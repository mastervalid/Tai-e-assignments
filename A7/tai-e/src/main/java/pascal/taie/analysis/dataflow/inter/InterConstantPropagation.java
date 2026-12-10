/*
 * Tai-e: A Static Analysis Framework for Java
 *
 * Copyright (C) 2022 Tian Tan <tiantan@nju.edu.cn>
 * Copyright (C) 2022 Yue Li <yueli@nju.edu.cn>
 *
 * This file is part of Tai-e.
 *
 * Tai-e is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License
 * as published by the Free Software Foundation, either version 3
 * of the License, or (at your option) any later version.
 *
 * Tai-e is distributed in the hope that it will be useful,but WITHOUT
 * ANY WARRANTY; without even the implied warranty of MERCHANTABILITY
 * or FITNESS FOR A PARTICULAR PURPOSE. See the GNU Lesser General
 * Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public
 * License along with Tai-e. If not, see <https://www.gnu.org/licenses/>.
 */

package pascal.taie.analysis.dataflow.inter;

import pascal.taie.World;
import pascal.taie.analysis.dataflow.analysis.constprop.CPFact;
import pascal.taie.analysis.dataflow.analysis.constprop.ConstantPropagation;
import pascal.taie.analysis.dataflow.analysis.constprop.Value;
import pascal.taie.analysis.graph.cfg.CFG;
import pascal.taie.analysis.graph.cfg.CFGBuilder;
import pascal.taie.analysis.graph.icfg.CallEdge;
import pascal.taie.analysis.graph.icfg.CallToReturnEdge;
import pascal.taie.analysis.graph.icfg.NormalEdge;
import pascal.taie.analysis.graph.icfg.ReturnEdge;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.config.AnalysisConfig;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.FieldAccess;
import pascal.taie.ir.exp.InstanceFieldAccess;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadArray;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreArray;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.JMethod;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;

/**
 * Implementation of interprocedural constant propagation for int values.
 */
public class InterConstantPropagation extends
        AbstractInterDataflowAnalysis<JMethod, Stmt, CPFact> {

    public static final String ID = "inter-constprop";

    private final ConstantPropagation cp;

    private PointerAnalysisResult pta;

    private final Map<LoadField, List<StoreField>> aliasedFieldStores =
            new HashMap<>();

    private final Map<LoadArray, List<StoreArray>> aliasedArrayStores =
            new HashMap<>();

    private final Map<Stmt, List<Stmt>> dependentLoads = new HashMap<>();

    private final Map<Stmt, Value> storedValues = new HashMap<>();

    private final Map<StoreArray, Value> storedIndexes = new HashMap<>();

    public InterConstantPropagation(AnalysisConfig config) {
        super(config);
        cp = new ConstantPropagation(new AnalysisConfig(ConstantPropagation.ID));
    }

    @Override
    protected void initialize() {
        String ptaId = getOptions().getString("pta");
        pta = World.get().getResult(ptaId);
        initializeAliasInfo();
    }

    private void initializeAliasInfo() {
        aliasedFieldStores.clear();
        aliasedArrayStores.clear();
        dependentLoads.clear();
        storedValues.clear();
        storedIndexes.clear();

        List<LoadField> fieldLoads = new ArrayList<>();
        List<StoreField> fieldStores = new ArrayList<>();
        List<LoadArray> arrayLoads = new ArrayList<>();
        List<StoreArray> arrayStores = new ArrayList<>();
        for (Stmt stmt : icfg.getNodes()) {
            if (stmt instanceof LoadField load
                    && ConstantPropagation.canHoldInt(load.getLValue())) {
                fieldLoads.add(load);
            } else if (stmt instanceof StoreField store
                    && ConstantPropagation.canHoldInt(store.getRValue())) {
                fieldStores.add(store);
            } else if (stmt instanceof LoadArray load
                    && ConstantPropagation.canHoldInt(load.getLValue())) {
                arrayLoads.add(load);
            } else if (stmt instanceof StoreArray store
                    && ConstantPropagation.canHoldInt(store.getRValue())) {
                arrayStores.add(store);
            }
        }

        for (LoadField load : fieldLoads) {
            List<StoreField> stores = new ArrayList<>();
            for (StoreField store : fieldStores) {
                if (mayAlias(store, load)) {
                    stores.add(store);
                    addDependency(store, load);
                }
            }
            aliasedFieldStores.put(load, stores);
        }
        for (LoadArray load : arrayLoads) {
            List<StoreArray> stores = new ArrayList<>();
            for (StoreArray store : arrayStores) {
                if (mayAlias(store.getArrayAccess().getBase(),
                        load.getArrayAccess().getBase())) {
                    stores.add(store);
                    addDependency(store, load);
                }
            }
            aliasedArrayStores.put(load, stores);
        }
    }

    private boolean mayAlias(StoreField store, LoadField load) {
        if (store.isStatic() != load.isStatic()
                || !Objects.equals(store.getFieldRef().resolve(),
                load.getFieldRef().resolve())) {
            return false;
        }
        if (store.isStatic()) {
            return true;
        }
        Var storeBase = ((InstanceFieldAccess) store.getFieldAccess()).getBase();
        Var loadBase = ((InstanceFieldAccess) load.getFieldAccess()).getBase();
        return mayAlias(storeBase, loadBase);
    }

    private boolean mayAlias(Var base1, Var base2) {
        Set<Obj> pointsTo1 = pta.getPointsToSet(base1);
        Set<Obj> pointsTo2 = pta.getPointsToSet(base2);
        for (Obj obj : pointsTo1) {
            if (pointsTo2.contains(obj)) {
                return true;
            }
        }
        return false;
    }

    private void addDependency(Stmt store, Stmt load) {
        dependentLoads.computeIfAbsent(store, ignored -> new ArrayList<>())
                .add(load);
    }

    private void reprocessDependentLoads(Stmt store) {
        List<Stmt> loads = dependentLoads.get(store);
        if (loads != null) {
            loads.forEach(solver::enqueue);
        }
    }

    private void updateStoredValue(Stmt store, Value value) {
        Value oldValue = storedValues.getOrDefault(store, Value.getUndef());
        Value newValue = cp.meetValue(oldValue, value);
        if (!newValue.equals(oldValue)) {
            storedValues.put(store, newValue);
            reprocessDependentLoads(store);
        }
    }

    private void updateArrayStore(StoreArray store, CPFact in) {
        updateStoredValue(store, in.get(store.getRValue()));
        Value oldIndex = storedIndexes.getOrDefault(store, Value.getUndef());
        Value newIndex = cp.meetValue(oldIndex,
                in.get(store.getArrayAccess().getIndex()));
        if (!newIndex.equals(oldIndex)) {
            storedIndexes.put(store, newIndex);
            reprocessDependentLoads(store);
        }
    }

    private Value getFieldValue(LoadField load) {
        Value value = Value.getUndef();
        for (StoreField store :
                aliasedFieldStores.getOrDefault(load, List.of())) {
            value = cp.meetValue(value,
                    storedValues.getOrDefault(store, Value.getUndef()));
        }
        return value;
    }

    private Value getArrayValue(LoadArray load, CPFact in) {
        Value value = Value.getUndef();
        Value loadIndex = in.get(load.getArrayAccess().getIndex());
        for (StoreArray store :
                aliasedArrayStores.getOrDefault(load, List.of())) {
            Value storeIndex = storedIndexes.getOrDefault(store,
                    Value.getUndef());
            if (mayAliasIndex(loadIndex, storeIndex)) {
                value = cp.meetValue(value,
                        storedValues.getOrDefault(store, Value.getUndef()));
                if (value.isNAC()) {
                    break;
                }
            }
        }
        return value;
    }

    private static boolean mayAliasIndex(Value index1, Value index2) {
        if (index1.isUndef() || index2.isUndef()) {
            return false;
        }
        if (index1.isNAC() || index2.isNAC()) {
            return true;
        }
        return index1.getConstant() == index2.getConstant();
    }

    private boolean updateOutFact(CPFact in, Var lhs, Value value,
                                  CPFact out) {
        CPFact newOut = in.copy();
        newOut.update(lhs, value);
        boolean changed = !newOut.equals(out);
        if (changed) {
            out.clear();
            out.copyFrom(newOut);
        }
        return changed;
    }

    @Override
    public boolean isForward() {
        return cp.isForward();
    }

    @Override
    public CPFact newBoundaryFact(Stmt boundary) {
        IR ir = icfg.getContainingMethodOf(boundary).getIR();
        return cp.newBoundaryFact(ir.getResult(CFGBuilder.ID));
    }

    @Override
    public CPFact newInitialFact() {
        return cp.newInitialFact();
    }

    @Override
    public void meetInto(CPFact fact, CPFact target) {
        cp.meetInto(fact, target);
    }

    @Override
    protected boolean transferCallNode(Stmt stmt, CPFact in, CPFact out) {
        boolean changed = !in.equals(out);
        if (changed) {
            out.clear();
            out.copyFrom(in);
        }
        return changed;
    }

    @Override
    protected boolean transferNonCallNode(Stmt stmt, CPFact in, CPFact out) {
        if (stmt instanceof LoadField load
                && ConstantPropagation.canHoldInt(load.getLValue())) {
            return updateOutFact(in, load.getLValue(), getFieldValue(load), out);
        }
        if (stmt instanceof LoadArray load
                && ConstantPropagation.canHoldInt(load.getLValue())) {
            return updateOutFact(in, load.getLValue(),
                    getArrayValue(load, in), out);
        }
        if (stmt instanceof StoreField store
                && ConstantPropagation.canHoldInt(store.getRValue())) {
            updateStoredValue(store, in.get(store.getRValue()));
        } else if (stmt instanceof StoreArray store
                && ConstantPropagation.canHoldInt(store.getRValue())) {
            updateArrayStore(store, in);
        }
        return cp.transferNode(stmt, in, out);
    }

    @Override
    protected CPFact transferNormalEdge(NormalEdge<Stmt> edge, CPFact out) {
        return out.copy();
    }

    @Override
    protected CPFact transferCallToReturnEdge(CallToReturnEdge<Stmt> edge, CPFact out) {
        CPFact result = out.copy();
        Var lhs = ((Invoke) edge.getSource()).getLValue();
        if (lhs != null) {
            result.remove(lhs);
        }
        return result;
    }

    @Override
    protected CPFact transferCallEdge(CallEdge<Stmt> edge, CPFact callSiteOut) {
        Invoke invoke = (Invoke) edge.getSource();
        IR calleeIR = edge.getCallee().getIR();
        CPFact result = new CPFact();
        for (int i = 0; i < calleeIR.getParams().size(); i++) {
            Var param = calleeIR.getParam(i);
            if (ConstantPropagation.canHoldInt(param)) {
                result.update(param,
                        callSiteOut.get(invoke.getInvokeExp().getArg(i)));
            }
        }
        return result;
    }

    @Override
    protected CPFact transferReturnEdge(ReturnEdge<Stmt> edge, CPFact returnOut) {
        Invoke callSite = (Invoke) edge.getCallSite();
        Var lhs = callSite.getLValue();
        CPFact result = new CPFact();
        if (lhs != null && ConstantPropagation.canHoldInt(lhs)) {
            Value returnValue = Value.getUndef();
            for (Var returnVar : edge.getReturnVars()) {
                returnValue = cp.meetValue(returnValue, returnOut.get(returnVar));
            }
            result.update(lhs, returnValue);
        }
        return result;
    }
}
