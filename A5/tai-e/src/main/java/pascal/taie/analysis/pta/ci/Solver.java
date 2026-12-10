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

package pascal.taie.analysis.pta.ci;

import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.Logger;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.CallGraphs;
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.DefaultCallGraph;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.heap.HeapModel;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.ir.exp.InvokeExp;
import pascal.taie.ir.exp.ReferenceLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadArray;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.StmtVisitor;
import pascal.taie.ir.stmt.StoreArray;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.AnalysisException;
import pascal.taie.language.type.Type;

import java.util.List;

class Solver {

    private static final Logger logger = LogManager.getLogger(Solver.class);

    private final HeapModel heapModel;

    private DefaultCallGraph callGraph;

    private PointerFlowGraph pointerFlowGraph;

    private WorkList workList;

    private StmtProcessor stmtProcessor;

    Solver(HeapModel heapModel) {
        this.heapModel = heapModel;
    }

    /**
     * Runs pointer analysis algorithm.
     */
    void solve() {
        initialize();
        analyze();
    }

    /**
     * Initializes pointer analysis.
     */
    private void initialize() {
        workList = new WorkList();
        pointerFlowGraph = new PointerFlowGraph();
        callGraph = new DefaultCallGraph();
        stmtProcessor = new StmtProcessor();
        // initialize main method
        JMethod main = World.get().getMainMethod();
        callGraph.addEntryMethod(main);
        addReachable(main);
    }

    /**
     * Processes new reachable method.
     */
    private void addReachable(JMethod method) {
        if (callGraph.addReachableMethod(method) && !method.isAbstract()) {
            method.getIR().forEach(stmt -> stmt.accept(stmtProcessor));
        }
    }

    /**
     * Processes statements in new reachable methods.
     */
    private class StmtProcessor implements StmtVisitor<Void> {

        @Override
        public Void visit(New stmt) {
            Pointer pointer = pointerFlowGraph.getVarPtr(stmt.getLValue());
            workList.addEntry(pointer, new PointsToSet(heapModel.getObj(stmt)));
            return null;
        }

        @Override
        public Void visit(AssignLiteral stmt) {
            if (stmt.getRValue() instanceof ReferenceLiteral literal) {
                Pointer pointer = pointerFlowGraph.getVarPtr(stmt.getLValue());
                workList.addEntry(pointer,
                        new PointsToSet(heapModel.getConstantObj(literal)));
            }
            return null;
        }

        @Override
        public Void visit(Copy stmt) {
            addPFGEdge(pointerFlowGraph.getVarPtr(stmt.getRValue()),
                    pointerFlowGraph.getVarPtr(stmt.getLValue()));
            return null;
        }

        @Override
        public Void visit(LoadField stmt) {
            if (stmt.isStatic()) {
                addPFGEdge(pointerFlowGraph.getStaticField(
                                stmt.getFieldRef().resolve()),
                        pointerFlowGraph.getVarPtr(stmt.getLValue()));
            }
            return null;
        }

        @Override
        public Void visit(StoreField stmt) {
            if (stmt.isStatic()) {
                addPFGEdge(pointerFlowGraph.getVarPtr(stmt.getRValue()),
                        pointerFlowGraph.getStaticField(
                                stmt.getFieldRef().resolve()));
            }
            return null;
        }

        @Override
        public Void visit(Invoke stmt) {
            if (stmt.isStatic()) {
                processCall(stmt, null, null);
            }
            return null;
        }
    }

    /**
     * Adds an edge "source -> target" to the PFG.
     */
    private void addPFGEdge(Pointer source, Pointer target) {
        if (pointerFlowGraph.addEdge(source, target)) {
            PointsToSet pointsToSet = source.getPointsToSet();
            if (!pointsToSet.isEmpty()) {
                workList.addEntry(target, pointsToSet);
            }
        }
    }

    /**
     * Processes work-list entries until the work-list is empty.
     */
    private void analyze() {
        while (!workList.isEmpty()) {
            WorkList.Entry entry = workList.pollEntry();
            Pointer pointer = entry.pointer();
            PointsToSet diff = propagate(pointer, entry.pointsToSet());
            if (diff.isEmpty()) {
                continue;
            }
            for (Pointer successor : pointerFlowGraph.getSuccsOf(pointer)) {
                workList.addEntry(successor, diff);
            }
            if (pointer instanceof VarPtr varPtr) {
                Var var = varPtr.getVar();
                for (Obj obj : diff) {
                    for (LoadField stmt : var.getLoadFields()) {
                        addPFGEdge(pointerFlowGraph.getInstanceField(
                                        obj, stmt.getFieldRef().resolve()),
                                pointerFlowGraph.getVarPtr(stmt.getLValue()));
                    }
                    for (StoreField stmt : var.getStoreFields()) {
                        addPFGEdge(pointerFlowGraph.getVarPtr(stmt.getRValue()),
                                pointerFlowGraph.getInstanceField(
                                        obj, stmt.getFieldRef().resolve()));
                    }
                    for (LoadArray stmt : var.getLoadArrays()) {
                        addPFGEdge(pointerFlowGraph.getArrayIndex(obj),
                                pointerFlowGraph.getVarPtr(stmt.getLValue()));
                    }
                    for (StoreArray stmt : var.getStoreArrays()) {
                        addPFGEdge(pointerFlowGraph.getVarPtr(stmt.getRValue()),
                                pointerFlowGraph.getArrayIndex(obj));
                    }
                    processCall(var, obj);
                }
            }
        }
    }

    /**
     * Propagates pointsToSet to pt(pointer) and its PFG successors,
     * returns the difference set of pointsToSet and pt(pointer).
     */
    private PointsToSet propagate(Pointer pointer, PointsToSet pointsToSet) {
        PointsToSet diff = new PointsToSet();
        for (Obj obj : pointsToSet) {
            if (pointer.getPointsToSet().addObject(obj)) {
                diff.addObject(obj);
            }
        }
        return diff;
    }

    /**
     * Processes instance calls when points-to set of the receiver variable changes.
     *
     * @param var the variable that holds receiver objects
     * @param recv a new discovered object pointed by the variable.
     */
    private void processCall(Var var, Obj recv) {
        for (Invoke callSite : var.getInvokes()) {
            processCall(callSite, var, recv);
        }
    }

    private void processCall(Invoke callSite, Var receiver, Obj recv) {
        JMethod callee = resolveCallee(recv, callSite);
        if (callee == null) {
            logger.warn("Cannot resolve callee of {} for receiver {}",
                    callSite, recv);
            return;
        }
        CallKind callKind = CallGraphs.getCallKind(callSite);
        if (!callGraph.addEdge(new Edge<>(callKind, callSite, callee))) {
            return;
        }
        addReachable(callee);
        if (callee.isAbstract()) {
            return;
        }

        var calleeIR = callee.getIR();
        if (receiver != null && calleeIR.getThis() != null) {
            addPFGEdge(pointerFlowGraph.getVarPtr(receiver),
                    pointerFlowGraph.getVarPtr(calleeIR.getThis()));
        }

        InvokeExp invokeExp = callSite.getInvokeExp();
        List<Var> args = invokeExp.getArgs();
        List<Var> params = calleeIR.getParams();
        if (args.size() != params.size()) {
            throw new AnalysisException("Mismatched arguments at " + callSite
                    + " for callee " + callee);
        }
        for (int i = 0; i < args.size(); ++i) {
            addPFGEdge(pointerFlowGraph.getVarPtr(args.get(i)),
                    pointerFlowGraph.getVarPtr(params.get(i)));
        }

        Var result = callSite.getResult();
        if (result != null) {
            for (Var returnVar : calleeIR.getReturnVars()) {
                addPFGEdge(pointerFlowGraph.getVarPtr(returnVar),
                        pointerFlowGraph.getVarPtr(result));
            }
        }
    }

    /**
     * Resolves the callee of a call site with the receiver object.
     *
     * @param recv     the receiver object of the method call. If the callSite
     *                 is static, this parameter is ignored (i.e., can be null).
     * @param callSite the call site to be resolved.
     * @return the resolved callee.
     */
    private JMethod resolveCallee(Obj recv, Invoke callSite) {
        Type type = recv != null ? recv.getType() : null;
        return CallGraphs.resolveCallee(type, callSite);
    }

    CIPTAResult getResult() {
        return new CIPTAResult(pointerFlowGraph, callGraph);
    }
}
