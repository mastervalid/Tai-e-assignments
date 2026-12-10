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

package pascal.taie.analysis.pta.plugin.taint;

import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.Logger;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.CallGraph;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.cs.Solver;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.Type;
import pascal.taie.util.AnalysisException;

import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;

public class TaintAnalysiss {

    private static final Logger logger = LogManager.getLogger(TaintAnalysiss.class);

    private final TaintManager manager;

    private final TaintConfig config;

    private final Solver solver;

    private final CSManager csManager;

    private final Context emptyContext;

    private final Map<CSVar, Set<TransferTarget>> transferTargets =
            new HashMap<>();

    private record TransferTarget(CSVar target, Type type) {
    }

    public TaintAnalysiss(Solver solver) {
        manager = new TaintManager();
        this.solver = solver;
        csManager = solver.getCSManager();
        emptyContext = solver.getContextSelector().getEmptyContext();
        config = TaintConfig.readConfig(
                solver.getOptions().getString("taint-config"),
                World.get().getClassHierarchy(),
                World.get().getTypeSystem());
        logger.info(config);
    }

    public void onCall(CSCallSite callSite, JMethod callee) {
        Invoke invoke = callSite.getCallSite();
        for (Source source : config.getSources()) {
            if (source.method().equals(callee) && invoke.getResult() != null) {
                Obj taint = manager.makeTaint(invoke, source.type());
                CSVar result = csManager.getCSVar(
                        callSite.getContext(), invoke.getResult());
                solver.addTaint(result, csManager.getCSObj(emptyContext, taint));
            }
        }
        for (TaintTransfer transfer : config.getTransfers()) {
            if (transfer.method().equals(callee)) {
                registerTransfer(callSite, transfer);
            }
        }
    }

    public void onNewPointsToSet(CSVar pointer, PointsToSet pointsToSet) {
        propagateTaints(pointer, pointsToSet);
    }

    private void registerTransfer(CSCallSite callSite,
                                  TaintTransfer transfer) {
        Invoke invoke = callSite.getCallSite();
        Var from = getTransferVariable(invoke, transfer.from(), false);
        Var to = getTransferVariable(invoke, transfer.to(), true);
        if (to == null) {
            return;
        }
        CSVar fromVar = csManager.getCSVar(callSite.getContext(), from);
        CSVar toVar = csManager.getCSVar(callSite.getContext(), to);
        TransferTarget target = new TransferTarget(toVar, transfer.type());
        if (transferTargets.computeIfAbsent(fromVar, ignored -> new HashSet<>())
                .add(target)) {
            propagateTaints(fromVar, fromVar.getPointsToSet());
        }
    }

    private Var getTransferVariable(Invoke invoke, int index, boolean target) {
        if (index == TaintTransfer.BASE) {
            if (invoke.getInvokeExp() instanceof InvokeInstanceExp instanceExp) {
                return instanceExp.getBase();
            }
            throw new AnalysisException(
                    "Taint transfer refers to a base variable at a static call: "
                            + invoke);
        }
        if (index == TaintTransfer.RESULT) {
            Var result = invoke.getResult();
            if (result == null && target) {
                return null;
            }
            if (result == null) {
                throw new AnalysisException(
                        "Taint transfer reads the result of a void call: " + invoke);
            }
            return result;
        }
        if (index >= 0 && index < invoke.getInvokeExp().getArgCount()) {
            return invoke.getInvokeExp().getArg(index);
        }
        throw new AnalysisException(
                "Invalid taint-transfer variable index " + index
                        + " at call: " + invoke);
    }

    private void propagateTaints(CSVar from, PointsToSet pointsToSet) {
        Set<TransferTarget> targets = transferTargets.get(from);
        if (targets == null) {
            return;
        }
        for (CSObj csObj : pointsToSet) {
            Obj obj = csObj.getObject();
            if (!manager.isTaint(obj)) {
                continue;
            }
            Invoke sourceCall = manager.getSourceCall(obj);
            for (TransferTarget target : targets) {
                Obj transferred = manager.makeTaint(sourceCall, target.type());
                solver.addTaint(target.target(),
                        csManager.getCSObj(emptyContext, transferred));
            }
        }
    }

    public void onFinish() {
        Set<TaintFlow> taintFlows = collectTaintFlows();
        solver.getResult().storeResult(getClass().getName(), taintFlows);
    }

    private Set<TaintFlow> collectTaintFlows() {
        Set<TaintFlow> taintFlows = new TreeSet<>();
        PointerAnalysisResult result = solver.getResult();
        CallGraph<CSCallSite, CSMethod> callGraph = result.getCSCallGraph();
        for (CSMethod method : callGraph.reachableMethods().toList()) {
            for (CSCallSite callSite : callGraph.getCallSitesIn(method)) {
                Invoke invoke = callSite.getCallSite();
                Set<CSMethod> callees = callGraph.getCalleesOf(callSite);
                for (Sink sink : config.getSinks()) {
                    if (callees.stream().noneMatch(
                            callee -> callee.getMethod().equals(sink.method()))) {
                        continue;
                    }
                    int index = sink.index();
                    if (index < 0 || index >= invoke.getInvokeExp().getArgCount()) {
                        throw new AnalysisException(
                                "Invalid sink argument index " + index
                                        + " at call: " + invoke);
                    }
                    CSVar arg = csManager.getCSVar(callSite.getContext(),
                            invoke.getInvokeExp().getArg(index));
                    for (CSObj csObj : arg.getPointsToSet()) {
                        Obj obj = csObj.getObject();
                        if (manager.isTaint(obj)) {
                            taintFlows.add(new TaintFlow(
                                    manager.getSourceCall(obj), invoke, index));
                        }
                    }
                }
            }
        }
        return taintFlows;
    }
}
