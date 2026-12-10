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

package pascal.taie.analysis.dataflow.analysis;

import pascal.taie.analysis.MethodAnalysis;
import pascal.taie.analysis.dataflow.analysis.constprop.CPFact;
import pascal.taie.analysis.dataflow.analysis.constprop.ConstantPropagation;
import pascal.taie.analysis.dataflow.analysis.constprop.Value;
import pascal.taie.analysis.dataflow.fact.DataflowResult;
import pascal.taie.analysis.dataflow.fact.SetFact;
import pascal.taie.analysis.graph.cfg.CFG;
import pascal.taie.analysis.graph.cfg.CFGBuilder;
import pascal.taie.analysis.graph.cfg.Edge;
import pascal.taie.config.AnalysisConfig;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ArithmeticExp;
import pascal.taie.ir.exp.ArrayAccess;
import pascal.taie.ir.exp.CastExp;
import pascal.taie.ir.exp.FieldAccess;
import pascal.taie.ir.exp.NewExp;
import pascal.taie.ir.exp.RValue;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.AssignStmt;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.SwitchStmt;

import java.util.ArrayDeque;
import java.util.Comparator;
import java.util.Deque;
import java.util.HashSet;
import java.util.Set;
import java.util.TreeSet;

public class DeadCodeDetection extends MethodAnalysis {

    public static final String ID = "deadcode";

    public DeadCodeDetection(AnalysisConfig config) {
        super(config);
    }

    @Override
    public Set<Stmt> analyze(IR ir) {
        // obtain CFG
        CFG<Stmt> cfg = ir.getResult(CFGBuilder.ID);
        // obtain result of constant propagation
        DataflowResult<Stmt, CPFact> constants =
                ir.getResult(ConstantPropagation.ID);
        // obtain result of live variable analysis
        DataflowResult<Stmt, SetFact<Var>> liveVars =
                ir.getResult(LiveVariableAnalysis.ID);
        // keep statements (dead code) sorted in the resulting set
        Set<Stmt> deadCode = new TreeSet<>(Comparator.comparing(Stmt::getIndex));
        Set<Stmt> reachable = new HashSet<>();
        Deque<Stmt> worklist = new ArrayDeque<>();
        worklist.add(cfg.getEntry());
        while (!worklist.isEmpty()) {
            Stmt stmt = worklist.removeFirst();
            if (!reachable.add(stmt)) {
                continue;
            }
            for (Edge<Stmt> edge : cfg.getOutEdgesOf(stmt)) {
                if (isReachableEdge(stmt, edge, constants.getInFact(stmt))) {
                    worklist.addLast(edge.getTarget());
                }
            }
        }

        for (Stmt stmt : ir) {
            if (!reachable.contains(stmt)) {
                deadCode.add(stmt);
            } else if (stmt instanceof AssignStmt<?, ?> assignStmt
                    && assignStmt.getLValue() instanceof Var var
                    && !liveVars.getOutFact(stmt).contains(var)
                    && hasNoSideEffect(assignStmt.getRValue())) {
                deadCode.add(stmt);
            }
        }
        return deadCode;
    }

    private static boolean isReachableEdge(Stmt stmt, Edge<Stmt> edge,
                                           CPFact constants) {
        if (stmt instanceof If ifStmt) {
            Value condition = ConstantPropagation.evaluate(
                    ifStmt.getCondition(), constants);
            if (condition.isConstant()) {
                boolean isTrue = condition.getConstant() != 0;
                if (edge.getKind() == Edge.Kind.IF_TRUE) {
                    return isTrue;
                }
                if (edge.getKind() == Edge.Kind.IF_FALSE) {
                    return !isTrue;
                }
            }
        } else if (stmt instanceof SwitchStmt switchStmt) {
            Value value = ConstantPropagation.evaluate(
                    switchStmt.getVar(), constants);
            if (value.isConstant()) {
                int constant = value.getConstant();
                if (edge.getKind() == Edge.Kind.SWITCH_CASE) {
                    return edge.getCaseValue() == constant;
                }
                if (edge.getKind() == Edge.Kind.SWITCH_DEFAULT) {
                    return !switchStmt.getCaseValues().contains(constant);
                }
            }
        }
        return true;
    }

    /**
     * @return true if given RValue has no side effect, otherwise false.
     */
    private static boolean hasNoSideEffect(RValue rvalue) {
        // new expression modifies the heap
        if (rvalue instanceof NewExp ||
                // cast may trigger ClassCastException
                rvalue instanceof CastExp ||
                // static field access may trigger class initialization
                // instance field access may trigger NPE
                rvalue instanceof FieldAccess ||
                // array access may trigger NPE
                rvalue instanceof ArrayAccess) {
            return false;
        }
        if (rvalue instanceof ArithmeticExp) {
            ArithmeticExp.Op op = ((ArithmeticExp) rvalue).getOperator();
            // may trigger DivideByZeroException
            return op != ArithmeticExp.Op.DIV && op != ArithmeticExp.Op.REM;
        }
        return true;
    }
}
