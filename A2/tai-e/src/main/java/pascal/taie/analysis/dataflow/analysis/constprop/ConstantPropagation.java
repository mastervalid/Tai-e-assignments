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

package pascal.taie.analysis.dataflow.analysis.constprop;

import pascal.taie.analysis.dataflow.analysis.AbstractDataflowAnalysis;
import pascal.taie.analysis.graph.cfg.CFG;
import pascal.taie.config.AnalysisConfig;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ArithmeticExp;
import pascal.taie.ir.exp.BinaryExp;
import pascal.taie.ir.exp.BitwiseExp;
import pascal.taie.ir.exp.ConditionExp;
import pascal.taie.ir.exp.Exp;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.LValue;
import pascal.taie.ir.exp.ShiftExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.DefinitionStmt;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.type.PrimitiveType;
import pascal.taie.language.type.Type;
import pascal.taie.util.AnalysisException;

public class ConstantPropagation extends
        AbstractDataflowAnalysis<Stmt, CPFact> {

    public static final String ID = "constprop";

    public ConstantPropagation(AnalysisConfig config) {
        super(config);
    }

    @Override
    public boolean isForward() {
        return true;
    }

    @Override
    public CPFact newBoundaryFact(CFG<Stmt> cfg) {
        CPFact boundary = new CPFact();
        IR ir = cfg.getIR();
        for (Var param : ir.getParams()) {
            if (canHoldInt(param)) {
                boundary.update(param, Value.getNAC());
            }
        }
        return boundary;
    }

    @Override
    public CPFact newInitialFact() {
        return new CPFact();
    }

    @Override
    public void meetInto(CPFact fact, CPFact target) {
        fact.forEach((var, value) -> {
            if (canHoldInt(var)) {
                target.update(var, meetValue(value, target.get(var)));
            }
        });
    }

    /**
     * Meets two Values.
     */
    public Value meetValue(Value v1, Value v2) {
        if (v1.isUndef()) {
            return v2;
        }
        if (v2.isUndef()) {
            return v1;
        }
        return v1.equals(v2) ? v1 : Value.getNAC();
    }

    @Override
    public boolean transferNode(Stmt stmt, CPFact in, CPFact out) {
        CPFact newOut = in.copy();
        if (stmt instanceof DefinitionStmt<?, ?> definitionStmt) {
            LValue lValue = definitionStmt.getLValue();
            if (lValue instanceof Var var && canHoldInt(var)) {
                newOut.update(var, evaluate(definitionStmt.getRValue(), in));
            }
        }
        boolean changed = !newOut.equals(out);
        if (changed) {
            out.clear();
            out.copyFrom(newOut);
        }
        return changed;
    }

    /**
     * @return true if the given variable can hold integer value, otherwise false.
     */
    public static boolean canHoldInt(Var var) {
        Type type = var.getType();
        if (type instanceof PrimitiveType) {
            switch ((PrimitiveType) type) {
                case BYTE:
                case SHORT:
                case INT:
                case CHAR:
                case BOOLEAN:
                    return true;
            }
        }
        return false;
    }

    /**
     * Evaluates the {@link Value} of given expression.
     *
     * @param exp the expression to be evaluated
     * @param in  IN fact of the statement
     * @return the resulting {@link Value}
     */
    public static Value evaluate(Exp exp, CPFact in) {
        if (exp instanceof IntLiteral literal) {
            return Value.makeConstant(literal.getValue());
        }
        if (exp instanceof Var var) {
            return canHoldInt(var) ? in.get(var) : Value.getNAC();
        }
        if (!(exp instanceof BinaryExp binaryExp)
                || !(binaryExp instanceof ArithmeticExp
                || binaryExp instanceof ConditionExp
                || binaryExp instanceof ShiftExp
                || binaryExp instanceof BitwiseExp)) {
            return Value.getNAC();
        }

        Var operand1 = binaryExp.getOperand1();
        Var operand2 = binaryExp.getOperand2();
        if (!canHoldInt(operand1) || !canHoldInt(operand2)) {
            return Value.getNAC();
        }
        Value value1 = in.get(operand1);
        Value value2 = in.get(operand2);

        if (binaryExp instanceof ArithmeticExp arithmeticExp
                && (arithmeticExp.getOperator() == ArithmeticExp.Op.DIV
                || arithmeticExp.getOperator() == ArithmeticExp.Op.REM)
                && value2.isConstant() && value2.getConstant() == 0) {
            return Value.getUndef();
        }
        if (value1.isNAC() || value2.isNAC()) {
            return Value.getNAC();
        }
        if (value1.isUndef() || value2.isUndef()) {
            return Value.getUndef();
        }

        int int1 = value1.getConstant();
        int int2 = value2.getConstant();
        if (binaryExp instanceof ArithmeticExp arithmeticExp) {
            int result = switch (arithmeticExp.getOperator()) {
                case ADD -> int1 + int2;
                case SUB -> int1 - int2;
                case MUL -> int1 * int2;
                case DIV -> int1 / int2;
                case REM -> int1 % int2;
            };
            return Value.makeConstant(result);
        }
        if (binaryExp instanceof ConditionExp conditionExp) {
            boolean result = switch (conditionExp.getOperator()) {
                case EQ -> int1 == int2;
                case NE -> int1 != int2;
                case LT -> int1 < int2;
                case GT -> int1 > int2;
                case LE -> int1 <= int2;
                case GE -> int1 >= int2;
            };
            return Value.makeConstant(result ? 1 : 0);
        }
        if (binaryExp instanceof ShiftExp shiftExp) {
            int result = switch (shiftExp.getOperator()) {
                case SHL -> int1 << int2;
                case SHR -> int1 >> int2;
                case USHR -> int1 >>> int2;
            };
            return Value.makeConstant(result);
        }
        if (binaryExp instanceof BitwiseExp bitwiseExp) {
            int result = switch (bitwiseExp.getOperator()) {
                case OR -> int1 | int2;
                case AND -> int1 & int2;
                case XOR -> int1 ^ int2;
            };
            return Value.makeConstant(result);
        }
        return Value.getNAC();
    }
}
