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

package pascal.taie.analysis.graph.callgraph;

import pascal.taie.World;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;

import java.util.ArrayDeque;
import java.util.Deque;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.Queue;
import java.util.Set;

/**
 * Implementation of the CHA algorithm.
 */
class CHABuilder implements CGBuilder<Invoke, JMethod> {

    private ClassHierarchy hierarchy;

    @Override
    public CallGraph<Invoke, JMethod> build() {
        hierarchy = World.get().getClassHierarchy();
        return buildCallGraph(World.get().getMainMethod());
    }

    private CallGraph<Invoke, JMethod> buildCallGraph(JMethod entry) {
        DefaultCallGraph callGraph = new DefaultCallGraph();
        callGraph.addEntryMethod(entry);
        Queue<JMethod> workList = new ArrayDeque<>();
        callGraph.addReachableMethod(entry);
        workList.add(entry);
        while (!workList.isEmpty()) {
            JMethod caller = workList.remove();
            callGraph.callSitesIn(caller).forEach(callSite -> {
                for (JMethod callee : resolve(callSite)) {
                    callGraph.addEdge(new Edge<>(
                            CallGraphs.getCallKind(callSite), callSite, callee));
                    if (callGraph.addReachableMethod(callee)) {
                        workList.add(callee);
                    }
                }
            });
        }
        return callGraph;
    }

    /**
     * Resolves call targets (callees) of a call site via CHA.
     */
    private Set<JMethod> resolve(Invoke callSite) {
        CallKind callKind = CallGraphs.getCallKind(callSite);
        MethodRef methodRef = callSite.getMethodRef();
        JClass declaringClass = methodRef.getDeclaringClass();
        Subsignature subsignature = methodRef.getSubsignature();
        Set<JMethod> targets = new LinkedHashSet<>();

        if (callKind == CallKind.STATIC || callKind == CallKind.SPECIAL) {
            JMethod target = dispatch(declaringClass, subsignature);
            if (target != null) {
                targets.add(target);
            }
            return targets;
        }

        if (callKind != CallKind.VIRTUAL && callKind != CallKind.INTERFACE) {
            throw new UnsupportedOperationException(
                    "CHA does not support call kind " + callKind);
        }

        Deque<JClass> workList = new ArrayDeque<>();
        Set<JClass> visited = new HashSet<>();
        workList.add(declaringClass);
        while (!workList.isEmpty()) {
            JClass current = workList.removeFirst();
            if (!visited.add(current)) {
                continue;
            }
            if (current.isInterface()) {
                if (callKind == CallKind.INTERFACE) {
                    workList.addAll(hierarchy.getDirectSubinterfacesOf(current));
                    workList.addAll(hierarchy.getDirectImplementorsOf(current));
                }
            } else {
                if (!current.isAbstract()) {
                    JMethod target = dispatch(current, subsignature);
                    if (target != null) {
                        targets.add(target);
                    }
                }
                workList.addAll(hierarchy.getDirectSubclassesOf(current));
            }
        }
        return targets;
    }

    /**
     * Looks up the target method based on given class and method subsignature.
     *
     * @return the dispatched target method, or null if no satisfying method
     * can be found.
     */
    private JMethod dispatch(JClass jclass, Subsignature subsignature) {
        for (JClass current = jclass;
             current != null;
             current = current.getSuperClass()) {
            JMethod method = current.getDeclaredMethod(subsignature);
            if (method != null) {
                return method.isAbstract() ? null : method;
            }
        }
        return null;
    }
}
