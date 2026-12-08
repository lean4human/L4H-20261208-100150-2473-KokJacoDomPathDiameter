# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Johan Kok’s Conjecture 2.9 on Dom-Path Length and the Diameter of Linear Jaco Graphs

## Original statement

    In arXiv:2507.16500v1, Johan Kok’s Conjecture 2.9 asserts that for every integer $n\ge 1$ the primary minimal dom-path $P_d$ satisfies
    $$
    \ell(P_d)-\operatorname{diam}(J_n(x))\le 1.
    $$
    Here $\ell$ counts edges. Every primary minimal dom-path satisfies $\operatorname{DomPath}_n(P)$, the admissibility condition from Observation 2.7 described below. In particular, the conjecture implies the following existence statement, which is the Lean target. Does it hold?
    $$
    \forall n\ge 1,\ \exists P:v_1\leadsto v_n,\quad
    \operatorname{DomPath}_n(P)\ \land\ \ell(P)\le\operatorname{diam}(J_n(x))+1.
    $$
    This implication uses only the admissibility of the primary path. A refutation of the existence statement at $n=33$ therefore refutes the original bound for every choice of primary minimal dom-path there.

## Source or original work

    Johan Kok, Integer sequences with conjectured relation with certain graph parameters of the family of linear Jaco graphs, arXiv:2507.16500v1, 22 July 2025. DOI 10.48550/arXiv.2507.16500. §2.3, Conjecture 2.9, printed p. 7. Observation 2.7, printed pp. 6–7, defines the primary minimal dom-path.

## Definitions and assumptions

    The finite linear Jaco graph $J_n(x)$ is a simple undirected graph on $v_1,\ldots,v_n$. For positive labels, define the earlier-neighbor count $d_i$ and right endpoint $r_i$ recursively by
    $$
    d_i=\#\{j:1\le j<i,\ i\le r_j\},\qquad r_i=2i-d_i.
    $$
    For $1\le i<j\le n$, the condition $j\le r_i$ is necessary and sufficient for an edge between $v_i$ and $v_j$.
    
    For a graph $H$, a $\gamma$-set is a dominating set of least cardinality. A vertex is dominated when it belongs to the set or has a neighbor in it. An admissible $P$ is a simple path from $v_1$ to $v_n$ for which a single set $D\subseteq V(P)$ is a $\gamma$-set of both $P$ and $J_n(x)$. For domination on $P$, use only the edges between consecutive vertices of the path. The diameter is the maximum shortest-path distance over all pairs of vertices, measured in edges.
