# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can a biconnected nonchordal graph without a five-vertex clique have a real-rooted clique polynomial?

## Original statement

    Does there exist a finite simple undirected graph $G$ that is biconnected, is nonchordal, contains no clique on five vertices, and has a real-rooted ordinary clique polynomial? In other words, for this graph every $z\in\mathbb{C}$ satisfying $C(G,z)=0$ must satisfy $z\in\mathbb{R}$.

## Source or original work

    Hossein Teimoori Faal, Sums of Polynomials and Clique Roots, 2021 preprint, first version. Section Four, Question Four dot One, on page Five.

## Definitions and assumptions

    A graph is biconnected if it has at least three vertices, is connected, and remains connected after any one vertex is deleted. A graph is nonchordal if it contains an induced cycle of length at least four.
    
    For every nonnegative integer $k$, let $c_k(G)$ count the $k$-element sets of pairwise adjacent vertices, with $c_0(G)=1$. The ordinary clique polynomial is
    $$C(G,x)=\sum_{k=0}^{\omega(G)}c_k(G)x^k,$$
    where $\omega(G)$ is the size of a largest clique.
