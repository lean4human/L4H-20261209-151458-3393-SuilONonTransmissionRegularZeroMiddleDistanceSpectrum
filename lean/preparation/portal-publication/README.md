# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Suil O’s classification question for non-transmission-regular graphs with three distance eigenvalues

## Original statement

    Let \(G\) be a finite connected simple graph whose distance matrix has exactly three distinct eigenvalues, with \(0\) the middle one. Suppose \(G\) is not transmission-regular. Must \(G\) be isomorphic to \(G_{36}\) or \(G_{55}\)?

## Source or original work

    Suil O, Graphs with three distinct distance eigenvalues, one of which is zero, arXiv:2611.00126v1 (2026). Section 4, “Concluding Remarks,” final sentence (printed p. 10).

## Definitions and assumptions

    The entry \(D(G)_{uv}=d_G(u,v)\) is the shortest-path length in edges. A vertex has transmission \(\sum_{v\in V(G)}d_G(u,v)\), and transmission regularity means that this sum is the same for all vertices. The Lean target uses the set of distinct real eigenvalues \(\{0,a,b\}\) with \(a<0<b\).
    
    Seidel switching with respect to a vertex set \(X\) exchanges edges and nonedges across \(X\) and its complement. The graph \(G_{36}\) is the switch of the lattice graph \(L_2(6)=K_6\square K_6\) with respect to one column. The graph \(G_{55}\) is the switch of the triangular graph \(T(11)\) with respect to the ten pairs containing one fixed point. The vertices of \(T(11)\) are the two-element subsets of an eleven-element set, with distinct pairs adjacent when they intersect.
