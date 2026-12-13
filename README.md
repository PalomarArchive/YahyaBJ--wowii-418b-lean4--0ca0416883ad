# Written on the Wall II: Conjecture 418b

This repository contains a standalone Lean 4.36.0 and Mathlib v4.36.0 independent proof of Conjecture 418b from E. DeLaViña's *Written on the Wall II (Conjectures of Graffiti.pc)*.

## Theorem statement

Let $G$ be a finite simple connected graph on $n > 3$ vertices. Let $A$ be the set of vertices of minimum degree in $G$, $N(A)$ the open neighborhood of $A$, $i(G)$ the independent domination number of $G$, $\alpha(G[V \setminus A])$ the independence number of the subgraph induced by $V \setminus A$, $|E(G[N(A)])|$ the number of edges of $G$ with both endpoints in $N(A)$, and $p(G)$ the path covering number of $G$. Then

$$i(G) \le \alpha(G[V \setminus A]) + |E(G[N(A)])| \, p(G).$$

In `Challenge.lean`, this theorem is copied verbatim from `google-deepmind/formal-conjectures` (`FormalConjectures/WrittenOnTheWallII/GraphConjecture418b.lean`, commit `c89aff535104632dcb4d9c0f53f182e8823b98fa`) as `WrittenOnTheWallII.GraphConjecture418b.conjecture418b`, together with the six verbatim `SimpleGraph` definitions copied from `FormalConjecturesForMathlib` (`IsPathCover`, `pathCoverNumber`, `internalEdges`, `IsDominating`, `IsNIndepDominatingSet`, and `indepDominationNumber`).

## Prior work and independence

On 2026-12-12, Luke Ivers archived a Lean 4.36.0 proof of Conjecture 418b on Zenodo (`https://doi.org/10.5281/zenodo.25133514`) and opened `google-deepmind/formal-conjectures` PR #10340. In `formalization.yaml`, E. DeLaViña's *Written on the Wall II* entry for Conjecture 418b is recorded as the source formalized here, and Luke Ivers's Zenodo archive is listed under `related_formalizations` as an independent earlier formalization.

The formal proof in `Solution.lean` was constructed independently without inspecting Luke Ivers's Lean code. Its argument splits the internal edges of $N(A)$ into $A$-incident and outer edges and bounds the remaining vertices of $A$ through path covers and leaf-path counting.

## Proof outline

Set $E = E(G[N(A)])$, $N_{\mathrm{out}} = N(A) \setminus A$, $E_2 = E(G[N_{\mathrm{out}}])$, and $E_1 = E \setminus E_2$, so $|E| = |E_1| + |E_2|$. Because $G$ is connected on more than three vertices, every vertex has at least one neighbor (`hAdj_exists`), and any minimum path cover $P$ satisfies $|P| = p(G) \ge 1$ (`hP_pos`).

Given any vertex cover $B \subseteq N_{\mathrm{out}}$ of $E_2$, the complement $S_0 = N_{\mathrm{out}} \setminus B$ is independent in $G[A^c]$. Extending $S_0$ to a maximal independent set $I^*$ of $G[A^c]$ (`hextend_max_indep`) gives $|I^*| \le \alpha(G[A^c])$ (`hindep_Ac`). We then take a maximal independent set $J$ among the vertices of $A$ with no neighbor in $I^*$, forming an independent dominating set $D = I^* \cup J$ of $G$ (`hbuild_from_cover`). Split $J$ into $J_1 = J \cap N(A)$ and $J_2 = J \setminus N(A)$:

- Each $a \in J_1$ has a neighbor $f(a) \in N(A)$, and $a \mapsto \{a, f(a)\}$ maps $J_1$ injectively into $E_1$ (two vertices of $J_1$ cannot be endpoints of the same edge because $J$ is independent), so $|J_1| \le |E_1| \le |E_1| \, p(G)$.
- Every neighbor of every $a \in J_2$ lies in $B$: any neighbor in $A$ would put $a \in N(A)$, and any neighbor in $S_0 \subseteq I^*$ would contradict the choice of $J$.

It therefore suffices to choose $B$ so that $|J_2| \le |E_2| \, p(G)$ (`hfinish`). Along any simple path $p$ ending at $v$, every vertex of $p \cap J_2$ other than $v$ is immediately followed on $p$ by a neighbor in $B$, giving $|p \cap J_2| \le |p.\mathrm{tail} \cap B| + \mathbf{1}_{v \in J_2}$ (`hpath_bound`). Summing over $P$ yields $|J_2| \le |B| + p(G)$ (`hcover_bound`). We finish by splitting on $(|E_2|, p(G))$:

1. If $|E_2| = 0$, taking $B = \emptyset$ forces $J_2 = \emptyset$ because every vertex has a neighbor.
2. If $|E_2| \ge 1$ and $p(G) = 1$, then $P$ consists of a single Hamiltonian path $p_0$ ending at $v_0$. When two distinct edges of $E_2$ share a vertex $z$, $E_2$ admits a vertex cover $B$ of size at most $|E_2| - 1$, giving $|J_2| \le |B| + 1 \le |E_2|$. Otherwise $E_2$ is a matching; picking a neighbor $z_0$ of $v_0$ and choosing for each $e \in E_2$ an endpoint different from $z_0$ gives a cover $B$ with $|B| \le |E_2|$ and $z_0 \notin B$, forcing $v_0 \notin J_2$ and hence $|J_2| \le |B| \le |E_2|$ by `hpath_bound`.
3. If $|E_2| = 1$ and $p(G) \ge 2$, write $E_2 = \{\{u, w\}\}$ and build the two single-vertex covers $B = \{u\}$ and $B = \{w\}$, producing leaf sets $J_{2,u}$ (every vertex adjacent only to $u$) and $J_{2,w}$ (every vertex adjacent only to $w$). If $\min(|J_{2,u}|, |J_{2,w}|) \le 2$, then that choice satisfies $|J_2| \le 2 \le p(G)$. When both sets have size at least $3$, `hleaf_path` shows that any path in $P$ containing $t \in \{u, w\}$ meets $J_{2,t}$ in at most $2$ vertices, while any other path meeting $J_{2,t}$ is a singleton $\{a\} \subseteq J_{2,t}$. The path containing $u$ is disjoint from both singleton collections, and the two singleton collections are disjoint from each other, yielding $p(G) \ge 1 + (|J_{2,u}| - 2) + (|J_{2,w}| - 2) \ge \min(|J_{2,u}|, |J_{2,w}|)$.
4. If $|E_2| \ge 2$ and $p(G) \ge 2$, taking one endpoint per edge of $E_2$ (`hcover_of_edges`) gives $|B| \le |E_2|$, so $|J_2| \le |E_2| + p(G) \le |E_2| \, p(G)$.

## Verification

- Toolchain: `leanprover/lean4:v4.36.0` with `mathlib4` pinned to `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- Both `Challenge.lean` and `Solution.lean` use Lean's `module` system. `Solution.lean` compiles with zero warnings under `-DwarningAsError=true`; `Challenge.lean` compiles cleanly aside from the single expected `declaration uses 'sorry'` warning on the compared theorem.
- `#print axioms WrittenOnTheWallII.GraphConjecture418b.conjecture418b` reports only `[propext, Classical.choice, Quot.sound]`.
- Local Comparator checks ran Lean 4.36.0's kernel in two modes of the same implementation (default and paranoid) alongside four independent external checkers (`lean4lean`, `NanoDa`, `con-leche`, and `con-ron`).
- Separately, `.github/workflows/palomar-preflight.yml` runs Palomar's reusable mechanical verification workflow (Lean's default kernel, `con-ron`, and `NanoDa`) on push.

## Authorship and AI disclosure

Yahya Baher Al-Askary (`YahyaBJ`, ORCID `0009-0002-6783-9102`) directed the problem selection, mathematical workflow, verification pipeline, and submission. Google Antigravity (Gemini) was used for computational testing, proof discovery, and writing the Lean 4 formalization. The proof was checked mechanically by the Lean 4.36.0 kernel (in default and paranoid modes) and the external checkers listed above; no external human mathematical review has been carried out yet.

## License

Apache License 2.0 (see `LICENSE`).
