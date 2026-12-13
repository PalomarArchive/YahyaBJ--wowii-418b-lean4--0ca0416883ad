/-
Copyright 2026 The Formal Conjectures Authors.
Proof copyright 2026 Yahya Baher Al-Askary.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Order.Lattice.Nat

/-!
# Written on the Wall II: Conjecture 418b

Standalone Lean 4 / Mathlib v4.36.0 statement of Conjecture 418b from E. DeLaViña's
*Written on the Wall II (Conjectures of Graffiti.pc)*, copied verbatim from
`google-deepmind/formal-conjectures` (`GraphConjecture418b.lean` and
`FormalConjecturesForMathlib`, commit `c89aff535104632dcb4d9c0f53f182e8823b98fa`).
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A family of paths covering all vertices without overlaps. -/
def IsPathCover (G : SimpleGraph α) (P : Finset (Finset α)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ s ∈ P, ∃ (u v : α) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset)

/-- Minimum size of a path cover of `G`. -/
noncomputable def pathCoverNumber (G : SimpleGraph α) : ℕ :=
  sInf { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P }

/-- Edges of `G` whose two endpoints lie in `S`. -/
def internalEdges (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    Finset (Sym2 α) :=
  G.edgeFinset.filter fun e => e.toFinset ⊆ S

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

@[mk_iff]
structure IsNIndepDominatingSet (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : G.IsDominating D
  card_eq : D.card = n

noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNIndepDominatingSet n D}

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture418b

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 418b](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on $n > 3$ vertices,
$$i(G) \le \alpha(G[V - A]) + |E(G[N(A)])| \, p(G),$$
where $i(G)$ is the independent domination number (the minimum size of an independent dominating
set), $\alpha(H)$ is the independence number of $H$, $A$ is the set of vertices of minimum degree,
$N(S)$ is the set of vertices adjacent to a vertex of $S$, and $p(G)$ is the path covering number.
-/
theorem conjecture418b (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    let A := Finset.univ.filter fun v => G.degree v = G.minDegree
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    G.indepDominationNumber ≤
      (G.induce (↑Aᶜ : Set α)).indepNum + (internalEdges G (N A)).card * G.pathCoverNumber := by
  classical
  dsimp only
  set A : Finset α := Finset.univ.filter fun v => G.degree v = G.minDegree
  set NA : Finset α := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
  set E : Finset (Sym2 α) := internalEdges G NA
  set NA_out : Finset α := NA \ A
  set E2 : Finset (Sym2 α) := internalEdges G NA_out
  set E1 : Finset (Sym2 α) := E \ E2
  -- Helper 1: every vertex in a connected graph on > 3 vertices has a neighbor.
  have hAdj_exists : ∀ v : α, ∃ w : α, G.Adj v w := by
    intro v
    have hcard : 1 < Fintype.card α := by omega
    have ⟨w, hw⟩ : ∃ w : α, w ≠ v := Fintype.exists_ne_of_one_lt_card hcard v
    obtain ⟨p⟩ := h v w
    cases p with
    | nil => exact absurd rfl hw.symm
    | @cons _ u _ hadj _ => exact ⟨u, hadj⟩
  -- Helper 2: E2 ⊆ E, so E.card = E1.card + E2.card.
  have hE2_sub : E2 ⊆ E := by
    intro e he
    simp only [E2, E, internalEdges, Finset.mem_filter] at he ⊢
    exact ⟨he.1, Finset.Subset.trans he.2 Finset.sdiff_subset⟩
  have hE_split : E1.card + E2.card = E.card := Finset.card_sdiff_add_card_eq_card hE2_sub
  -- Helper 3: attain pathCoverNumber G by a path cover P, and show 1 ≤ P.card.
  have hPC_nonempty : { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P }.Nonempty := by
    refine ⟨Fintype.card α, Finset.univ.image (fun v : α => ({v} : Finset α)), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
        Finset.card_univ]
    · refine ⟨?_, ?_, ?_⟩
      · intro s1 hs1 s2 hs2 hne
        rcases Finset.mem_image.mp hs1 with ⟨v1, -, rfl⟩
        rcases Finset.mem_image.mp hs2 with ⟨v2, -, rfl⟩
        exact Finset.disjoint_singleton.mpr (fun h => hne (congrArg _ h))
      · intro v _
        exact Finset.mem_biUnion.mpr
          ⟨{v}, Finset.mem_image_of_mem _ (Finset.mem_univ v), Finset.mem_singleton_self v⟩
      · intro s hs
        rcases Finset.mem_image.mp hs with ⟨v, -, rfl⟩
        exact ⟨v, v, Walk.nil, Walk.IsPath.nil, by simp⟩
  obtain ⟨P, hP_card, hP_disj, hP_cov, hP_paths⟩ := Nat.sInf_mem hPC_nonempty
  change P.card = G.pathCoverNumber at hP_card
  have hP_pos : 1 ≤ G.pathCoverNumber := by
    rw [← hP_card]
    by_contra h0
    have hP_empty : P = ∅ := Finset.card_eq_zero.mp (by omega)
    have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := hne
    have hv := hP_cov (Finset.mem_univ v)
    rw [hP_empty] at hv
    simp at hv
  -- Helper 4: any independent set I ⊆ Aᶜ has I.card ≤ (G.induce (↑Aᶜ : Set α)).indepNum.
  have hindep_Ac : ∀ I : Finset α, I ⊆ Aᶜ → G.IsIndepSet (I : Set α) →
      I.card ≤ (G.induce (↑Aᶜ : Set α)).indepNum := by
    intro I hIA hI
    let I' : Finset (↑Aᶜ : Set α) := Finset.univ.filter fun x => (x : α) ∈ I
    have hI'_card : I'.card = I.card := by
      refine Finset.card_bij (fun x _ => (x : α)) ?_ ?_ ?_
      · intro x hx
        exact (Finset.mem_filter.mp hx).2
      · intro x _ y _ hxy
        exact Subtype.ext hxy
      · intro x hx
        have hxAc : x ∈ (↑Aᶜ : Set α) := Finset.mem_coe.mpr (hIA hx)
        exact ⟨⟨x, hxAc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    have hI'_indep : (G.induce (↑Aᶜ : Set α)).IsIndepSet (I' : Set (↑Aᶜ : Set α)) := by
      intro x hx y hy hne hadj
      have hxI : (x : α) ∈ (I : Set α) := Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hyI : (y : α) ∈ (I : Set α) := Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      exact hI hxI hyI (fun h => hne (Subtype.ext h)) hadj
    rw [← hI'_card]
    exact le_csSup
      ⟨Fintype.card (↑Aᶜ : Set α), fun k ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩
      ⟨I', hI'_indep, rfl⟩
  -- Helper 5: extending any independent set S inside a domain U to a maximal independent set of U.
  have hextend_max_indep : ∀ (U S : Finset α), S ⊆ U → G.IsIndepSet (S : Set α) →
      ∃ M : Finset α, S ⊆ M ∧ M ⊆ U ∧ G.IsIndepSet (M : Set α) ∧
        ∀ x ∈ U, x ∈ M ∨ ∃ y ∈ M, G.Adj x y := by
    intro U S hSU hS
    let cands : Finset (Finset α) :=
      U.powerset.filter fun M => S ⊆ M ∧ G.IsIndepSet (M : Set α)
    have hne : cands.Nonempty :=
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSU, Finset.Subset.refl S, hS⟩⟩
    obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image cands Finset.card hne
    have hM_sub : M ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hM_mem).1
    obtain ⟨hSM, hM_ind⟩ := (Finset.mem_filter.mp hM_mem).2
    refine ⟨M, hSM, hM_sub, hM_ind, fun x hxU => ?_⟩
    by_cases hxM : x ∈ M
    · exact Or.inl hxM
    · right
      by_contra hno
      push Not at hno
      let M' := insert x M
      have hM'_ind : G.IsIndepSet (M' : Set α) := by
        intro u hu v hv hne hadj
        simp only [M', Finset.coe_insert, Set.mem_insert_iff] at hu hv
        rcases hu with rfl | huM <;> rcases hv with rfl | hvM
        · exact hne rfl
        · exact hno v (Finset.mem_coe.mp hvM) hadj
        · exact hno u (Finset.mem_coe.mp huM) hadj.symm
        · exact hM_ind huM hvM hne hadj
      have hM'_mem : M' ∈ cands := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hxU hM_sub),
          Finset.Subset.trans hSM (Finset.subset_insert x M), hM'_ind⟩
      have hle : M'.card ≤ M.card := hM_max M' hM'_mem
      rw [Finset.card_insert_of_notMem hxM] at hle
      omega
  -- Helper 6: given any vertex cover B ⊆ NA_out of E2, construct independent dominating I* ∪ J1 ∪ J2
  -- with I*.card ≤ α(G[Aᶜ]), J1.card ≤ E1.card, and every a ∈ J2 satisfying N_G(a) ⊆ B.
  have hbuild_from_cover : ∀ B : Finset α, B ⊆ NA_out →
      (∀ e ∈ E2, ∃ b ∈ B, b ∈ e) →
      ∃ (Istar J1 J2 : Finset α),
        G.indepDominationNumber ≤ Istar.card + J1.card + J2.card ∧
        Istar.card ≤ (G.induce (↑Aᶜ : Set α)).indepNum ∧
        J1.card ≤ E1.card ∧
        G.IsIndepSet (J2 : Set α) ∧
        J2 ⊆ A \ NA ∧
        (∀ a ∈ J2, ∀ y : α, G.Adj a y → y ∈ B) ∧
        (∀ a ∈ J2, ∀ y ∈ NA_out \ B, ¬ G.Adj a y) := by
    intro B hB_sub hB_cov
    let S0 : Finset α := NA_out \ B
    have hS0_sub_Ac : S0 ⊆ Aᶜ := by
      intro v hv
      have hv_out : v ∈ NA_out := (Finset.mem_sdiff.mp hv).1
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hv_out).2
    have hS0_indep : G.IsIndepSet (S0 : Set α) := by
      intro u hu v hv _ hadj
      have hu0 : u ∈ S0 := Finset.mem_coe.mp hu
      have hv0 : v ∈ S0 := Finset.mem_coe.mp hv
      have hu_out : u ∈ NA_out := (Finset.mem_sdiff.mp hu0).1
      have hv_out : v ∈ NA_out := (Finset.mem_sdiff.mp hv0).1
      have he_mem : s(u, v) ∈ E2 := by
        simp only [E2, internalEdges, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
        refine ⟨hadj, ?_⟩
        intro x hx
        simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx
        rcases hx with rfl | rfl <;> assumption
      obtain ⟨b, hbB, hbe⟩ := hB_cov s(u, v) he_mem
      rw [Sym2.mem_iff] at hbe
      rcases hbe with rfl | rfl
      · exact (Finset.mem_sdiff.mp hu0).2 hbB
      · exact (Finset.mem_sdiff.mp hv0).2 hbB
    obtain ⟨Istar, hS0_Istar, hIstar_Ac, hIstar_ind, hIstar_domAc⟩ :=
      hextend_max_indep Aᶜ S0 hS0_sub_Ac hS0_indep
    let Urem : Finset α := A.filter fun a => ∀ w ∈ Istar, ¬ G.Adj a w
    obtain ⟨J, -, hJ_Urem, hJ_ind, hJ_domU⟩ :=
      hextend_max_indep Urem ∅ (Finset.empty_subset _) (by simp)
    have hIJ_disj : Disjoint Istar J := by
      rw [Finset.disjoint_left]
      intro x hxI hxJ
      have hxAc : x ∈ Aᶜ := hIstar_Ac hxI
      have hxA : x ∈ A := (Finset.mem_filter.mp (hJ_Urem hxJ)).1
      exact Finset.mem_compl.mp hxAc hxA
    let D : Finset α := Istar ∪ J
    have hD_ind : G.IsIndepSet (D : Set α) := by
      intro u hu v hv hne hadj
      simp only [D, Finset.coe_union, Set.mem_union] at hu hv
      rcases hu with huI | huJ <;> rcases hv with hvI | hvJ
      · exact hIstar_ind huI hvI hne hadj
      · exact (Finset.mem_filter.mp (hJ_Urem (Finset.mem_coe.mp hvJ))).2 u
          (Finset.mem_coe.mp huI) hadj.symm
      · exact (Finset.mem_filter.mp (hJ_Urem (Finset.mem_coe.mp huJ))).2 v
          (Finset.mem_coe.mp hvI) hadj
      · exact hJ_ind huJ hvJ hne hadj
    have hD_dom : G.IsDominating (D : Set α) := by
      intro v
      by_cases hvA : v ∈ A
      · by_cases hdom : ∃ w ∈ Istar, G.Adj v w
        · rcases hdom with ⟨w, hwI, hadj⟩
          exact Or.inr ⟨w, Finset.mem_coe.mpr (Finset.mem_union_left J hwI), hadj⟩
        · push Not at hdom
          have hvU : v ∈ Urem := Finset.mem_filter.mpr ⟨hvA, hdom⟩
          rcases hJ_domU v hvU with hvJ | ⟨w, hwJ, hadj⟩
          · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right Istar hvJ))
          · exact Or.inr ⟨w, Finset.mem_coe.mpr (Finset.mem_union_right Istar hwJ), hadj⟩
      · have hvAc : v ∈ Aᶜ := Finset.mem_compl.mpr hvA
        rcases hIstar_domAc v hvAc with hvI | ⟨w, hwI, hadj⟩
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left J hvI))
        · exact Or.inr ⟨w, Finset.mem_coe.mpr (Finset.mem_union_left J hwI), hadj⟩
    have hi_le : G.indepDominationNumber ≤ D.card :=
      Nat.sInf_le ⟨D, ⟨hD_ind, hD_dom, rfl⟩⟩
    let J1 : Finset α := J ∩ NA
    let J2 : Finset α := J \ NA
    have hJ_split : J1.card + J2.card = J.card := by
      rw [add_comm]
      exact Finset.card_sdiff_add_card_inter J NA
    have hD_card : D.card = Istar.card + J1.card + J2.card := by
      rw [Finset.card_union_of_disjoint hIJ_disj, ← hJ_split, add_assoc]
    -- Show J1.card ≤ E1.card via injective map a ↦ s(a, w_a).
    have hJ1_le : J1.card ≤ E1.card := by
      choose f hf using hAdj_exists
      have hmaps : ∀ a ∈ J1, s(a, f a) ∈ E1 := by
        intro a ha1
        have haJ : a ∈ J := (Finset.mem_inter.mp ha1).1
        have haNA : a ∈ NA := (Finset.mem_inter.mp ha1).2
        have haA : a ∈ A := (Finset.mem_filter.mp (hJ_Urem haJ)).1
        have hfaNA : f a ∈ NA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, haA, hf a⟩
        have heE : s(a, f a) ∈ E := by
          simp only [E, internalEdges, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
          refine ⟨hf a, ?_⟩
          intro x hx
          simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · exact haNA
          · exact hfaNA
        have heNotE2 : s(a, f a) ∉ E2 := by
          intro he2
          have hsub := (Finset.mem_filter.mp he2).2
          have ha_in : a ∈ s(a, f a).toFinset := Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a (f a))
          exact (Finset.mem_sdiff.mp (hsub ha_in)).2 haA
        exact Finset.mem_sdiff.mpr ⟨heE, heNotE2⟩
      have hinj : Set.InjOn (fun a => s(a, f a)) (J1 : Set α) := by
        intro a ha b hb heq
        by_contra hne
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hab, _⟩ | ⟨hab, _⟩
        · exact hne hab
        · have haJ : a ∈ (J : Set α) := Finset.mem_coe.mpr (Finset.mem_inter.mp (Finset.mem_coe.mp ha)).1
          have hbJ : b ∈ (J : Set α) := Finset.mem_coe.mpr (Finset.mem_inter.mp (Finset.mem_coe.mp hb)).1
          exact hJ_ind haJ hbJ hne (hab ▸ hf b).symm
      exact Finset.card_le_card_of_injOn (fun a => s(a, f a)) hmaps hinj
    have hJ2_ind : G.IsIndepSet (J2 : Set α) :=
      hJ_ind.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
    have hJ2_sub : J2 ⊆ A \ NA := by
      intro a ha2
      have haJ : a ∈ J := (Finset.mem_sdiff.mp ha2).1
      have haNotNA : a ∉ NA := (Finset.mem_sdiff.mp ha2).2
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (hJ_Urem haJ)).1, haNotNA⟩
    have hJ2_nb : ∀ a ∈ J2, ∀ y : α, G.Adj a y → y ∈ B := by
      intro a ha2 y hadj
      have haJ : a ∈ J := (Finset.mem_sdiff.mp ha2).1
      have haNotNA : a ∉ NA := (Finset.mem_sdiff.mp ha2).2
      have haA : a ∈ A := (Finset.mem_filter.mp (hJ_Urem haJ)).1
      have hyNA : y ∈ NA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, haA, hadj⟩
      have hyNotA : y ∉ A := by
        intro hyA
        exact haNotNA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hyA, hadj.symm⟩)
      have hyOut : y ∈ NA_out := Finset.mem_sdiff.mpr ⟨hyNA, hyNotA⟩
      by_contra hyNotB
      have hyS0 : y ∈ S0 := Finset.mem_sdiff.mpr ⟨hyOut, hyNotB⟩
      have hyI : y ∈ Istar := hS0_Istar hyS0
      exact (Finset.mem_filter.mp (hJ_Urem haJ)).2 y hyI hadj
    have hJ2_noS0 : ∀ a ∈ J2, ∀ y ∈ NA_out \ B, ¬ G.Adj a y := by
      intro a ha2 y hy hadj
      exact (Finset.mem_sdiff.mp hy).2 (hJ2_nb a ha2 y hadj)
    exact ⟨Istar, J1, J2, hD_card ▸ hi_le, hindep_Ac Istar hIstar_Ac hIstar_ind, hJ1_le,
      hJ2_ind, hJ2_sub, hJ2_nb, hJ2_noS0⟩
  -- Local sum monotonicity helper (avoids extra BigOperators order imports).
  have hsum_le : ∀ (S : Finset (Finset α)) (f g : Finset α → ℕ),
      (∀ s ∈ S, f s ≤ g s) → ∑ s ∈ S, f s ≤ ∑ s ∈ S, g s := by
    intro S f g hfg
    induction S using Finset.induction_on with
    | empty => simp
    | @insert s S' hs ih =>
      rw [Finset.sum_insert hs, Finset.sum_insert hs]
      exact Nat.add_le_add (hfg s (Finset.mem_insert_self s S'))
        (ih fun t ht => hfg t (Finset.mem_insert_of_mem ht))
  -- Helper 7 (Lemma P1): path inequality on any path p : G.Walk u v.
  have hpath_bound : ∀ (J2 B : Finset α),
      (∀ a ∈ J2, ∀ y : α, G.Adj a y → y ∈ B) →
      ∀ {u v : α} (p : G.Walk u v), p.IsPath →
        (p.support.toFinset ∩ J2).card ≤
          (p.support.tail.toFinset ∩ B).card + (if v ∈ J2 then 1 else 0) := by
    intro J2 B hNB u v p hp
    induction p with
    | @nil u0 =>
      simp only [Walk.support_nil, List.tail_cons, List.toFinset_cons, List.toFinset_nil,
        Finset.empty_inter, Finset.card_empty, zero_add]
      by_cases hu : u0 ∈ J2
      · simp only [hu, ite_true]
        exact le_trans (Finset.card_le_card Finset.inter_subset_left) (by simp)
      · simp only [hu, ite_false]
        have hemp : insert u0 (∅ : Finset α) ∩ J2 = ∅ := by
          ext a
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.notMem_empty, or_false,
            iff_false, not_and]
          rintro rfl
          exact hu
        rw [hemp, Finset.card_empty]
    | @cons x w z hadj q ih =>
      have hq_path : q.IsPath := hp.of_cons
      have hx_not_q : x ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
      have hq_cons : q.support = w :: q.support.tail := by
        cases q <;> rfl
      have hw_not_qt : w ∉ q.support.tail := by
        have hnd := hq_path.support_nodup
        rw [hq_cons] at hnd
        exact (List.nodup_cons.mp hnd).1
      have hih := ih hq_path
      have htail : (Walk.cons hadj q).support.tail = q.support := by
        simp [Walk.support_cons]
      rw [htail]
      have hsup_eq : (Walk.cons hadj q).support.toFinset = insert x q.support.toFinset := by
        simp [Walk.support_cons]
      rw [hsup_eq]
      by_cases hxJ : x ∈ J2
      · have hwB : w ∈ B := hNB x hxJ w hadj
        have hJ_card : (insert x q.support.toFinset ∩ J2).card =
            (q.support.toFinset ∩ J2).card + 1 := by
          rw [Finset.insert_inter_of_mem hxJ, Finset.card_insert_of_notMem]
          intro hmem
          exact hx_not_q (List.mem_toFinset.mp (Finset.mem_inter.mp hmem).1)
        have hq_sup : q.support.toFinset = insert w q.support.tail.toFinset := by
          conv_lhs => rw [hq_cons]
          rw [List.toFinset_cons]
        have hB_card : (q.support.toFinset ∩ B).card =
            (q.support.tail.toFinset ∩ B).card + 1 := by
          rw [hq_sup, Finset.insert_inter_of_mem hwB, Finset.card_insert_of_notMem]
          intro hmem
          exact hw_not_qt (List.mem_toFinset.mp (Finset.mem_inter.mp hmem).1)
        omega
      · have hJ_card : (insert x q.support.toFinset ∩ J2).card =
            (q.support.toFinset ∩ J2).card := by
          rw [Finset.insert_inter_of_notMem hxJ]
        have hB_le : (q.support.tail.toFinset ∩ B).card ≤ (q.support.toFinset ∩ B).card := by
          refine Finset.card_le_card (Finset.inter_subset_inter_right ?_)
          intro y hy
          exact List.mem_toFinset.mpr (List.mem_of_mem_tail (List.mem_toFinset.mp hy))
        omega
  -- Helper 8: sum the path inequality over the path cover P: J2.card ≤ B.card + P.card.
  have hcover_bound : ∀ (J2 B : Finset α),
      (∀ a ∈ J2, ∀ y : α, G.Adj a y → y ∈ B) →
      J2.card ≤ B.card + P.card := by
    intro J2 B hNB
    have hJ2_eq : J2 = P.biUnion fun s => s ∩ J2 := by
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro ha
        rcases Finset.mem_biUnion.mp (hP_cov (Finset.mem_univ a)) with ⟨s, hsP, has⟩
        exact ⟨s, hsP, has, ha⟩
      · rintro ⟨_, _, _, ha⟩
        exact ha
    have hB_sub : (P.biUnion fun s => s ∩ B) ⊆ B := by
      intro b hb
      rcases Finset.mem_biUnion.mp hb with ⟨_, _, hmem⟩
      exact (Finset.mem_inter.mp hmem).2
    have hdisj_J2 : Set.PairwiseDisjoint (P : Set (Finset α)) (fun s => s ∩ J2) := by
      intro s1 hs1 s2 hs2 hne
      exact (hP_disj s1 hs1 s2 hs2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hdisj_B : Set.PairwiseDisjoint (P : Set (Finset α)) (fun s => s ∩ B) := by
      intro s1 hs1 s2 hs2 hne
      exact (hP_disj s1 hs1 s2 hs2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
    calc
      J2.card = (P.biUnion fun s => s ∩ J2).card := by rw [← hJ2_eq]
      _ = ∑ s ∈ P, (s ∩ J2).card := Finset.card_biUnion hdisj_J2
      _ ≤ ∑ s ∈ P, ((s ∩ B).card + 1) := by
        refine hsum_le P _ _ fun s hsP => ?_
        obtain ⟨u, v, p, hp, rfl⟩ := hP_paths s hsP
        have hpb := hpath_bound J2 B hNB p hp
        have htail_le : (p.support.tail.toFinset ∩ B).card ≤ (p.support.toFinset ∩ B).card := by
          refine Finset.card_le_card (Finset.inter_subset_inter_right ?_)
          intro y hy
          exact List.mem_toFinset.mpr (List.mem_of_mem_tail (List.mem_toFinset.mp hy))
        split_ifs at hpb <;> omega
      _ = (∑ s ∈ P, (s ∩ B).card) + P.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = (P.biUnion fun s => s ∩ B).card + P.card := by
        rw [Finset.card_biUnion hdisj_B]
      _ ≤ B.card + P.card := Nat.add_le_add_right (Finset.card_le_card hB_sub) _
  -- Helper 9: build a vertex cover of any edge subset F ⊆ E2 of size ≤ F.card.
  have hcover_of_edges : ∀ F : Finset (Sym2 α), F ⊆ E2 →
      ∃ B : Finset α, B ⊆ NA_out ∧ B.card ≤ F.card ∧ ∀ e ∈ F, ∃ b ∈ B, b ∈ e := by
    intro F hF
    induction F using Finset.induction_on with
    | empty =>
      exact ⟨∅, Finset.empty_subset _, le_rfl, fun _ he => (Finset.notMem_empty _ he).elim⟩
    | @insert e F' heF' ih =>
      have hF'_sub : F' ⊆ E2 := Finset.Subset.trans (Finset.subset_insert e F') hF
      obtain ⟨B', hB'_sub, hB'_card, hB'_cov⟩ := ih hF'_sub
      have he_mem : e ∈ E2 := hF (Finset.mem_insert_self e F')
      have hex_mem : ∃ x : α, x ∈ e := by
        induction e using Sym2.ind with
        | _ x y => exact ⟨x, Sym2.mem_mk_left x y⟩
      obtain ⟨x, hx⟩ := hex_mem
      have hx_out : x ∈ NA_out := (Finset.mem_filter.mp he_mem).2 (Sym2.mem_toFinset.mpr hx)
      refine ⟨insert x B', Finset.insert_subset hx_out hB'_sub, ?_, ?_⟩
      · calc
          (insert x B').card ≤ B'.card + 1 := Finset.card_insert_le x B'
          _ ≤ F'.card + 1 := Nat.add_le_add_right hB'_card 1
          _ = (insert e F').card := (Finset.card_insert_of_notMem heF').symm
      · intro e' he'
        rcases Finset.mem_insert.mp he' with rfl | he''
        · exact ⟨x, Finset.mem_insert_self x B', hx⟩
        · obtain ⟨b, hb, hbe⟩ := hB'_cov e' he''
          exact ⟨b, Finset.mem_insert_of_mem hb, hbe⟩
  -- Helper 10: wrap up from any valid (Istar, J1, J2) once J2.card ≤ E2.card * pathCoverNumber G.
  have hfinish : ∀ (Istar J1 J2 : Finset α),
      G.indepDominationNumber ≤ Istar.card + J1.card + J2.card →
      Istar.card ≤ (G.induce (↑Aᶜ : Set α)).indepNum →
      J1.card ≤ E1.card →
      J2.card ≤ E2.card * G.pathCoverNumber →
      G.indepDominationNumber ≤ (G.induce (↑Aᶜ : Set α)).indepNum + E.card * G.pathCoverNumber := by
    intro Istar J1 J2 h1 h2 h3 h4
    have hJ1_mul : J1.card ≤ E1.card * G.pathCoverNumber :=
      le_trans h3 (Nat.le_mul_of_pos_right _ hP_pos)
    have hsum : E1.card * G.pathCoverNumber + E2.card * G.pathCoverNumber =
        E.card * G.pathCoverNumber := by
      rw [← Nat.add_mul, hE_split]
    omega
  -- Now split into the four airtight cases on (E2.card, G.pathCoverNumber)!
  by_cases hE2_zero : E2.card = 0
  · -- Case 5a: E2 = ∅. Take B = ∅; then J2 = ∅.
    have hE2_empty : E2 = ∅ := Finset.card_eq_zero.mp hE2_zero
    obtain ⟨Istar, J1, J2, h1, h2, h3, -, -, hJ2_nb, -⟩ :=
      hbuild_from_cover ∅ (Finset.empty_subset _) (fun e he => by rw [hE2_empty] at he; simp at he)
    have hJ2_empty : J2 = ∅ := by
      by_contra hne
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨w, hadj⟩ := hAdj_exists a
      exact Finset.notMem_empty w (hJ2_nb a ha w hadj)
    exact hfinish Istar J1 J2 h1 h2 h3 (by simp [hJ2_empty])
  · by_cases hP_one : G.pathCoverNumber = 1
    · -- Case 5c: E2.card ≥ 1 and pathCoverNumber G = 1 (Hamiltonian path!).
      have hP1 : P.card = 1 := hP_card.trans hP_one
      obtain ⟨s0, rfl⟩ := Finset.card_eq_one.mp hP1
      obtain ⟨u0, v0, p0, hp0, hs0_eq⟩ := hP_paths s0 (Finset.mem_singleton_self s0)
      have hs0_univ : s0 = Finset.univ := by
        ext x
        simp only [Finset.mem_univ, iff_true]
        have hx := hP_cov (Finset.mem_univ x)
        simp only [Finset.mem_biUnion, Finset.mem_singleton, id_eq, exists_eq_left] at hx
        exact hx
      -- Subcase 5c(i): two distinct edges of E2 share a vertex -> vertex cover B of size ≤ E2.card - 1.
      by_cases hshare : ∃ e1 ∈ E2, ∃ e2 ∈ E2, e1 ≠ e2 ∧ ∃ z : α, z ∈ e1 ∧ z ∈ e2
      · rcases hshare with ⟨e1, he1, e2, he2, hne12, z, hz1, hz2⟩
        have hz_out : z ∈ NA_out := (Finset.mem_filter.mp he1).2 (Sym2.mem_toFinset.mpr hz1)
        let Frest : Finset (Sym2 α) := (E2.erase e1).erase e2
        have hFrest_sub : Frest ⊆ E2 :=
          Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
        obtain ⟨Brest, hBrest_sub, hBrest_card, hBrest_cov⟩ := hcover_of_edges Frest hFrest_sub
        let B : Finset α := insert z Brest
        have hB_sub : B ⊆ NA_out := Finset.insert_subset hz_out hBrest_sub
        have hB_cov : ∀ e ∈ E2, ∃ b ∈ B, b ∈ e := by
          intro e he
          by_cases h1 : e = e1
          · exact ⟨z, Finset.mem_insert_self z Brest, h1 ▸ hz1⟩
          · by_cases h2 : e = e2
            · exact ⟨z, Finset.mem_insert_self z Brest, h2 ▸ hz2⟩
            · have heF : e ∈ Frest :=
                Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, he⟩⟩
              obtain ⟨b, hb, hbe⟩ := hBrest_cov e heF
              exact ⟨b, Finset.mem_insert_of_mem hb, hbe⟩
        have hFrest_card : Frest.card + 2 = E2.card := by
          have he2' : e2 ∈ E2.erase e1 := Finset.mem_erase.mpr ⟨hne12.symm, he2⟩
          have h1 : ((E2.erase e1).erase e2).card + 1 = (E2.erase e1).card :=
            Finset.card_erase_add_one he2'
          have h2 : (E2.erase e1).card + 1 = E2.card := Finset.card_erase_add_one he1
          change ((E2.erase e1).erase e2).card + 2 = E2.card
          omega
        have hB_card : B.card + 1 ≤ E2.card := by
          have hle : (insert z Brest).card ≤ Brest.card + 1 := Finset.card_insert_le z Brest
          change (insert z Brest).card + 1 ≤ E2.card
          omega
        obtain ⟨Istar, J1, J2, h1, h2, h3, -, -, hJ2_nb, -⟩ := hbuild_from_cover B hB_sub hB_cov
        have hJ2_le : J2.card ≤ B.card + 1 := by
          have hc := hcover_bound J2 B hJ2_nb
          simpa only [Finset.card_singleton] using hc
        exact hfinish Istar J1 J2 h1 h2 h3 (by rw [hP_one, mul_one]; omega)
      · -- Subcase 5c(ii): E2 is a matching (pairwise disjoint edges)!
        push Not at hshare
        -- Pick neighbor z0 of the last vertex v0 of p0; exclude z0 from B!
        obtain ⟨z0, hz0_adj⟩ := hAdj_exists v0
        -- Build B of size ≤ E2.card covering E2 with z0 ∉ B:
        -- for every e ∈ E2, since e is a non-loop edge of G, e has an endpoint ≠ z0!
        have hB_avoid : ∃ B : Finset α, B ⊆ NA_out ∧ B.card ≤ E2.card ∧
            z0 ∉ B ∧ ∀ e ∈ E2, ∃ b ∈ B, b ∈ e := by
          have haux : ∀ F : Finset (Sym2 α), F ⊆ E2 →
              ∃ B : Finset α, B ⊆ NA_out ∧ B.card ≤ F.card ∧ z0 ∉ B ∧
                ∀ e ∈ F, ∃ b ∈ B, b ∈ e := by
            intro F hF
            induction F using Finset.induction_on with
            | empty =>
              exact ⟨∅, Finset.empty_subset _, le_rfl, Finset.notMem_empty _,
                fun _ he => (Finset.notMem_empty _ he).elim⟩
            | @insert e F' heF' ih =>
              obtain ⟨B', hB'_sub, hB'_card, hz0', hB'_cov⟩ :=
                ih (Finset.Subset.trans (Finset.subset_insert e F') hF)
              have heE2 : e ∈ E2 := hF (Finset.mem_insert_self e F')
              have he_edge : e ∈ G.edgeSet := mem_edgeFinset.mp (Finset.mem_filter.mp heE2).1
              -- Extract the two distinct endpoints of e!
              induction e using Sym2.ind with
              | _ x y =>
                have hxy : G.Adj x y := he_edge
                have hne : x ≠ y := hxy.ne
                have hpick : ∃ b : α, b ∈ s(x, y) ∧ b ≠ z0 := by
                  by_cases hx : x = z0
                  · exact ⟨y, Sym2.mem_mk_right x y, fun hy => hne (hx.trans hy.symm)⟩
                  · exact ⟨x, Sym2.mem_mk_left x y, hx⟩
                obtain ⟨b, hbe, hb_ne⟩ := hpick
                have hb_out : b ∈ NA_out :=
                  (Finset.mem_filter.mp heE2).2 (Sym2.mem_toFinset.mpr hbe)
                refine ⟨insert b B', Finset.insert_subset hb_out hB'_sub, ?_, ?_, ?_⟩
                · calc
                    (insert b B').card ≤ B'.card + 1 := Finset.card_insert_le b B'
                    _ ≤ F'.card + 1 := Nat.add_le_add_right hB'_card 1
                    _ = (insert s(x, y) F').card := (Finset.card_insert_of_notMem heF').symm
                · simp [Finset.mem_insert, hb_ne.symm, hz0']
                · intro e' he'
                  rcases Finset.mem_insert.mp he' with rfl | he''
                  · exact ⟨b, Finset.mem_insert_self b B', hbe⟩
                  · obtain ⟨b', hb', hb'e⟩ := hB'_cov e' he''
                    exact ⟨b', Finset.mem_insert_of_mem hb', hb'e⟩
          exact haux E2 (Finset.Subset.refl E2)
        obtain ⟨B, hB_sub, hB_card, hz0_notB, hB_cov⟩ := hB_avoid
        obtain ⟨Istar, J1, J2, h1, h2, h3, -, -, hJ2_nb, -⟩ := hbuild_from_cover B hB_sub hB_cov
        have hv0_notJ2 : v0 ∉ J2 := fun hv0 => hz0_notB (hJ2_nb v0 hv0 z0 hz0_adj)
        have hpb := hpath_bound J2 B hJ2_nb p0 hp0
        simp only [hv0_notJ2, ↓reduceIte, add_zero] at hpb
        have hJ2_eq : p0.support.toFinset ∩ J2 = J2 := by
          rw [← hs0_eq, hs0_univ, Finset.univ_inter]
        have hB_le : (p0.support.tail.toFinset ∩ B).card ≤ B.card :=
          Finset.card_le_card Finset.inter_subset_right
        rw [hJ2_eq] at hpb
        exact hfinish Istar J1 J2 h1 h2 h3 (by rw [hP_one, mul_one]; omega)
    · -- Now G.pathCoverNumber ≥ 2 and E2.card ≥ 1.
      have hP_ge2 : 2 ≤ G.pathCoverNumber := by omega
      by_cases hE2_one : E2.card = 1
      · -- Case 5d: E2.card = 1 and pathCoverNumber G ≥ 2!
        obtain ⟨e0, he0_eq⟩ := Finset.card_eq_one.mp hE2_one
        have he0_mem : e0 ∈ E2 := by rw [he0_eq]; exact Finset.mem_singleton_self e0
        have he0_edge : e0 ∈ G.edgeSet := mem_edgeFinset.mp (Finset.mem_filter.mp he0_mem).1
        induction e0 using Sym2.ind with
        | _ u w =>
          have huw : G.Adj u w := he0_edge
          have huw_ne : u ≠ w := huw.ne
          have hu_out : u ∈ NA_out :=
            (Finset.mem_filter.mp he0_mem).2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u w))
          have hw_out : w ∈ NA_out :=
            (Finset.mem_filter.mp he0_mem).2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u w))
          -- Build covers {u} and {w}, both of size 1 covering E2 = {s(u, w)}.
          have hcov_u : ∀ e ∈ E2, ∃ b ∈ ({u} : Finset α), b ∈ e := by
            intro e he
            rw [he0_eq, Finset.mem_singleton] at he
            exact ⟨u, Finset.mem_singleton_self u, he ▸ Sym2.mem_mk_left u w⟩
          have hcov_w : ∀ e ∈ E2, ∃ b ∈ ({w} : Finset α), b ∈ e := by
            intro e he
            rw [he0_eq, Finset.mem_singleton] at he
            exact ⟨w, Finset.mem_singleton_self w, he ▸ Sym2.mem_mk_right u w⟩
          obtain ⟨Iu, J1u, J2u, h1u, h2u, h3u, -, -, hnb_u, -⟩ :=
            hbuild_from_cover {u} (Finset.singleton_subset_iff.mpr hu_out) hcov_u
          obtain ⟨Iw, J1w, J2w, h1w, h2w, h3w, -, -, hnb_w, -⟩ :=
            hbuild_from_cover {w} (Finset.singleton_subset_iff.mpr hw_out) hcov_w
          -- Every vertex in J2u has unique neighbor u; every vertex in J2w has unique neighbor w!
          -- Helper (Lemma P2): for any vertex t and leaf-set L with ∀ a ∈ L, ∀ y, G.Adj a y → y = t,
          -- on any path p : G.Walk x y (p.IsPath),
          --   (a) if t ∉ p.support and p is cons, then p.support.toFinset ∩ L = ∅;
          --   (b) if x = t, then (p.support.toFinset ∩ L).card ≤ 1;
          --   (c) always, (p.support.toFinset ∩ L).card ≤ 2!
          have hleaf_path : ∀ (t : α) (L : Finset α), t ∉ L →
              (∀ a ∈ L, ∀ y : α, G.Adj a y → y = t) →
              (∀ {x y : α} (p : G.Walk x y), p.IsPath → t ∉ p.support →
                (p.support.toFinset ∩ L).card ≤ 1 ∧
                (p.support.length ≥ 2 → p.support.toFinset ∩ L = ∅)) ∧
              (∀ {x y : α} (p : G.Walk x y), p.IsPath → x = t →
                (p.support.toFinset ∩ L).card ≤ 1) ∧
              (∀ {x y : α} (p : G.Walk x y), p.IsPath →
                (p.support.toFinset ∩ L).card ≤ 2) := by
            intro t L htNotL hLnb
            have hpart1 : ∀ {x y : α} (p : G.Walk x y), p.IsPath → t ∉ p.support →
                (p.support.toFinset ∩ L).card ≤ 1 ∧
                (p.support.length ≥ 2 → p.support.toFinset ∩ L = ∅) := by
              intro x y p hp htNot
              have hrec : ∀ {a b : α} (r : G.Walk a b), r.IsPath → t ∉ r.support →
                  r.support.length ≥ 2 → r.support.toFinset ∩ L = ∅ := by
                intro a b r
                induction r with
                | nil => intro _ _ hrlen; simp at hrlen
                | @cons a1 b1 c1 hadj q ih =>
                  intro hr htN _
                  have ha1_notL : a1 ∉ L := fun h =>
                    htN (by
                      rw [Walk.support_cons]
                      exact List.mem_cons_of_mem a1 ((hLnb a1 h b1 hadj) ▸ q.start_mem_support))
                  have hb1_notL : b1 ∉ L := fun h =>
                    htN (by
                      rw [Walk.support_cons]
                      exact (hLnb b1 h a1 hadj.symm) ▸ List.mem_cons_self)
                  have hq_not_t : t ∉ q.support := fun h =>
                    htN (by rw [Walk.support_cons]; exact List.mem_cons_of_mem a1 h)
                  cases q with
                  | nil =>
                    ext z
                    simp only [Walk.support_cons, Walk.support_nil, List.toFinset_cons,
                      List.toFinset_nil, Finset.mem_inter, Finset.mem_insert,
                      Finset.notMem_empty, or_false, iff_false, not_and]
                    rintro (rfl | rfl) hL
                    · exact ha1_notL hL
                    · exact hb1_notL hL
                  | @cons b2 c2 d2 hadj2 q2 =>
                    have hih_q := ih hr.of_cons hq_not_t (by simp)
                    ext z
                    simp only [Walk.support_cons, List.toFinset_cons, Finset.mem_inter,
                      Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
                    rintro (rfl | hz) hL
                    · exact ha1_notL hL
                    · have hmem : z ∈ (Walk.cons hadj2 q2).support.toFinset ∩ L :=
                        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (by simpa using hz), hL⟩
                      rw [hih_q] at hmem
                      exact Finset.notMem_empty z hmem
              cases p with
              | nil =>
                refine ⟨?_, fun hlen => by simp at hlen⟩
                simp only [Walk.support_nil, List.toFinset_cons, List.toFinset_nil]
                exact le_trans (Finset.card_le_card Finset.inter_subset_left) (by simp)
              | cons hadj1 q1 =>
                have h_empty := hrec (Walk.cons hadj1 q1) hp htNot (by simp)
                refine ⟨by rw [h_empty]; simp, fun _ => h_empty⟩
            have hpart2 : ∀ {x y : α} (p : G.Walk x y), p.IsPath → x = t →
                (p.support.toFinset ∩ L).card ≤ 1 := by
              intro x y p hp hxt
              subst hxt
              cases p with
              | nil =>
                simp [htNotL]
              | cons hadj1 q1 =>
                have ht_not_q1 := (List.nodup_cons.mp hp.support_nodup).1
                have h1 := (hpart1 q1 hp.of_cons ht_not_q1).1
                have hsup : (Walk.cons hadj1 q1).support.toFinset ∩ L =
                    q1.support.toFinset ∩ L := by
                  rw [Walk.support_cons, List.toFinset_cons, Finset.insert_inter_of_notMem htNotL]
                rw [hsup]
                exact h1
            have hpart3 : ∀ {x y : α} (p : G.Walk x y), p.IsPath →
                (p.support.toFinset ∩ L).card ≤ 2 := by
              intro x y p hp
              induction p with
              | nil =>
                simp only [Walk.support_nil, List.toFinset_cons, List.toFinset_nil]
                exact le_trans (Finset.card_le_card Finset.inter_subset_left) (by simp)
              | @cons x1 w1 z1 hadj1 q1 ih =>
                by_cases hx1L : x1 ∈ L
                · have hw1t : w1 = t := hLnb x1 hx1L w1 hadj1
                  have hq1 := hpart2 q1 hp.of_cons hw1t
                  have hsup : (Walk.cons hadj1 q1).support.toFinset ∩ L =
                      insert x1 (q1.support.toFinset ∩ L) := by
                    rw [Walk.support_cons, List.toFinset_cons, Finset.insert_inter_of_mem hx1L]
                  rw [hsup]
                  exact le_trans (Finset.card_insert_le _ _) (by omega)
                · have hsup : (Walk.cons hadj1 q1).support.toFinset ∩ L =
                      q1.support.toFinset ∩ L := by
                    rw [Walk.support_cons, List.toFinset_cons, Finset.insert_inter_of_notMem hx1L]
                  rw [hsup]
                  exact ih hp.of_cons
            exact ⟨hpart1, hpart2, hpart3⟩
          -- Prove: min J2u.card J2w.card ≤ G.pathCoverNumber!
          by_cases hk : min J2u.card J2w.card ≤ 2
          · -- Either J2u.card ≤ 2 ≤ P.card or J2w.card ≤ 2 ≤ P.card!
            rcases min_le_iff.mp hk with hku | hkw
            · exact hfinish Iu J1u J2u h1u h2u h3u (by rw [hE2_one, one_mul]; omega)
            · exact hfinish Iw J1w J2w h1w h2w h3w (by rw [hE2_one, one_mul]; omega)
          · -- Both J2u.card ≥ 3 and J2w.card ≥ 3!
            have hJu3 : 3 ≤ J2u.card := by omega
            have hJw3 : 3 ≤ J2w.card := by omega
            have hu_not_Ju : u ∉ J2u := fun hu => huw_ne.symm (Finset.mem_singleton.mp (hnb_u u hu w huw))
            have hw_not_Jw : w ∉ J2w := fun hw => huw_ne (Finset.mem_singleton.mp (hnb_w w hw u huw.symm))
            have hlu := hleaf_path u J2u hu_not_Ju (fun a ha y hy => Finset.mem_singleton.mp (hnb_u a ha y hy))
            have hlw := hleaf_path w J2w hw_not_Jw (fun a ha y hy => Finset.mem_singleton.mp (hnb_w a ha y hy))
            -- Every path s ∈ P with u ∉ s that meets J2u must be a singleton {a} (a ∈ J2u),
            -- and similarly for w and J2w; plus u lies in some path su ∈ P (which is NOT a singleton in J2u or J2w).
            -- Count isolated singleton paths from J2u \ su and J2w \ sw!
            rcases Finset.mem_biUnion.mp (hP_cov (Finset.mem_univ u)) with ⟨su, hsuP, husu⟩
            rcases Finset.mem_biUnion.mp (hP_cov (Finset.mem_univ w)) with ⟨sw, hswP, hwsw⟩
            have hP_count : ∀ (t : α) (L : Finset α) (st : Finset α),
                st ∈ P → t ∈ st → t ∉ L →
                (∀ a ∈ L, ∀ y : α, G.Adj a y → y = t) →
                (P.filter fun s => s ≠ st ∧ (s ∩ L).Nonempty).card ≥ L.card - 2 := by
              intro t L st hstP htst htNotL hLnb
              have hlp := hleaf_path t L htNotL hLnb
              -- On st, (st ∩ L).card ≤ 2; on every other s ∈ P, t ∉ s (disjoint from st!), so (s ∩ L).card ≤ 1!
              have hst_le2 : (st ∩ L).card ≤ 2 := by
                obtain ⟨x, y, p, hp, rfl⟩ := hP_paths st hstP
                exact hlp.2.2 p hp
              have hL_eq : L = P.biUnion fun s => s ∩ L := by
                ext a
                simp only [Finset.mem_biUnion, Finset.mem_inter]
                constructor
                · intro ha
                  rcases Finset.mem_biUnion.mp (hP_cov (Finset.mem_univ a)) with ⟨s, hsP, has⟩
                  exact ⟨s, hsP, has, ha⟩
                · rintro ⟨_, _, _, ha⟩; exact ha
              have hdisj_L : Set.PairwiseDisjoint (P : Set (Finset α)) (fun s => s ∩ L) :=
                fun s1 hs1 s2 hs2 hne =>
                  (hP_disj s1 hs1 s2 hs2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
              have hsum_L : L.card = ∑ s ∈ P, (s ∩ L).card := by
                rw [← Finset.card_biUnion hdisj_L, ← hL_eq]
              have hsplit_st : ∑ s ∈ P, (s ∩ L).card =
                  (st ∩ L).card + ∑ s ∈ P.erase st, (s ∩ L).card :=
                (Finset.add_sum_erase P (fun s => (s ∩ L).card) hstP).symm
              have hrest_le : ∑ s ∈ P.erase st, (s ∩ L).card ≤
                  (P.filter fun s => s ≠ st ∧ (s ∩ L).Nonempty).card := by
                have hsub_eq : ∑ s ∈ P.erase st, (s ∩ L).card =
                    ∑ s ∈ P.filter (fun s => s ≠ st ∧ (s ∩ L).Nonempty), (s ∩ L).card := by
                  symm
                  refine Finset.sum_subset ?_ ?_
                  · intro s hs
                    have ⟨hsP, hne, _⟩ := Finset.mem_filter.mp hs
                    exact Finset.mem_erase.mpr ⟨hne, hsP⟩
                  · intro s hs hnot
                    have ⟨hne, hsP⟩ := Finset.mem_erase.mp hs
                    have hemp : s ∩ L = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hneL =>
                      hnot (Finset.mem_filter.mpr ⟨hsP, hne, hneL⟩)
                    rw [hemp, Finset.card_empty]
                rw [hsub_eq]
                calc
                  ∑ s ∈ P.filter (fun s => s ≠ st ∧ (s ∩ L).Nonempty), (s ∩ L).card
                      ≤ ∑ _s ∈ P.filter (fun s => s ≠ st ∧ (s ∩ L).Nonempty), 1 := by
                        refine hsum_le _ _ _ fun s hs => ?_
                        have ⟨hsP, hne, _⟩ := Finset.mem_filter.mp hs
                        have ht_not_s : t ∉ s := Finset.disjoint_left.mp (hP_disj st hstP s hsP hne.symm) htst
                        obtain ⟨x, y, p, hp, rfl⟩ := hP_paths s hsP
                        have ht_not_sup : t ∉ p.support := fun h => ht_not_s (List.mem_toFinset.mpr h)
                        exact (hlp.1 p hp ht_not_sup).1
                  _ = (P.filter fun s => s ≠ st ∧ (s ∩ L).Nonempty).card := by
                        rw [Finset.sum_const, smul_eq_mul, mul_one]
              omega
            let Pu := P.filter fun s => s ≠ su ∧ (s ∩ J2u).Nonempty
            let Pw := P.filter fun s => s ≠ sw ∧ (s ∩ J2w).Nonempty
            have hPu_card : J2u.card - 2 ≤ Pu.card :=
              hP_count u J2u su hsuP husu hu_not_Ju (fun a ha y hy => Finset.mem_singleton.mp (hnb_u a ha y hy))
            have hPw_card : J2w.card - 2 ≤ Pw.card :=
              hP_count w J2w sw hswP hwsw hw_not_Jw (fun a ha y hy => Finset.mem_singleton.mp (hnb_w a ha y hy))
            -- Every s ∈ Pu is a singleton {a} with a ∈ J2u (since u ∉ s and s meets J2u)!
            -- In particular, su ∉ Pu, su ∉ Pw, and Pu ∩ Pw = ∅ (since J2u ∩ J2w = ∅)!
            have hJuJw_disj : Disjoint J2u J2w := by
              rw [Finset.disjoint_left]
              intro a hau haw
              obtain ⟨y, hadj⟩ := hAdj_exists a
              have h1 := Finset.mem_singleton.mp (hnb_u a hau y hadj)
              have h2 := Finset.mem_singleton.mp (hnb_w a haw y hadj)
              exact huw_ne (h1.symm.trans h2)
            have hPu_sub_Ju : ∀ s ∈ Pu, s ⊆ J2u := by
              intro s hs
              have ⟨hsP, hne, ⟨a, ha⟩⟩ := Finset.mem_filter.mp hs
              have hu_not_s : u ∉ s := Finset.disjoint_left.mp (hP_disj su hsuP s hsP hne.symm) husu
              obtain ⟨x, y, p, hp, rfl⟩ := hP_paths s hsP
              have hu_not_sup : u ∉ p.support := fun h => hu_not_s (List.mem_toFinset.mpr h)
              have hlen1 : p.support.length < 2 := by
                by_contra hge
                have hemp := (hlu.1 p hp hu_not_sup).2 (by omega)
                rw [hemp] at ha
                exact Finset.notMem_empty a ha
              cases p with
              | nil =>
                have haJ : a ∈ J2u := (Finset.mem_inter.mp ha).2
                have hax : a = x := by
                  have h1 := (Finset.mem_inter.mp ha).1
                  simp at h1
                  exact h1
                subst hax
                simp [haJ]
              | cons _ _ => simp at hlen1
            have hPw_sub_Jw : ∀ s ∈ Pw, s ⊆ J2w := by
              intro s hs
              have ⟨hsP, hne, ⟨a, ha⟩⟩ := Finset.mem_filter.mp hs
              have hw_not_s : w ∉ s := Finset.disjoint_left.mp (hP_disj sw hswP s hsP hne.symm) hwsw
              obtain ⟨x, y, p, hp, rfl⟩ := hP_paths s hsP
              have hw_not_sup : w ∉ p.support := fun h => hw_not_s (List.mem_toFinset.mpr h)
              have hlen1 : p.support.length < 2 := by
                by_contra hge
                have hemp := (hlw.1 p hp hw_not_sup).2 (by omega)
                rw [hemp] at ha
                exact Finset.notMem_empty a ha
              cases p with
              | nil =>
                have haJ : a ∈ J2w := (Finset.mem_inter.mp ha).2
                have hax : a = x := by
                  have h1 := (Finset.mem_inter.mp ha).1
                  simp at h1
                  exact h1
                subst hax
                simp [haJ]
              | cons _ _ => simp at hlen1
            have hPuPw_disj : Disjoint Pu Pw := by
              rw [Finset.disjoint_left]
              intro s hsu' hsw'
              obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hsu').2.2
              have haJu : a ∈ J2u := (Finset.mem_inter.mp ha).2
              have haJw : a ∈ J2w := hPw_sub_Jw s hsw' (Finset.mem_inter.mp ha).1
              exact Finset.disjoint_left.mp hJuJw_disj haJu haJw
            have hsu_not_Pu : su ∉ Pu := fun h => (Finset.mem_filter.mp h).2.1 rfl
            have hsu_not_Pw : su ∉ Pw := by
              intro h
              have huJw : u ∈ J2w := hPw_sub_Jw su h husu
              obtain ⟨a1, ha1, a2, ha2, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < J2u.card)
              obtain ⟨y1, hy1⟩ := hAdj_exists a1
              have hy1u : y1 = u := Finset.mem_singleton.mp (hnb_u a1 ha1 y1 hy1)
              rw [hy1u] at hy1
              obtain ⟨y2, hy2⟩ := hAdj_exists a2
              have hy2u : y2 = u := Finset.mem_singleton.mp (hnb_u a2 ha2 y2 hy2)
              rw [hy2u] at hy2
              have h1w : a1 = w := Finset.mem_singleton.mp (hnb_w u huJw a1 hy1.symm)
              have h2w : a2 = w := Finset.mem_singleton.mp (hnb_w u huJw a2 hy2.symm)
              exact hne12 (h1w.trans h2w.symm)
            have hP_ge_sum : 1 + Pu.card + Pw.card ≤ P.card := by
              have hsub : insert su (Pu ∪ Pw) ⊆ P :=
                Finset.insert_subset hsuP (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
              have hnot : su ∉ Pu ∪ Pw := by
                simp [Finset.mem_union, hsu_not_Pu, hsu_not_Pw]
              have hc := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hPuPw_disj] at hc
              omega
            -- Since J2u.card ≥ 3 and J2w.card ≥ 3, 1 + (J2u - 2) + (J2w - 2) ≥ min(J2u, J2w)!
            by_cases hle_uw : J2u.card ≤ J2w.card
            · exact hfinish Iu J1u J2u h1u h2u h3u (by rw [hE2_one, one_mul, ← hP_card]; omega)
            · exact hfinish Iw J1w J2w h1w h2w h3w (by rw [hE2_one, one_mul, ← hP_card]; omega)
      · -- Case 5b: E2.card ≥ 2 and pathCoverNumber G ≥ 2!
        have hE2_ge2 : 2 ≤ E2.card := by omega
        obtain ⟨B, hB_sub, hB_card, hB_cov⟩ := hcover_of_edges E2 (Finset.Subset.refl E2)
        obtain ⟨Istar, J1, J2, h1, h2, h3, -, -, hJ2_nb, -⟩ := hbuild_from_cover B hB_sub hB_cov
        have hJ2_le : J2.card ≤ B.card + P.card := hcover_bound J2 B hJ2_nb
        have hmul : E2.card + G.pathCoverNumber ≤ E2.card * G.pathCoverNumber := by
          have hm1 : 2 * G.pathCoverNumber ≤ E2.card * G.pathCoverNumber :=
            Nat.mul_le_mul_right _ hE2_ge2
          have hm2 : 2 * E2.card ≤ E2.card * G.pathCoverNumber := by
            rw [Nat.mul_comm 2 E2.card]
            exact Nat.mul_le_mul_left _ hP_ge2
          omega
        exact hfinish Istar J1 J2 h1 h2 h3 (by rw [hP_card] at hJ2_le; omega)

end WrittenOnTheWallII.GraphConjecture418b
