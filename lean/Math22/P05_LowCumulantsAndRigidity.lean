import Math22.P05_SpiderSpectralReconstruction
import Math22.P05_RigidityHelpers
import Math22.P05_SpectralConnectivity
import Math22.P05_TreeToSpider
import Math22.P05_TreeReconstruction
import Math22.P05_RegularGirth
/-! # Low-order transposition cumulants, universal modular invariants, and degree-class rigidity
This module formalizes:
1. Exact low-order support cumulants for `K₂`, `P₃`, `K₃`, `P₄`, `K₁,₃`, and `C₄`.
2. Exact copy counts of `K₂`, `P₃`, and `K₁,₃` in terms of edge count, `degPowerSum G 2`, and `clawCount`.
3. Exact cumulant formulas `cayleyCumulant G 2`, `cayleyCumulant G 4`, and `cayleyCumulant G 6`
   (for triangle-free graphs).
4. **Theorem 1.7**: Universal modular invariants `p₂(G) mod 12` (all graphs) and `N_{K₁,₃}(G) mod 2`
   (all triangle-free graphs) from `cayleySpectrum G`.
5. Connectivity and tree recognition from `cayleySpectrum G`.
6. **Theorem 3.3**: Unconditional degree-class rigidity among all triangle-free graphs, plus
   unconditional path, 3-spider, and 4-spider reconstruction among all triangle-free graphs. -/
namespace Math22.P05
open Classical BigOperators P04 Polynomial SimpleGraph TranspositionMoments
section SmallGraphHelpers
theorem egirth_ge_three (G : SimpleGraph V) : (3 : ℕ∞) ≤ G.egirth := by
  rw [SimpleGraph.le_egirth]
  intro v c hc
  exact_mod_cast hc.three_le_length
theorem active_connected_card_two_iso_path2 {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hconn : T.Connected) (hcard : Fintype.card V = 2) :
    Nonempty (pathGraph 2 ≃g T) := by
  classical
  have : Nonempty V := hconn.nonempty
  have hacyc : T.IsAcyclic := by
    intro v c hc
    have h1 := hc.three_le_length
    have h2 : c.length ≤ Fintype.card V := by
      simpa only [Nat.card_eq_fintype_card] using hc.length_le_natCard
    omega
  have hdeg : ∀ v : V, T.degree v ≤ 2 := fun v => by
    have := T.degree_lt_card_verts v
    omega
  have hi := Spider.isTree_of_deg_le_two_iso_pathGraph T ⟨hconn, hacyc⟩ hdeg
  rwa [hcard] at hi
theorem active_connected_card_three_cases {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hconn : T.Connected) (hcard : Fintype.card V = 3) :
    Nonempty (pathGraph 3 ≃g T) ∨ Nonempty (P04.cycleGraph 3 ≃g T) := by
  classical
  have : Nonempty V := hconn.nonempty
  by_cases hacyc : T.IsAcyclic
  · left
    have hdeg : ∀ v : V, T.degree v ≤ 2 := fun v => by
      have := T.degree_lt_card_verts v
      omega
    have hi := Spider.isTree_of_deg_le_two_iso_pathGraph T ⟨hconn, hacyc⟩ hdeg
    rwa [hcard] at hi
  · right
    exact iso_cycle_of_not_isAcyclic_of_card_le_egirth T le_rfl (by omega)
      (egirth_ge_three T) hacyc
theorem active_connected_card_four_triangleFree_cases {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hconn : T.Connected) (hcard : Fintype.card V = 4)
    (hgirth : (4 : ℕ∞) ≤ T.egirth) :
    Nonempty (pathGraph 4 ≃g T) ∨ Nonempty (P04.starGraph 3 ≃g T) ∨
      Nonempty (P04.cycleGraph 4 ≃g T) := by
  classical
  have : Nonempty V := hconn.nonempty
  by_cases hacyc : T.IsAcyclic
  · by_cases hbranch : ∃ u : V, 3 ≤ T.degree u
    · right; left
      obtain ⟨u, hu⟩ := hbranch
      have htree : T.IsTree := ⟨hconn, hacyc⟩
      have hdeg_lt := T.degree_lt_card_verts u
      have hdeg3 : T.degree u = 3 := by omega
      have hne_card : Fintype.card {x : V // x ≠ u} = 3 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        omega
      let eRest : Fin 3 ≃ {x : V // x ≠ u} := (Fintype.equivOfCardEq (by simp [hne_card]))
      let e : Fin 4 ≃ V :=
        { toFun := fun i => if hi : i = 0 then u else (eRest ⟨i.val - 1, by omega⟩).1
          invFun := fun x =>
            if hx : x = u then 0 else ⟨(eRest.symm ⟨x, hx⟩).val + 1, by omega⟩
          left_inv := fun i => by
            by_cases hi : i = 0
            · subst hi; simp
            · have hne : (eRest ⟨i.val - 1, by omega⟩).1 ≠ u := (eRest _).2
              simp only [hi, ↓reduceDIte, hne]
              apply Fin.ext
              change (eRest.symm (eRest ⟨i.val - 1, by omega⟩)).val + 1 = i.val
              rw [eRest.symm_apply_apply]
              have : i.val ≠ 0 := fun h => hi (Fin.ext h)
              dsimp; omega
          right_inv := fun x => by
            by_cases hx : x = u
            · subst hx; simp
            · have hnz : (⟨(eRest.symm ⟨x, hx⟩).val + 1, by omega⟩ : Fin 4) ≠ 0 := by
                intro h
                have := congrArg Fin.val h
                simp at this
              simp only [hx, ↓reduceDIte, hnz]
              have hidx : (⟨(eRest.symm ⟨x, hx⟩).val + 1 - 1, by omega⟩ : Fin 3) =
                  eRest.symm ⟨x, hx⟩ := Fin.ext rfl
              rw [hidx]
              exact congrArg Subtype.val (eRest.apply_symm_apply ⟨x, hx⟩) }
      have hall_adj : ∀ x : V, x ≠ u → T.Adj u x := by
        have hsub : T.neighborFinset u ⊆ Finset.univ.erase u := by
          intro x hx
          exact Finset.mem_erase.mpr ⟨(T.mem_neighborFinset u x).mp hx |>.ne', Finset.mem_univ _⟩
        have heq : T.neighborFinset u = Finset.univ.erase u :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
            exact hdeg3.ge)
        intro x hx
        exact (T.mem_neighborFinset u x).mp (heq ▸ Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
      let f : P04.starGraph 3 →g T :=
        ⟨e, fun {a b} hab => by
          rcases hab with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
          · simp only [e, Equiv.coe_fn_mk, ↓reduceDIte, hb]
            exact hall_adj _ (eRest _).2
          · simp only [e, Equiv.coe_fn_mk, ↓reduceDIte, ha]
            exact (hall_adj _ (eRest _).2).symm⟩
      have hcardE_star : (edgeFin (P04.starGraph 3)).card = 3 := by
        have h := card_edgeFin_of_isTree (P04.starGraph_isTree 3)
        simp at h
        omega
      have hcardE_T : (edgeFin T).card = 3 := by
        have h := card_edgeFin_of_isTree htree
        omega
      exact ⟨isoOfInjectiveHomCardEdge' f e.injective (by simp [hcard]) (hcardE_star.trans hcardE_T.symm)⟩
    · left
      push Not at hbranch
      have hdeg : ∀ v : V, T.degree v ≤ 2 := fun v => Nat.lt_succ_iff.mp (hbranch v)
      have hi := Spider.isTree_of_deg_le_two_iso_pathGraph T ⟨hconn, hacyc⟩ hdeg
      rwa [hcard] at hi
  · right; right
    exact iso_cycle_of_not_isAcyclic_of_card_le_egirth T (by omega) (by omega) hgirth hacyc
end SmallGraphHelpers
section CopyCountFormulas
private theorem labelledCopyCount_eq_natCard'' {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (T : SimpleGraph W) :
    G.labelledCopyCount T = Nat.card (T.Copy G) := by
  classical
  unfold SimpleGraph.labelledCopyCount
  exact Nat.card_eq_fintype_card.symm
theorem copyCount_path2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.copyCount (pathGraph 2) = G.edgeFinset.card := by
  classical
  have h1 := labelledCopyCount_eq_card_aut_mul_copyCount G (pathGraph 2)
  rw [Spider.card_aut_pathGraph (k := 1) le_rfl] at h1
  have h2 : G.labelledCopyCount (pathGraph 2) = 2 * G.edgeFinset.card := by
    rw [labelledCopyCount_eq_natCard'']
    let e1 : (pathGraph 2).Copy G ≃ {p : V × V // G.Adj p.1 p.2} :=
      { toFun := fun f => ⟨(f 0, f 1), f.toHom.map_adj (by rw [pathGraph_adj]; decide)⟩
        invFun := fun p =>
          ⟨⟨fun i => if i = 0 then p.1.1 else p.1.2, fun {a b} hab => by
              fin_cases a <;> fin_cases b <;> simp [pathGraph_adj] at hab ⊢
              · exact p.2
              · exact p.2.symm⟩,
           fun a b hab => by
             fin_cases a <;> fin_cases b <;> simp at hab ⊢
             · exact absurd hab p.2.ne
             · exact absurd hab p.2.ne'⟩
        left_inv := fun f => Copy.ext fun i => by fin_cases i <;> rfl
        right_inv := fun p => Subtype.ext (by rfl) }
    rw [Nat.card_congr e1, Nat.card_eq_fintype_card]
    have hsum : Fintype.card {p : V × V // G.Adj p.1 p.2} = ∑ v : V, G.degree v := by
      let e2 : {p : V × V // G.Adj p.1 p.2} ≃ (Σ v : V, G.neighborSet v) :=
        { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
          invFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e2, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun v _ => SimpleGraph.card_neighborSet_eq_degree G v
    rw [hsum, G.sum_degrees_eq_twice_card_edges]
  omega
theorem copyCount_path3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.copyCount (pathGraph 3) = ∑ v : V, (G.degree v).choose 2 := by
  classical
  have h1 := labelledCopyCount_eq_card_aut_mul_copyCount G (pathGraph 3)
  rw [Spider.card_aut_pathGraph (k := 2) (by omega)] at h1
  have h2 : G.labelledCopyCount (pathGraph 3) = 2 * ∑ v : V, (G.degree v).choose 2 := by
    rw [labelledCopyCount_eq_natCard'']
    let e1 : (pathGraph 3).Copy G ≃
        (Σ v : V, {p : G.neighborSet v × G.neighborSet v // p.1 ≠ p.2}) :=
      { toFun := fun f =>
          ⟨f 1, ⟨(⟨f 0, (f.toHom.map_adj (by rw [pathGraph_adj]; decide)).symm⟩,
                  ⟨f 2, f.toHom.map_adj (by rw [pathGraph_adj]; decide)⟩),
                 fun h => by
                   have h02 : f 0 = f 2 := congrArg Subtype.val h
                   have := f.injective h02
                   exact absurd this (by decide)⟩⟩
        invFun := fun q =>
          ⟨⟨fun i => match i with | 0 => q.2.1.1.1 | 1 => q.1 | 2 => q.2.1.2.1,
            fun {a b} hab => by
              fin_cases a <;> fin_cases b <;> simp [pathGraph_adj] at hab ⊢
              · exact q.2.1.1.2.symm
              · exact q.2.1.1.2
              · exact q.2.1.2.2
              · exact q.2.1.2.2.symm⟩,
           fun a b hab => by
             fin_cases a <;> fin_cases b <;> simp at hab ⊢
             · exact absurd hab q.2.1.1.2.ne'
             · exact absurd (Subtype.ext hab) q.2.2
             · exact absurd hab q.2.1.1.2.ne
             · exact absurd hab q.2.1.2.2.ne
             · exact absurd (Subtype.ext hab.symm) q.2.2
             · exact absurd hab q.2.1.2.2.ne'⟩
        left_inv := fun f => Copy.ext fun i => by fin_cases i <;> rfl
        right_inv := fun q => by rcases q with ⟨v, ⟨⟨a, b⟩, h⟩⟩; rfl }
    rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hc : Fintype.card {p : G.neighborSet v × G.neighborSet v // p.1 ≠ p.2} =
        G.degree v * (G.degree v - 1) := by
      rw [Fintype.card_subtype_compl, Fintype.card_prod, SimpleGraph.card_neighborSet_eq_degree]
      have hdiag : Fintype.card {p : G.neighborSet v × G.neighborSet v // p.1 = p.2} = G.degree v := by
        let ed : G.neighborSet v ≃ {p : G.neighborSet v × G.neighborSet v // p.1 = p.2} :=
          { toFun := fun x => ⟨(x, x), rfl⟩
            invFun := fun p => p.1.1
            left_inv := fun _ => rfl
            right_inv := fun ⟨⟨x, y⟩, h⟩ => Subtype.ext (Prod.ext rfl h) }
        rw [← Fintype.card_congr ed, SimpleGraph.card_neighborSet_eq_degree]
      rw [hdiag]
      cases G.degree v with
      | zero => simp
      | succ d => simp [Nat.mul_succ]
    rw [hc, Nat.choose_two_right]
    have heven : 2 ∣ G.degree v * (G.degree v - 1) := by
      cases G.degree v with
      | zero => simp
      | succ d =>
        rw [Nat.add_sub_cancel]
        exact Nat.even_mul_succ_self d |>.two_dvd.trans (by rw [mul_comm])
    exact (Nat.mul_div_cancel' heven).symm
  omega
theorem two_mul_copyCount_path3_add_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    2 * G.copyCount (pathGraph 3) + 2 * G.edgeFinset.card = P06.degPowerSum G 2 := by
  rw [copyCount_path3, ← G.sum_degrees_eq_twice_card_edges, Finset.mul_sum,
    ← Finset.sum_add_distrib, P06.degPowerSum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Nat.choose_two_right]
  cases G.degree v with
  | zero => simp
  | succ d =>
    have heven : 2 ∣ (d + 1) * d := by
      simpa [mul_comm] using (Nat.even_mul_succ_self d).two_dvd
    rw [Nat.add_sub_cancel, Nat.mul_div_cancel' heven]
    ring
private theorem card_aut_star3 : Nat.card (P04.starGraph 3 ≃g P04.starGraph 3) = 6 := by
  classical
  have hdeg0 : (P04.starGraph 3).degree 0 = 3 := by
    have : (P04.starGraph 3).neighborFinset 0 = {1, 2, 3} := by
      ext x
      rw [SimpleGraph.mem_neighborFinset]
      simp only [P04.starGraph, Finset.mem_insert, Finset.mem_singleton]
      fin_cases x <;> decide
    rw [SimpleGraph.degree, this]; decide
  have hdeg_pos (i : Fin 4) (hi : i ≠ 0) : (P04.starGraph 3).degree i = 1 := by
    have : (P04.starGraph 3).neighborFinset i = {0} := by
      ext x
      rw [SimpleGraph.mem_neighborFinset]
      simp only [P04.starGraph, Finset.mem_singleton]
      constructor
      · rintro (⟨h, _⟩ | ⟨rfl, _⟩)
        · exact absurd h hi
        · rfl
      · rintro rfl
        exact Or.inr ⟨rfl, hi⟩
    rw [SimpleGraph.degree, this]; decide
  have hfix (f : P04.starGraph 3 ≃g P04.starGraph 3) : f 0 = 0 := by
    by_contra hne
    have hd := f.degree_eq 0
    rw [hdeg0, hdeg_pos (f 0) hne] at hd
    omega
  let eFin : Fin 3 ≃ {i : Fin 4 // i ≠ 0} :=
    { toFun := fun j => ⟨⟨j.val + 1, by omega⟩, by intro h; have := congrArg Fin.val h; simp at this⟩
      invFun := fun i => ⟨i.1.val - 1, by have := i.1.isLt; have : i.1.val ≠ 0 := fun h => i.2 (Fin.ext h); omega⟩
      left_inv := fun j => Fin.ext rfl
      right_inv := fun i => Subtype.ext (Fin.ext (by
        have : i.1.val ≠ 0 := fun h => i.2 (Fin.ext h)
        dsimp; omega)) }
  let eAut : (P04.starGraph 3 ≃g P04.starGraph 3) ≃ Equiv.Perm {i : Fin 4 // i ≠ 0} :=
    { toFun := fun f =>
        { toFun := fun i => ⟨f i.1, fun h => i.2 (f.injective (h.trans (hfix f).symm))⟩
          invFun := fun i => ⟨f.symm i.1, fun h => i.2 (f.symm.injective (h.trans (by
            have := congrArg f.symm (hfix f); simpa using this)))⟩
          left_inv := fun i => Subtype.ext (f.symm_apply_apply i.1)
          right_inv := fun i => Subtype.ext (f.apply_symm_apply i.1) }
      invFun := fun σ =>
        { toEquiv :=
            { toFun := fun i => if hi : i = 0 then 0 else (σ ⟨i, hi⟩).1
              invFun := fun i => if hi : i = 0 then 0 else (σ.symm ⟨i, hi⟩).1
              left_inv := fun i => by
                by_cases hi : i = 0
                · subst hi; simp
                · have hne := (σ ⟨i, hi⟩).2
                  simp [hi, hne]
              right_inv := fun i => by
                by_cases hi : i = 0
                · subst hi; simp
                · have hne := (σ.symm ⟨i, hi⟩).2
                  simp [hi, hne] }
          map_rel_iff' := fun {a b} => by
            by_cases ha : a = 0 <;> by_cases hb : b = 0
            · subst ha hb; simp [P04.starGraph]
            · subst ha
              simp [P04.starGraph, hb, (σ ⟨b, hb⟩).2]
            · subst hb
              simp [P04.starGraph, ha, (σ ⟨a, ha⟩).2]
            · simp [P04.starGraph, ha, hb, (σ ⟨a, ha⟩).2, (σ ⟨b, hb⟩).2] }
      left_inv := fun f => RelIso.ext fun i => by
        by_cases hi : i = 0
        · subst hi; exact (hfix f).symm
        · simp [hi]
      right_inv := fun σ => Equiv.ext fun i => Subtype.ext (by simp [i.2]) }
  rw [Nat.card_congr eAut, Nat.card_eq_fintype_card, Fintype.card_perm,
    ← Fintype.card_congr eFin, Fintype.card_fin]
  decide
theorem copyCount_star3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.copyCount (P04.starGraph 3) = clawCount G := by
  classical
  have h1 := labelledCopyCount_eq_card_aut_mul_copyCount G (P04.starGraph 3)
  rw [card_aut_star3] at h1
  have h2 : G.labelledCopyCount (P04.starGraph 3) = 6 * clawCount G := by
    rw [labelledCopyCount_eq_natCard'']
    let e1 : (P04.starGraph 3).Copy G ≃ (Σ v : V, Fin 3 ↪ G.neighborSet v) :=
      { toFun := fun f =>
          ⟨f 0,
           ⟨fun j => ⟨f ⟨j.val + 1, by omega⟩, f.toHom.map_adj (by
              left; exact ⟨rfl, by intro h; have := congrArg Fin.val h; simp at this⟩)⟩,
            fun j1 j2 h => by
              have hf := f.injective (congrArg Subtype.val h)
              have hv := congrArg Fin.val hf
              exact Fin.ext (by dsimp at hv; omega)⟩⟩
        invFun := fun q =>
          ⟨⟨fun i => if hi : i = 0 then q.1 else (q.2 ⟨i.val - 1, by
              have := i.isLt; have : i.val ≠ 0 := fun h => hi (Fin.ext h); omega⟩).1,
            fun {a b} hab => by
              rcases hab with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
              · simp only [↓reduceDIte, hb]
                exact (q.2 _).2
              · simp only [↓reduceDIte, ha]
                exact (q.2 _).2.symm⟩,
           fun a b hab => by
             dsimp at hab
             by_cases ha : a = 0 <;> by_cases hb : b = 0
             · exact ha.trans hb.symm
             · simp only [ha, hb, ↓reduceDIte] at hab
               exact absurd hab (q.2 _).2.ne
             · simp only [ha, hb, ↓reduceDIte] at hab
               exact absurd hab.symm (q.2 _).2.ne
             · simp only [ha, hb, ↓reduceDIte] at hab
               have hsub : q.2 ⟨a.val - 1, by have := a.isLt; have : a.val ≠ 0 := fun h => ha (Fin.ext h); omega⟩ =
                   q.2 ⟨b.val - 1, by have := b.isLt; have : b.val ≠ 0 := fun h => hb (Fin.ext h); omega⟩ :=
                 Subtype.ext hab
               have he := congrArg Fin.val (q.2.injective hsub)
               have ha0 : a.val ≠ 0 := fun h => ha (Fin.ext h)
               have hb0 : b.val ≠ 0 := fun h => hb (Fin.ext h)
               exact Fin.ext (by dsimp at he; omega)⟩
        left_inv := fun f => Copy.ext fun i => by
          change (if hi : i = 0 then f 0 else f ⟨i.val - 1 + 1, _⟩) = f i
          split_ifs with hi
          · subst hi; rfl
          · congr 1; apply Fin.ext
            have : i.val ≠ 0 := fun h => hi (Fin.ext h)
            dsimp; omega
        right_inv := fun q => by
          rcases q with ⟨v, emb⟩
          refine Sigma.ext rfl (heq_of_eq (Function.Embedding.ext fun j => Subtype.ext ?_))
          change (if hi : (⟨j.val + 1, by omega⟩ : Fin 4) = 0 then v else (emb ⟨j.val + 1 - 1, _⟩).1) = (emb j).1
          split_ifs with h0
          · exfalso; have := congrArg Fin.val h0; simp at this
          · rfl }
    rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_sigma, clawCount, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.card_embedding_eq, Fintype.card_fin, SimpleGraph.card_neighborSet_eq_degree,
      Nat.descFactorial_eq_factorial_mul_choose]
    rfl
  omega
end CopyCountFormulas
section SmallSupportCumulants
private theorem chromaticPoly_card_one {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) (hcard : Fintype.card U = 1) :
    (chromaticPoly H).coeff 1 = 1 := by
  have heq : chromaticPoly H = X := by
    apply int_poly_eq_of_eval_nat_eq
    intro k
    rw [chromaticPoly_eval_nat, eval_X]
    have hfull : properColorings H k = Finset.univ := by
      ext c
      simp only [properColorings, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro u v huv
      have : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp hcard.le
      exact absurd (Subsingleton.elim u v) huv.ne
    rw [hfull, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcard, pow_one]
  rw [heq, coeff_X_one]
private theorem chromaticPoly_edge_card_two {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) {u v : U} (huv : H.Adj u v) (hcard : Fintype.card U = 2) :
    (chromaticPoly H).coeff 1 = -1 := by
  have heq : chromaticPoly H = X * (X - 1) := by
    apply int_poly_eq_of_eval_nat_eq
    intro k
    rw [chromaticPoly_eval_nat, eval_mul, eval_X, eval_sub, eval_X, eval_one]
    have hall : ∀ x : U, x = u ∨ x = v := by
      have hset : ({u, v} : Finset U) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_pair huv.ne, hcard]
      intro x
      have hx : x ∈ ({u, v} : Finset U) := hset.symm ▸ Finset.mem_univ x
      simpa using hx
    let e : ↥(properColorings H k) ≃ {p : Fin k × Fin k // p.1 ≠ p.2} :=
      { toFun := fun c => ⟨(c.1 u, c.1 v), (Finset.mem_filter.mp c.2).2 u v huv⟩
        invFun := fun p =>
          ⟨fun x => if x = u then p.1.1 else p.1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            intro a b hab
            rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
            · exact absurd rfl hab.ne
            · simp [huv.ne.symm, p.2]
            · simp [huv.ne.symm, p.2.symm]
            · exact absurd rfl hab.ne⟩⟩
        left_inv := fun c => Subtype.ext (funext fun x => by
          rcases hall x with rfl | rfl
          · simp
          · simp [huv.ne.symm])
        right_inv := fun p => Subtype.ext (Prod.ext (by simp) (by simp [huv.ne.symm])) }
    have hcard_p : (properColorings H k).card = k * (k - 1) := by
      rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_subtype_compl,
        Fintype.card_prod, Fintype.card_fin]
      have hdiag : Fintype.card {p : Fin k × Fin k // p.1 = p.2} = k := by
        let ed : Fin k ≃ {p : Fin k × Fin k // p.1 = p.2} :=
          { toFun := fun x => ⟨(x, x), rfl⟩
            invFun := fun p => p.1.1
            left_inv := fun _ => rfl
            right_inv := fun ⟨⟨x, y⟩, h⟩ => Subtype.ext (Prod.ext rfl h) }
        rw [← Fintype.card_congr ed, Fintype.card_fin]
      rw [hdiag]
      cases k with
      | zero => simp
      | succ m => simp [Nat.mul_succ]
    rw [hcard_p]
    cases k with
    | zero => simp
    | succ m => push_cast; ring
  rw [heq, mul_sub, mul_one, coeff_sub, show (X * X : ℤ[X]) = X ^ 2 by ring, coeff_X_pow,
    coeff_X_one]
  norm_num
private theorem chromaticPoly_card_three_two_edges {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) {a b c : U} (hne_ac : a ≠ c) (hab : H.Adj a b) (hbc : H.Adj b c)
    (hac : ¬ H.Adj a c) (hcard : Fintype.card U = 3) :
    (chromaticPoly H).coeff 1 = 1 := by
  have heq : chromaticPoly H = X * (X - 1) ^ 2 := by
    apply int_poly_eq_of_eval_nat_eq
    intro k
    rw [chromaticPoly_eval_nat, eval_mul, eval_X, eval_pow, eval_sub, eval_X, eval_one]
    have hall : ∀ x : U, x = a ∨ x = b ∨ x = c := by
      have hset : ({a, b, c} : Finset U) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton, hcard]
        · simp [hbc.ne]
        · simp [hab.ne, hne_ac]
      intro x
      have hx : x ∈ ({a, b, c} : Finset U) := hset.symm ▸ Finset.mem_univ x
      simpa using hx
    let e1 : ↥(properColorings H k) ≃
        {t : Fin k × Fin k × Fin k // t.2.1 ≠ t.1 ∧ t.2.2 ≠ t.1} :=
      { toFun := fun f =>
          ⟨(f.1 b, f.1 a, f.1 c),
           ⟨(Finset.mem_filter.mp f.2).2 a b hab, (Finset.mem_filter.mp f.2).2 c b hbc.symm⟩⟩
        invFun := fun q =>
          ⟨fun x => if x = a then q.1.2.1 else if x = b then q.1.1 else q.1.2.2,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
             intro x y hxy
             rcases hall x with rfl | rfl | rfl <;> rcases hall y with rfl | rfl | rfl
             · exact absurd rfl hxy.ne
             · simp [hab.ne.symm, q.2.1]
             · exact absurd hxy hac
             · simp [hab.ne.symm, q.2.1.symm]
             · exact absurd rfl hxy.ne
             · simp [hab.ne.symm, hne_ac.symm, hbc.ne.symm, q.2.2.symm]
             · exact absurd hxy.symm hac
             · simp [hab.ne.symm, hne_ac.symm, hbc.ne.symm, q.2.2]
             · exact absurd rfl hxy.ne⟩⟩
        left_inv := fun f => Subtype.ext (funext fun x => by
          rcases hall x with rfl | rfl | rfl
          · simp
          · simp [hab.ne.symm]
          · simp [hne_ac.symm, hbc.ne.symm])
        right_inv := fun q => Subtype.ext (by
          rcases q with ⟨⟨cb, ca, cc⟩, _, _⟩
          simp [hab.ne.symm, hne_ac.symm, hbc.ne.symm]) }
    let e2 : {t : Fin k × Fin k × Fin k // t.2.1 ≠ t.1 ∧ t.2.2 ≠ t.1} ≃
        (Σ cb : Fin k, {x : Fin k // x ≠ cb} × {y : Fin k // y ≠ cb}) :=
      { toFun := fun q => ⟨q.1.1, ⟨⟨q.1.2.1, q.2.1⟩, ⟨q.1.2.2, q.2.2⟩⟩⟩
        invFun := fun s => ⟨(s.1, s.2.1.1, s.2.2.1), ⟨s.2.1.2, s.2.2.2⟩⟩
        left_inv := fun ⟨⟨_, _, _⟩, _, _⟩ => rfl
        right_inv := fun ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl }
    have hcard_p : (properColorings H k).card = k * (k - 1) ^ 2 := by
      rw [← Fintype.card_coe, Fintype.card_congr (e1.trans e2), Fintype.card_sigma]
      have hfib (cb : Fin k) :
          Fintype.card ({x : Fin k // x ≠ cb} × {y : Fin k // y ≠ cb}) = (k - 1) ^ 2 := by
        rw [Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
        ring
      simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hcard_p]
    cases k with
    | zero => simp
    | succ m => push_cast; ring
  rw [heq]
  have hexp : (X * (X - 1) ^ 2 : ℤ[X]) = X ^ 3 - 2 * X ^ 2 + X := by ring
  rw [hexp, coeff_add, coeff_sub, coeff_X_pow, coeff_X_one]
  have h2 : (2 * X ^ 2 : ℤ[X]).coeff 1 = 0 := by
    rw [show (2 : ℤ[X]) = C 2 by rfl, coeff_C_mul, coeff_X_pow]; norm_num
  rw [h2]; norm_num
private theorem chromaticPoly_card_three_three_edges {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) {a b c : U} (hab : H.Adj a b) (hbc : H.Adj b c) (hac : H.Adj a c)
    (hcard : Fintype.card U = 3) :
    (chromaticPoly H).coeff 1 = 2 := by
  have heq : chromaticPoly H = X * (X - 1) * (X - 2) := by
    apply int_poly_eq_of_eval_nat_eq
    intro k
    rw [chromaticPoly_eval_nat, eval_mul, eval_mul, eval_X, eval_sub, eval_X, eval_one,
      eval_sub, eval_X, eval_ofNat]
    have hall : ∀ x : U, x = a ∨ x = b ∨ x = c := by
      have hset : ({a, b, c} : Finset U) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton, hcard]
        · simp [hbc.ne]
        · simp [hab.ne, hac.ne]
      intro x
      have hx : x ∈ ({a, b, c} : Finset U) := hset.symm ▸ Finset.mem_univ x
      simpa using hx
    let e : ↥(properColorings H k) ≃ (Fin 3 ↪ Fin k) :=
      { toFun := fun f =>
          ⟨fun i => match i with | 0 => f.1 a | 1 => f.1 b | 2 => f.1 c,
           fun i j hij => by
             fin_cases i <;> fin_cases j <;> simp at hij ⊢
             · exact absurd hij ((Finset.mem_filter.mp f.2).2 a b hab)
             · exact absurd hij ((Finset.mem_filter.mp f.2).2 a c hac)
             · exact absurd hij.symm ((Finset.mem_filter.mp f.2).2 a b hab)
             · exact absurd hij ((Finset.mem_filter.mp f.2).2 b c hbc)
             · exact absurd hij.symm ((Finset.mem_filter.mp f.2).2 a c hac)
             · exact absurd hij.symm ((Finset.mem_filter.mp f.2).2 b c hbc)⟩
        invFun := fun g =>
          ⟨fun x => if x = a then g 0 else if x = b then g 1 else g 2,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
             intro x y hxy
             rcases hall x with rfl | rfl | rfl <;> rcases hall y with rfl | rfl | rfl
             · exact absurd rfl hxy.ne
             · simp [hab.ne.symm, g.injective.ne (by decide : (0 : Fin 3) ≠ 1)]
             · simp [hac.ne.symm, hbc.ne.symm, g.injective.ne (by decide : (0 : Fin 3) ≠ 2)]
             · simp [hab.ne.symm, g.injective.ne (by decide : (1 : Fin 3) ≠ 0)]
             · exact absurd rfl hxy.ne
             · simp [hab.ne.symm, hac.ne.symm, hbc.ne.symm, g.injective.ne (by decide : (1 : Fin 3) ≠ 2)]
             · simp [hac.ne.symm, hbc.ne.symm, g.injective.ne (by decide : (2 : Fin 3) ≠ 0)]
             · simp [hab.ne.symm, hac.ne.symm, hbc.ne.symm, g.injective.ne (by decide : (2 : Fin 3) ≠ 1)]
             · exact absurd rfl hxy.ne⟩⟩
        left_inv := fun f => Subtype.ext (funext fun x => by
          rcases hall x with rfl | rfl | rfl
          · simp; rfl
          · simp [hab.ne.symm]; rfl
          · simp [hac.ne.symm, hbc.ne.symm]; rfl)
        right_inv := fun g => Function.Embedding.ext fun i => by
          fin_cases i
          · simp
          · simp [hab.ne.symm]
          · simp [hac.ne.symm, hbc.ne.symm] }
    have hcard_p : (properColorings H k).card = k.descFactorial 3 := by
      rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin,
        Fintype.card_fin]
    rw [hcard_p]
    rcases k with _ | _ | k
    · simp
    · simp
    · simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
      ring
  rw [heq]
  have hexp : (X * (X - 1) * (X - 2) : ℤ[X]) = X ^ 3 - 3 * X ^ 2 + 2 * X := by ring
  rw [hexp, coeff_add, coeff_sub, coeff_X_pow]
  have h2 : (3 * X ^ 2 : ℤ[X]).coeff 1 = 0 := by
    rw [show (3 : ℤ[X]) = C 3 by rfl, coeff_C_mul, coeff_X_pow]; norm_num
  have h1 : (2 * X : ℤ[X]).coeff 1 = 2 := by
    rw [show (2 : ℤ[X]) = C 2 by rfl, coeff_C_mul, coeff_X_one]; norm_num
  rw [h2, h1]; norm_num
private theorem pathGraph_isTree_succ' (k : ℕ) : (pathGraph (k + 1)).IsTree := by
  have hconn : (pathGraph (k + 1)).Connected := by
    refine ⟨fun u v => ?_⟩
    have h0 (x : Fin (k + 1)) : (pathGraph (k + 1)).Reachable ⟨0, Nat.succ_pos k⟩ x :=
      (Spider.ascendingWalk (k + 1) x.val x.isLt).reachable
    exact (h0 u).symm.trans (h0 v)
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hcard : Nat.card (Fin (k + 1)) = k + 1 := by simp
  rw [hcard]
  have he : Nat.card (pathGraph (k + 1)).edgeSet = k := by
    let minFun : Sym2 (Fin (k + 1)) → ℕ :=
      Sym2.lift ⟨fun a b => min a.val b.val, fun a b => min_comm _ _⟩
    have minFun_mk (a b : Fin (k + 1)) : minFun s(a, b) = min a.val b.val := rfl
    let e : Fin k ≃ (pathGraph (k + 1)).edgeSet :=
      { toFun := fun i => ⟨s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩),
          by rw [mem_edgeSet, pathGraph_adj]; exact Or.inl rfl⟩
        invFun := fun s =>
          ⟨minFun s.1, by
            induction hs : s.1 using Sym2.ind with
            | _ a b =>
              have hadj : (pathGraph (k + 1)).Adj a b := by
                have := s.2; rw [hs] at this; exact this
              rw [pathGraph_adj] at hadj; rw [minFun_mk]; omega⟩
        left_inv := fun i => Fin.ext (by change min i.val (i.val + 1) = i.val; omega)
        right_inv := fun s => by
          apply Subtype.ext
          induction hs : s.1 using Sym2.ind with
          | _ a b =>
            have hadj : (pathGraph (k + 1)).Adj a b := by
              have := s.2; rw [hs] at this; exact this
            rw [pathGraph_adj] at hadj
            simp only [hs, minFun_mk]
            rcases hadj with h | h
            · congr 1 <;> apply Fin.ext <;> dsimp <;> omega
            · rw [Sym2.eq_swap]; congr 1 <;> apply Fin.ext <;> dsimp <;> omega }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega
private theorem walk_first_step {U : Type*} {H : SimpleGraph U} {x y : U} (hne : x ≠ y)
    (p : H.Walk x y) : ∃ z, H.Adj x z := by
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ z _ hstep _ => exact ⟨z, hstep⟩
theorem supportCumulant_path2_two : supportCumulant (pathGraph 2) 2 = 1 := by
  classical
  let E : Finset (Sym2 (Fin 2)) :=
    @SimpleGraph.edgeFinset _ (pathGraph 2) (@SimpleGraph.fintypeEdgeSet _ _ _ (Classical.decRel _))
  have hedge : E = {s((0 : Fin 2), 1)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [E, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, pathGraph_adj,
        Finset.mem_singleton, Sym2.eq_iff]
      fin_cases u <;> fin_cases v <;> decide
  have hcard : E.card = 1 := by rw [hedge, Finset.card_singleton]
  have htree := pathGraph_isTree_succ' 1
  have hpoly : supportColorPolynomial (pathGraph 2) 2 = treeColorSum (pathGraph 2) := by
    have h := tree_supportColorPolynomial (pathGraph 2) htree.isAcyclic (by
      change 1 ≤ E.card; omega)
    have h2 : 2 * E.card = 2 := by omega
    exact (congrArg (supportColorPolynomial (pathGraph 2)) h2.symm).trans h
  rw [supportCumulant, hpoly, treeColorSum, finsetSum_coeff]
  have hdow : treeDoubleWords (pathGraph 2) = {[s((0 : Fin 2), 1), s(0, 1)]} := by
    ext w
    rw [treeDoubleWords, Finset.mem_filter, mem_wordsOfLen, Finset.mem_singleton]
    change (w.length = 2 * E.card ∧ ∀ a ∈ w, a ∈ E) ∧ DoubleOccurrence E w ↔ _
    simp only [hcard]
    constructor
    · rintro ⟨⟨hlen, hsub⟩, _⟩
      rcases w with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · simp at hlen
      · simp at hlen
      · have ha : a = s((0 : Fin 2), 1) := by
          have := hsub a (by simp); rwa [hedge, Finset.mem_singleton] at this
        have hb : b = s((0 : Fin 2), 1) := by
          have := hsub b (by simp); rwa [hedge, Finset.mem_singleton] at this
        subst ha hb; rfl
      · simp at hlen
    · rintro rfl
      refine ⟨⟨rfl, fun e he => by rw [hedge]; simp at he ⊢; exact he⟩, fun e => ?_⟩
      rw [hedge]
      by_cases he : e = s((0 : Fin 2), 1)
      · subst he; simp
      · simp [he, List.count_eq_zero]
  rw [hdow, Finset.sum_singleton]
  exact chromaticPoly_card_one _ (by change Fintype.card E = 1; rw [Fintype.card_coe, hcard])
theorem supportCumulant_path2_four : supportCumulant (pathGraph 2) 4 = -2 := by
  classical
  let e0 : Sym2 (Fin 2) := s((0 : Fin 2), 1)
  have hedge : edgeFin (pathGraph 2) = {e0} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeFin, SimpleGraph.mem_edgeSet, pathGraph_adj, Finset.mem_singleton,
        Sym2.eq_iff, e0]
      fin_cases u <;> fin_cases v <;> decide
  have hcov : coveringWords (pathGraph 2) 4 = {fun _ => e0} := by
    ext w
    simp only [coveringWords, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      hedge]
    constructor
    · rintro ⟨hsub, _⟩
      funext i
      exact hsub i
    · rintro rfl
      exact ⟨fun _ => rfl, fun e he => ⟨0, he.symm⟩⟩
  have hpoly : supportColorPolynomial (pathGraph 2) 4 = 3 * X ^ 2 - 2 * X := by
    apply int_poly_eq_of_eval_nat_eq
    intro k
    rw [supportColorPolynomial_eval, hcov, Finset.sum_singleton]
    have hsw : edgeSwap e0 * edgeSwap e0 = 1 := edgeSwap_mul_self e0
    have hne1 : edgeSwap e0 ≠ 1 :=
      edgeSwap_ne_one_of_not_isDiag (by simp [e0])
    have hwp_val (l : List (Sym2 (Fin 2))) (hl : ∀ x ∈ l, x = e0) :
        wordProd l = if Even l.length then 1 else edgeSwap e0 := by
      induction l with
      | nil => simp
      | cons a t ih =>
        have ha : a = e0 := hl a (by simp)
        subst ha
        have ht := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        rw [wordProd_cons, ht, List.length_cons]
        by_cases hev : Even t.length
        · simp [hev, Nat.even_add_one]
        · simp [hev, Nat.even_add_one, hsw]
    have hwp (l : List (Sym2 (Fin 2))) (hl : ∀ x ∈ l, x = e0) :
        wordProd l = 1 ↔ Even l.length := by
      rw [hwp_val l hl]
      split_ifs with hev
      · simp [hev]
      · simp [hev, hne1]
    have hadm (c : Fin 4 → Fin k) :
        c ∈ admissibleColorings (fun _ => e0) k ↔
          (c 0 = c 1 ∧ c 2 = c 3) ∨
          (c 0 = c 2 ∧ c 1 = c 3 ∧ c 0 ≠ c 1) ∨
          (c 0 = c 3 ∧ c 1 = c 2 ∧ c 0 ≠ c 1) := by
      simp only [admissibleColorings, Finset.mem_filter, Finset.mem_univ, true_and]
      have hiff : (∀ j : Fin k, wordProd (partitionSubword (fun _ : Fin 4 => e0)
          (Finset.univ.filter fun i => c i = j)) = 1) ↔
          ∀ j : Fin k, Even (Finset.univ.filter fun i : Fin 4 => c i = j).card := by
        refine forall_congr' fun j => ?_
        rw [hwp _ (fun x hx => by obtain ⟨_, _, rfl⟩ := mem_partitionSubword.mp hx; rfl),
          partitionSubword_length]
      rw [hiff]
      constructor
      · intro hev
        have h0 := hev (c 0)
        have hc0_pos : 1 ≤ (Finset.univ.filter fun i : Fin 4 => c i = c 0).card :=
          Finset.card_pos.mpr ⟨0, by simp⟩
        have hc0_le : (Finset.univ.filter fun i : Fin 4 => c i = c 0).card ≤ 4 := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter fun i : Fin 4 => c i = c 0)
        have hcases : (Finset.univ.filter fun i : Fin 4 => c i = c 0).card = 2 ∨
            (Finset.univ.filter fun i : Fin 4 => c i = c 0).card = 4 := by
          obtain ⟨m, hm⟩ := h0; omega
        rcases hcases with h2 | h4
        · have hmem : 0 ∈ (Finset.univ.filter fun i : Fin 4 => c i = c 0) := by simp
          by_cases h01 : c 0 = c 1
          · left
            refine ⟨h01, ?_⟩
            have hne2 : c 2 ≠ c 0 := by
              intro h
              have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun i => c i = c 0) := by
                intro x hx; fin_cases x <;> simp [h01.symm, h] at hx ⊢
              have := Finset.card_le_card hsub
              have h3 : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
              omega
            have hne3 : c 3 ≠ c 0 := by
              intro h
              have hsub : ({0, 1, 3} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun i => c i = c 0) := by
                intro x hx; fin_cases x <;> simp [h01.symm, h] at hx ⊢
              have := Finset.card_le_card hsub
              have h3 : ({0, 1, 3} : Finset (Fin 4)).card = 3 := by decide
              omega
            have he2 := hev (c 2)
            by_contra h23
            have hf2 : (Finset.univ.filter fun i : Fin 4 => c i = c 2) = {2} := by
              ext x; fin_cases x <;> simp [hne2.symm, h01.symm ▸ hne2.symm, Ne.symm h23]
            rw [hf2, Finset.card_singleton] at he2
            exact absurd he2 (by decide)
          · by_cases h02 : c 0 = c 2
            · right; left
              refine ⟨h02, ?_, h01⟩
              have hne3 : c 3 ≠ c 0 := by
                intro h
                have hsub : ({0, 2, 3} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun i => c i = c 0) := by
                  intro x hx; fin_cases x <;> simp [h02.symm, h] at hx ⊢
                have := Finset.card_le_card hsub
                have h3 : ({0, 2, 3} : Finset (Fin 4)).card = 3 := by decide
                omega
              have he1 := hev (c 1)
              by_contra h13
              have hf1 : (Finset.univ.filter fun i : Fin 4 => c i = c 1) = {1} := by
                ext x; fin_cases x <;> simp [h01, h02.symm ▸ h01, Ne.symm h13]
              rw [hf1, Finset.card_singleton] at he1
              exact absurd he1 (by decide)
            · have h03 : c 0 = c 3 := by
                by_contra h03
                have hf0 : (Finset.univ.filter fun i : Fin 4 => c i = c 0) = {0} := by
                  ext x; fin_cases x <;> simp [Ne.symm h01, Ne.symm h02, Ne.symm h03]
                rw [hf0, Finset.card_singleton] at h2
                omega
              right; right
              refine ⟨h03, ?_, h01⟩
              have he1 := hev (c 1)
              by_contra h12
              have hf1 : (Finset.univ.filter fun i : Fin 4 => c i = c 1) = {1} := by
                ext x; fin_cases x <;> simp [h01, h03.symm ▸ h01, Ne.symm h12]
              rw [hf1, Finset.card_singleton] at he1
              exact absurd he1 (by decide)
        · have hall : (Finset.univ.filter fun i : Fin 4 => c i = c 0) = Finset.univ :=
            Finset.eq_univ_of_card _ (by simpa using h4)
          have hmem_all (i : Fin 4) : c i = c 0 := by
            have hm : i ∈ Finset.univ.filter (fun j : Fin 4 => c j = c 0) := by
              rw [hall]; exact Finset.mem_univ i
            exact (Finset.mem_filter.mp hm).2
          exact Or.inl ⟨(hmem_all 1).symm, (hmem_all 2).trans (hmem_all 3).symm⟩
      · intro h j
        rcases h with ⟨h01, h23⟩ | ⟨h02, h13, hne⟩ | ⟨h03, h12, hne⟩
        · by_cases hj0 : c 0 = j <;> by_cases hj2 : c 2 = j
          · have hf : (Finset.univ.filter fun i : Fin 4 => c i = j) = Finset.univ := by
              ext x; fin_cases x <;> simp [hj0, hj2, ← h01, ← h23]
            rw [hf]; decide
          · have hf : (Finset.univ.filter fun i : Fin 4 => c i = j) = {0, 1} := by
              ext x; fin_cases x <;> simp [hj0, hj2, ← h01, ← h23]
            rw [hf]; decide
          · have hf : (Finset.univ.filter fun i : Fin 4 => c i = j) = {2, 3} := by
              ext x; fin_cases x <;> simp [hj0, hj2, ← h01, ← h23]
            rw [hf]; decide
          · have hf : (Finset.univ.filter fun i : Fin 4 => c i = j) = ∅ := by
              ext x; fin_cases x <;> simp [hj0, hj2, ← h01, ← h23]
            rw [hf]; decide
        · by_cases hj0 : c 0 = j
          · have hj1 : c 1 ≠ j := fun h => hne (hj0.trans h.symm)
            have hf : (Finset.univ.filter fun i : Fin 4 => c i = j) = {0, 2} := by
              ext x; fin_cases x <;> simp [hj0, hj1, ← h02, ← h13]
            rw [hf]; decide
          · by_cases hj1 : c 1 = j
            · have hf : (Finset.univ.filter fun i : Fin 4 => c i = j) = {1, 3} := by
                ext x; fin_cases x <;> simp [hj0, hj1, ← h02, ← h13]
              rw [hf]; decide
            · have hf : (Finset.univ.filter fun i : Fin 4 => c i = j) = ∅ := by
                ext x; fin_cases x <;> simp [hj0, hj1, ← h02, ← h13]
              rw [hf]; decide
        · by_cases hj0 : c 0 = j
          · have hj1 : c 1 ≠ j := fun h => hne (hj0.trans h.symm)
            have hf : (Finset.univ.filter fun i : Fin 4 => c i = j) = {0, 3} := by
              ext x; fin_cases x <;> simp [hj0, hj1, ← h03, ← h12]
            rw [hf]; decide
          · by_cases hj1 : c 1 = j
            · have hf : (Finset.univ.filter fun i : Fin 4 => c i = j) = {1, 2} := by
                ext x; fin_cases x <;> simp [hj0, hj1, ← h03, ← h12]
              rw [hf]; decide
            · have hf : (Finset.univ.filter fun i : Fin 4 => c i = j) = ∅ := by
                ext x; fin_cases x <;> simp [hj0, hj1, ← h03, ← h12]
              rw [hf]; decide
    let S1 : Finset (Fin 4 → Fin k) := Finset.univ.filter fun c => c 0 = c 1 ∧ c 2 = c 3
    let S2 : Finset (Fin 4 → Fin k) := Finset.univ.filter fun c => c 0 = c 2 ∧ c 1 = c 3 ∧ c 0 ≠ c 1
    let S3 : Finset (Fin 4 → Fin k) := Finset.univ.filter fun c => c 0 = c 3 ∧ c 1 = c 2 ∧ c 0 ≠ c 1
    have hunion : admissibleColorings (fun _ => e0) k = S1 ∪ S2 ∪ S3 := by
      ext c; rw [hadm]; simp [S1, S2, S3]
    have hd12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro c h1 h2
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2.2.2 h1.1
    have hd123 : Disjoint (S1 ∪ S2) S3 := by
      rw [Finset.disjoint_left]; intro c h12 h3
      simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h12 h3
      rcases h12 with h1 | h2
      · exact h3.2.2 h1.1
      · exact h3.2.2 (h2.1.trans h3.2.1.symm)
    have hcardS1 : S1.card = k * k := by
      let e : ↥S1 ≃ Fin k × Fin k :=
        { toFun := fun c => (c.1 0, c.1 2)
          invFun := fun p => ⟨fun i => match i with | 0 => p.1 | 1 => p.1 | 2 => p.2 | 3 => p.2,
            by simp [S1]⟩
          left_inv := fun c => Subtype.ext (funext fun i => by
            have hc := (Finset.mem_filter.mp c.2).2
            fin_cases i <;> simp [hc.1, hc.2])
          right_inv := fun _ => rfl }
      rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
    have hcard_ne : Fintype.card {p : Fin k × Fin k // p.1 ≠ p.2} = k * (k - 1) := by
      rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin]
      have hd : Fintype.card {p : Fin k × Fin k // p.1 = p.2} = k := by
        let ed : Fin k ≃ {p : Fin k × Fin k // p.1 = p.2} :=
          { toFun := fun x => ⟨(x, x), rfl⟩, invFun := fun p => p.1.1,
            left_inv := fun _ => rfl, right_inv := fun ⟨⟨_, _⟩, h⟩ => Subtype.ext (Prod.ext rfl h) }
        rw [← Fintype.card_congr ed, Fintype.card_fin]
      rw [hd]; cases k with | zero => simp | succ m => simp [Nat.mul_succ]
    have hcardS2 : S2.card = k * (k - 1) := by
      let e : ↥S2 ≃ {p : Fin k × Fin k // p.1 ≠ p.2} :=
        { toFun := fun c => ⟨(c.1 0, c.1 1), (Finset.mem_filter.mp c.2).2.2.2⟩
          invFun := fun p => ⟨fun i => match i with | 0 => p.1.1 | 1 => p.1.2 | 2 => p.1.1 | 3 => p.1.2,
            by simp [S2, p.2]⟩
          left_inv := fun c => Subtype.ext (funext fun i => by
            have hc := (Finset.mem_filter.mp c.2).2
            fin_cases i <;> simp [hc.1, hc.2.1])
          right_inv := fun _ => Subtype.ext rfl }
      rw [← Fintype.card_coe, Fintype.card_congr e, hcard_ne]
    have hcardS3 : S3.card = k * (k - 1) := by
      let e : ↥S3 ≃ {p : Fin k × Fin k // p.1 ≠ p.2} :=
        { toFun := fun c => ⟨(c.1 0, c.1 1), (Finset.mem_filter.mp c.2).2.2.2⟩
          invFun := fun p => ⟨fun i => match i with | 0 => p.1.1 | 1 => p.1.2 | 2 => p.1.2 | 3 => p.1.1,
            by simp [S3, p.2]⟩
          left_inv := fun c => Subtype.ext (funext fun i => by
            have hc := (Finset.mem_filter.mp c.2).2
            fin_cases i <;> simp [hc.1, hc.2.1])
          right_inv := fun _ => Subtype.ext rfl }
      rw [← Fintype.card_coe, Fintype.card_congr e, hcard_ne]
    rw [hunion, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
      hcardS1, hcardS2, hcardS3]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X]
    cases k with
    | zero => simp
    | succ m => push_cast; ring
  rw [supportCumulant, hpoly, coeff_sub]
  have h1 : (3 * X ^ 2 : ℤ[X]).coeff 1 = 0 := by
    rw [show (3 : ℤ[X]) = C 3 by rfl, coeff_C_mul, coeff_X_pow]; norm_num
  have h2 : (2 * X : ℤ[X]).coeff 1 = 2 := by
    rw [show (2 : ℤ[X]) = C 2 by rfl, coeff_C_mul, coeff_X_one]; norm_num
  rw [h1, h2]; norm_num
theorem supportCumulant_path3_four : supportCumulant (pathGraph 3) 4 = -2 := by
  classical
  let E : Finset (Sym2 (Fin 3)) :=
    @SimpleGraph.edgeFinset _ (pathGraph 3) (@SimpleGraph.fintypeEdgeSet _ _ _ (Classical.decRel _))
  let e0 : Sym2 (Fin 3) := s((0 : Fin 3), 1)
  let e1 : Sym2 (Fin 3) := s((1 : Fin 3), 2)
  have hene : e0 ≠ e1 := by decide
  have hedge : E = {e0, e1} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [E, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, pathGraph_adj,
        Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, e0, e1]
      fin_cases u <;> fin_cases v <;> decide
  have hcard : E.card = 2 := by rw [hedge, Finset.card_pair hene]
  have htree := pathGraph_isTree_succ' 2
  have hpoly : supportColorPolynomial (pathGraph 3) 4 = treeColorSum (pathGraph 3) := by
    have h := tree_supportColorPolynomial (pathGraph 3) htree.isAcyclic (by
      change 1 ≤ E.card; omega)
    have h4 : 2 * E.card = 4 := by omega
    rw [← h4]
    exact h
  rw [supportCumulant, hpoly, treeColorSum, finsetSum_coeff]
  let u0 : E := ⟨e0, by rw [hedge]; simp⟩
  let u1 : E := ⟨e1, by rw [hedge]; simp⟩
  have hu_ne : u0 ≠ u1 := fun h => hene (congrArg Subtype.val h)
  have hterm (w : List (Sym2 (Fin 3))) (hw : w ∈ treeDoubleWords (pathGraph 3)) :
      (chromaticPoly (crossingGraph (pathGraph 3) w)).coeff 1 =
        if w = [e0, e1, e0, e1] ∨ w = [e1, e0, e1, e0] then -1 else 0 := by
    have hlen : w.length = 4 := by
      have : w.length = 2 * E.card := (mem_wordsOfLen.mp (Finset.mem_filter.mp hw).1).1
      omega
    have hadj_iff : (crossingGraph (pathGraph 3) w).Adj u0 u1 ↔
        w = [e0, e1, e0, e1] ∨ w = [e1, e0, e1, e0] := by
      change u0 ≠ u1 ∧ (∃ x : Fin 3, x ∈ u0.1 ∧ x ∈ u1.1) ∧
        ([u0.1, u1.1, u0.1, u1.1].Sublist w ∨ [u1.1, u0.1, u1.1, u0.1].Sublist w) ↔ _
      have hinc : ∃ x : Fin 3, x ∈ u0.1 ∧ x ∈ u1.1 := ⟨1, by simp [u0, e0], by simp [u1, e1]⟩
      simp only [hu_ne, ne_eq, not_false_eq_true, hinc, true_and]
      constructor
      · rintro (hs | hs)
        · exact Or.inl (hs.eq_of_length (by simp [hlen])).symm
        · exact Or.inr (hs.eq_of_length (by simp [hlen])).symm
      · rintro (rfl | rfl)
        · exact Or.inl (List.Sublist.refl _)
        · exact Or.inr (List.Sublist.refl _)
    by_cases hc : w = [e0, e1, e0, e1] ∨ w = [e1, e0, e1, e0]
    · rw [ite_eq_left hc]
      exact chromaticPoly_edge_card_two _ (hadj_iff.mpr hc) (by change Fintype.card E = 2; rw [Fintype.card_coe, hcard])
    · rw [ite_eq_right hc]
      have hnc : ¬ (crossingGraph (pathGraph 3) w).Connected := by
        intro hconn
        obtain ⟨p⟩ := hconn u0 u1
        obtain ⟨z, hstep⟩ := walk_first_step hu_ne p
        have hz : z = u1 := by
          have hm : z.1 ∈ ({e0, e1} : Finset (Sym2 (Fin 3))) := hedge ▸ z.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact absurd (Subtype.ext h) hstep.ne'
          · exact Subtype.ext h
        subst hz
        exact hc (hadj_iff.mp hstep)
      have : Nonempty E := ⟨u0⟩
      exact chromaticPoly_coeff_one_of_not_connected _ hnc
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : (treeDoubleWords (pathGraph 3)).filter
      (fun w => w = [e0, e1, e0, e1] ∨ w = [e1, e0, e1, e0]) =
      {[e0, e1, e0, e1], [e1, e0, e1, e0]} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases h with rfl | rfl
    · refine Finset.mem_filter.mpr ⟨mem_wordsOfLen.mpr ⟨by change 4 = 2 * E.card; omega, fun e he => by
        change e ∈ E; rw [hedge]; simp at he ⊢; tauto⟩, fun e => ?_⟩
      change List.count e _ = if e ∈ E then 2 else 0
      rw [hedge]
      by_cases h1 : e = e0
      · subst h1; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, ↓reduceIte, e0, e1]; decide
      · by_cases h2 : e = e1
        · subst h2; simp only [Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceIte, e0, e1]; decide
        · simp [h1, h2, List.count_eq_zero]
    · refine Finset.mem_filter.mpr ⟨mem_wordsOfLen.mpr ⟨by change 4 = 2 * E.card; omega, fun e he => by
        change e ∈ E; rw [hedge]; simp at he ⊢; tauto⟩, fun e => ?_⟩
      change List.count e _ = if e ∈ E then 2 else 0
      rw [hedge]
      by_cases h1 : e = e0
      · subst h1; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, ↓reduceIte, e0, e1]; decide
      · by_cases h2 : e = e1
        · subst h2; simp only [Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceIte, e0, e1]; decide
        · simp [h1, h2, List.count_eq_zero]
  rw [hfilt, Finset.sum_pair (by intro h; have := congrArg List.head? h; simp [hene] at this)]
  norm_num
theorem supportCumulant_cycle3_four : supportCumulant (P04.cycleGraph 3) 4 = 12 := by
  have h := supportCumulant_cycle_minimum (v := 3) le_rfl
  simpa [catalan] using h
theorem supportCumulant_cycle4_six : supportCumulant (P04.cycleGraph 4) 6 = 72 := by
  have h := supportCumulant_cycle_minimum (v := 4) (by omega)
  simpa [catalan] using h
private def allLists3 : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | n + 1 => (allLists3 n).flatMap fun l => [(0 : Fin 3) :: l, (1 : Fin 3) :: l, (2 : Fin 3) :: l]
private theorem mem_allLists3 (n : ℕ) (w : List (Fin 3)) :
    w ∈ allLists3 n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    cases w <;> simp [allLists3]
  | succ n ih =>
    cases w with
    | nil => simp [allLists3]
    | cons a l =>
      simp only [allLists3, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
        List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨l', hl', h⟩
        rcases h with h | h | h <;> (injection h with _ hl; subst hl; exact (ih l).mp hl')
      · intro hlen
        refine ⟨l, (ih l).mpr hlen, ?_⟩
        fin_cases a <;> simp
private theorem allLists3_nodup (n : ℕ) : (allLists3 n).Nodup := by
  induction n with
  | zero => simp [allLists3]
  | succ n ih =>
    rw [allLists3, List.nodup_flatMap]
    refine ⟨fun l _ => by simp [List.nodup_cons], ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hne : (allLists3 n)[i] ≠ (allLists3 n)[j] :=
      (List.nodup_iff_injective_getElem.mp ih).ne
        (show (⟨i, hi⟩ : Fin (allLists3 n).length) ≠ ⟨j, hj⟩ from Fin.ne_of_val_ne (Nat.ne_of_lt hij))
    intro w hw1 hw2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
    rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h | h | h <;> simp [hne] at h
private def dow3List : List (List (Fin 3)) :=
  (allLists3 6).filter fun w => w.count 0 == 2 && w.count 1 == 2 && w.count 2 == 2
private def crosses3 (i j : Fin 3) (w : List (Fin 3)) : Bool :=
  let sub := w.filter fun x => x == i || x == j
  sub == [i, j, i, j] || sub == [j, i, j, i]
private theorem crosses3_iff {i j : Fin 3} (hij : i ≠ j) {w : List (Fin 3)}
    (hi : w.count i = 2) (hj : w.count j = 2) :
    crosses3 i j w = true ↔ ([i, j, i, j].Sublist w ∨ [j, i, j, i].Sublist w) := by
  have hlen : (w.filter fun x => x == i || x == j).length = 4 := by
    have hcnt : ∀ (l : List (Fin 3)),
        (l.filter fun x => x == i || x == j).length = l.count i + l.count j := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        by_cases ha1 : a = i
        · subst ha1
          simp [hij, ih]; omega
        · by_cases ha2 : a = j
          · subst ha2
            simp [hij.symm, ih]; omega
          · simp [ha1, ha2, ih]
    rw [hcnt w, hi, hj]
  have hsub_iff (a b : Fin 3) (ha : a = i ∨ a = j) (hb : b = i ∨ b = j) :
      [a, b, a, b].Sublist w ↔ w.filter (fun x => x == i || x == j) = [a, b, a, b] := by
    constructor
    · intro hs
      have hs' := hs.filter (fun x => x == i || x == j)
      have hfilt : [a, b, a, b].filter (fun x => x == i || x == j) = [a, b, a, b] := by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
      rw [hfilt] at hs'
      exact (hs'.eq_of_length (by simp [hlen])).symm
    · intro heq
      rw [← heq]
      exact List.filter_sublist
  simp only [crosses3, Bool.or_eq_true, beq_iff_eq]
  rw [hsub_iff i j (Or.inl rfl) (Or.inr rfl), hsub_iff j i (Or.inr rfl) (Or.inl rfl)]
private theorem dow3_path4_count :
    (dow3List.filter fun w => crosses3 0 1 w && crosses3 1 2 w).length = 12 := by decide
private theorem dow3_star3_two_count :
    (dow3List.filter fun w =>
      (crosses3 0 1 w && crosses3 1 2 w && !crosses3 0 2 w) ||
      (crosses3 0 1 w && crosses3 0 2 w && !crosses3 1 2 w) ||
      (crosses3 1 2 w && crosses3 0 2 w && !crosses3 0 1 w)).length = 18 := by decide
private theorem dow3_star3_three_count :
    (dow3List.filter fun w =>
      crosses3 0 1 w && crosses3 1 2 w && crosses3 0 2 w).length = 6 := by decide
private theorem dow3_toFinset_card {p : List (Fin 3) → Bool} :
    (dow3List.toFinset.filter fun w => p w = true).card = (dow3List.filter p).length := by
  have hnd : dow3List.Nodup := (allLists3_nodup 6).filter _
  rw [← List.toFinset_filter, List.toFinset_card_of_nodup (hnd.filter _)]
private theorem treeDoubleWords_map_fin3 {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (e : Fin 3 ↪ Sym2 V)
    (hedge : T.edgeFinset = Finset.univ.image e) :
    treeDoubleWords T = dow3List.toFinset.image (List.map e) := by
  have hcard : T.edgeFinset.card = 3 := by
    rw [hedge, Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  ext w
  simp only [treeDoubleWords, Finset.mem_filter, mem_wordsOfLen, hcard, Finset.mem_image,
    List.mem_toFinset, dow3List, List.mem_filter, mem_allLists3, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨hlen, hsub⟩, hcnt⟩
    have hex : ∀ x ∈ w, ∃ i : Fin 3, e i = x := fun x hx => by
      have := hsub x hx; rw [hedge] at this
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp this
      exact ⟨i, hi⟩
    have hmap : ∃ l : List (Fin 3), l.map e = w := by
      clear hlen hcnt
      induction w with
      | nil => exact ⟨[], rfl⟩
      | cons a t ih =>
        obtain ⟨i, hi⟩ := hex a (by simp)
        obtain ⟨l, hl⟩ := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
          (fun x hx => hex x (List.mem_cons_of_mem _ hx))
        exact ⟨i :: l, by simp [hi, hl]⟩
    obtain ⟨l, rfl⟩ := hmap
    refine ⟨l, ⟨by simpa using hlen, ?_⟩, rfl⟩
    have hcl (i : Fin 3) : l.count i = 2 := by
      have hc := hcnt (e i)
      have hmem : e i ∈ T.edgeFinset := hedge ▸ Finset.mem_image_of_mem e (Finset.mem_univ i)
      simp only [hmem, ↓reduceIte] at hc
      rwa [List.count_map_of_injective l e e.injective] at hc
    exact ⟨⟨hcl 0, hcl 1⟩, hcl 2⟩
  · rintro ⟨l, ⟨hlen, ⟨hc0, hc1⟩, hc2⟩, rfl⟩
    refine ⟨⟨by simp [hlen], fun x hx => ?_⟩, fun x => ?_⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact hedge ▸ Finset.mem_image_of_mem e (Finset.mem_univ i)
    · by_cases hx : x ∈ T.edgeFinset
      · rw [hedge] at hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        have hmem : e i ∈ T.edgeFinset := hedge ▸ Finset.mem_image_of_mem e (Finset.mem_univ i)
        simp only [hmem, ↓reduceIte, List.count_map_of_injective l e e.injective]
        fin_cases i <;> assumption
      · simp only [hx, ↓reduceIte]
        apply List.count_eq_zero.mpr
        intro hm
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
        exact hx (hedge ▸ Finset.mem_image_of_mem e (Finset.mem_univ i))
private theorem sublist_map_iff_of_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {l₁ l₂ : List α} : (l₁.map f).Sublist (l₂.map f) ↔ l₁.Sublist l₂ := by
  constructor
  · intro h
    generalize hm1 : l₁.map f = m₁ at h
    generalize hm2 : l₂.map f = m₂ at h
    induction h generalizing l₁ l₂ with
    | slnil =>
      cases l₁ <;> cases l₂ <;> simp at hm1 hm2 ⊢
    | cons b _ ih =>
      cases l₂ with
      | nil => simp at hm2
      | cons b' t₂ =>
        simp only [List.map_cons] at hm2
        injection hm2 with _ ht2
        exact List.Sublist.cons b' (ih hm1 ht2)
    | cons_cons a _ ih =>
      cases l₁ with
      | nil => simp at hm1
      | cons a₁ t₁ =>
        cases l₂ with
        | nil => simp at hm2
        | cons a₂ t₂ =>
          simp only [List.map_cons] at hm1 hm2
          injection hm1 with ha1 ht1
          injection hm2 with ha2 ht2
          have h12 : a₁ = a₂ := hf (ha1.trans ha2.symm)
          subst h12
          exact List.Sublist.cons_cons a₁ (ih ht1 ht2)
  · exact fun h => h.map f
theorem supportCumulant_path4_six : supportCumulant (pathGraph 4) 6 = 12 := by
  classical
  let E : Finset (Sym2 (Fin 4)) :=
    @SimpleGraph.edgeFinset _ (pathGraph 4) (@SimpleGraph.fintypeEdgeSet _ _ _ (Classical.decRel _))
  let e : Fin 3 ↪ Sym2 (Fin 4) :=
    ⟨fun i => match i with | 0 => s(0, 1) | 1 => s(1, 2) | 2 => s(2, 3),
     fun a b h => by fin_cases a <;> fin_cases b <;> simp at h ⊢⟩
  have himg : Finset.univ.image e = {s((0 : Fin 4), 1), s(1, 2), s(2, 3)} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hedge : E = Finset.univ.image e := by
    rw [himg]
    ext x
    induction x using Sym2.ind with
    | _ u v =>
      simp only [E, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, pathGraph_adj,
        Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      fin_cases u <;> fin_cases v <;> decide
  have hcard : E.card = 3 := by
    rw [hedge, Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  have htree := pathGraph_isTree_succ' 3
  have hpoly : supportColorPolynomial (pathGraph 4) 6 = treeColorSum (pathGraph 4) := by
    have h := tree_supportColorPolynomial (pathGraph 4) htree.isAcyclic (by
      change 1 ≤ E.card; omega)
    have h6 : 2 * E.card = 6 := by omega
    rw [← h6]
    exact h
  rw [supportCumulant, hpoly, treeColorSum, finsetSum_coeff, treeDoubleWords_map_fin3 _ e hedge,
    Finset.sum_image (fun _ _ _ _ h => List.map_injective_iff.mpr e.injective h)]
  let u (i : Fin 3) : E :=
    ⟨e i, hedge ▸ Finset.mem_image_of_mem e (Finset.mem_univ i)⟩
  have hu_inj : Function.Injective u := fun i j h => e.injective (congrArg Subtype.val h)
  have hterm (l : List (Fin 3)) (hl : l ∈ dow3List.toFinset) :
      (chromaticPoly (crossingGraph (pathGraph 4) (l.map e))).coeff 1 =
        if (crosses3 0 1 l && crosses3 1 2 l) = true then 1 else 0 := by
    have hlc : l.count 0 = 2 ∧ l.count 1 = 2 ∧ l.count 2 = 2 := by
      simp only [List.mem_toFinset, dow3List, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hl
      exact ⟨hl.2.1.1, hl.2.1.2, hl.2.2⟩
    have hcnt_all (i : Fin 3) : l.count i = 2 := by
      fin_cases i
      · exact hlc.1
      · exact hlc.2.1
      · exact hlc.2.2
    have hadj_map (i j : Fin 3) (hij : i ≠ j) :
        ([e i, e j, e i, e j].Sublist (l.map e) ∨ [e j, e i, e j, e i].Sublist (l.map e)) ↔
        crosses3 i j l = true := by
      have hs (a b : Fin 3) : [e a, e b, e a, e b].Sublist (l.map e) ↔ [a, b, a, b].Sublist l := by
        simpa using (sublist_map_iff_of_injective e.injective (l₁ := [a, b, a, b]) (l₂ := l))
      rw [hs i j, hs j i, crosses3_iff hij (hcnt_all i) (hcnt_all j)]
    have h01 : (crossingGraph (pathGraph 4) (l.map e)).Adj (u 0) (u 1) ↔ crosses3 0 1 l = true := by
      change u 0 ≠ u 1 ∧ (∃ x : Fin 4, x ∈ (u 0).1 ∧ x ∈ (u 1).1) ∧ _ ↔ _
      have hinc : ∃ x : Fin 4, x ∈ (u 0).1 ∧ x ∈ (u 1).1 :=
        ⟨1, by change (1 : Fin 4) ∈ s(0, 1); simp, by change (1 : Fin 4) ∈ s(1, 2); simp⟩
      simp only [hu_inj.ne (by decide : (0 : Fin 3) ≠ 1), ne_eq, not_false_eq_true, hinc, true_and]
      exact hadj_map 0 1 (by decide)
    have h12 : (crossingGraph (pathGraph 4) (l.map e)).Adj (u 1) (u 2) ↔ crosses3 1 2 l = true := by
      change u 1 ≠ u 2 ∧ (∃ x : Fin 4, x ∈ (u 1).1 ∧ x ∈ (u 2).1) ∧ _ ↔ _
      have hinc : ∃ x : Fin 4, x ∈ (u 1).1 ∧ x ∈ (u 2).1 :=
        ⟨2, by change (2 : Fin 4) ∈ s(1, 2); simp, by change (2 : Fin 4) ∈ s(2, 3); simp⟩
      simp only [hu_inj.ne (by decide : (1 : Fin 3) ≠ 2), ne_eq, not_false_eq_true, hinc, true_and]
      exact hadj_map 1 2 (by decide)
    have h02 : ¬ (crossingGraph (pathGraph 4) (l.map e)).Adj (u 0) (u 2) := by
      rintro ⟨_, ⟨x, hx0, hx2⟩, _⟩
      change x ∈ s((0 : Fin 4), 1) at hx0
      change x ∈ s((2 : Fin 4), 3) at hx2
      fin_cases x <;> simp at hx0 hx2
    by_cases hboth : (crosses3 0 1 l && crosses3 1 2 l) = true
    · rw [ite_eq_left hboth]
      simp only [Bool.and_eq_true] at hboth
      exact chromaticPoly_card_three_two_edges _ (hu_inj.ne (by decide : (0 : Fin 3) ≠ 2))
        (h01.mpr hboth.1) (h12.mpr hboth.2) h02 (by change Fintype.card E = 3; rw [Fintype.card_coe, hcard])
    · rw [ite_eq_right hboth]
      have hnc : ¬ (crossingGraph (pathGraph 4) (l.map e)).Connected := by
        intro hconn
        simp only [Bool.and_eq_true, not_and] at hboth
        have hall_u (z : E) : z = u 0 ∨ z = u 1 ∨ z = u 2 := by
          have hz : z.1 ∈ Finset.univ.image e := hedge ▸ z.2
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
          fin_cases i
          · exact Or.inl (Subtype.ext hi.symm)
          · exact Or.inr (Or.inl (Subtype.ext hi.symm))
          · exact Or.inr (Or.inr (Subtype.ext hi.symm))
        by_cases h1 : crosses3 0 1 l = true
        · have h2 : crosses3 1 2 l ≠ true := hboth h1
          obtain ⟨p⟩ := hconn (u 2) (u 0)
          obtain ⟨z, hstep⟩ := walk_first_step (hu_inj.ne (by decide : (2 : Fin 3) ≠ 0)) p
          rcases hall_u z with rfl | rfl | rfl
          · exact h02 hstep.symm
          · exact h2 (h12.mp hstep.symm)
          · exact hstep.ne rfl
        · obtain ⟨p⟩ := hconn (u 0) (u 2)
          obtain ⟨z, hstep⟩ := walk_first_step (hu_inj.ne (by decide : (0 : Fin 3) ≠ 2)) p
          rcases hall_u z with rfl | rfl | rfl
          · exact hstep.ne rfl
          · exact h1 (h01.mp hstep)
          · exact h02 hstep
      have : Nonempty E := ⟨u 0⟩
      exact chromaticPoly_coeff_one_of_not_connected _ hnc
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    dow3_toFinset_card, dow3_path4_count]
  rfl
theorem supportCumulant_star3_six : supportCumulant (P04.starGraph 3) 6 = 30 := by
  classical
  let e : Fin 3 ↪ Sym2 (Fin 4) :=
    ⟨fun i => match i with | 0 => s(0, 1) | 1 => s(0, 2) | 2 => s(0, 3),
     fun a b h => by fin_cases a <;> fin_cases b <;> simp at h ⊢⟩
  have himg : Finset.univ.image e = {s((0 : Fin 4), 1), s(0, 2), s(0, 3)} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hedge : (P04.starGraph 3).edgeFinset = Finset.univ.image e := by
    rw [himg]
    ext x
    induction x using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      simp only [P04.starGraph, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      fin_cases u <;> fin_cases v <;> decide
  have hcard : (P04.starGraph 3).edgeFinset.card = 3 := by
    rw [hedge, Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  have htree := P04.starGraph_isTree 3
  have hpoly : supportColorPolynomial (P04.starGraph 3) 6 = treeColorSum (P04.starGraph 3) := by
    have h := tree_supportColorPolynomial (P04.starGraph 3) htree.isAcyclic (by omega)
    have h6 : 2 * (P04.starGraph 3).edgeFinset.card = 6 := by omega
    rw [← h6]
    exact h
  rw [supportCumulant, hpoly, treeColorSum, finsetSum_coeff, treeDoubleWords_map_fin3 _ e hedge,
    Finset.sum_image (fun _ _ _ _ h => List.map_injective_iff.mpr e.injective h)]
  let u (i : Fin 3) : (P04.starGraph 3).edgeFinset :=
    ⟨e i, hedge ▸ Finset.mem_image_of_mem e (Finset.mem_univ i)⟩
  have hu_inj : Function.Injective u := fun i j h => e.injective (congrArg Subtype.val h)
  let pTwo (l : List (Fin 3)) : Bool :=
    (crosses3 0 1 l && crosses3 1 2 l && !crosses3 0 2 l) ||
    (crosses3 0 1 l && crosses3 0 2 l && !crosses3 1 2 l) ||
    (crosses3 1 2 l && crosses3 0 2 l && !crosses3 0 1 l)
  let pThree (l : List (Fin 3)) : Bool :=
    crosses3 0 1 l && crosses3 1 2 l && crosses3 0 2 l
  have hterm (l : List (Fin 3)) (hl : l ∈ dow3List.toFinset) :
      (chromaticPoly (crossingGraph (P04.starGraph 3) (l.map e))).coeff 1 =
        (if pTwo l = true then (1 : ℤ) else 0) + (if pThree l = true then 2 else 0) := by
    have hlc : l.count 0 = 2 ∧ l.count 1 = 2 ∧ l.count 2 = 2 := by
      simp only [List.mem_toFinset, dow3List, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hl
      exact ⟨hl.2.1.1, hl.2.1.2, hl.2.2⟩
    have hcnt_all (i : Fin 3) : l.count i = 2 := by
      fin_cases i
      · exact hlc.1
      · exact hlc.2.1
      · exact hlc.2.2
    have hadj_iff (i j : Fin 3) (hij : i ≠ j) :
        (crossingGraph (P04.starGraph 3) (l.map e)).Adj (u i) (u j) ↔ crosses3 i j l = true := by
      simp only [crossingGraph, hu_inj.ne hij, ne_eq, not_false_eq_true, true_and]
      have hinc : ∃ x : Fin 4, x ∈ (u i).1 ∧ x ∈ (u j).1 :=
        ⟨0, by fin_cases i <;> exact Sym2.mem_mk_left _ _, by fin_cases j <;> exact Sym2.mem_mk_left _ _⟩
      simp only [hinc, true_and]
      have hs (a b : Fin 3) : [e a, e b, e a, e b].Sublist (l.map e) ↔ [a, b, a, b].Sublist l := by
        simpa using (sublist_map_iff_of_injective e.injective (l₁ := [a, b, a, b]) (l₂ := l))
      rw [hs i j, hs j i, crosses3_iff hij (hcnt_all i) (hcnt_all j)]
    have h01 := hadj_iff 0 1 (by decide)
    have h12 := hadj_iff 1 2 (by decide)
    have h02 := hadj_iff 0 2 (by decide)
    have hall_u (z : (P04.starGraph 3).edgeFinset) : z = u 0 ∨ z = u 1 ∨ z = u 2 := by
      have hz : z.1 ∈ Finset.univ.image e := hedge ▸ z.2
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
      fin_cases i
      · exact Or.inl (Subtype.ext hi.symm)
      · exact Or.inr (Or.inl (Subtype.ext hi.symm))
      · exact Or.inr (Or.inr (Subtype.ext hi.symm))
    cases hc01 : crosses3 0 1 l <;> cases hc12 : crosses3 1 2 l <;> cases hc02 : crosses3 0 2 l
    · -- 0 edges: disconnected
      simp only [pTwo, pThree, hc01, hc12, hc02]; norm_num
      have hnc : ¬ (crossingGraph (P04.starGraph 3) (l.map e)).Connected := by
        intro hconn; obtain ⟨p⟩ := hconn (u 0) (u 1)
        obtain ⟨z, hstep⟩ := walk_first_step (hu_inj.ne (by decide : (0 : Fin 3) ≠ 1)) p
        rcases hall_u z with rfl | rfl | rfl
        · exact hstep.ne rfl
        · exact Bool.false_ne_true (hc01.symm.trans (h01.mp hstep))
        · exact Bool.false_ne_true (hc02.symm.trans (h02.mp hstep))
      have : Nonempty (P04.starGraph 3).edgeFinset := ⟨u 0⟩
      exact chromaticPoly_coeff_one_of_not_connected _ hnc
    · -- only (0,2): u 1 isolated
      simp only [pTwo, pThree, hc01, hc12, hc02]; norm_num
      have hnc : ¬ (crossingGraph (P04.starGraph 3) (l.map e)).Connected := by
        intro hconn; obtain ⟨p⟩ := hconn (u 1) (u 0)
        obtain ⟨z, hstep⟩ := walk_first_step (hu_inj.ne (by decide : (1 : Fin 3) ≠ 0)) p
        rcases hall_u z with rfl | rfl | rfl
        · exact Bool.false_ne_true (hc01.symm.trans (h01.mp hstep.symm))
        · exact hstep.ne rfl
        · exact Bool.false_ne_true (hc12.symm.trans (h12.mp hstep))
      have : Nonempty (P04.starGraph 3).edgeFinset := ⟨u 0⟩
      exact chromaticPoly_coeff_one_of_not_connected _ hnc
    · -- only (1,2): u 0 isolated
      simp only [pTwo, pThree, hc01, hc12, hc02]; norm_num
      have hnc : ¬ (crossingGraph (P04.starGraph 3) (l.map e)).Connected := by
        intro hconn; obtain ⟨p⟩ := hconn (u 0) (u 1)
        obtain ⟨z, hstep⟩ := walk_first_step (hu_inj.ne (by decide : (0 : Fin 3) ≠ 1)) p
        rcases hall_u z with rfl | rfl | rfl
        · exact hstep.ne rfl
        · exact Bool.false_ne_true (hc01.symm.trans (h01.mp hstep))
        · exact Bool.false_ne_true (hc02.symm.trans (h02.mp hstep))
      have : Nonempty (P04.starGraph 3).edgeFinset := ⟨u 0⟩
      exact chromaticPoly_coeff_one_of_not_connected _ hnc
    · -- (1,2) and (0,2): center u 2
      simp only [pTwo, pThree, hc01, hc12, hc02]; norm_num
      exact chromaticPoly_card_three_two_edges _ (hu_inj.ne (by decide : (0 : Fin 3) ≠ 1))
        (h02.mpr hc02) (h12.mpr hc12).symm (fun h => Bool.false_ne_true (hc01.symm.trans (h01.mp h)))
        (by rw [Fintype.card_coe, hcard])
    · -- only (0,1): u 2 isolated
      simp only [pTwo, pThree, hc01, hc12, hc02]; norm_num
      have hnc : ¬ (crossingGraph (P04.starGraph 3) (l.map e)).Connected := by
        intro hconn; obtain ⟨p⟩ := hconn (u 2) (u 0)
        obtain ⟨z, hstep⟩ := walk_first_step (hu_inj.ne (by decide : (2 : Fin 3) ≠ 0)) p
        rcases hall_u z with rfl | rfl | rfl
        · exact Bool.false_ne_true (hc02.symm.trans (h02.mp hstep.symm))
        · exact Bool.false_ne_true (hc12.symm.trans (h12.mp hstep.symm))
        · exact hstep.ne rfl
      have : Nonempty (P04.starGraph 3).edgeFinset := ⟨u 0⟩
      exact chromaticPoly_coeff_one_of_not_connected _ hnc
    · -- (0,1) and (0,2): center u 0
      simp only [pTwo, pThree, hc01, hc12, hc02]; norm_num
      exact chromaticPoly_card_three_two_edges _ (hu_inj.ne (by decide : (1 : Fin 3) ≠ 2))
        (h01.mpr hc01).symm (h02.mpr hc02) (fun h => Bool.false_ne_true (hc12.symm.trans (h12.mp h)))
        (by rw [Fintype.card_coe, hcard])
    · -- (0,1) and (1,2): center u 1
      simp only [pTwo, pThree, hc01, hc12, hc02]; norm_num
      exact chromaticPoly_card_three_two_edges _ (hu_inj.ne (by decide : (0 : Fin 3) ≠ 2))
        (h01.mpr hc01) (h12.mpr hc12) (fun h => Bool.false_ne_true (hc02.symm.trans (h02.mp h)))
        (by rw [Fintype.card_coe, hcard])
    · -- all 3 edges: K_3
      simp only [pTwo, pThree, hc01, hc12, hc02]; norm_num
      exact chromaticPoly_card_three_three_edges _ (h01.mpr hc01) (h12.mpr hc12) (h02.mpr hc02)
        (by rw [Fintype.card_coe, hcard])
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
    dow3_toFinset_card, dow3_toFinset_card, dow3_star3_two_count, dow3_star3_three_count]
  norm_num
end SmallSupportCumulants
section LowCumulantFormulas
private noncomputable def iso_activeGraph_map' {V W : Type*} {T : SimpleGraph V}
    (hT : T.support = Set.univ) (f : V ↪ W) : T ≃g activeGraph (T.map f) := by
  have hs : (T.map f).support = Set.range f := by
    rw [SimpleGraph.support_map, hT, Set.image_univ]
  let e := (Equiv.ofInjective f f.injective).trans
    (Equiv.subtypeEquivRight (fun v => Set.ext_iff.mp hs.symm v))
  refine ⟨e, fun {a b} => ?_⟩
  change (T.map f).Adj (f a) (f b) ↔ _
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨x, y, h, ha, hb⟩
    simpa [f.injective ha, f.injective hb] using h
  · exact fun h => ⟨a, b, h, rfl, rfl⟩
private def matchesShape {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) : SupportShape V → Prop :=
  Quotient.lift (fun F : SimpleGraph V => Nonempty (activeGraph F ≃g T))
    (fun _ _ ⟨i⟩ => propext ⟨fun ⟨j⟩ => ⟨i.symm.trans j⟩, fun ⟨j⟩ => ⟨i.trans j⟩⟩)
private theorem matchesShape_disjoint {V W₁ W₂ : Type*} [Fintype V] [DecidableEq V]
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    (T₁ : SimpleGraph W₁) (T₂ : SimpleGraph W₂) (hne : ¬ Nonempty (T₁ ≃g T₂)) :
    Disjoint (Finset.univ.filter (matchesShape (V := V) T₁))
      (Finset.univ.filter (matchesShape (V := V) T₂)) := by
  rw [Finset.disjoint_left]
  intro σ h1 h2
  rw [Finset.mem_filter] at h1 h2
  have h1' := h1.2
  have h2' := h2.2
  induction σ using Quotient.inductionOn with
  | _ F =>
    simp only [matchesShape, Quotient.lift_mk] at h1' h2'
    obtain ⟨i1⟩ := h1'
    obtain ⟨i2⟩ := h2'
    exact hne ⟨i1.symm.trans i2⟩
private theorem sum_filter_matchesShape {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (T : SimpleGraph W)
    (hsupp : T.support = Set.univ) (n : ℕ) :
    (∑ σ ∈ Finset.univ.filter (matchesShape (V := V) T),
        shapeWeight n σ * (shapeCopies G σ : ℤ)) =
      supportCumulant T n * (G.copyCount T : ℤ) := by
  by_cases hsub : T ⊑ G
  · obtain ⟨f⟩ := hsub
    let J := T.map f.toEmbedding
    let iJ : T ≃g activeGraph J := iso_activeGraph_map' hsupp f.toEmbedding
    let c : SupportShape V := shape J
    have hfilt : Finset.univ.filter (matchesShape (V := V) T) = {c} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      induction σ using Quotient.inductionOn with
      | _ F =>
        simp only [matchesShape, Quotient.lift_mk]
        constructor
        · rintro ⟨i⟩
          exact Quotient.sound ⟨i.trans iJ⟩
        · intro h
          obtain ⟨i⟩ := Quotient.exact h
          exact ⟨i.trans iJ.symm⟩
    rw [hfilt, Finset.sum_singleton]
    have hw : shapeWeight n c = supportCumulant T n := shapeWeight_eq_of_iso J iJ n
    have hc : shapeCopies G c = G.copyCount T := by
      simp only [c, shape, shapeCopies, Quotient.lift_mk]
      exact (copyCount_eq_of_source_iso G iJ).symm
    rw [hw, hc]
  · have hzero : G.copyCount T = 0 := SimpleGraph.copyCount_eq_zero.mpr hsub
    rw [hzero, Nat.cast_zero, mul_zero]
    apply Finset.sum_eq_zero
    intro σ hσ
    rw [Finset.mem_filter] at hσ
    have hσ' := hσ.2
    induction σ using Quotient.inductionOn with
    | _ F =>
      simp only [matchesShape, Quotient.lift_mk] at hσ'
      obtain ⟨i⟩ := hσ'
      have hc : shapeCopies G (shape F) = G.copyCount T := by
        simp only [shape, shapeCopies, Quotient.lift_mk]
        exact (copyCount_eq_of_source_iso G i.symm).symm
      change shapeWeight n (shape F) * (shapeCopies G (shape F) : ℤ) = 0
      rw [hc, hzero, Nat.cast_zero, mul_zero]
private theorem active_props_of_term_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G F : SimpleGraph V} {n : ℕ} (hn : 1 ≤ n)
    (h : shapeWeight n (shape F) * (shapeCopies G (shape F) : ℤ) ≠ 0) :
    (activeGraph F).Connected ∧ 2 ≤ Fintype.card F.support ∧
      2 * (Fintype.card F.support - 1) ≤ n ∧ activeGraph F ⊑ G := by
  have hcoef : supportCumulant (activeGraph F) n ≠ 0 := by
    intro hz
    apply h
    change supportCumulant (activeGraph F) n * (G.copyCount (activeGraph F) : ℤ) = 0
    simp [hz]
  have hcopy_ne : G.copyCount (activeGraph F) ≠ 0 := by
    intro hz
    apply h
    change supportCumulant (activeGraph F) n * (G.copyCount (activeGraph F) : ℤ) = 0
    simp [hz]
  have hsub : activeGraph F ⊑ G := SimpleGraph.copyCount_pos.mp (Nat.pos_of_ne_zero hcopy_ne)
  have hN : Nonempty F.support := by
    by_contra hE
    have hIso : IsEmpty F.support := not_nonempty_iff.mp hE
    apply hcoef
    have hcov : coveringWords (activeGraph F) n = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w _
      exact (Sym2.ind (fun u _ => hIso.false u) (w ⟨0, by omega⟩))
    simp [supportCumulant, supportColorPolynomial, hcov]
  have hpre : (activeGraph F).Preconnected := by
    by_contra hnp
    exact hcoef (supportCumulant_eq_zero_of_not_preconnected _ hnp (activeGraph_support_univ F) n)
  have hconn : (activeGraph F).Connected := ⟨hpre⟩
  have hcard2 : 2 ≤ Fintype.card F.support := by
    obtain ⟨x⟩ := hN
    have hx : x ∈ (activeGraph F).support := by rw [activeGraph_support_univ]; trivial
    obtain ⟨y, hxy⟩ := (activeGraph F).mem_support.mp hx
    have : Nontrivial F.support := hxy.nontrivial
    exact Fintype.one_lt_card
  have hbound : 2 * (Fintype.card F.support - 1) ≤ n := by
    by_contra hbig
    push Not at hbig
    apply hcoef
    unfold supportCumulant
    rw [supportColorPolynomial_eq_zero_of_connected_length_lt hconn hbig, coeff_zero]
  exact ⟨hconn, hcard2, hbound, hsub⟩
private theorem support_eq_univ_pathGraph {k : ℕ} (hk : 1 ≤ k) :
    (pathGraph (k + 1)).support = Set.univ := by
  have : Nontrivial (Fin (k + 1)) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  exact (pathGraph_isTree_succ' k).connected.preconnected.support_eq_univ
private theorem support_eq_univ_star3 : (P04.starGraph 3).support = Set.univ := by
  have : Nontrivial (Fin 4) := Fintype.one_lt_card_iff_nontrivial.mp (by decide)
  exact (P04.starGraph_isTree 3).connected.preconnected.support_eq_univ
private theorem support_eq_univ_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    (P04.cycleGraph k).support = Set.univ := by
  have : Nontrivial (Fin k) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  exact (P04.cycleGraph_connected hk).preconnected.support_eq_univ
private theorem not_iso_of_card_ne {U W : Type*} [Fintype U] [Fintype W]
    (G : SimpleGraph U) (H : SimpleGraph W) (h : Fintype.card U ≠ Fintype.card W) :
    ¬ Nonempty (G ≃g H) := fun ⟨i⟩ => h (Fintype.card_congr i.toEquiv)
private theorem cycleGraph_not_isAcyclic' {k : ℕ} (hk : 3 ≤ k) : ¬ (P04.cycleGraph k).IsAcyclic := by
  intro hacyc
  have hcopy : SimpleGraph.cycleGraph k ⊑ P04.cycleGraph k := by
    rw [← cycleGraph_eq_mathlib hk]
    exact ⟨Copy.id _⟩
  obtain ⟨v, p, hp, _⟩ := (SimpleGraph.cycleGraph_isContained_iff (by omega)).mp hcopy
  exact hacyc p hp
private theorem not_iso_path3_cycle3 : ¬ Nonempty (pathGraph 3 ≃g P04.cycleGraph 3) := by
  rintro ⟨i⟩
  have hacyc : (P04.cycleGraph 3).IsAcyclic := by
    have ht := pathGraph_isTree_succ' 2
    intro v c hc
    exact ht.isAcyclic (c.map i.symm.toHom) (hc.map i.symm.injective)
  exact cycleGraph_not_isAcyclic' le_rfl hacyc
private theorem pathGraph_degree_le_two (m : ℕ) (x : Fin (m + 1)) :
    (pathGraph (m + 1)).degree x ≤ 2 := by
  have hsub : (pathGraph (m + 1)).neighborFinset x ⊆
      ({⟨x.val - 1, by omega⟩, ⟨min m (x.val + 1), by omega⟩} : Finset (Fin (m + 1))) := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset, pathGraph_adj] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hy with h | h
    · right; apply Fin.ext; dsimp; omega
    · left; apply Fin.ext; dsimp; omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two
private theorem not_iso_path4_star3 : ¬ Nonempty (pathGraph 4 ≃g P04.starGraph 3) := by
  rintro ⟨i⟩
  have hdeg : (pathGraph 4).degree (i.symm 0) = (P04.starGraph 3).degree 0 :=
    i.symm.degree_eq 0
  have hstar : (P04.starGraph 3).degree 0 = 3 := by
    have : (P04.starGraph 3).neighborFinset 0 = {1, 2, 3} := by
      ext x; rw [SimpleGraph.mem_neighborFinset]
      simp only [P04.starGraph, Finset.mem_insert, Finset.mem_singleton]
      fin_cases x <;> decide
    rw [SimpleGraph.degree, this]; decide
  have hle : (pathGraph 4).degree (i.symm 0) ≤ 2 := by
    exact pathGraph_degree_le_two 3 (i.symm 0)
  omega
private theorem not_iso_tree_cycle {U : Type*} [Fintype U] {T : SimpleGraph U}
    (hT : T.IsTree) {k : ℕ} (hk : 3 ≤ k) : ¬ Nonempty (T ≃g P04.cycleGraph k) := by
  rintro ⟨i⟩
  have hacyc : (P04.cycleGraph k).IsAcyclic := by
    intro v c hc
    exact hT.isAcyclic (c.map i.symm.toHom) (hc.map i.symm.injective)
  exact cycleGraph_not_isAcyclic' hk hacyc
/-- Exact formula for the second transposition cumulant: `κ₂(G) = |E(G)|`. -/
theorem cayleyCumulant_two {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    cayleyCumulant G 2 = (G.edgeFinset.card : ℤ) := by
  rw [cayleyCumulant_eq_sum_copy_profiles]
  let S := Finset.univ.filter (matchesShape (V := V) (pathGraph 2))
  have hsum : (∑ σ : SupportShape V, shapeWeight 2 σ * (shapeCopies G σ : ℤ)) =
      ∑ σ ∈ S, shapeWeight 2 σ * (shapeCopies G σ : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun σ _ hnot => ?_
    by_contra hne
    induction σ using Quotient.inductionOn with
    | _ F =>
      obtain ⟨hconn, hcard2, hbound, _⟩ := active_props_of_term_ne_zero (by omega) hne
      have hc : Fintype.card F.support = 2 := by omega
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (active_connected_card_two_iso_path2 hconn hc).map (fun i => i.symm)⟩)
  rw [hsum, sum_filter_matchesShape G (pathGraph 2) (support_eq_univ_pathGraph le_rfl) 2,
    supportCumulant_path2_two, copyCount_path2, one_mul]
/-- Exact formula for the fourth transposition cumulant:
`κ₄(G) = -∑_v deg(v)² + 12 · N_{K₃}(G)`. -/
theorem cayleyCumulant_four {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    cayleyCumulant G 4 = -(P06.degPowerSum G 2 : ℤ) + 12 * (G.copyCount (P04.cycleGraph 3) : ℤ) := by
  rw [cayleyCumulant_eq_sum_copy_profiles]
  let S1 := Finset.univ.filter (matchesShape (V := V) (pathGraph 2))
  let S2 := Finset.univ.filter (matchesShape (V := V) (pathGraph 3))
  let S3 := Finset.univ.filter (matchesShape (V := V) (P04.cycleGraph 3))
  have hd12 : Disjoint S1 S2 := matchesShape_disjoint _ _ (not_iso_of_card_ne _ _ (by decide))
  have hd13 : Disjoint S1 S3 := matchesShape_disjoint _ _ (not_iso_of_card_ne _ _ (by decide))
  have hd23 : Disjoint S2 S3 := matchesShape_disjoint _ _ not_iso_path3_cycle3
  have hsum : (∑ σ : SupportShape V, shapeWeight 4 σ * (shapeCopies G σ : ℤ)) =
      ∑ σ ∈ S1 ∪ S2 ∪ S3, shapeWeight 4 σ * (shapeCopies G σ : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
    by_contra hne
    have hmem_union : σ ∈ S1 ∪ S2 ∪ S3 := by
      simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      induction σ using Quotient.inductionOn with
      | _ F =>
        obtain ⟨hconn, hcard2, hbound, _⟩ := active_props_of_term_ne_zero (by omega) hne
        have hc : Fintype.card F.support = 2 ∨ Fintype.card F.support = 3 := by omega
        simp only [matchesShape, Quotient.lift_mk]
        rcases hc with h2 | h3
        · exact Or.inl (Or.inl ((active_connected_card_two_iso_path2 hconn h2).map (fun i => i.symm)))
        · rcases active_connected_card_three_cases hconn h3 with hp | hc3
          · exact Or.inl (Or.inr (hp.map (fun i => i.symm)))
          · exact Or.inr (hc3.map (fun i => i.symm))
    exact hnot hmem_union
  rw [hsum, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
    Finset.sum_union hd12,
    sum_filter_matchesShape G (pathGraph 2) (support_eq_univ_pathGraph le_rfl) 4,
    sum_filter_matchesShape G (pathGraph 3) (support_eq_univ_pathGraph (by omega)) 4,
    sum_filter_matchesShape G (P04.cycleGraph 3) (support_eq_univ_cycleGraph le_rfl) 4,
    supportCumulant_path2_four, supportCumulant_path3_four, supportCumulant_cycle3_four,
    copyCount_path2]
  have hp2 := two_mul_copyCount_path3_add_edges G
  have hp2z : (2 * G.copyCount (pathGraph 3) + 2 * G.edgeFinset.card : ℤ) =
      (P06.degPowerSum G 2 : ℤ) := by exact_mod_cast hp2
  linarith
private theorem copyCount_cycle3_eq_zero_of_triangleFree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hg : (4 : ℕ∞) ≤ G.egirth) : G.copyCount (P04.cycleGraph 3) = 0 := by
  apply SimpleGraph.copyCount_eq_zero.mpr
  intro hcopy
  have hle : G.egirth ≤ (P04.cycleGraph 3).egirth := hcopy.egirth_le
  have hc3 : (P04.cycleGraph 3).egirth ≤ 3 := by
    rw [cycleGraph_eq_mathlib le_rfl]
    have hcopy_self : SimpleGraph.cycleGraph 3 ⊑ SimpleGraph.cycleGraph 3 := ⟨Copy.id _⟩
    rw [SimpleGraph.cycleGraph_isContained_iff (by omega)] at hcopy_self
    obtain ⟨v, p, hp, hlen⟩ := hcopy_self
    simpa [hlen] using hp.egirth_le_length
  have : (4 : ℕ∞) ≤ 3 := hg.trans (hle.trans hc3)
  exact absurd (ENat.natCast_le_natCast.mp this) (by decide)
/-- Exact formula for the sixth transposition cumulant on any triangle-free graph. -/
theorem cayleyCumulant_six_triangleFree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hg : (4 : ℕ∞) ≤ G.egirth) :
    cayleyCumulant G 6 =
      supportCumulant (pathGraph 2) 6 * (G.edgeFinset.card : ℤ) +
      supportCumulant (pathGraph 3) 6 * (G.copyCount (pathGraph 3) : ℤ) +
      12 * (G.copyCount (pathGraph 4) : ℤ) +
      30 * (clawCount G : ℤ) +
      72 * (G.copyCount (P04.cycleGraph 4) : ℤ) := by
  rw [cayleyCumulant_eq_sum_copy_profiles]
  let S1 := Finset.univ.filter (matchesShape (V := V) (pathGraph 2))
  let S2 := Finset.univ.filter (matchesShape (V := V) (pathGraph 3))
  let S3 := Finset.univ.filter (matchesShape (V := V) (pathGraph 4))
  let S4 := Finset.univ.filter (matchesShape (V := V) (P04.starGraph 3))
  let S5 := Finset.univ.filter (matchesShape (V := V) (P04.cycleGraph 4))
  have hd12 : Disjoint S1 S2 := matchesShape_disjoint _ _ (not_iso_of_card_ne _ _ (by decide))
  have hd13 : Disjoint S1 S3 := matchesShape_disjoint _ _ (not_iso_of_card_ne _ _ (by decide))
  have hd14 : Disjoint S1 S4 := matchesShape_disjoint _ _ (not_iso_of_card_ne _ _ (by decide))
  have hd15 : Disjoint S1 S5 := matchesShape_disjoint _ _ (not_iso_of_card_ne _ _ (by decide))
  have hd23 : Disjoint S2 S3 := matchesShape_disjoint _ _ (not_iso_of_card_ne _ _ (by decide))
  have hd24 : Disjoint S2 S4 := matchesShape_disjoint _ _ (not_iso_of_card_ne _ _ (by decide))
  have hd25 : Disjoint S2 S5 := matchesShape_disjoint _ _ (not_iso_of_card_ne _ _ (by decide))
  have hd34 : Disjoint S3 S4 := matchesShape_disjoint _ _ not_iso_path4_star3
  have hd35 : Disjoint S3 S5 := matchesShape_disjoint _ _ (not_iso_tree_cycle (pathGraph_isTree_succ' 3) (by omega))
  have hd45 : Disjoint S4 S5 := matchesShape_disjoint _ _ (not_iso_tree_cycle (P04.starGraph_isTree 3) (by omega))
  have hsum : (∑ σ : SupportShape V, shapeWeight 6 σ * (shapeCopies G σ : ℤ)) =
      ∑ σ ∈ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5, shapeWeight 6 σ * (shapeCopies G σ : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
    by_contra hne
    have hmem_union : σ ∈ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 := by
      simp only [S1, S2, S3, S4, S5, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      induction σ using Quotient.inductionOn with
      | _ F =>
        obtain ⟨hconn, hcard2, hbound, hsub⟩ := active_props_of_term_ne_zero (by omega) hne
        have hgF : (4 : ℕ∞) ≤ (activeGraph F).egirth := hg.trans hsub.egirth_le
        have hc : Fintype.card F.support = 2 ∨ Fintype.card F.support = 3 ∨ Fintype.card F.support = 4 := by
          omega
        simp only [matchesShape, Quotient.lift_mk]
        rcases hc with h2 | h3 | h4
        · exact Or.inl (Or.inl (Or.inl (Or.inl ((active_connected_card_two_iso_path2 hconn h2).map (fun i => i.symm)))))
        · rcases active_connected_card_three_cases hconn h3 with hp | ⟨ic3⟩
          · exact Or.inl (Or.inl (Or.inl (Or.inr (hp.map (fun i => i.symm)))))
          · exfalso
            obtain ⟨fsub⟩ := hsub
            have hcopy3 : P04.cycleGraph 3 ⊑ G := ⟨fsub.comp ic3.some.toCopy⟩
            exact absurd (SimpleGraph.copyCount_pos.mpr hcopy3)
              (by rw [copyCount_cycle3_eq_zero_of_triangleFree hg]; decide)
        · rcases active_connected_card_four_triangleFree_cases hconn h4 hgF with hp4 | hs3 | hc4
          · exact Or.inl (Or.inl (Or.inr (hp4.map (fun i => i.symm))))
          · exact Or.inl (Or.inr (hs3.map (fun i => i.symm)))
          · exact Or.inr (hc4.map (fun i => i.symm))
    exact hnot hmem_union
  rw [hsum,
    Finset.sum_union (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hd15, hd25⟩, hd35⟩, hd45⟩),
    Finset.sum_union (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hd14, hd24⟩, hd34⟩),
    Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
    Finset.sum_union hd12,
    sum_filter_matchesShape G (pathGraph 2) (support_eq_univ_pathGraph le_rfl) 6,
    sum_filter_matchesShape G (pathGraph 3) (support_eq_univ_pathGraph (by omega)) 6,
    sum_filter_matchesShape G (pathGraph 4) (support_eq_univ_pathGraph (by omega)) 6,
    sum_filter_matchesShape G (P04.starGraph 3) support_eq_univ_star3 6,
    sum_filter_matchesShape G (P04.cycleGraph 4) (support_eq_univ_cycleGraph (by omega)) 6,
    supportCumulant_path4_six, supportCumulant_star3_six, supportCumulant_cycle4_six,
    copyCount_path2, copyCount_star3]
end LowCumulantFormulas
section UniversalModularInvariants
/-- Cospectral graphs on the same number of vertices have the same number of edges. -/
theorem edgeCount_eq_of_cayleySpectrum_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hcard : Fintype.card V = Fintype.card W) (hs : cayleySpectrum G = cayleySpectrum H) :
    G.edgeFinset.card = H.edgeFinset.card := by
  have hk2 := cayleyCumulant_eq_of_cayleySpectrum_eq hcard hs 2
  rw [cayleyCumulant_two, cayleyCumulant_two] at hk2
  exact_mod_cast hk2
/-- **Theorem 1.7 (1)**: The degree-square sum `∑_v deg(v)²` modulo `12` is a universal
invariant of the transposition Cayley spectrum for all finite simple graphs. -/
theorem degPowerSum_two_mod_twelve_eq_of_cayleySpectrum_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hcard : Fintype.card V = Fintype.card W) (hs : cayleySpectrum G = cayleySpectrum H) :
    P06.degPowerSum G 2 % 12 = P06.degPowerSum H 2 % 12 := by
  have hk4 := cayleyCumulant_eq_of_cayleySpectrum_eq hcard hs 4
  rw [cayleyCumulant_four, cayleyCumulant_four] at hk4
  omega
/-- On triangle-free graphs, the degree-square sum `∑_v deg(v)²` itself is determined by the
transposition Cayley spectrum. -/
theorem degPowerSum_two_eq_of_cayleySpectrum_eq_triangleFree {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hcard : Fintype.card V = Fintype.card W) (hs : cayleySpectrum G = cayleySpectrum H)
    (hG : (4 : ℕ∞) ≤ G.egirth) (hH : (4 : ℕ∞) ≤ H.egirth) :
    P06.degPowerSum G 2 = P06.degPowerSum H 2 := by
  have hk4 := cayleyCumulant_eq_of_cayleySpectrum_eq hcard hs 4
  rw [cayleyCumulant_four, cayleyCumulant_four,
    copyCount_cycle3_eq_zero_of_triangleFree hG, copyCount_cycle3_eq_zero_of_triangleFree hH] at hk4
  omega
/-- **Theorem 1.7 (2)**: On triangle-free graphs, the parity of the claw count
`∑_v C(deg(v), 3) mod 2` is determined by the transposition Cayley spectrum. -/
theorem clawCount_mod_two_eq_of_cayleySpectrum_eq_triangleFree {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hcard : Fintype.card V = Fintype.card W) (hs : cayleySpectrum G = cayleySpectrum H)
    (hG : (4 : ℕ∞) ≤ G.egirth) (hH : (4 : ℕ∞) ≤ H.egirth) :
    clawCount G % 2 = clawCount H % 2 := by
  have hm := edgeCount_eq_of_cayleySpectrum_eq hcard hs
  have hp2 := degPowerSum_two_eq_of_cayleySpectrum_eq_triangleFree hcard hs hG hH
  have hp3G := two_mul_copyCount_path3_add_edges G
  have hp3H := two_mul_copyCount_path3_add_edges H
  have hP3 : G.copyCount (pathGraph 3) = H.copyCount (pathGraph 3) := by omega
  have hk6 := cayleyCumulant_eq_of_cayleySpectrum_eq hcard hs 6
  rw [cayleyCumulant_six_triangleFree hG, cayleyCumulant_six_triangleFree hH, hm, hP3] at hk6
  omega
end UniversalModularInvariants
/-- Connectivity is determined by the transposition Cayley spectrum (on equal vertex counts). -/
theorem connected_of_cayleySpectrum_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hcard : Fintype.card V = Fintype.card W) (hs : cayleySpectrum G = cayleySpectrum H)
    (hG : G.Connected) : H.Connected := by
  have hm := edgeCount_eq_of_cayleySpectrum_eq hcard hs
  have hpreH : H.Preconnected := by
    rw [preconnected_iff_cayleySpectrum_count_edges, ← hm, ← hs,
      ← preconnected_iff_cayleySpectrum_count_edges]
    exact hG.preconnected
  have : Nonempty V := hG.nonempty
  have hpos : 0 < Fintype.card W := hcard ▸ Fintype.card_pos
  have : Nonempty W := Fintype.card_pos_iff.mp hpos
  exact ⟨hpreH⟩
/-- Being a tree is determined by the transposition Cayley spectrum (on equal vertex counts). -/
theorem isTree_of_cayleySpectrum_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hcard : Fintype.card V = Fintype.card W) (hs : cayleySpectrum G = cayleySpectrum H)
    (hG : G.IsTree) : H.IsTree := by
  have hconnH : H.Connected := connected_of_cayleySpectrum_eq hcard hs hG.connected
  have hm := edgeCount_eq_of_cayleySpectrum_eq hcard hs
  have hGcard := (SimpleGraph.isTree_iff_connected_and_card.mp hG).2
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconnH, ?_⟩
  have heH : Nat.card H.edgeSet = H.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe H.edgeFinset]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => SimpleGraph.mem_edgeFinset.symm)
  have heG : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe G.edgeFinset]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => SimpleGraph.mem_edgeFinset.symm)
  rw [heH, ← hm, ← heG, hGcard]
  exact (Nat.card_eq_fintype_card.trans (hcard.trans Nat.card_eq_fintype_card.symm))
section DegreeClassRigidity
/-- **Theorem 3.3**: Among all triangle-free graphs on the same number of vertices,
the transposition Cayley spectrum preserves the multiset of branching degrees (`deg ≥ 3`)
whenever `G` is connected with branching excess at most `6`. -/
theorem branchDegrees_eq_of_cayleySpectrum_eq_triangleFree {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Nontrivial V]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hsmall : branchExcess (branchDegrees G) ≤ 6)
    (hGtf : (4 : ℕ∞) ≤ G.egirth) (hHtf : (4 : ℕ∞) ≤ H.egirth)
    (hcard : Fintype.card V = Fintype.card W) (hs : cayleySpectrum G = cayleySpectrum H) :
    branchDegrees G = branchDegrees H := by
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (hcard ▸ Fintype.one_lt_card)
  have hH := connected_of_cayleySpectrum_eq hcard hs hG
  exact branchDegrees_eq_of_degree_invariants hG.preconnected hH.preconnected hsmall hcard
    (edgeCount_eq_of_cayleySpectrum_eq hcard hs)
    (degPowerSum_two_eq_of_cayleySpectrum_eq_triangleFree hcard hs hGtf hHtf)
    (clawCount_mod_two_eq_of_cayleySpectrum_eq_triangleFree hcard hs hGtf hHtf)
/-- Unconditional version of Theorem 3.3 for trees: any graph `H` (not assumed triangle-free)
cospectral with a tree `G` of branching excess at most `6` is a tree with the same
branching degrees. -/
theorem isTree_and_branchDegrees_eq_of_cayleySpectrum_eq {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Nontrivial V]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hsmall : branchExcess (branchDegrees G) ≤ 6)
    (hcard : Fintype.card V = Fintype.card W) (hs : cayleySpectrum G = cayleySpectrum H) :
    H.IsTree ∧ branchDegrees G = branchDegrees H := by
  have hH := isTree_of_cayleySpectrum_eq hcard hs hG
  have hGtf : (4 : ℕ∞) ≤ G.egirth := by rw [hG.isAcyclic.egirth_eq_top]; exact le_top
  have hHtf : (4 : ℕ∞) ≤ H.egirth := by rw [hH.isAcyclic.egirth_eq_top]; exact le_top
  exact ⟨hH, branchDegrees_eq_of_cayleySpectrum_eq_triangleFree hG.connected hsmall hGtf hHtf hcard hs⟩
/-- **Unconditional path reconstruction**: Any finite simple graph cospectral with `P_n`
(`n ≥ 1`) is isomorphic to `P_n`. -/
theorem pathGraph_iso_of_cayleySpectrum_eq {W : Type*} [Fintype W] [DecidableEq W]
    {n : ℕ} (hn : 1 ≤ n) {H : SimpleGraph W}
    (hcard : Fintype.card (Fin n) = Fintype.card W)
    (hs : cayleySpectrum (pathGraph n) = cayleySpectrum H) :
    Nonempty (H ≃g pathGraph n) := by
  rcases n with _ | m
  · omega
  by_cases hm : m = 0
  · subst hm
    have hcardW : Fintype.card W = 1 := by simpa using hcard.symm
    let e : W ≃ Fin 1 := Fintype.equivOfCardEq (by simp [hcardW])
    have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hcardW.le
    exact ⟨⟨e, fun {a b} => by
      have hab : a = b := Subsingleton.elim a b
      subst hab; simp⟩⟩
  · have : Nontrivial (Fin (m + 1)) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
    have htreeP : (pathGraph (m + 1)).IsTree := pathGraph_isTree_succ' m
    have hbrP : branchDegrees (pathGraph (m + 1)) = 0 := by
      unfold branchDegrees
      simp only [Multiset.map_eq_zero, Finset.val_eq_zero, Finset.filter_eq_empty_iff]
      intro x _
      have hsub : (@SimpleGraph.neighborFinset _ (pathGraph (m + 1)) x
          (Fintype.ofFinite _)) ⊆
          ({⟨x.val - 1, by omega⟩, ⟨min m (x.val + 1), by omega⟩} : Finset (Fin (m + 1))) := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset, pathGraph_adj] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hy with h | h
        · right; apply Fin.ext; dsimp; omega
        · left; apply Fin.ext; dsimp; omega
      have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
      have heq_deg : @SimpleGraph.degree _ (pathGraph (m + 1)) x _ =
          (@SimpleGraph.neighborFinset _ (pathGraph (m + 1)) x (Fintype.ofFinite _)).card := by
        simp only [SimpleGraph.degree]
        congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
      intro h
      rw [← SimpleGraph.ncard_neighborSet] at h
      have hle' : ((pathGraph (m + 1)).neighborSet x).ncard ≤ 2 := by
        rw [SimpleGraph.ncard_neighborSet, heq_deg]
        exact hle
      omega
    have hsmall : branchExcess (branchDegrees (pathGraph (m + 1))) ≤ 6 := by
      rw [hbrP]; decide
    obtain ⟨hHtree, hbrEq⟩ :=
      isTree_and_branchDegrees_eq_of_cayleySpectrum_eq htreeP hsmall hcard hs
    have hbrH : branchDegrees H = 0 := hbrEq.symm.trans hbrP
    have hdegH (v : W) : H.degree v ≤ 2 := by
      by_contra hbig
      have h3 : 3 ≤ H.degree v := by omega
      have hmem : H.degree v ∈ branchDegrees H := by
        unfold branchDegrees
        exact Multiset.mem_map.mpr ⟨v, Finset.mem_def.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h3⟩), rfl⟩
      rw [hbrH] at hmem
      exact Multiset.notMem_zero _ hmem
    have : Nonempty W := hHtree.connected.nonempty
    obtain ⟨i⟩ := Spider.isTree_of_deg_le_two_iso_pathGraph H hHtree hdegH
    have hcardW : Fintype.card W = m + 1 := by simpa using hcard.symm
    exact ⟨(hcardW ▸ i).symm⟩
theorem spider_branchDegrees {ι : Type*} [Fintype ι] (a : ι → ℕ) (ha : ∀ i, 0 < a i)
    (hcard_ι : 3 ≤ Fintype.card ι) :
    branchDegrees (Spider.graph a) = {Fintype.card ι} := by
  have hdeg0 : (Spider.graph a).degree none = Fintype.card ι := by
    have hnb : (Spider.graph a).neighborFinset none =
        Finset.univ.image (fun i : ι => (some ⟨i, ⟨0, ha i⟩⟩ : Spider.Vertex a)) := by
      ext v
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rcases v with _ | ⟨i, j⟩
      · simp [Spider.graph]
      · simp only [Spider.graph, Spider.adj, Option.some.injEq, Sigma.mk.injEq]
        constructor
        · intro hj0
          refine ⟨i, rfl, ?_⟩
          exact heq_of_eq (Fin.ext hj0.symm)
        · rintro ⟨i', rfl, hj⟩
          have := eq_of_heq hj
          subst this; rfl
    rw [SimpleGraph.degree, hnb, Finset.card_image_of_injective, Finset.card_univ]
    intro i j h
    exact congrArg Sigma.fst (Option.some.inj h)
  have hdeg_pos (p : Σ i : ι, Fin (a i)) : (Spider.graph a).degree (some p) ≤ 2 := by
    rcases p with ⟨i, j⟩
    let prev : Spider.Vertex a :=
      if hj : j.val = 0 then none else some ⟨i, ⟨j.val - 1, by omega⟩⟩
    let next : Spider.Vertex a :=
      if hj : j.val + 1 < a i then some ⟨i, ⟨j.val + 1, hj⟩⟩ else none
    have hsub : (Spider.graph a).neighborFinset (some ⟨i, j⟩) ⊆ {prev, next} := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases v with _ | ⟨i', j'⟩
      · have hj0 : j.val = 0 := hv
        left; simp [prev, hj0]
      · obtain ⟨hi, hstep⟩ := hv
        dsimp only at hi hstep
        subst hi
        have hj'_lt := j'.isLt
        have hj_lt := j.isLt
        rcases hstep with h | h
        · right
          have hlt : j.val + 1 < a i := by omega
          simp only [next, hlt, ↓reduceDIte, Option.some.injEq, Sigma.mk.injEq, true_and]
          exact heq_of_eq (Fin.ext h.symm)
        · left
          have hnz : j.val ≠ 0 := by omega
          simp only [prev, hnz, ↓reduceDIte, Option.some.injEq, Sigma.mk.injEq, true_and]
          exact heq_of_eq (Fin.ext (by dsimp; omega))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hfilt : (Finset.univ.filter fun v : Spider.Vertex a => 3 ≤ (Spider.graph a).degree v) =
      {none} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases v with _ | p
    · simp [hdeg0, hcard_ι]
    · have := hdeg_pos p
      simp only [reduceCtorEq, iff_false]; omega
  unfold branchDegrees
  rw [hfilt]
  simp [hdeg0]

end DegreeClassRigidity
end Math22.P05
