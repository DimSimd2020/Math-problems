import Math22.P05_RigidityHelpers
import Math22.TranspositionCayley
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.ClosureSwap

/-! # Connectivity of the transposition Cayley graph and the multiplicity of `|E(G)|`

The multiplicity of the eigenvalue `|E(G)|` in `cayleySpectrum G` equals the number of
connected components of `Cay(Sym(V), E(G))`, which is connected iff `G` is. -/

namespace Math22.P05

open Classical BigOperators P04 Polynomial SimpleGraph TranspositionMoments

section ConnectivityFromSpectrum

private theorem transpositionCayley_row_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : Equiv.Perm V) :
    ∑ y : Equiv.Perm V, (transpositionCayley G).adjMatrix ℝ x y = (G.edgeFinset.card : ℝ) := by
  have hfilt : (Finset.univ.filter fun y : Equiv.Perm V => (transpositionCayley G).Adj x y) =
      (edgeFin G).image (fun e => x * edgeSwap e) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      transpositionCayley_adj]
  have hinj : Set.InjOn (fun e : Sym2 V => x * edgeSwap e) (edgeFin G : Set (Sym2 V)) := by
    intro a ha b hb hab
    exact edgeSwap_injOn_not_isDiag
      (G.not_isDiag_of_mem_edgeSet (mem_edgeFin.mp ha))
      (G.not_isDiag_of_mem_edgeSet (mem_edgeFin.mp hb))
      (mul_left_cancel hab)
  simp only [SimpleGraph.adjMatrix_apply]
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_image_of_injOn hinj, edgeFin_card_eq_edgeFinset_card]

private theorem dirichlet_aux {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (c : ℝ)
    (hsymm : ∀ x y, M x y = M y x) (hrow : ∀ x, ∑ y, M x y = c) (v : ι → ℝ) :
    (∑ x, ∑ y, M x y * (v x - v y) ^ 2) =
      2 * c * (∑ x, v x ^ 2) - 2 * ∑ x, v x * (M.mulVec v) x := by
  have hexp : ∀ x y, M x y * (v x - v y) ^ 2 =
      M x y * v x ^ 2 + M x y * v y ^ 2 - 2 * (v x * (M x y * v y)) := fun x y => by ring
  have h1 : ∑ x, ∑ y, M x y * v x ^ 2 = c * ∑ x, v x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, hrow x]
  have h2 : ∑ x, ∑ y, M x y * v y ^ 2 = c * ∑ x, v x ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul]
    have : ∑ x, M x y = c := by
      rw [← hrow y]
      exact Finset.sum_congr rfl fun x _ => hsymm x y
    rw [this]
  have h3 : ∑ x, ∑ y, 2 * (v x * (M x y * v y)) = 2 * ∑ x, v x * (M.mulVec v) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  calc (∑ x, ∑ y, M x y * (v x - v y) ^ 2)
      = ∑ x, ∑ y, (M x y * v x ^ 2 + M x y * v y ^ 2 - 2 * (v x * (M x y * v y))) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hexp x y
    _ = (∑ x, ∑ y, M x y * v x ^ 2) + (∑ x, ∑ y, M x y * v y ^ 2) -
          ∑ x, ∑ y, 2 * (v x * (M x y * v y)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = _ := by rw [h1, h2, h3]; ring

private theorem transpositionCayley_dirichlet_energy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : Equiv.Perm V → ℝ) :
    (∑ x : Equiv.Perm V, ∑ y : Equiv.Perm V,
      (transpositionCayley G).adjMatrix ℝ x y * (v x - v y) ^ 2) =
    2 * (G.edgeFinset.card : ℝ) * (∑ x : Equiv.Perm V, v x ^ 2) -
      2 * ∑ x : Equiv.Perm V, v x * ((transpositionCayley G).adjMatrix ℝ).mulVec v x :=
  dirichlet_aux _ _ (fun x y => by simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm])
    (transpositionCayley_row_sum G) v


/-- The multiplicity of `|E(G)|` in the transposition Cayley spectrum equals the number of
connected components of the transposition Cayley graph `Cay(Sym(V), E(G))`. -/
theorem cayleySpectrum_count_edges_eq_card_connectedComponent
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (cayleySpectrum G).count (G.edgeFinset.card : ℝ) =
      Fintype.card (transpositionCayley G).ConnectedComponent := by
  let A := (transpositionCayley G).adjMatrix ℝ
  let d : ℝ := (G.edgeFinset.card : ℝ)
  have hA : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (transpositionCayley G).isSymm_adjMatrix
  let L : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ := d • (1 : Matrix _ _ ℝ) - A
  have hL_diag : L = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
      (Matrix.diagonal (fun i => d - hA.eigenvalues i)) := by
    have hdiag_sub : Matrix.diagonal (fun i => d - hA.eigenvalues i) =
        d • (1 : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) -
          Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag_sub, map_sub, map_smul, map_one, ← hA.spectral_theorem]
  have hL_rank : L.rank = Fintype.card {i // hA.eigenvalues i ≠ d} := by
    rw [hL_diag, Unitary.conjStarAlgAut_apply]
    let U : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ :=
      (hA.eigenvectorUnitary : Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ)
    have hmem : U ∈ unitary (Matrix (Equiv.Perm V) (Equiv.Perm V) ℝ) :=
      hA.eigenvectorUnitary.2
    have hU1 : star U * U = 1 := (Unitary.mem_iff.mp hmem).1
    have hU2 : U * star U = 1 := (Unitary.mem_iff.mp hmem).2
    have hmul : (U * Matrix.diagonal (fun i => d - hA.eigenvalues i) * star U).rank =
        (Matrix.diagonal (fun i => d - hA.eigenvalues i)).rank := by
      have hu : IsUnit U := ⟨⟨U, star U, hU2, hU1⟩, rfl⟩
      have hus : IsUnit (star U) := ⟨⟨star U, U, hU1, hU2⟩, rfl⟩
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hus),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hu)]
    rw [hmul, Matrix.rank_diagonal]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
      rw [ne_eq, ne_eq, sub_eq_zero]; exact ne_comm)
  have hcount : (cayleySpectrum G).count d = Fintype.card {i // hA.eigenvalues i = d} := by
    rw [cayleySpectrum, hA.roots_charpoly_eq_eigenvalues]
    change (Multiset.map hA.eigenvalues Finset.univ.val).count d = _
    rw [Multiset.count_map, Fintype.card_subtype]
    change (Finset.univ.filter fun a => d = hA.eigenvalues a).card =
      (Finset.univ.filter fun i => hA.eigenvalues i = d).card
    congr 1; ext a; simp [eq_comm]
  have hcard_split : Fintype.card {i // hA.eigenvalues i ≠ d} +
      Fintype.card {i // hA.eigenvalues i = d} = Fintype.card (Equiv.Perm V) := by
    have hcomp : Fintype.card {i // hA.eigenvalues i ≠ d} =
        Fintype.card (Equiv.Perm V) - Fintype.card {i // hA.eigenvalues i = d} :=
      Fintype.card_subtype_compl _
    have hle := Fintype.card_subtype_le (fun i => hA.eigenvalues i = d)
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin L)
  rw [Module.finrank_pi] at hrn
  have hker_eq : Fintype.card {i // hA.eigenvalues i = d} =
      Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin L)) := by
    have : L.rank = Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin L)) := rfl
    omega
  have hker_iff (v : Equiv.Perm V → ℝ) :
      v ∈ LinearMap.ker (Matrix.mulVecLin L) ↔
        ∀ x y : Equiv.Perm V, (transpositionCayley G).Adj x y → v x = v y := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hLv : L.mulVec v = d • v - A.mulVec v := by
      simp [L, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hLv, sub_eq_zero]
    constructor
    · intro hv
      have henergy := transpositionCayley_dirichlet_energy G v
      have hrhs : 2 * d * (∑ x : Equiv.Perm V, v x ^ 2) -
          2 * ∑ x : Equiv.Perm V, v x * A.mulVec v x = 0 := by
        have hdot : ∑ x : Equiv.Perm V, v x * A.mulVec v x = d * ∑ x : Equiv.Perm V, v x ^ 2 := by
          rw [← hv, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [Pi.smul_apply, smul_eq_mul]; ring
        rw [hdot]; ring
      change (∑ x, ∑ y, A x y * (v x - v y) ^ 2) = 2 * d * _ - 2 * _ at henergy
      rw [hrhs] at henergy
      have hnn : ∀ x y : Equiv.Perm V, 0 ≤ A x y * (v x - v y) ^ 2 := fun x y => by
        apply mul_nonneg
        · simp only [A, SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
        · exact sq_nonneg _
      have hall0 : ∀ x ∈ (Finset.univ : Finset (Equiv.Perm V)),
          ∑ y : Equiv.Perm V, A x y * (v x - v y) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)).mp henergy
      intro x y hxy
      have hterm0 : A x y * (v x - v y) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hnn x z)).mp (hall0 x (Finset.mem_univ x))
          y (Finset.mem_univ y)
      have hA1 : A x y = 1 := by simp [A, SimpleGraph.adjMatrix_apply, hxy]
      rw [hA1, one_mul, sq_eq_zero_iff, sub_eq_zero] at hterm0
      exact hterm0
    · intro hconst
      ext x
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      have hrow : ∑ y : Equiv.Perm V, A x y * v y = (∑ y : Equiv.Perm V, A x y) * v x := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hxy : (transpositionCayley G).Adj x y
        · rw [hconst x y hxy]
        · simp [A, SimpleGraph.adjMatrix_apply, hxy]
      rw [hrow, transpositionCayley_row_sum G x, mul_comm]
  have hwalk (v : LinearMap.ker (Matrix.mulVecLin L)) :
      ∀ (x y : Equiv.Perm V) (p : (transpositionCayley G).Walk x y), v.1 x = v.1 y := by
    intro x y p
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact ((hker_iff v.1).mp v.2 _ _ hadj).trans ih
  let eKer : LinearMap.ker (Matrix.mulVecLin L) ≃ₗ[ℝ]
      ((transpositionCayley G).ConnectedComponent → ℝ) :=
    { toFun := fun v c => c.lift v.1 (fun x y p _ => hwalk v x y p)
      invFun := fun f => ⟨fun x => f ((transpositionCayley G).connectedComponentMk x),
        (hker_iff _).mpr fun x y hxy =>
          congrArg f (SimpleGraph.ConnectedComponent.eq.mpr hxy.reachable)⟩
      map_add' := fun v w => funext fun c =>
        SimpleGraph.ConnectedComponent.ind (fun _ => rfl) c
      map_smul' := fun r v => funext fun c =>
        SimpleGraph.ConnectedComponent.ind (fun _ => rfl) c
      left_inv := fun v => Subtype.ext (funext fun x => rfl)
      right_inv := fun f => funext fun c =>
        SimpleGraph.ConnectedComponent.ind (fun _ => rfl) c }
  rw [hcount, hker_eq, LinearEquiv.finrank_eq eKer, Module.finrank_pi]

private theorem swap_eq_conj_of_ne {V : Type*} [DecidableEq V] {u w v : V}
    (huw : u ≠ w) (hwv : w ≠ v) (huv : u ≠ v) :
    Equiv.swap u v = Equiv.swap u w * Equiv.swap w v * Equiv.swap u w := by
  ext x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hxu : x = u
  · subst hxu; simp [Equiv.swap_apply_of_ne_of_ne huv.symm hwv.symm]
  · by_cases hxv : x = v
    · subst hxv; simp [Equiv.swap_apply_of_ne_of_ne huv.symm hwv.symm]
    · by_cases hxw : x = w
      · subst hxw; simp [Equiv.swap_apply_of_ne_of_ne hxu hxv,
          Equiv.swap_apply_of_ne_of_ne huw huv]
      · simp [Equiv.swap_apply_of_ne_of_ne hxu hxv, Equiv.swap_apply_of_ne_of_ne hxu hxw,
          Equiv.swap_apply_of_ne_of_ne hxw hxv]

/-- The transposition Cayley graph of `G` is connected if and only if `G` is preconnected. -/
theorem transpositionCayley_connected_iff_preconnected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : (transpositionCayley G).Connected ↔ G.Preconnected := by
  let S : Subgroup (Equiv.Perm V) := Subgroup.closure (edgeSwap '' G.edgeSet)
  have hreach_iff (x y : Equiv.Perm V) :
      (transpositionCayley G).Reachable x y ↔ x⁻¹ * y ∈ S := by
    constructor
    · rintro ⟨p⟩
      induction p with
      | nil => simp
      | @cons a b c hab _ ih =>
        obtain ⟨e, he, hmul⟩ := (transpositionCayley_adj G a b).mp hab
        have hstep : a⁻¹ * b ∈ S := by
          have : a⁻¹ * b = edgeSwap e := by rw [← hmul, inv_mul_cancel_left]
          rw [this]
          exact Subgroup.subset_closure ⟨e, mem_edgeFin.mp he, rfl⟩
        have heq : a⁻¹ * c = (a⁻¹ * b) * (b⁻¹ * c) := by group
        rw [heq]
        exact S.mul_mem hstep ih
    · intro hmem
      have h1 : ∀ g ∈ S, ∀ a : Equiv.Perm V, (transpositionCayley G).Reachable a (a * g) := by
        intro g hg
        refine Subgroup.closure_induction (p := fun g _ => ∀ a, (transpositionCayley G).Reachable a (a * g))
          ?_ ?_ ?_ ?_ hg
        · rintro _ ⟨e, he, rfl⟩ a
          exact SimpleGraph.Adj.reachable ((transpositionCayley_adj G a _).mpr ⟨e, mem_edgeFin.mpr he, rfl⟩)
        · intro a; simp
        · intro g1 g2 _ _ ih1 ih2 a
          rw [← mul_assoc]
          exact (ih1 a).trans (ih2 (a * g1))
        · intro g1 _ ih a
          have hrev := (ih (a * g1⁻¹)).symm
          simpa [mul_assoc] using hrev
      simpa using h1 (x⁻¹ * y) hmem x
  constructor
  · intro hconn u v
    have hmem : Equiv.swap u v ∈ S := by
      simpa using (hreach_iff 1 (Equiv.swap u v)).mp (hconn.preconnected 1 (Equiv.swap u v))
    have hcomp : ∀ g ∈ S, ∀ x : V, G.Reachable x (g x) := by
      intro g hg
      refine Subgroup.closure_induction (p := fun g _ => ∀ x : V, G.Reachable x (g x)) ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨e, he, rfl⟩ x
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := he
          rw [edgeSwap_mk]
          by_cases hxa : x = a
          · subst hxa; rw [Equiv.swap_apply_left]; exact hab.reachable
          · by_cases hxb : x = b
            · subst hxb; rw [Equiv.swap_apply_right]; exact hab.symm.reachable
            · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      · intro x; exact SimpleGraph.Reachable.refl x
      · intro g1 g2 _ _ ih1 ih2 x
        exact (ih2 x).trans (ih1 (g2 x))
      · intro g1 _ ih x
        have := ih (g1⁻¹ x)
        simpa using this.symm
    have := hcomp (Equiv.swap u v) hmem u
    simpa [Equiv.swap_apply_left] using this
  · intro hpre
    have hswaps : ∀ u v : V, Equiv.swap u v ∈ S := by
      intro u v
      obtain ⟨p⟩ := hpre u v
      induction p with
      | nil => rw [Equiv.swap_self]; exact S.one_mem
      | @cons a b c hab _ ih =>
        have habS : Equiv.swap a b ∈ S :=
          Subgroup.subset_closure ⟨s(a, b), hab, rfl⟩
        by_cases hac : a = c
        · subst hac; rw [Equiv.swap_self]; exact S.one_mem
        · by_cases hbc : b = c
          · subst hbc; exact habS
          · rw [swap_eq_conj_of_ne hab.ne hbc hac]
            exact S.mul_mem (S.mul_mem habS ih) habS
    have htop : S = ⊤ := by
      rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
      rintro σ ⟨u, v, _, rfl⟩
      exact hswaps u v
    refine ⟨fun x y => (hreach_iff x y).mpr (by rw [htop]; trivial)⟩

/-- `G` is preconnected if and only if `|E(G)|` has multiplicity `1` in `cayleySpectrum G`. -/
theorem preconnected_iff_cayleySpectrum_count_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    G.Preconnected ↔ (cayleySpectrum G).count (G.edgeFinset.card : ℝ) = 1 := by
  rw [cayleySpectrum_count_edges_eq_card_connectedComponent,
    ← transpositionCayley_connected_iff_preconnected]
  have : Nonempty (Equiv.Perm V) := ⟨1⟩
  constructor
  · intro hconn
    exact Fintype.card_eq_one_iff.mpr ⟨(transpositionCayley G).connectedComponentMk 1, fun c =>
      SimpleGraph.ConnectedComponent.ind
        (fun x => SimpleGraph.ConnectedComponent.eq.mpr (hconn.preconnected x 1)) c⟩
  · intro h1
    have : Subsingleton (transpositionCayley G).ConnectedComponent :=
      Fintype.card_le_one_iff_subsingleton.mp h1.le
    refine ⟨fun x y => SimpleGraph.ConnectedComponent.eq.mp (Subsingleton.elim _ _)⟩

private theorem permCongr_swap {V W : Type*} [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    (a b : V) : e.permCongr (Equiv.swap a b) = Equiv.swap (e a) (e b) := by
  ext w
  obtain ⟨z, rfl⟩ := e.surjective w
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  by_cases ha : z = a
  · subst z; simp
  · by_cases hb : z = b
    · subst z; simp
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb,
        Equiv.swap_apply_of_ne_of_ne (fun h => ha (e.injective h)) (fun h => hb (e.injective h))]

/-- Isomorphic finite graphs have the same transposition Cayley spectrum. -/
theorem cayleySpectrum_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (i : G ≃g H) : cayleySpectrum G = cayleySpectrum H := by
  have hadj (x y : Equiv.Perm V) :
      (transpositionCayley H).Adj (i.toEquiv.permCongr x) (i.toEquiv.permCongr y) ↔
        (transpositionCayley G).Adj x y := by
    rw [transpositionCayley_adj, transpositionCayley_adj]
    constructor
    · rintro ⟨f, hf, hmul⟩
      induction f using Sym2.ind with
      | _ a b =>
        have hab : H.Adj a b := mem_edgeFin.mp hf
        refine ⟨s(i.symm a, i.symm b), mem_edgeFin.mpr (i.symm.map_rel_iff.mpr hab), ?_⟩
        apply i.toEquiv.permCongr.injective
        have h1 : i.toEquiv (i.symm a) = a := i.apply_symm_apply a
        have h2 : i.toEquiv (i.symm b) = b := i.apply_symm_apply b
        rw [Equiv.permCongr_mul, edgeSwap_mk, permCongr_swap, h1, h2, ← edgeSwap_mk]
        exact hmul
    · rintro ⟨f, hf, hmul⟩
      induction f using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := mem_edgeFin.mp hf
        refine ⟨s(i.toEquiv a, i.toEquiv b), mem_edgeFin.mpr (i.map_rel_iff.mpr hab), ?_⟩
        rw [edgeSwap_mk, ← permCongr_swap, ← Equiv.permCongr_mul, ← edgeSwap_mk, hmul]
  have hmat : ((transpositionCayley G).adjMatrix ℝ).reindex i.toEquiv.permCongr
      i.toEquiv.permCongr = (transpositionCayley H).adjMatrix ℝ := by
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]
    have := hadj (i.toEquiv.permCongr.symm x) (i.toEquiv.permCongr.symm y)
    simp only [Equiv.apply_symm_apply] at this
    exact if_congr this.symm rfl rfl
  unfold cayleySpectrum
  rw [← hmat, Matrix.charpoly_reindex]

end ConnectivityFromSpectrum

end Math22.P05
