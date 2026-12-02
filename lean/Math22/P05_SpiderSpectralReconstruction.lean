import Math22.P05_SpiderPaths
import Math22.P05_ProfileSeparation

/-! # Full spectral reconstruction of spider trees (Theorem 3.4)

We complete the formalization of spider reconstruction from the transposition Cayley spectrum:
1. Exact distances and path-count formula in `Spider.graph`, matching `secondProfile`.
2. Classification of degree-at-most-2 finite trees as `pathGraph`s.
3. Full spectral reconstruction: two `d`-spiders (`d ≥ 3`) with positive arms, equal vertex
   count, and equal `cayleySpectrum` are isomorphic. -/

namespace Math22.P05.Spider

open Classical BigOperators P04 SimpleGraph TranspositionMoments

section Distances

private def armWalkUp {ι : Type*} (a : ι → ℕ) (i : ι) (x : ℕ) (hx : x < a i) :
    (k : ℕ) → (hk : x + k < a i) →
      (graph a).Walk (some ⟨i, ⟨x, hx⟩⟩) (some ⟨i, ⟨x + k, hk⟩⟩)
  | 0, _ => .nil
  | k + 1, hk =>
    (armWalkUp a i x hx k (by omega)).concat
      (show (graph a).Adj (some ⟨i, ⟨x + k, by omega⟩⟩) (some ⟨i, ⟨x + k + 1, hk⟩⟩) from
        ⟨rfl, Or.inl rfl⟩)

private theorem armWalkUp_length {ι : Type*} (a : ι → ℕ) (i : ι) (x : ℕ) (hx : x < a i)
    (k : ℕ) (hk : x + k < a i) : (armWalkUp a i x hx k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((armWalkUp a i x hx k (by omega)).concat _).length = k + 1
    rw [Walk.length_concat, ih]

private theorem armWalkUp_support_bound {ι : Type*} (a : ι → ℕ) (i : ι) (x : ℕ) (hx : x < a i)
    (k : ℕ) (hk : x + k < a i) (v : Vertex a) (hv : v ∈ (armWalkUp a i x hx k hk).support) :
    ∃ (m : ℕ) (hm : m < a i), v = some ⟨i, ⟨m, hm⟩⟩ ∧ x ≤ m ∧ m ≤ x + k := by
  induction k with
  | zero =>
    change v ∈ (Walk.nil : (graph a).Walk (some ⟨i, ⟨x, hx⟩⟩) _).support at hv
    simp only [Walk.support_nil, List.mem_singleton] at hv
    exact ⟨x, hx, hv, le_rfl, le_rfl⟩
  | succ k ih =>
    change v ∈ ((armWalkUp a i x hx k (by omega)).concat _).support at hv
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
    rcases hv with h | rfl
    · obtain ⟨m, hm, rfl, h1, h2⟩ := ih (by omega) h
      exact ⟨m, hm, rfl, h1, by omega⟩
    · exact ⟨x + k + 1, hk, rfl, by omega, le_rfl⟩

private theorem armWalkUp_isPath {ι : Type*} (a : ι → ℕ) (i : ι) (x : ℕ) (hx : x < a i)
    (k : ℕ) (hk : x + k < a i) : (armWalkUp a i x hx k hk).IsPath := by
  induction k with
  | zero =>
    change (Walk.nil : (graph a).Walk (some ⟨i, ⟨x, hx⟩⟩) _).IsPath
    simp
  | succ k ih =>
    change ((armWalkUp a i x hx k (by omega)).concat _).IsPath
    apply Walk.IsPath.concat (ih (by omega))
    intro hm
    obtain ⟨m, _, heq, _, hle⟩ := armWalkUp_support_bound a i x hx k (by omega) _ hm
    have hm' : m = x + k + 1 := by
      have := congrArg depth heq
      simp [depth] at this
      omega
    omega

theorem dist_same_arm {ι : Type*} [Fintype ι] (a : ι → ℕ) {i : ι}
    (x y : Fin (a i)) :
    (graph a).dist (some ⟨i, x⟩) (some ⟨i, y⟩) = Int.natAbs ((x.val : ℤ) - y.val) := by
  rcases le_total x.val y.val with hxy | hyx
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hxy
    have hlt : x.val + k < a i := by rw [← hk]; exact y.isLt
    let p : (graph a).Walk (some ⟨i, x⟩) (some ⟨i, y⟩) :=
      (armWalkUp a i x.val x.isLt k hlt).copy (by congr 2) (by congr 2; exact Fin.ext hk.symm)
    have hp : p.IsPath := (Walk.isPath_copy _ _ _).mpr (armWalkUp_isPath a i x.val x.isLt k hlt)
    have hlen := tree_path_length_eq_dist (graph_isTree a) p hp
    rw [Walk.length_copy, armWalkUp_length] at hlen
    omega
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hyx
    have hlt : y.val + k < a i := by rw [← hk]; exact x.isLt
    let p : (graph a).Walk (some ⟨i, y⟩) (some ⟨i, x⟩) :=
      (armWalkUp a i y.val y.isLt k hlt).copy (by congr 2) (by congr 2; exact Fin.ext hk.symm)
    have hp : p.IsPath := (Walk.isPath_copy _ _ _).mpr (armWalkUp_isPath a i y.val y.isLt k hlt)
    have hlen := tree_path_length_eq_dist (graph_isTree a) p hp
    rw [Walk.length_copy, armWalkUp_length, SimpleGraph.dist_comm] at hlen
    omega

private def centerWalk {ι : Type*} (a : ι → ℕ) (i : ι) :
    (k : ℕ) → (hk : k < a i) → (graph a).Walk none (some ⟨i, ⟨k, hk⟩⟩)
  | 0, hk => Walk.cons (show (graph a).Adj none (some ⟨i, ⟨0, hk⟩⟩) by change 0 = 0; rfl) .nil
  | k + 1, hk =>
    (centerWalk a i k (by omega)).concat
      (show (graph a).Adj (some ⟨i, ⟨k, by omega⟩⟩) (some ⟨i, ⟨k + 1, hk⟩⟩) from
        ⟨rfl, Or.inl rfl⟩)

private theorem centerWalk_length {ι : Type*} (a : ι → ℕ) (i : ι) (k : ℕ) (hk : k < a i) :
    (centerWalk a i k hk).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((centerWalk a i k (by omega)).concat _).length = k + 1 + 1
    rw [Walk.length_concat, ih]

private theorem centerWalk_support_mem {ι : Type*} (a : ι → ℕ) (i : ι) (k : ℕ) (hk : k < a i)
    (v : Vertex a) (hv : v ∈ (centerWalk a i k hk).support) :
    v = none ∨ ∃ (m : ℕ) (hm : m < a i), v = some ⟨i, ⟨m, hm⟩⟩ ∧ m ≤ k := by
  induction k with
  | zero =>
    change v ∈ (Walk.cons _ Walk.nil).support at hv
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨0, hk, rfl, le_rfl⟩
  | succ k ih =>
    change v ∈ ((centerWalk a i k (by omega)).concat _).support at hv
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
    rcases hv with h | rfl
    · rcases ih (by omega) h with rfl | ⟨m, hm, rfl, hle⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨m, hm, rfl, by omega⟩
    · exact Or.inr ⟨k + 1, hk, rfl, le_rfl⟩

private theorem centerWalk_isPath {ι : Type*} (a : ι → ℕ) (i : ι) (k : ℕ) (hk : k < a i) :
    (centerWalk a i k hk).IsPath := by
  induction k with
  | zero =>
    change (Walk.cons _ Walk.nil).IsPath
    simp
  | succ k ih =>
    change ((centerWalk a i k (by omega)).concat _).IsPath
    apply Walk.IsPath.concat (ih (by omega))
    intro hm
    rcases centerWalk_support_mem a i k (by omega) _ hm with h | ⟨m, _, heq, hle⟩
    · simp at h
    · have := congrArg depth heq
      simp [depth] at this
      omega

theorem dist_diff_arm {ι : Type*} [Fintype ι] (a : ι → ℕ) {i j : ι} (hij : i ≠ j)
    (x : Fin (a i)) (y : Fin (a j)) :
    (graph a).dist (some ⟨i, x⟩) (some ⟨j, y⟩) = x.val + y.val + 2 := by
  let p := centerWalk a i x.val x.isLt
  let q := centerWalk a j y.val y.isLt
  have hp : p.IsPath := centerWalk_isPath a i x.val x.isLt
  have hq : q.IsPath := centerWalk_isPath a j y.val y.isLt
  let r := p.reverse.append q
  have hdisj : List.Disjoint p.reverse.support q.support.tail := by
    intro v hv1 hv2
    rw [Walk.support_reverse, List.mem_reverse] at hv1
    have hv2' : v ∈ q.support := List.mem_of_mem_tail hv2
    have hvne : v ≠ none := by
      intro hnone
      subst hnone
      have hnodup : q.support.Nodup := hq.support_nodup
      cases hq_walk : q with
      | cons _ q' =>
        rw [hq_walk, Walk.support_cons, List.tail_cons] at hv2
        rw [hq_walk, Walk.support_cons, List.nodup_cons] at hnodup
        exact hnodup.1 hv2
    rcases centerWalk_support_mem a i x.val x.isLt v hv1 with h1 | ⟨m1, hm1, heq1, _⟩
    · exact hvne h1
    · rcases centerWalk_support_mem a j y.val y.isLt v hv2' with h2 | ⟨m2, hm2, heq2, _⟩
      · exact hvne h2
      · have := congrArg (Option.map Sigma.fst) (heq1.symm.trans heq2)
        simp at this
        exact hij this
  have hr : r.IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    exact (hp.reverse.support_nodup).append (hq.support_nodup.tail) hdisj
  have hlen := tree_path_length_eq_dist (graph_isTree a) r hr
  have hl : r.length = x.val + y.val + 2 := by
    simp [r, Walk.length_append, Walk.length_reverse, p, q, centerWalk_length]
    omega
  have hx : some ⟨i, ⟨x.val, x.isLt⟩⟩ = (some ⟨i, x⟩ : Vertex a) := rfl
  have hy : some ⟨j, ⟨y.val, y.isLt⟩⟩ = (some ⟨j, y⟩ : Vertex a) := rfl
  rw [← hx, ← hy]
  exact hlen.symm.trans hl

end Distances

section PathCounting

/-- Number of ordered pairs `(x, y) ∈ [1, u] × [1, v]` summing to `k`. -/
def crossArmCount (u v k : ℕ) : ℕ :=
  ((Finset.range u ×ˢ Finset.range v).filter (fun p => p.1 + p.2 + 2 = k)).card

/-- Number of ordered pairs at distance `k ≥ 1` on a single branch (including the center). -/
def sameArmCount (u k : ℕ) : ℕ :=
  2 * (u + 1 - k)

private theorem card_endpointPairs_same_arm {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (i : ι) {k : ℕ} (hk : 1 ≤ k) :
    Nat.card ({p : Vertex a × Vertex a // (graph a).dist p.1 p.2 = k ∧
      ((p.1 = none ∧ ∃ y, p.2 = some ⟨i, y⟩) ∨
       (p.2 = none ∧ ∃ x, p.1 = some ⟨i, x⟩) ∨
       (∃ x y, p.1 = some ⟨i, x⟩ ∧ p.2 = some ⟨i, y⟩))}) = sameArmCount (a i) k := by
  classical
  let S := ({p : Vertex a × Vertex a // (graph a).dist p.1 p.2 = k ∧
    ((p.1 = none ∧ ∃ y, p.2 = some ⟨i, y⟩) ∨
     (p.2 = none ∧ ∃ x, p.1 = some ⟨i, x⟩) ∨
     (∃ x y, p.1 = some ⟨i, x⟩ ∧ p.2 = some ⟨i, y⟩))})
  let leftV (j : ℕ) (hj : j < a i + 1 - k) : Vertex a :=
    match j with
    | 0 => none
    | m + 1 => some ⟨i, ⟨m, by omega⟩⟩
  let rightV (j : ℕ) (hj : j < a i + 1 - k) : Vertex a :=
    some ⟨i, ⟨j + k - 1, by omega⟩⟩
  let fwd (q : Bool × Fin (a i + 1 - k)) : Vertex a × Vertex a :=
    if q.1 then (leftV q.2.val q.2.isLt, rightV q.2.val q.2.isLt)
    else (rightV q.2.val q.2.isLt, leftV q.2.val q.2.isLt)
  have hdist_lr (j : ℕ) (hj : j < a i + 1 - k) :
      (graph a).dist (leftV j hj) (rightV j hj) = k := by
    cases j with
    | zero =>
      dsimp [leftV, rightV]
      rw [depth_dist_center]
      simp [depth]; omega
    | succ m =>
      dsimp [leftV, rightV]
      rw [dist_same_arm]
      dsimp; omega
  have hmem (q : Bool × Fin (a i + 1 - k)) : fwd q ∈ {p : Vertex a × Vertex a |
      (graph a).dist p.1 p.2 = k ∧
      ((p.1 = none ∧ ∃ y, p.2 = some ⟨i, y⟩) ∨
       (p.2 = none ∧ ∃ x, p.1 = some ⟨i, x⟩) ∨
       (∃ x y, p.1 = some ⟨i, x⟩ ∧ p.2 = some ⟨i, y⟩))} := by
    rcases q with ⟨b, ⟨j, hj⟩⟩
    cases b <;> dsimp [fwd]
    · refine ⟨?_, ?_⟩
      · rw [SimpleGraph.dist_comm]; exact hdist_lr j hj
      · cases j with
        | zero =>
          exact Or.inr (Or.inl ⟨rfl, ⟨⟨k - 1, by omega⟩, by dsimp [rightV]; congr 3; omega⟩⟩)
        | succ m =>
          exact Or.inr (Or.inr ⟨⟨m + 1 + k - 1, by omega⟩, ⟨m, by omega⟩, rfl, rfl⟩)
    · refine ⟨hdist_lr j hj, ?_⟩
      cases j with
      | zero =>
        exact Or.inl ⟨rfl, ⟨⟨k - 1, by omega⟩, by dsimp [rightV]; congr 3; omega⟩⟩
      | succ m =>
        exact Or.inr (Or.inr ⟨⟨m, by omega⟩, ⟨m + 1 + k - 1, by omega⟩, rfl, rfl⟩)
  have depth_leftV (j : ℕ) (hj : j < a i + 1 - k) : depth (leftV j hj) = j := by
    cases j <;> simp [leftV, depth]
  have depth_rightV (j : ℕ) (hj : j < a i + 1 - k) : depth (rightV j hj) = j + k := by
    simp [rightV, depth]; omega
  let e : (Bool × Fin (a i + 1 - k)) ≃ S := by
    apply Equiv.ofBijective (fun q => ⟨fwd q, hmem q⟩)
    constructor
    · intro ⟨b1, ⟨j1, hj1⟩⟩ ⟨b2, ⟨j2, hj2⟩⟩ he
      have he' := congrArg Subtype.val he
      have hd1 := congrArg (fun p : Vertex a × Vertex a => depth p.1) he'
      have hd2 := congrArg (fun p : Vertex a × Vertex a => depth p.2) he'
      cases b1 <;> cases b2 <;> dsimp [fwd] at hd1 hd2
      · change depth (rightV j1 hj1) = depth (rightV j2 hj2) at hd1
        rw [depth_rightV j1 hj1, depth_rightV j2 hj2] at hd1
        have : j1 = j2 := by omega
        subst this; rfl
      · change depth (rightV j1 hj1) = depth (leftV j2 hj2) at hd1
        change depth (leftV j1 hj1) = depth (rightV j2 hj2) at hd2
        rw [depth_rightV j1 hj1, depth_leftV j2 hj2] at hd1
        rw [depth_leftV j1 hj1, depth_rightV j2 hj2] at hd2
        omega
      · change depth (leftV j1 hj1) = depth (rightV j2 hj2) at hd1
        change depth (rightV j1 hj1) = depth (leftV j2 hj2) at hd2
        rw [depth_leftV j1 hj1, depth_rightV j2 hj2] at hd1
        rw [depth_rightV j1 hj1, depth_leftV j2 hj2] at hd2
        omega
      · change depth (leftV j1 hj1) = depth (leftV j2 hj2) at hd1
        rw [depth_leftV j1 hj1, depth_leftV j2 hj2] at hd1
        have : j1 = j2 := by omega
        subst this; rfl
    · intro ⟨⟨u, v⟩, hdist, hcase⟩
      rcases hcase with ⟨hu, y, hv⟩ | ⟨hv, x, hu⟩ | ⟨x, y, hu, hv⟩
      · dsimp at hu hv; subst hu hv
        rw [depth_dist_center] at hdist
        simp [depth] at hdist
        have hj : 0 < a i + 1 - k := by have := y.isLt; omega
        refine ⟨⟨true, ⟨0, hj⟩⟩, Subtype.ext ?_⟩
        dsimp [fwd, leftV, rightV]
        congr 3; apply Fin.ext; dsimp; omega
      · dsimp at hu hv; subst hu hv
        rw [SimpleGraph.dist_comm, depth_dist_center] at hdist
        simp [depth] at hdist
        have hj : 0 < a i + 1 - k := by have := x.isLt; omega
        refine ⟨⟨false, ⟨0, hj⟩⟩, Subtype.ext ?_⟩
        dsimp [fwd, leftV, rightV]
        congr 3; apply Fin.ext; dsimp; omega
      · dsimp at hu hv; subst hu hv
        rw [dist_same_arm] at hdist
        rcases le_or_gt x.val y.val with hle | hlt
        · have hj : x.val + 1 < a i + 1 - k := by have := y.isLt; omega
          refine ⟨⟨true, ⟨x.val + 1, hj⟩⟩, Subtype.ext ?_⟩
          dsimp [fwd, leftV, rightV]
          congr 3; apply Fin.ext; dsimp; omega
        · have hj : y.val + 1 < a i + 1 - k := by have := x.isLt; omega
          refine ⟨⟨false, ⟨y.val + 1, hj⟩⟩, Subtype.ext ?_⟩
          dsimp [fwd, leftV, rightV]
          congr 3; apply Fin.ext; dsimp; omega
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin]
  rfl

private theorem card_endpointPairs_cross_arm {ι : Type*} [Fintype ι] (a : ι → ℕ)
    {i j : ι} (hij : i ≠ j) (k : ℕ) :
    Nat.card ({q : Vertex a × Vertex a // (graph a).dist q.1 q.2 = k ∧
      ∃ x y, q.1 = some ⟨i, x⟩ ∧ q.2 = some ⟨j, y⟩}) = crossArmCount (a i) (a j) k := by
  classical
  let S := {q : Vertex a × Vertex a // (graph a).dist q.1 q.2 = k ∧
    ∃ x y, q.1 = some ⟨i, x⟩ ∧ q.2 = some ⟨j, y⟩}
  let F := (Finset.range (a i) ×ˢ Finset.range (a j)).filter (fun p => p.1 + p.2 + 2 = k)
  let fwd (p : F) : S :=
    let hp := Finset.mem_product.mp (Finset.mem_filter.mp p.2).1
    let x : Fin (a i) := ⟨p.1.1, Finset.mem_range.mp hp.1⟩
    let y : Fin (a j) := ⟨p.1.2, Finset.mem_range.mp hp.2⟩
    ⟨(some ⟨i, x⟩, some ⟨j, y⟩),
     by rw [dist_diff_arm a hij]; exact (Finset.mem_filter.mp p.2).2,
     ⟨x, y, rfl, rfl⟩⟩
  let e : F ≃ S := by
    apply Equiv.ofBijective fwd
    constructor
    · intro p1 p2 he
      have he' := congrArg Subtype.val he
      have h1 := congrArg (fun z : Vertex a × Vertex a => depth z.1) he'
      have h2 := congrArg (fun z : Vertex a × Vertex a => depth z.2) he'
      simp [fwd, depth] at h1 h2
      exact Subtype.ext (Prod.ext h1 h2)
    · intro ⟨⟨u, v⟩, hdist, x, y, hu, hv⟩
      dsimp at hu hv; subst hu hv
      rw [dist_diff_arm a hij] at hdist
      refine ⟨⟨(x.val, y.val), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr x.isLt, Finset.mem_range.mpr y.isLt⟩,
         hdist⟩⟩, Subtype.ext rfl⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

theorem card_endpointPairs_spider {ι : Type*} [Fintype ι] (a : ι → ℕ)
    {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (EndpointPairs (graph a) k) =
      (∑ i : ι, sameArmCount (a i) k) +
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, crossArmCount (a i) (a j) k := by
  classical
  let _ : Fintype (EndpointPairs (graph a) k) := Subtype.fintype _
  let E : Finset (EndpointPairs (graph a) k) := Finset.univ
  let cls : EndpointPairs (graph a) k → (ι ⊕ (Σ i : ι, {j : ι // j ≠ i})) :=
    fun ⟨⟨u, v⟩, hdist⟩ =>
      match u, v with
      | none, none => False.elim (by simp [SimpleGraph.dist_self] at hdist; omega)
      | none, some ⟨i, _⟩ => Sum.inl i
      | some ⟨i, _⟩, none => Sum.inl i
      | some ⟨i, _⟩, some ⟨j, _⟩ =>
        if hij : i = j then Sum.inl i else Sum.inr ⟨i, ⟨j, fun h => hij h.symm⟩⟩
  have hmaps : Set.MapsTo cls (↑E) (↑(Finset.univ : Finset (ι ⊕ (Σ i : ι, {j : ι // j ≠ i})))) :=
    fun _ _ => Finset.mem_univ _
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  change E.card = _
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← card_endpointPairs_same_arm a i hk, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      rcases p with ⟨⟨u, v⟩, hdist⟩
      have hp' := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist, ?_⟩
      rcases u with _ | ⟨j1, x⟩ <;> rcases v with _ | ⟨j2, y⟩
      · rw [SimpleGraph.dist_self] at hdist; omega
      · dsimp [cls] at hp'
        have hij : j2 = i := Sum.inl.inj hp'
        subst hij
        exact Or.inl ⟨rfl, y, rfl⟩
      · dsimp [cls] at hp'
        have hij : j1 = i := Sum.inl.inj hp'
        subst hij
        exact Or.inr (Or.inl ⟨rfl, x, rfl⟩)
      · dsimp [cls] at hp'
        by_cases hj : j1 = j2
        · subst hj
          simp only [↓reduceDIte] at hp'
          have hij : j1 = i := Sum.inl.inj hp'
          subst hij
          exact Or.inr (Or.inr ⟨x, y, rfl, rfl⟩)
        · simp only [hj, ↓reduceDIte] at hp'
          exact absurd hp' (by simp)
    · intro p1 _ p2 _ h
      exact Subtype.ext h
    · intro ⟨u, v⟩ hp
      obtain ⟨hdist, hcase⟩ := (Finset.mem_filter.mp hp).2
      refine ⟨⟨(u, v), hdist⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rcases hcase with ⟨rfl, y, rfl⟩ | ⟨rfl, x, rfl⟩ | ⟨x, y, rfl, rfl⟩
      · dsimp [cls]
      · dsimp [cls]
      · dsimp [cls]
        split_ifs with h
        · rfl
        · exact absurd rfl h
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort (Finset.univ.erase i)]
    let ej : {j : ι // j ≠ i} ≃ ↥(Finset.univ.erase i) :=
      { toFun := fun j => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
        invFun := fun j => ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine Fintype.sum_equiv ej _ _ fun j => ?_
    change {a ∈ E | cls a = Sum.inr ⟨i, j⟩}.card = crossArmCount (a i) (a j.1) k
    rw [← card_endpointPairs_cross_arm a j.2.symm k, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      rcases p with ⟨⟨u, v⟩, hdist⟩
      have hp' := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist, ?_⟩
      rcases u with _ | ⟨j1, x⟩ <;> rcases v with _ | ⟨j2, y⟩
      · rw [SimpleGraph.dist_self] at hdist; omega
      · exact absurd hp' (by simp [cls])
      · exact absurd hp' (by simp [cls])
      · dsimp [cls] at hp'
        by_cases hj : j1 = j2
        · subst hj
          simp only [↓reduceDIte] at hp'
          exact absurd hp' (by simp)
        · simp only [hj, ↓reduceDIte] at hp'
          have heq := Sum.inr.inj hp'
          have h1 : j1 = i := congrArg Sigma.fst heq
          subst h1
          have h2 : j2 = j.1 := by
            have := congrArg (fun s : Σ i : ι, {j : ι // j ≠ i} => s.2.1) heq
            exact this
          subst h2
          exact ⟨x, y, rfl, rfl⟩
    · intro p1 _ p2 _ h
      exact Subtype.ext h
    · intro ⟨u, v⟩ hp
      obtain ⟨hdist, x, y, hu, hv⟩ := (Finset.mem_filter.mp hp).2
      dsimp at hu hv; subst hu hv
      refine ⟨⟨_, hdist⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      dsimp [cls]
      rw [dite_eq_right]
      intro h; exact absurd h j.2.symm

end PathCounting

section SecondDiffIdentity

/-- Centered second difference `f(L+2) - 2 f(L+1) + f(L)`. -/
def secondDiff (f : ℕ → ℤ) (L : ℕ) : ℤ :=
  f (L + 2) - 2 * f (L + 1) + f L

private theorem secondDiff_sameArm (u : ℕ) {L : ℕ} (_hL : 1 ≤ L) :
    secondDiff (fun k => (sameArmCount u k : ℤ)) L = if u = L then 2 else 0 := by
  unfold secondDiff sameArmCount
  dsimp only
  split_ifs with h <;> omega

private theorem card_range_le_eq (u : ℕ) (n : ℤ) :
    (((Finset.range u).filter (fun x : ℕ => (x : ℤ) + 1 ≤ n)).card : ℤ) =
      max n 0 - max (n - u) 0 := by
  by_cases hn0 : n ≤ 0
  · have he : (Finset.range u).filter (fun x : ℕ => (x : ℤ) + 1 ≤ n) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      intro _; omega
    rw [he, Finset.card_empty, Nat.cast_zero]
    have h1 : max n 0 = 0 := max_eq_right hn0
    have h2 : max (n - u) 0 = 0 := max_eq_right (by omega)
    rw [h1, h2, sub_self]
  · have hn_pos : 0 < n := lt_of_not_ge hn0
    rcases le_or_gt n u with hnu | hun
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hn_pos.le
      have he : (Finset.range u).filter (fun x : ℕ => (x : ℤ) + 1 ≤ n) = Finset.range m := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [he, Finset.card_range]
      have h1 : max n 0 = m := by rw [max_eq_left hn_pos.le, hm]
      have h2 : max (n - u) 0 = 0 := max_eq_right (by omega)
      rw [h1, h2, sub_zero]
    · have he : (Finset.range u).filter (fun x : ℕ => (x : ℤ) + 1 ≤ n) = Finset.range u := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [he, Finset.card_range]
      have h1 : max n 0 = n := max_eq_left hn_pos.le
      have h2 : max (n - u) 0 = n - u := max_eq_left (by omega)
      rw [h1, h2]
      ring

private theorem crossArmCount_eq_ramp (u v : ℕ) {k : ℕ} (_hk : 1 ≤ k) :
    (crossArmCount u v k : ℤ) =
      max ((k : ℤ) - 1) 0 - max ((k : ℤ) - 1 - u) 0 -
        max ((k : ℤ) - 1 - v) 0 + max ((k : ℤ) - 1 - (u + v)) 0 := by
  unfold crossArmCount
  let emb : ℕ ↪ ℕ × ℕ := ⟨fun x => (x, k - 2 - x), fun x₁ x₂ h => (Prod.ext_iff.mp h).1⟩
  have hemb (x : ℕ) : emb x = (x, k - 2 - x) := rfl
  have hfilter :
      (Finset.range u ×ˢ Finset.range v).filter (fun p => p.1 + p.2 + 2 = k) =
        ((Finset.range u).filter (fun x : ℕ =>
            (k : ℤ) - 1 - v < (x : ℤ) + 1 ∧ (x : ℤ) + 1 ≤ (k : ℤ) - 1)).map emb := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_map, hemb,
      Prod.ext_iff]
    constructor
    · rintro ⟨⟨hx, hy⟩, hsum⟩
      refine ⟨x, ⟨hx, by omega, by omega⟩, rfl, by omega⟩
    · rintro ⟨x', ⟨hx', hlo, hhi⟩, rfl, rfl⟩
      exact ⟨⟨hx', by omega⟩, by omega⟩
  rw [hfilter, Finset.card_map]
  let A : Finset ℕ := (Finset.range u).filter (fun x : ℕ => (x : ℤ) + 1 ≤ (k : ℤ) - 1)
  let B : Finset ℕ := (Finset.range u).filter (fun x : ℕ => (x : ℤ) + 1 ≤ (k : ℤ) - 1 - v)
  have hsub : B ⊆ A := by
    intro x hx
    simp only [A, B, Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨hx.1, by omega⟩
  have hsdiff :
      (Finset.range u).filter (fun x : ℕ =>
          (k : ℤ) - 1 - v < (x : ℤ) + 1 ∧ (x : ℤ) + 1 ≤ (k : ℤ) - 1) = A \ B := by
    ext x
    simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range]
    omega
  rw [hsdiff, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub),
    card_range_le_eq u ((k : ℤ) - 1), card_range_le_eq u ((k : ℤ) - 1 - v)]
  ring_nf

private theorem secondDiff_ramp (m : ℕ) {L : ℕ} (_hL : 1 ≤ L) :
    secondDiff (fun k => max ((k : ℤ) - 1 - m) 0) L = if m = L then 1 else 0 := by
  unfold secondDiff
  push_cast
  simp only [max_def]
  split_ifs <;> omega

private theorem secondDiff_crossArm (u v : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    secondDiff (fun k => (crossArmCount u v k : ℤ)) L =
      -(if u = L then (1 : ℤ) else 0) - (if v = L then 1 else 0) +
        (if u + v = L then 1 else 0) := by
  have h0 := crossArmCount_eq_ramp u v hL
  have h1 := crossArmCount_eq_ramp u v (show 1 ≤ L + 1 by omega)
  have h2 := crossArmCount_eq_ramp u v (show 1 ≤ L + 2 by omega)
  have r0 := secondDiff_ramp 0 hL
  have ru := secondDiff_ramp u hL
  have rv := secondDiff_ramp v hL
  have ruv := secondDiff_ramp (u + v) hL
  unfold secondDiff at r0 ru rv ruv ⊢
  have h0ne : (0 : ℕ) ≠ L := by omega
  have r0' : max ((L : ℤ) + 2 - 1) 0 - 2 * max ((L : ℤ) + 1 - 1) 0 + max ((L : ℤ) - 1) 0 = 0 := by
    simpa [h0ne] using r0
  push_cast at h0 h1 h2 ru rv ruv ⊢
  linarith

private theorem sum_cross_eq_pairNumerator {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (ha : ∀ i, 0 < a i) {L : ℕ} (hL : 1 ≤ L) :
    (∑ i : ι, ∑ j ∈ Finset.univ.erase i, (if a i + a j = L then (1 : ℤ) else 0)) =
      pairNumerator (armMultiplicity (armLengths a)) L := by
  classical
  have hdiag (i : ι) :
      (∑ j ∈ Finset.univ.erase i, (if a i + a j = L then (1 : ℤ) else 0)) =
        (∑ j : ι, (if a i + a j = L then (1 : ℤ) else 0)) -
          (if a i + a i = L then 1 else 0) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => if a i + a j = L then (1 : ℤ) else 0)
      (Finset.mem_univ i)]
    ring
  simp_rw [hdiag, Finset.sum_sub_distrib]
  have htot :
      (∑ i : ι, ∑ j : ι, (if a i + a j = L then (1 : ℤ) else 0)) =
        ∑ k ∈ Finset.Icc 1 (L - 1),
          armMultiplicity (armLengths a) k * armMultiplicity (armLengths a) (L - k) := by
    have h1 :
        (∑ i : ι, ∑ j : ι, (if a i + a j = L then (1 : ℤ) else 0)) =
          ∑ k ∈ Finset.Icc 1 (L - 1),
            ∑ i ∈ Finset.univ.filter (fun i => a i = k),
              ∑ j : ι, (if a i + a j = L then (1 : ℤ) else 0) := by
      let M := ∑ m, a m
      have hmaps : Set.MapsTo a (↑(Finset.univ : Finset ι))
          (↑(Finset.Icc 1 (L - 1) ∪ {0} ∪ Finset.Icc L (L + M))) := by
        intro i _
        simp only [Finset.coe_union, Finset.mem_coe, Set.mem_union, Finset.mem_Icc,
          Finset.mem_singleton]
        by_cases hlt : a i < L
        · exact Or.inl (Or.inl ⟨ha i, by omega⟩)
        · have hle : a i ≤ M :=
            Finset.single_le_sum (fun m _ => Nat.zero_le (a m)) (Finset.mem_univ i)
          exact Or.inr ⟨by omega, le_add_of_nonneg_of_le (Nat.zero_le L) hle⟩
      have hpart :
          (∑ i : ι, ∑ j : ι, (if a i + a j = L then (1 : ℤ) else 0)) =
            ∑ k ∈ Finset.Icc 1 (L - 1) ∪ {0} ∪ Finset.Icc L (L + M),
              ∑ i ∈ Finset.univ.filter (fun i => a i = k),
                ∑ j : ι, (if a i + a j = L then (1 : ℤ) else 0) := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      rw [hpart]
      have hd1 : Disjoint (Finset.Icc 1 (L - 1)) {0} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega
      have hd2 : Disjoint (Finset.Icc 1 (L - 1) ∪ {0}) (Finset.Icc L (L + M)) := by
        rw [Finset.disjoint_left]
        intro x hx hx2
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hx hx2
        rcases hx with ⟨_, h1⟩ | rfl <;> omega
      rw [Finset.sum_union hd2, Finset.sum_union hd1]
      have hz :
          (∑ k ∈ ({0} : Finset ℕ), ∑ i ∈ Finset.univ.filter (fun i => a i = k),
            ∑ j : ι, (if a i + a j = L then (1 : ℤ) else 0)) = 0 := by
        simp only [Finset.sum_singleton]
        apply Finset.sum_eq_zero
        intro i hi
        have := (Finset.mem_filter.mp hi).2
        have := ha i
        omega
      have hbig :
          (∑ k ∈ Finset.Icc L (L + M), ∑ i ∈ Finset.univ.filter (fun i => a i = k),
            ∑ j : ι, (if a i + a j = L then (1 : ℤ) else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        apply Finset.sum_eq_zero
        intro i hi
        apply Finset.sum_eq_zero
        intro j _
        have hkl := (Finset.mem_Icc.mp hk).1
        have hik := (Finset.mem_filter.mp hi).2
        have hj := ha j
        simp [show a i + a j ≠ L by omega]
      rw [hz, hbig, add_zero, add_zero]
    rw [h1]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_pos : 1 ≤ k ∧ k ≤ L - 1 := Finset.mem_Icc.mp hk
    have hinner (i : ι) (hi : i ∈ Finset.univ.filter (fun i => a i = k)) :
        (∑ j : ι, (if a i + a j = L then (1 : ℤ) else 0)) =
          armMultiplicity (armLengths a) (L - k) := by
      have hik : a i = k := (Finset.mem_filter.mp hi).2
      have hiff (j : ι) : a i + a j = L ↔ a j = L - k := by omega
      simp_rw [hiff]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      unfold armMultiplicity
      rw [armLengths_count, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    congr 1
    unfold armMultiplicity
    rw [armLengths_count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hself :
      (∑ i : ι, (if a i + a i = L then (1 : ℤ) else 0)) =
        if 2 ∣ L then armMultiplicity (armLengths a) (L / 2) else 0 := by
    by_cases he : 2 ∣ L
    · rw [ite_eq_left he]
      have hiff (i : ι) : a i + a i = L ↔ a i = L / 2 := by omega
      simp_rw [hiff, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      unfold armMultiplicity
      rw [armLengths_count, Nat.card_eq_fintype_card, Fintype.card_subtype]
    · rw [ite_eq_right he]
      apply Finset.sum_eq_zero
      intro i _
      simp [show a i + a i ≠ L by omega]
  rw [htot, hself]
  rfl

private theorem pathGraph_isTree_succ (k : ℕ) : (pathGraph (k + 1)).IsTree := by
  have hconn : (pathGraph (k + 1)).Connected := by
    refine ⟨fun u v => ?_⟩
    have h0 (x : Fin (k + 1)) : (pathGraph (k + 1)).Reachable ⟨0, Nat.succ_pos k⟩ x :=
      (ascendingWalk (k + 1) x.val x.isLt).reachable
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
                have := s.2
                rw [hs] at this
                exact this
              rw [pathGraph_adj] at hadj
              rw [minFun_mk]
              omega⟩
        left_inv := fun i => by
          apply Fin.ext
          change min i.val (i.val + 1) = i.val
          omega
        right_inv := fun s => by
          apply Subtype.ext
          induction hs : s.1 using Sym2.ind with
          | _ a b =>
            have hadj : (pathGraph (k + 1)).Adj a b := by
              have := s.2
              rw [hs] at this
              exact this
            rw [pathGraph_adj] at hadj
            simp only [hs, minFun_mk]
            rcases hadj with h | h
            · congr 1 <;> apply Fin.ext <;> dsimp <;> omega
            · rw [Sym2.eq_swap]
              congr 1 <;> apply Fin.ext <;> dsimp <;> omega }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

private theorem pathGraph_dist_le (k : ℕ) (u v : Fin (k + 1)) :
    (pathGraph (k + 1)).dist u v ≤ Int.natAbs ((u.val : ℤ) - v.val) := by
  wlog hle : u.val ≤ v.val generalizing u v
  · rw [SimpleGraph.dist_comm]
    have h := this v u (le_of_not_ge hle)
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  have hrec : ∀ m : ℕ, ∀ hm : u.val + m < k + 1,
      (pathGraph (k + 1)).dist u ⟨u.val + m, hm⟩ ≤ m := by
    intro m
    induction m with
    | zero =>
      intro hm
      have heq : (⟨u.val + 0, hm⟩ : Fin (k + 1)) = u := Fin.ext rfl
      rw [heq, SimpleGraph.dist_self]
    | succ m ih =>
      intro hm
      have hprev : u.val + m < k + 1 := by omega
      have hadj : (pathGraph (k + 1)).Adj ⟨u.val + m, hprev⟩ ⟨u.val + (m + 1), hm⟩ := by
        rw [pathGraph_adj]
        dsimp only
        exact Or.inl (by omega)
      have ht := (pathGraph_isTree_succ k).connected.dist_triangle (u := u)
        (v := ⟨u.val + m, hprev⟩) (w := ⟨u.val + (m + 1), hm⟩)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at ht
      have := ih hprev
      omega
  have hv : (⟨u.val + d, by omega⟩ : Fin (k + 1)) = v := Fin.ext hd.symm
  have hres := hrec d (by omega)
  rw [hv] at hres
  omega

private noncomputable def isoOfInjectiveHomCardEdge {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f)
    (hcardV : Fintype.card V = Fintype.card W)
    (hcardE : (edgeFin G).card = (edgeFin H).card) :
    G ≃g H :=
  let e : V ≃ W := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcardV⟩)
  ⟨e, fun {u v} => by
    have hsub : (edgeFin G).map e.toEmbedding.sym2Map ⊆ edgeFin H := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hx
      induction d using Sym2.ind with
      | _ a b => exact mem_edgeFin.mpr (f.map_adj (mem_edgeFin.mp hd))
    have heq : (edgeFin G).map e.toEmbedding.sym2Map = edgeFin H :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_map, hcardE])
    refine ⟨fun h => ?_, fun h => f.map_adj h⟩
    have hmem : s(e u, e v) ∈ (edgeFin G).map e.toEmbedding.sym2Map :=
      heq.symm ▸ mem_edgeFin.mpr h
    obtain ⟨d, hd, hd_eq⟩ := Finset.mem_map.mp hmem
    induction d using Sym2.ind with
    | _ x y =>
      have hd' : s(e x, e y) = s(e u, e v) := hd_eq
      rw [Sym2.eq_iff] at hd'
      rcases hd' with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [← e.injective hx, ← e.injective hy]
        exact mem_edgeFin.mp hd
      · rw [← e.injective hx, ← e.injective hy]
        exact (mem_edgeFin.mp hd).symm⟩

theorem card_aut_pathGraph {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (pathGraph (k + 1) ≃g pathGraph (k + 1)) = 2 := by
  classical
  let e1 : (pathGraph (k + 1) ≃g pathGraph (k + 1)) ≃
      ((pathGraph (k + 1)).Copy (pathGraph (k + 1))) :=
    { toFun := fun i => i.toCopy
      invFun := fun f => isoOfInjectiveHomCardEdge f.toHom f.injective rfl rfl
      left_inv := fun i => RelIso.ext fun _ => rfl
      right_inv := fun f => Copy.ext fun _ => rfl }
  let e2 := e1.trans (pathCopyEndpointEquiv (pathGraph (k + 1)) (pathGraph_isTree_succ k) k)
  let p0 : Fin (k + 1) × Fin (k + 1) := (0, Fin.last k)
  let p1 : Fin (k + 1) × Fin (k + 1) := (Fin.last k, 0)
  have hp0 : (pathGraph (k + 1)).dist p0.1 p0.2 = k := by
    have hp := ascendingWalk_isPath (k + 1) k (by omega)
    have hlen := tree_path_length_eq_dist (pathGraph_isTree_succ k)
      (ascendingWalk (k + 1) k (by omega)) hp
    rw [ascendingWalk_length] at hlen
    exact hlen.symm
  have hp1 : (pathGraph (k + 1)).dist p1.1 p1.2 = k := by
    rw [SimpleGraph.dist_comm]; exact hp0
  have hne : p0 ≠ p1 := by
    intro h
    have := congrArg (fun p : Fin (k + 1) × Fin (k + 1) => p.1.val) h
    simp [p0, p1] at this
    omega
  let e3 : EndpointPairs (pathGraph (k + 1)) k ≃ Bool :=
    { toFun := fun q => decide (q.1 = p0)
      invFun := fun b => if b then ⟨p0, hp0⟩ else ⟨p1, hp1⟩
      left_inv := fun ⟨⟨u, v⟩, hdist⟩ => by
        have hle := pathGraph_dist_le k u v
        rw [hdist] at hle
        by_cases h : (u, v) = p0
        · apply Subtype.ext
          simp [h]
        · have h' : (u, v) = p1 := by
            have hu : u.val ≤ k := by omega
            have hv : v.val ≤ k := by omega
            have huv : (u.val = 0 ∧ v.val = k) ∨ (u.val = k ∧ v.val = 0) := by omega
            rcases huv with ⟨hu0, hvk⟩ | ⟨huk, hv0⟩
            · exact absurd (Prod.ext (Fin.ext hu0) (Fin.ext hvk)) h
            · exact Prod.ext (Fin.ext huk) (Fin.ext hv0)
          apply Subtype.ext
          simp [hne.symm, h']
      right_inv := fun b => by
        cases b
        · simp [hne.symm]
        · simp }
  rw [Nat.card_congr (e2.trans e3), Nat.card_eq_fintype_card, Fintype.card_bool]

private theorem labelledCopyCount_eq_natCard' {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (T : SimpleGraph W) :
    G.labelledCopyCount T = Nat.card (T.Copy G) := by
  classical
  unfold SimpleGraph.labelledCopyCount
  exact Nat.card_eq_fintype_card.symm

theorem two_mul_copyCount_pathGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.IsTree) {k : ℕ} (hk : 1 ≤ k) :
    2 * G.copyCount (pathGraph (k + 1)) = Nat.card (EndpointPairs G k) := by
  classical
  have h1 := labelledCopyCount_eq_card_aut_mul_copyCount G (pathGraph (k + 1))
  rw [card_aut_pathGraph hk] at h1
  rw [← h1, labelledCopyCount_eq_natCard']
  exact Nat.card_congr (pathCopyEndpointEquiv G hG k)

private theorem sum_erase_count_eq {ι : Type*} [Fintype ι] (a : ι → ℕ) (L : ℕ) :
    (∑ i : ι, ∑ _j ∈ Finset.univ.erase i, (if a i = L then (1 : ℤ) else 0)) =
      ((armLengths a).card - 1 : ℤ) * armMultiplicity (armLengths a) L := by
  classical
  have hc_arms : (armLengths a).card = Fintype.card ι := by
    unfold armLengths; simp
  rw [hc_arms]
  have hinner (i : ι) :
      (∑ _j ∈ Finset.univ.erase i, (if a i = L then (1 : ℤ) else 0)) =
        ((Fintype.card ι - 1 : ℕ) : ℤ) * (if a i = L then 1 else 0) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ]
  simp_rw [hinner, ← Finset.mul_sum]
  have hcount :
      (∑ i : ι, (if a i = L then (1 : ℤ) else 0)) = armMultiplicity (armLengths a) L := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    unfold armMultiplicity
    rw [armLengths_count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases h0 : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    simp [armMultiplicity, armLengths]
  · rw [hcount, Nat.cast_sub (by omega), Nat.cast_one]

private theorem sum_erase_count_eq_snd {ι : Type*} [Fintype ι] (a : ι → ℕ) (L : ℕ) :
    (∑ i : ι, ∑ j ∈ Finset.univ.erase i, (if a j = L then (1 : ℤ) else 0)) =
      ((armLengths a).card - 1 : ℤ) * armMultiplicity (armLengths a) L := by
  classical
  have hinner (i : ι) :
      (∑ j ∈ Finset.univ.erase i, (if a j = L then (1 : ℤ) else 0)) =
        (∑ j : ι, (if a j = L then (1 : ℤ) else 0)) - (if a i = L then 1 else 0) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => if a j = L then (1 : ℤ) else 0)
      (Finset.mem_univ i)]
    ring
  simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc_arms : (armLengths a).card = Fintype.card ι := by unfold armLengths; simp
  have hcount :
      (∑ i : ι, (if a i = L then (1 : ℤ) else 0)) = armMultiplicity (armLengths a) L := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    unfold armMultiplicity
    rw [armLengths_count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcount, hc_arms]
  ring

theorem spider_path_secondDiff {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (ha : ∀ i, 0 < a i) {L : ℕ} (hL : 1 ≤ L) :
    2 * secondDiff (fun k => ((graph a).copyCount (pathGraph (k + 1)) : ℤ)) L =
      secondProfile (armLengths a).card (armMultiplicity (armLengths a)) L := by
  let P (k : ℕ) : ℤ := ((graph a).copyCount (pathGraph (k + 1)) : ℤ)
  have hE (k : ℕ) (hk : 1 ≤ k) :
      2 * P k = ((∑ i : ι, (sameArmCount (a i) k : ℤ)) +
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (crossArmCount (a i) (a j) k : ℤ)) := by
    have ht := two_mul_copyCount_pathGraph (graph a) (graph_isTree a) hk
    rw [card_endpointPairs_spider a hk] at ht
    have ht' : (2 * (graph a).copyCount (pathGraph (k + 1)) : ℤ) =
        ((∑ i : ι, sameArmCount (a i) k +
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i, crossArmCount (a i) (a j) k : ℕ) : ℤ) :=
      congrArg Nat.cast ht
    push_cast at ht'
    exact ht'
  have h2P : 2 * secondDiff P L =
      secondDiff (fun k =>
        (∑ i : ι, (sameArmCount (a i) k : ℤ)) +
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (crossArmCount (a i) (a j) k : ℤ)) L := by
    unfold secondDiff
    have e0 := hE L hL
    have e1 := hE (L + 1) (by omega)
    have e2 := hE (L + 2) (by omega)
    linarith
  rw [h2P]
  have hlin :
      secondDiff (fun k =>
        (∑ i : ι, (sameArmCount (a i) k : ℤ)) +
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (crossArmCount (a i) (a j) k : ℤ)) L =
        (∑ i : ι, secondDiff (fun k => (sameArmCount (a i) k : ℤ)) L) +
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          secondDiff (fun k => (crossArmCount (a i) (a j) k : ℤ)) L := by
    unfold secondDiff
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hmul1 : 2 * (∑ i : ι, (sameArmCount (a i) (L + 1) : ℤ)) =
        ∑ i : ι, 2 * (sameArmCount (a i) (L + 1) : ℤ) := Finset.mul_sum ..
    have hmul2 : 2 * (∑ i : ι, ∑ j ∈ Finset.univ.erase i, (crossArmCount (a i) (a j) (L + 1) : ℤ)) =
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, 2 * (crossArmCount (a i) (a j) (L + 1) : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
    linarith
  rw [hlin]
  simp_rw [secondDiff_sameArm _ hL, secondDiff_crossArm _ _ hL]
  have hsame :
      (∑ i : ι, (if a i = L then (2 : ℤ) else 0)) =
        2 * armMultiplicity (armLengths a) L := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    unfold armMultiplicity
    rw [armLengths_count, Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm]
  have hcross1 := sum_erase_count_eq a L
  have hcross2 := sum_erase_count_eq_snd a L
  have hsplit :
      (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        (-(if a i = L then (1 : ℤ) else 0) - (if a j = L then 1 else 0) +
          (if a i + a j = L then 1 else 0))) =
        -(∑ i : ι, ∑ j ∈ Finset.univ.erase i, (if a i = L then (1 : ℤ) else 0)) -
         (∑ i : ι, ∑ j ∈ Finset.univ.erase i, (if a j = L then (1 : ℤ) else 0)) +
         (∑ i : ι, ∑ j ∈ Finset.univ.erase i, (if a i + a j = L then (1 : ℤ) else 0)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hsplit, hsame, hcross1, hcross2, sum_cross_eq_pairNumerator a ha hL]
  unfold secondProfile
  ring

theorem spider_copyCount_path2 {ι : Type*} [Fintype ι] (a : ι → ℕ) :
    2 * (graph a).copyCount (pathGraph 2) = 2 * (Fintype.card (Vertex a) - 1) := by
  rw [two_mul_copyCount_pathGraph (graph a) (graph_isTree a) le_rfl,
    card_endpointPairs_spider a le_rfl]
  have hc : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, crossArmCount (a i) (a j) 1 = 0 := by
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    unfold crossArmCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _
    omega
  rw [hc, add_zero]
  unfold sameArmCount
  simp only [Nat.add_sub_cancel, ← Finset.mul_sum]
  rw [graph_card a]
  omega

theorem spider_copyCount_path3 {ι : Type*} [Fintype ι] (a : ι → ℕ) (ha : ∀ i, 0 < a i) :
    2 * (graph a).copyCount (pathGraph 3) =
      2 * ((Fintype.card (Vertex a) - 1) - Fintype.card ι) +
        Fintype.card ι * (Fintype.card ι - 1) := by
  rw [two_mul_copyCount_pathGraph (graph a) (graph_isTree a) (by omega),
    card_endpointPairs_spider a (by omega)]
  have hsame : ∑ i : ι, sameArmCount (a i) 2 = 2 * ((Fintype.card (Vertex a) - 1) - Fintype.card ι) := by
    unfold sameArmCount
    rw [← Finset.mul_sum]
    congr 1
    have h1 : ∑ i : ι, (a i + 1 - 2) = ∑ i : ι, (a i - 1) := by
      refine Finset.sum_congr rfl fun i _ => by omega
    rw [h1]
    have h2 : (∑ i : ι, (a i - 1)) + Fintype.card ι = ∑ i : ι, a i := by
      calc
        (∑ i : ι, (a i - 1)) + Fintype.card ι
            = ∑ i : ι, ((a i - 1) + 1) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
        _ = ∑ i : ι, a i := Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (ha i)
    rw [graph_card a]
    omega
  have hcross : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, crossArmCount (a i) (a j) 2 =
      Fintype.card ι * (Fintype.card ι - 1) := by
    have hterm (i j : ι) : crossArmCount (a i) (a j) 2 = 1 := by
      unfold crossArmCount
      have hset : (Finset.range (a i) ×ˢ Finset.range (a j)).filter (fun p => p.1 + p.2 + 2 = 2) =
          {(0, 0)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
          Prod.ext_iff]
        have hi := ha i; have hj := ha j
        omega
      rw [hset, Finset.card_singleton]
    simp_rw [hterm, Finset.sum_const, smul_eq_mul, mul_one]
    have hinner (i : ι) : (Finset.univ.erase i).card = Fintype.card ι - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    simp_rw [hinner, Finset.sum_const, smul_eq_mul, Finset.card_univ]
  rw [hsame, hcross]

theorem path_copyCount_eq_of_prefix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℕ) (b : κ → ℕ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hcard_arms : Fintype.card ι = Fintype.card κ)
    (hcard_verts : Fintype.card (Vertex a) = Fintype.card (Vertex b))
    {L : ℕ} (_hL : 1 ≤ L)
    (hprefix : ∀ j < L, (armLengths a).count j = (armLengths b).count j) :
    ∀ k, 1 ≤ k → k ≤ L + 1 →
      (graph a).copyCount (pathGraph (k + 1)) = (graph b).copyCount (pathGraph (k + 1)) := by
  intro k hk1 hk2
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases eq_or_lt_of_le hk1 with rfl | hk_gt1
    · have h1 := spider_copyCount_path2 a
      have h2 := spider_copyCount_path2 b
      rw [hcard_verts] at h1
      have hgoal : 2 * (graph a).copyCount (pathGraph 2) = 2 * (graph b).copyCount (pathGraph 2) :=
        h1.trans h2.symm
      exact Nat.eq_of_mul_eq_mul_left (by omega) hgoal
    · rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk_gt2
      · have h1 := spider_copyCount_path3 a ha
        have h2 := spider_copyCount_path3 b hb
        rw [hcard_verts, hcard_arms] at h1
        have hgoal : 2 * (graph a).copyCount (pathGraph 3) = 2 * (graph b).copyCount (pathGraph 3) :=
          h1.trans h2.symm
        exact Nat.eq_of_mul_eq_mul_left (by omega) hgoal
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        have hm1 : 1 ≤ m := by omega
        have hmL : m < L := by omega
        have h1 := ih m (by omega) hm1 (by omega)
        have h2 := ih (m + 1) (by omega) (by omega) (by omega)
        have hdA := spider_path_secondDiff a ha hm1
        have hdB := spider_path_secondDiff b hb hm1
        have hprof :
            secondProfile (armLengths a).card (armMultiplicity (armLengths a)) m =
              secondProfile (armLengths b).card (armMultiplicity (armLengths b)) m := by
          unfold secondProfile
          have hcard : (armLengths a).card = (armLengths b).card := by
            simp [armLengths, hcard_arms]
          rw [hcard, pairNumerator_eq_of_prefix hm1 (fun j hj => by
            unfold armMultiplicity; exact congrArg Nat.cast (hprefix j (hj.trans hmL)))]
          have hcountm : armMultiplicity (armLengths a) m = armMultiplicity (armLengths b) m := by
            unfold armMultiplicity; exact congrArg Nat.cast (hprefix m hmL)
          rw [hcountm]
          rfl
        rw [← hdA, ← hdB] at hprof
        unfold secondDiff at hprof
        dsimp only at hprof
        have h1' : ((graph a).copyCount (pathGraph (m + 1)) : ℤ) =
            (graph b).copyCount (pathGraph (m + 1)) := congrArg Nat.cast h1
        have h2' : ((graph a).copyCount (pathGraph (m + 1 + 1)) : ℤ) =
            (graph b).copyCount (pathGraph (m + 1 + 1)) := congrArg Nat.cast h2
        have h3' : ((graph a).copyCount (pathGraph (m + 2 + 1)) : ℤ) =
            (graph b).copyCount (pathGraph (m + 2 + 1)) := by linarith
        exact_mod_cast h3'

theorem path_copyCount_ne_at_first_diff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℕ) (b : κ → ℕ) (hd : 3 ≤ Fintype.card ι)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hcard_arms : Fintype.card ι = Fintype.card κ)
    (hcard_verts : Fintype.card (Vertex a) = Fintype.card (Vertex b))
    {L : ℕ} (hL : 1 ≤ L)
    (hprefix : ∀ j < L, (armLengths a).count j = (armLengths b).count j)
    (hne : (armLengths a).count L ≠ (armLengths b).count L) :
    (graph a).copyCount (pathGraph (L + 3)) ≠ (graph b).copyCount (pathGraph (L + 3)) := by
  intro heq
  have h1 := path_copyCount_eq_of_prefix a b ha hb hcard_arms hcard_verts hL hprefix L hL (by omega)
  have h2 := path_copyCount_eq_of_prefix a b ha hb hcard_arms hcard_verts hL hprefix (L + 1)
    (by omega) le_rfl
  have hdA := spider_path_secondDiff a ha hL
  have hdB := spider_path_secondDiff b hb hL
  have hcard : (armLengths a).card = (armLengths b).card := by simp [armLengths, hcard_arms]
  have hdiff :
      secondProfile (armLengths a).card (armMultiplicity (armLengths a)) L =
        secondProfile (armLengths b).card (armMultiplicity (armLengths b)) L := by
    rw [← hdA, ← hdB]
    unfold secondDiff
    dsimp only
    have hL2 : (graph a).copyCount (pathGraph (L + 2 + 1)) =
        (graph b).copyCount (pathGraph (L + 2 + 1)) := heq
    rw [h1, h2, hL2]
  rw [← hcard] at hdiff
  exact secondProfile_ne_of_first_difference (by simp [armLengths, hd]) hL
    (fun j hj => by unfold armMultiplicity; exact congrArg Nat.cast (hprefix j hj))
    (by unfold armMultiplicity; exact_mod_cast hne) hdiff

end SecondDiffIdentity

section SubgraphClassification

private theorem exists_boundary_edge_of_walk {W : Type*} {T : SimpleGraph W}
    (s : Set W) {a b : W} (q : T.Walk a b) (ha : a ∈ s) (hb : b ∉ s) :
    ∃ z ∈ s, ∃ y ∉ s, T.Adj z y := by
  induction q with
  | nil => exact absurd ha hb
  | @cons x z w hxz q' ih =>
    by_cases hz : z ∈ s
    · exact ih hz hb
    · exact ⟨x, ha, z, hz, hxz⟩

private theorem exists_two_neighbors_of_mem_isPath {W : Type*} {T : SimpleGraph W}
    {a b z : W} {p : T.Walk a b} (hp : p.IsPath) (hz : z ∈ p.support)
    (hza : z ≠ a) (hzb : z ≠ b) :
    ∃ x₁ ∈ p.support, ∃ x₂ ∈ p.support, x₁ ≠ x₂ ∧ T.Adj z x₁ ∧ T.Adj z x₂ := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact absurd hz hza
  | @cons u v w huv p' ih =>
    obtain ⟨hp', hu_not⟩ := (Walk.cons_isPath_iff huv p').mp hp
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact absurd rfl hza
    · by_cases hzv : z = v
      · subst hzv
        cases p' with
        | nil => exact absurd rfl hzb
        | @cons _ c _ hvc p'' =>
          have hc_mem : c ∈ (Walk.cons hvc p'').support := by simp
          have huc : u ≠ c := fun h => hu_not (h ▸ hc_mem)
          refine ⟨u, Walk.start_mem_support _, c, List.mem_cons_of_mem u hc_mem, huc, huv.symm, hvc⟩
      · obtain ⟨x₁, hx1, x₂, hx2, hne, ha1, ha2⟩ := ih hp' hz' hzv hzb
        exact ⟨x₁, List.mem_cons_of_mem u hx1, x₂, List.mem_cons_of_mem u hx2, hne, ha1, ha2⟩

private theorem card_edgeFin_eq_natCard {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (edgeFin G).card = Nat.card G.edgeSet := by
  rw [edgeFin, Set.toFinset_card]
  exact (Nat.card_eq_fintype_card).symm

/-- Every finite tree with all vertex degrees at most 2 is isomorphic to a path graph. -/
theorem isTree_of_deg_le_two_iso_pathGraph {W : Type*} [Fintype W] [Nonempty W]
    (T : SimpleGraph W) (hT : T.IsTree) (hdeg : ∀ v : W, T.degree v ≤ 2) :
    Nonempty (pathGraph (Fintype.card W) ≃g T) := by
  classical
  let lengths : Finset ℕ := (Finset.range (Fintype.card W)).filter fun m =>
    ∃ (u v : W) (p : T.Walk u v), p.IsPath ∧ p.length = m
  have h0 : 0 ∈ lengths := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr Fintype.card_pos, ?_⟩
    let u := Classical.arbitrary W
    exact ⟨u, u, .nil, Walk.IsPath.nil, rfl⟩
  let m := lengths.max' ⟨0, h0⟩
  have hm_mem : m ∈ lengths := Finset.max'_mem lengths ⟨0, h0⟩
  obtain ⟨u, v, p, hp, hlen⟩ := (Finset.mem_filter.mp hm_mem).2
  have hmax : ∀ (u' v' : W) (q : T.Walk u' v'), q.IsPath → q.length ≤ p.length := by
    intro u' v' q hq
    have hmem : q.length ∈ lengths :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq.length_lt, u', v', q, hq, rfl⟩
    exact hlen ▸ Finset.le_max' lengths q.length hmem
  have hall : ∀ x : W, x ∈ p.support := by
    by_contra! hnot
    obtain ⟨x, hx⟩ := hnot
    obtain ⟨q, _, _⟩ := hT.existsUnique_path u x
    obtain ⟨z, hz, y, hy, hzy⟩ :=
      exists_boundary_edge_of_walk {w | w ∈ p.support} q (Walk.start_mem_support p) hx
    by_cases hzu : z = u
    · subst hzu
      have hp' : (Walk.cons hzy.symm p).IsPath :=
        (Walk.cons_isPath_iff hzy.symm p).mpr ⟨hp, hy⟩
      have hle := hmax y v (Walk.cons hzy.symm p) hp'
      rw [Walk.length_cons] at hle
      omega
    · by_cases hzv : z = v
      · subst hzv
        have hp' : (p.concat hzy).IsPath := hp.concat hy hzy
        have hle := hmax u y (p.concat hzy) hp'
        rw [Walk.length_concat] at hle
        omega
      · obtain ⟨x₁, hx1, x₂, hx2, hx12, ha1, ha2⟩ :=
          exists_two_neighbors_of_mem_isPath hp hz hzu hzv
        have hy1 : y ≠ x₁ := fun h => hy (h ▸ hx1)
        have hy2 : y ≠ x₂ := fun h => hy (h ▸ hx2)
        have hsub : ({x₁, x₂, y} : Finset W) ⊆ T.neighborFinset z := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [mem_neighborFinset]
          rcases hw with rfl | rfl | rfl
          · exact ha1
          · exact ha2
          · exact hzy
        have hc3 : ({x₁, x₂, y} : Finset W).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hy2.symm]
          · simp [hx12, hy1.symm]
        have hle := (Finset.card_le_card hsub).trans (by rfl : (T.neighborFinset z).card ≤ T.degree z)
        have hdz := hdeg z
        omega
  have hcardW : p.length + 1 = Fintype.card W := by
    have hfull : p.support.toFinset = Finset.univ :=
      Finset.eq_univ_of_forall fun x => List.mem_toFinset.mpr (hall x)
    have hc := congrArg Finset.card hfull
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, Finset.card_univ] at hc
    exact hc
  let f := hp.pathGraphCopy
  have hcardE_path : (edgeFin (pathGraph (p.length + 1))).card = p.length := by
    have h1 : (edgeFin (pathGraph (p.length + 1))).card =
        Nat.card (pathGraph (p.length + 1)).edgeSet := by
      rw [edgeFin, Set.toFinset_card]
      convert Nat.card_eq_fintype_card.symm
    have hc := (isTree_iff_connected_and_card.mp (pathGraph_isTree_succ p.length)).2
    have hfin : Nat.card (Fin (p.length + 1)) = p.length + 1 := by simp
    omega
  have hcardE_T : (edgeFin T).card = p.length := by
    have h1 : (edgeFin T).card = Nat.card T.edgeSet := card_edgeFin_eq_natCard T
    have hc := (isTree_iff_connected_and_card.mp hT).2
    have hW : Nat.card W = Fintype.card W := Nat.card_eq_fintype_card
    omega
  rw [← hcardW]
  exact ⟨isoOfInjectiveHomCardEdge f.toHom f.injective
    (by simpa using hcardW) (hcardE_path.trans hcardE_T.symm)⟩

end SubgraphClassification

section SpectralReconstruction

private theorem copyCount_eq_of_target_iso {V W X : Type*} [Fintype V] [Fintype W] [Fintype X]
    {G : SimpleGraph V} {H : SimpleGraph W} (i : G ≃g H) (T : SimpleGraph X) :
    G.copyCount T = H.copyCount T := by
  classical
  apply copyCount_eq_of_labelledCopyCount_eq
  unfold SimpleGraph.labelledCopyCount
  exact Fintype.card_congr
    { toFun := fun f => i.toCopy.comp f
      invFun := fun f => i.symm.toCopy.comp f
      left_inv := fun f => Copy.ext fun x => i.symm_apply_apply (f x)
      right_inv := fun f => Copy.ext fun x => i.apply_symm_apply (f x) }

private noncomputable def isoActiveGraphMap {V W : Type*} {T : SimpleGraph V}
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

private theorem wordMoment_map_equiv {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (e : V ≃ W) (m : ℕ) :
    wordMoment (G.map e.toEmbedding) m = wordMoment G m := by
  classical
  unfold wordMoment
  refine Finset.card_bij (fun w _ => w.map (Sym2.map e.symm.toEmbedding)) ?_ ?_ ?_
  · intro w hw
    simp only [identityWords, Finset.mem_filter, mem_wordsOfLen] at hw ⊢
    refine ⟨⟨by simp [hw.1.1], fun d hd => ?_⟩, ?_⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hd
      have hu' := mem_edgeFin.mp (hw.1.2 u hu)
      rw [SimpleGraph.edgeSet_map] at hu'
      obtain ⟨x, hx, hxu⟩ := hu'
      have hsym : Sym2.map e.symm.toEmbedding u = x := by
        rw [← hxu]
        induction x using Sym2.ind with
        | _ a b => simp
      rw [hsym]
      exact mem_edgeFin.mpr hx
    · rw [wordProd_map_embedding_eq_one_iff]
      exact hw.2
  · intro w1 _ w2 _ h
    exact List.map_injective_iff.mpr e.symm.toEmbedding.sym2Map.injective h
  · intro w hw
    simp only [identityWords, Finset.mem_filter, mem_wordsOfLen] at hw ⊢
    refine ⟨w.map (Sym2.map e.toEmbedding), ⟨⟨by simp [hw.1.1], fun d hd => ?_⟩, ?_⟩, ?_⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hd
      have hu' : Sym2.map e.toEmbedding u ∈ (G.map e.toEmbedding).edgeSet := by
        rw [SimpleGraph.edgeSet_map]
        exact ⟨u, mem_edgeFin.mp (hw.1.2 u hu), rfl⟩
      exact mem_edgeFin.mpr hu'
    · rw [wordProd_map_embedding_eq_one_iff]
      exact hw.2
    · rw [List.map_map]
      have hcomp : (Sym2.map e.symm.toEmbedding ∘ Sym2.map e.toEmbedding) = id := by
        ext x
        induction x using Sym2.ind with
        | _ a b => simp
      rw [hcomp, List.map_id]

/-- Theorem 3.4 (Full spectral reconstruction of spiders):
Two `d`-spiders (`d ≥ 3`) with positive arm lengths, equal vertex count, and equal
transposition Cayley spectra are isomorphic. -/
theorem spider_iso_of_cayleySpectrum_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℕ) (b : κ → ℕ) (hd : 3 ≤ Fintype.card ι)
    (hcard_arms : Fintype.card ι = Fintype.card κ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hcard_verts : Fintype.card (Vertex a) = Fintype.card (Vertex b))
    (hs : cayleySpectrum (graph a) = cayleySpectrum (graph b)) :
    Nonempty (graph a ≃g graph b) := by
  classical
  apply graph_iso_of_armLengths_eq
  by_contra hne_arms
  have hne_count : ∃ L : ℕ, (armLengths a).count L ≠ (armLengths b).count L := by
    by_contra! hall
    exact hne_arms (Multiset.ext.mpr hall)
  let L := Nat.find hne_count
  have hL_ne : (armLengths a).count L ≠ (armLengths b).count L := Nat.find_spec hne_count
  have hL_prefix : ∀ j < L, (armLengths a).count j = (armLengths b).count j := by
    intro j hj
    by_contra hne
    exact Nat.find_min hne_count hj hne
  have h0a : 0 ∉ armLengths a := by
    simp only [armLengths, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, not_exists]
    intro i hi
    exact absurd hi (ha i).ne'
  have h0b : 0 ∉ armLengths b := by
    simp only [armLengths, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, not_exists]
    intro j hj
    exact absurd hj (hb j).ne'
  have hL_pos : 1 ≤ L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    rw [hL0, Multiset.count_eq_zero_of_notMem h0a, Multiset.count_eq_zero_of_notMem h0b] at hL_ne
    exact hL_ne rfl
  have hpath_ne := path_copyCount_ne_at_first_diff a b hd ha hb hcard_arms hcard_verts
    hL_pos hL_prefix hL_ne
  let eV : Vertex b ≃ Vertex a := Fintype.equivOfCardEq hcard_verts.symm
  let H : SimpleGraph (Vertex a) := (graph b).map eV.toEmbedding
  let iH : graph b ≃g H :=
    { toEquiv := eV
      map_rel_iff' := fun {u v} => by
        change ((graph b).map eV.toEmbedding).Adj (eV u) (eV v) ↔ (graph b).Adj u v
        rw [SimpleGraph.map_adj]
        constructor
        · rintro ⟨x, y, hxy, hx, hy⟩
          simpa [eV.injective hx, eV.injective hy] using hxy
        · exact fun hxy => ⟨u, v, hxy, rfl, rfl⟩ }
  have hH_isTree : H.IsTree := by
    have ht := graph_isTree b
    refine ⟨?_, ?_⟩
    · exact ⟨fun u v => by
        obtain ⟨w⟩ := ht.connected (eV.symm u) (eV.symm v)
        exact ⟨(w.map iH.toHom).copy (eV.apply_symm_apply u) (eV.apply_symm_apply v)⟩⟩
    · exact ht.isAcyclic.comap iH.symm.toHom iH.symm.injective
  have hcum : cayleyCumulant (graph a) (2 * (L + 2)) = cayleyCumulant H (2 * (L + 2)) := by
    have hc1 := cayleyCumulant_eq_of_cayleySpectrum_eq hcard_verts hs (2 * (L + 2))
    have hc2 : cayleyCumulant (graph b) (2 * (L + 2)) = cayleyCumulant H (2 * (L + 2)) := by
      unfold cayleyCumulant
      rw [momentColorPolynomial_eq_sum_partitions, momentColorPolynomial_eq_sum_partitions]
      simp_rw [show ∀ m, wordMoment H m = wordMoment (graph b) m from
        fun m => wordMoment_map_equiv (graph b) eV m]
    exact hc1.trans hc2
  have hex : pathGraph (L + 3) ⊑ graph a ∨ pathGraph (L + 3) ⊑ H := by
    by_cases hpos : 0 < (graph a).copyCount (pathGraph (L + 3))
    · exact Or.inl (SimpleGraph.copyCount_pos.mp hpos)
    · have hpos2 : 0 < (graph b).copyCount (pathGraph (L + 3)) := by omega
      rw [copyCount_eq_of_target_iso iH (pathGraph (L + 3))] at hpos2
      exact Or.inr (SimpleGraph.copyCount_pos.mp hpos2)
  have hf_exists : Nonempty (Fin (L + 3) ↪ Vertex a) := by
    rcases hex with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · exact ⟨f.toEmbedding⟩
    · exact ⟨f.toEmbedding⟩
  obtain ⟨f⟩ := hf_exists
  have hsupp_path : (pathGraph (L + 3)).support = Set.univ := by
    have htr := (pathGraph_isTree_succ (L + 2)).connected
    exact htr.preconnected.support_eq_univ
  let J := (pathGraph (L + 3)).map f
  let iJ : pathGraph (L + 3) ≃g activeGraph J := isoActiveGraphMap hsupp_path f
  have he_card : (pathGraph (L + 3)).edgeFinset.card = L + 2 := by
    have ht := pathGraph_isTree_succ (L + 2)
    have hc := (isTree_iff_connected_and_card.mp ht).2
    change Nat.card (pathGraph (L + 3)).edgeSet + 1 = Nat.card (Fin (L + 3)) at hc
    have hfin : Nat.card (Fin (L + 3)) = L + 3 := by simp
    have hce : (pathGraph (L + 3)).edgeFinset.card = Nat.card (pathGraph (L + 3)).edgeSet := by
      rw [SimpleGraph.edgeFinset, Set.toFinset_card]
      convert Nat.card_eq_fintype_card.symm
    omega
  have hJ_weight : shapeWeight (2 * (L + 2)) (shape J) ≠ 0 := by
    have he1 : 1 ≤ (pathGraph (L + 3)).edgeFinset.card := by omega
    have hw := tree_shapeWeight_ne_zero J (pathGraph (L + 3)) iJ (pathGraph_isTree_succ (L + 2))
      (by convert he1)
    have heq : 2 * (L + 2) = 2 * (@SimpleGraph.edgeFinset _ (pathGraph (L + 3))
        (@SimpleGraph.fintypeEdgeSet _ _ _ (Classical.decRel _))).card := by
      congr 1
      convert he_card.symm
    rw [heq]
    exact hw
  have hrest : ∀ σ : SupportShape (Vertex a), σ ≠ shape J →
      shapeWeight (2 * (L + 2)) σ = 0 ∨ shapeCopies (graph a) σ = shapeCopies H σ := by
    intro σ hne
    induction σ using Quotient.inductionOn with
    | _ F =>
      let T := activeGraph F
      simp only [shapeWeight, shapeCopies, Quotient.lift_mk]
      change supportCumulant T (2 * (L + 2)) = 0 ∨ (graph a).copyCount T = H.copyCount T
      by_cases hpre : T.Preconnected
      swap
      · exact Or.inl (supportCumulant_eq_zero_of_not_preconnected T hpre (activeGraph_support_univ F) _)
      by_cases hN : Nonempty F.support
      swap
      · have : IsEmpty F.support := not_nonempty_iff.mp hN
        exact Or.inr (by rw [SimpleGraph.copyCount_of_isEmpty, SimpleGraph.copyCount_of_isEmpty])
      have : Nonempty F.support := hN
      have hconn : T.Connected := ⟨hpre⟩
      by_cases hsmall : Fintype.card F.support ≤ L + 3
      swap
      · refine Or.inl ?_
        unfold supportCumulant
        rw [supportColorPolynomial_eq_zero_of_connected_length_lt hconn (by omega),
          Polynomial.coeff_zero]
      by_cases hC : T ⊑ graph a ∨ T ⊑ H
      swap
      · exact Or.inr (by
          rw [SimpleGraph.copyCount_eq_zero.mpr (fun h => hC (Or.inl h)),
            SimpleGraph.copyCount_eq_zero.mpr (fun h => hC (Or.inr h))])
      have hT_isTree : T.IsTree := by
        refine ⟨hconn, ?_⟩
        rcases hC with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩
        · exact (graph_isTree a).isAcyclic.comap g.toHom g.injective
        · exact hH_isTree.isAcyclic.comap g.toHom g.injective
      by_cases hbranch : ∃ u : F.support, 3 ≤ T.degree u
      · refine Or.inr ?_
        rw [← copyCount_eq_of_target_iso iH T]
        have hc_eq : (armLengths a).card = (armLengths b).card := by simp [armLengths, hcard_arms]
        exact branching_copyCount_eq_of_prefix a b L T hconn hbranch hsmall hc_eq hL_prefix
      · push Not at hbranch
        have hdeg : ∀ u : F.support, T.degree u ≤ 2 := fun u => Nat.lt_succ_iff.mp (hbranch u)
        obtain ⟨iT⟩ := isTree_of_deg_le_two_iso_pathGraph T hT_isTree hdeg
        have h2 : 2 ≤ Fintype.card F.support := by
          obtain ⟨x⟩ := hN
          have hx : x ∈ T.support := by
            change x ∈ (activeGraph F).support
            rw [activeGraph_support_univ]
            trivial
          obtain ⟨y, hxy⟩ := T.mem_support.mp hx
          have hne_xy : x ≠ y := hxy.ne
          exact Fintype.one_lt_card_iff.mpr ⟨x, y, hne_xy⟩
        rcases eq_or_lt_of_le hsmall with heq_card | hlt_card
        · have iTL : pathGraph (L + 3) ≃g T := heq_card ▸ iT
          exact False.elim (hne (Quotient.sound ⟨iJ.comp iTL.symm⟩))
        · obtain ⟨k, hk_eq⟩ : ∃ k, Fintype.card F.support = k + 1 := ⟨Fintype.card F.support - 1, by omega⟩
          have hk1 : 1 ≤ k := by omega
          have hk2 : k ≤ L + 1 := by omega
          have iTk : pathGraph (k + 1) ≃g T := hk_eq ▸ iT
          refine Or.inr ?_
          rw [← copyCount_eq_of_target_iso iH T,
            ← copyCount_eq_of_source_iso (graph a) iTk,
            ← copyCount_eq_of_source_iso (graph b) iTk]
          exact path_copyCount_eq_of_prefix a b ha hb hcard_arms hcard_verts hL_pos hL_prefix k hk1 hk2
  have hcopies := shapeCopies_eq_of_single_weighted_difference (shape J) hJ_weight hrest hcum
  simp only [shape, shapeCopies, Quotient.lift_mk] at hcopies
  rw [← copyCount_eq_of_source_iso (graph a) iJ, ← copyCount_eq_of_source_iso H iJ,
    ← copyCount_eq_of_target_iso iH (pathGraph (L + 3))] at hcopies
  exact hpath_ne hcopies

end SpectralReconstruction

end Math22.P05.Spider
