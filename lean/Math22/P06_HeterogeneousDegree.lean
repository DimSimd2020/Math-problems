import Math22.P06_PrimeOnFin
import Math22.P06_ArithmeticHooks

/-!
Degree preservation away from the glue vertex. This is needed to
turn the signed p₂ invariant of the original graphs into the p₂
invariant of the prime-order glued pair.
-/

namespace Math22.P06.HeterogeneousWedge

universe u v
variable {I : Type u} {W : I → Type v}
  (H : ∀ i, SimpleGraph (W i)) (root : ∀ i, W i)

theorem lift_injective (i : I) : Function.Injective (lift root i) := by
  intro u w heq
  by_cases hu : u = root i
  · by_cases hw : w = root i
    · exact hu.trans hw.symm
    · simp [lift, hu, hw] at heq
  · by_cases hw : w = root i
    · simp [lift, hu, hw] at heq
    · simp only [lift, dite_eq_right hu, dite_eq_right hw, Option.some.injEq,
        Sigma.mk.injEq] at heq
      exact congrArg Subtype.val (eq_of_heq heq.2)

noncomputable def nonrootNeighborMap (i : I)
    (w : {w : W i // w ≠ root i}) :
    (H i).neighborSet w.val →
      (graph H root).neighborSet (some ⟨i,w⟩) :=
  fun t => ⟨lift root i t.val, by
    have hh := (inclHom H root i).map_adj t.property
    change (graph H root).Adj (lift root i w.val) (lift root i t.val) at hh
    simpa [lift, w.property] using hh⟩

theorem nonrootNeighborMap_injective (i : I)
    (w : {w : W i // w ≠ root i}) :
    Function.Injective (nonrootNeighborMap H root i w) := by
  intro p q hpq
  apply Subtype.ext
  exact lift_injective root i (congrArg Subtype.val hpq)

theorem nonrootNeighborMap_surjective (i : I)
    (w : {w : W i // w ≠ root i}) :
    Function.Surjective (nonrootNeighborMap H root i w) := by
  intro ⟨y,hy⟩
  cases y with
  | none =>
    have hwi : (H i).Adj w.val (root i) := hy
    refine ⟨⟨root i,hwi⟩, ?_⟩
    apply Subtype.ext
    simp [nonrootNeighborMap, lift]
  | some p =>
    rcases hy with ⟨j,x,t,hx,ht,hxt⟩
    have hj : i = j := congrArg Sigma.fst hx
    cases hj
    have hxx : w = x := by
      have hh := hx
      simp only [Sigma.mk.inj_iff] at hh
      exact eq_of_heq hh.2
    subst x
    have htt : p = ⟨i,t⟩ := ht
    cases htt
    refine ⟨⟨t.val,hxt⟩, ?_⟩
    apply Subtype.ext
    simp [nonrootNeighborMap, lift, t.property]

noncomputable def nonrootNeighborEquiv (i : I)
    (w : {w : W i // w ≠ root i}) :
    (H i).neighborSet w.val ≃
      (graph H root).neighborSet (some ⟨i,w⟩) :=
  Equiv.ofBijective (nonrootNeighborMap H root i w)
    ⟨nonrootNeighborMap_injective H root i w,
      nonrootNeighborMap_surjective H root i w⟩

theorem nonrootDegree [Fintype I] [∀ i, Fintype (W i)]
    (i : I) (w : {w : W i // w ≠ root i}) :
    Nat.card ((graph H root).neighborSet (some ⟨i,w⟩)) =
      Nat.card ((H i).neighborSet w.val) :=
  (Nat.card_congr (nonrootNeighborEquiv H root i w)).symm


/-- Degree-square sum in terms of actual graph neighbour sets. -/
noncomputable def squareDegreeSum {X : Type*} [Fintype X]
    (G : SimpleGraph X) : ℕ :=
  ∑ x : X, (Nat.card (G.neighborSet x)) ^ 2

/-- All squared-degree contributions away from the glue vertex are
unchanged, including when the component vertex types differ. -/
theorem squareDegreeSum_glue [Fintype I] [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] :
    squareDegreeSum (graph H root) =
      (∑ i : I, Nat.card ((H i).neighborSet (root i))) ^ 2 +
      ∑ i : I, ∑ w : {w : W i // w ≠ root i},
        (Nat.card ((H i).neighborSet w.val)) ^ 2 := by
  classical
  unfold squareDegreeSum
  change (∑ x : Vertex W root,
    (Nat.card ((graph H root).neighborSet x)) ^ 2) = _
  rw [Fintype.sum_option]
  simp only [Fintype.sum_sigma]
  rw [rootDegree H root]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro w _
  rw [nonrootDegree H root i w]


private theorem squareDegreeSum_split_root [Fintype I] [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] (i : I) :
    squareDegreeSum (H i) =
      (Nat.card ((H i).neighborSet (root i))) ^ 2 +
      ∑ w : {w : W i // w ≠ root i},
        (Nat.card ((H i).neighborSet w.val)) ^ 2 := by
  classical
  unfold squareDegreeSum
  let f : W i → ℕ := fun w => (Nat.card ((H i).neighborSet w)) ^ 2
  have hremove : (∑ w ∈ (Finset.univ.erase (root i)), f w) =
      (∑ w : {w : W i // w ≠ root i}, f w.val) := by
    exact Finset.sum_subtype (Finset.univ.erase (root i)) (by
      intro w
      simp) f
  have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (W i)))
    f (Finset.mem_univ (root i))
  change f (root i) + ∑ w ∈ (Finset.univ.erase (root i)), f w =
    ∑ w : W i, f w at hsplit
  rw [← hsplit]
  rw [hremove]

/-- The degree-square invariant of a glued graph differs from the sum of
its components *only* at the common root. This is the exact algebraic
correction used to distinguish the final graphs in Theorem 2.1. -/
theorem squareDegreeSum_glue_correction [Fintype I] [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] :
    squareDegreeSum (graph H root) +
      ∑ i : I, (Nat.card ((H i).neighborSet (root i))) ^ 2 =
      (∑ i : I, squareDegreeSum (H i)) +
        (∑ i : I, Nat.card ((H i).neighborSet (root i))) ^ 2 := by
  rw [squareDegreeSum_glue H root]
  have hsum : (∑ i : I, squareDegreeSum (H i)) =
      (∑ i : I, (Nat.card ((H i).neighborSet (root i))) ^ 2) +
      ∑ i : I, ∑ w : {w : W i // w ≠ root i},
        (Nat.card ((H i).neighborSet w.val)) ^ 2 := by
    simp_rw [squareDegreeSum_split_root H root]
    rw [Finset.sum_add_distrib]
  rw [hsum]
  omega


/-- The neighbour-set definition is exactly the existing Math22
degree-power invariant p₂, not a surrogate graph statistic. -/
theorem squareDegreeSum_eq_degPowerSum_two {X : Type*}
    [Fintype X] [DecidableEq X] (G : SimpleGraph X) :
    squareDegreeSum G = Math22.P06.degPowerSum G 2 := by
  classical
  unfold squareDegreeSum Math22.P06.degPowerSum
  apply Finset.sum_congr rfl
  intro x _
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]

end Math22.P06.HeterogeneousWedge
