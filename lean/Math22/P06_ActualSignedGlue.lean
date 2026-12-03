import Math22.P06_SignedGlueArithmetic

/-!
Step 4 of Theorem 2.1: actual (not merely symbolic) central gluing
of the positive and negative integer-multiplicity graph families.
-/

namespace Math22.P06.ActualSignedGlue
open Math22.P06.HeterogeneousWedge

universe u v
variable {I : Type u} [Fintype I] (W : I → Type v)
  [∀ i, Fintype (W i)] (H : ∀ i, SimpleGraph (W i))
  (root : ∀ i, W i) (z : I → ℤ)

abbrev PositiveIndex (z : I → ℤ) := Σ i : I, Fin (positiveMultiplicity z i)
abbrev NegativeIndex (z : I → ℤ) := Σ i : I, Fin (negativeMultiplicity z i)

def positiveGraph :
    SimpleGraph (HeterogeneousWedge.Vertex
      (fun p : PositiveIndex z => W p.1) (fun p => root p.1)) :=
  HeterogeneousWedge.graph (fun p : PositiveIndex z => H p.1)
    (fun p => root p.1)

def negativeGraph :
    SimpleGraph (HeterogeneousWedge.Vertex
      (fun p : NegativeIndex z => W p.1) (fun p => root p.1)) :=
  HeterogeneousWedge.graph (fun p : NegativeIndex z => H p.1)
    (fun p => root p.1)

theorem positiveGraph_connected
    (hconn : ∀ i, (H i).Connected) :
    (positiveGraph W H root z).Connected :=
  HeterogeneousWedge.connected _ _ (fun p => hconn p.1)

theorem negativeGraph_connected
    (hconn : ∀ i, (H i).Connected) :
    (negativeGraph W H root z).Connected :=
  HeterogeneousWedge.connected _ _ (fun p => hconn p.1)

theorem positiveOrder :
    Nat.card (HeterogeneousWedge.Vertex
      (fun p : PositiveIndex z => W p.1) (fun p => root p.1)) =
    1 + ∑ i : I, positiveMultiplicity z i * (Fintype.card (W i) - 1) := by
  classical
  rw [HeterogeneousWedge.vertexCard (fun p : PositiveIndex z => (⊥ : SimpleGraph (W p.1)))
    (fun p => root p.1)]
  simp only [Fintype.sum_sigma]
  have hinner (i : I) :
      (∑ _j : Fin (positiveMultiplicity z i), (Fintype.card (W i) - 1)) =
        positiveMultiplicity z i * (Fintype.card (W i) - 1) := by
    have hh := Finset.sum_const_nat (s := (Finset.univ : Finset (Fin (positiveMultiplicity z i))))
      (f := fun _ : Fin (positiveMultiplicity z i) => Fintype.card (W i) - 1)
      (m := Fintype.card (W i) - 1) (by intro _ _; rfl)
    simpa using hh
  simp_rw [hinner]

theorem negativeOrder :
    Nat.card (HeterogeneousWedge.Vertex
      (fun p : NegativeIndex z => W p.1) (fun p => root p.1)) =
    1 + ∑ i : I, negativeMultiplicity z i * (Fintype.card (W i) - 1) := by
  exact positiveOrder W root (fun i => -z i)

/-- The two *actual connected graphs* obtained from the positive and
negative integral families have the same number of vertices. -/
theorem equalOrder
    (hmass : ∑ i : I, z i = 0)
    (hsize : ∑ i : I, z i * (Fintype.card (W i) : ℤ) = 0) :
    Nat.card (HeterogeneousWedge.Vertex
      (fun p : PositiveIndex z => W p.1) (fun p => root p.1)) =
    Nat.card (HeterogeneousWedge.Vertex
      (fun p : NegativeIndex z => W p.1) (fun p => root p.1)) := by
  rw [positiveOrder W root z, negativeOrder W root z]
  have hpos (i : I) : 1 ≤ Fintype.card (W i) := by
    letI : Nonempty (W i) := ⟨root i⟩
    exact Fintype.card_pos
  exact signedGlue_equal_order_from_invariants z
    (fun i => Fintype.card (W i)) hpos hmass hsize

end Math22.P06.ActualSignedGlue
