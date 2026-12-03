import Math22.P06_CumulantLinearBridge

/-!
Prime-order graphs on a *common* type `Fin p`, carrying explicit
isomorphisms from the heterogeneous glued constructions. This is the
last purely vertex-type normalization required by Theorem 2.1.
It does not assert equality of cumulants or inequality of p₂.
-/

namespace Math22.P06
open PrimePaddedGlue

universe u
variable {I : Type u} [Fintype I] (W : I → Type)
  [∀ i, Fintype (W i)] (K : ∀ i, SimpleGraph (W i))
  (root : ∀ i, W i) (z : I → ℤ)

theorem exists_prime_order_graphs_over_fin
    (hconn : ∀ i, (K i).Connected)
    (hmass : ∑ i : I, z i = 0)
    (hsize : ∑ i : I, z i * (Fintype.card (W i) : ℤ) = 0)
    (R : ℕ) :
    ∃ (p q : ℕ), p.Prime ∧ 2 * R + 2 ≤ q ∧
      ∃ (G H : SimpleGraph (Fin p)),
        G.Connected ∧ H.Connected ∧
        Nonempty (positivePaddedGraph W K root z q ≃g G) ∧
        Nonempty (negativePaddedGraph W K root z q ≃g H) := by
  obtain ⟨p,q,hp,hq,hcp,hcn,hvp,hvn⟩ :=
    exists_connected_prime_order_pair W K root z hconn hmass hsize R
  classical
  letI : ∀ j : Option (ActualSignedGlue.PositiveIndex z),
      Fintype (positiveTailType W z q j) := by
    intro j
    cases j <;> dsimp [positiveTailType] <;> infer_instance
  letI : ∀ j : Option (ActualSignedGlue.NegativeIndex z),
      Fintype (negativeTailType W z q j) := by
    intro j
    cases j <;> dsimp [negativeTailType] <;> infer_instance
  letI : Fintype (HeterogeneousWedge.Vertex
      (positiveTailType W z q) (positiveTailRoot W root z q)) := inferInstance
  letI : Fintype (HeterogeneousWedge.Vertex
      (negativeTailType W z q) (negativeTailRoot W root z q)) := inferInstance
  have hcP : Fintype.card (HeterogeneousWedge.Vertex
      (positiveTailType W z q) (positiveTailRoot W root z q)) = p := by
    rw [← Nat.card_eq_fintype_card]
    exact hvp
  have hcN : Fintype.card (HeterogeneousWedge.Vertex
      (negativeTailType W z q) (negativeTailRoot W root z q)) = p := by
    rw [← Nat.card_eq_fintype_card]
    exact hvn
  let G : SimpleGraph (Fin p) :=
    (positivePaddedGraph W K root z q).overFin hcP
  let H : SimpleGraph (Fin p) :=
    (negativePaddedGraph W K root z q).overFin hcN
  let eG : positivePaddedGraph W K root z q ≃g G :=
    (positivePaddedGraph W K root z q).overFinIso hcP
  let eH : negativePaddedGraph W K root z q ≃g H :=
    (negativePaddedGraph W K root z q).overFinIso hcN
  refine ⟨p,q,hp,hq,G,H,?_,?_,⟨eG⟩,⟨eH⟩⟩
  · exact eG.connected_iff.mp hcp
  · exact eH.connected_iff.mp hcn

end Math22.P06
