import Math22.P06_PaddedP2

namespace Math22.P06

theorem degPowerSum_two_eq_of_iso {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    degPowerSum G 2 = degPowerSum H 2 := by
  classical
  unfold degPowerSum
  rw [← Fintype.sum_equiv e.toEquiv
    (fun x : V => (G.degree x) ^ 2)
    (fun x : W => (H.degree x) ^ 2)]
  intro v
  congr 1
  have hc := Fintype.card_congr (e.mapNeighborSet v)
  exact (G.card_neighborSet_eq_degree v).symm.trans
    (hc.trans (H.card_neighborSet_eq_degree (e v)))


/-- The signed p₂ obstruction survives prime padding and transferring
both finite graphs to the *same* vertex type Fin p. -/
theorem exists_connected_prime_order_p2_distinct
    {I : Type*} [Fintype I] [DecidableEq I]
    (W : I → Type) [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (K : ∀ i, SimpleGraph (W i)) (root : ∀ i, W i)
    (z : I → ℤ)
    (hconn : ∀ i, (K i).Connected)
    (hleaf : ∀ i, Nat.card ((K i).neighborSet (root i)) = 1)
    (hmass : ∑ i : I, z i = 0)
    (hsize : ∑ i : I, z i * (Fintype.card (W i) : ℤ) = 0)
    (hnonzero : (∑ i : I, z i * (degPowerSum (K i) 2 : ℤ)) ≠ 0)
    (R : ℕ) :
    ∃ (p : ℕ), p.Prime ∧
      ∃ (G H : SimpleGraph (Fin p)),
        G.Connected ∧ H.Connected ∧
        degPowerSum G 2 ≠ degPowerSum H 2 := by
  obtain ⟨p, q, hp, _hq, G, H, hcG, hcH, ⟨eG⟩, ⟨eH⟩⟩ :=
    exists_prime_order_graphs_over_fin W K root z hconn hmass hsize R
  classical
  letI : Fintype (HeterogeneousWedge.Vertex
      (PrimePaddedGlue.positiveTailType W z q)
      (PrimePaddedGlue.positiveTailRoot W root z q)) :=
    instPositivePaddedFintype W root z q
  letI : Fintype (HeterogeneousWedge.Vertex
      (PrimePaddedGlue.negativeTailType W z q)
      (PrimePaddedGlue.negativeTailRoot W root z q)) :=
    instNegativePaddedFintype W root z q
  have hdistinct := padded_p2_distinct W K root z hleaf hmass hnonzero q
  have heG := degPowerSum_two_eq_of_iso eG
  have heH := degPowerSum_two_eq_of_iso eH
  refine ⟨p, hp, G, H, hcG, hcH, ?_⟩
  intro heq
  apply hdistinct
  exact heG.trans (heq.trans heH.symm)


/-- The exact signed degree-square difference survives the entire
prime-order construction, not merely its nonvanishing. -/
theorem exists_connected_prime_order_p2_exact
    {I : Type*} [Fintype I] [DecidableEq I]
    (W : I → Type) [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (K : ∀ i, SimpleGraph (W i)) (root : ∀ i, W i)
    (z : I → ℤ)
    (hconn : ∀ i, (K i).Connected)
    (hleaf : ∀ i, Nat.card ((K i).neighborSet (root i)) = 1)
    (hmass : ∑ i : I, z i = 0)
    (hsize : ∑ i : I, z i * (Fintype.card (W i) : ℤ) = 0)
    (R : ℕ) :
    ∃ (p : ℕ), p.Prime ∧
      ∃ (G H : SimpleGraph (Fin p)),
        G.Connected ∧ H.Connected ∧
        (degPowerSum G 2 : ℤ) - (degPowerSum H 2 : ℤ) =
          ∑ i : I, z i * (degPowerSum (K i) 2 : ℤ) := by
  obtain ⟨p, q, hp, _hq, G, H, hcG, hcH, ⟨eG⟩, ⟨eH⟩⟩ :=
    exists_prime_order_graphs_over_fin W K root z hconn hmass hsize R
  classical
  letI : Fintype (HeterogeneousWedge.Vertex
      (PrimePaddedGlue.positiveTailType W z q)
      (PrimePaddedGlue.positiveTailRoot W root z q)) :=
    instPositivePaddedFintype W root z q
  letI : Fintype (HeterogeneousWedge.Vertex
      (PrimePaddedGlue.negativeTailType W z q)
      (PrimePaddedGlue.negativeTailRoot W root z q)) :=
    instNegativePaddedFintype W root z q
  have hd := padded_p2_difference W K root z hleaf hmass q
  rw [degPowerSum_two_eq_of_iso eG, degPowerSum_two_eq_of_iso eH] at hd
  exact ⟨p, hp, G, H, hcG, hcH, hd⟩

end Math22.P06
