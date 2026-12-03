import Math22.P06_ActualSignedGlue
import Math22.P06_PrimePadding

/-!
Prime-order completion of the central gluing in §2.
For an integral signed null-direction with equal vertex-weight and mass,
this builds two concrete connected graphs of a common prime order.
Equality of their Cayley moments is the remaining separate obligation.
-/

namespace Math22.P06.PrimePaddedGlue
open Math22.P06.HeterogeneousWedge Math22.P06.ActualSignedGlue
universe u
variable {I : Type u} [Fintype I] (W : I → Type)
  [∀ i, Fintype (W i)] (H : ∀ i, SimpleGraph (W i))
  (root : ∀ i, W i) (z : I → ℤ)

def positiveTailType (q : ℕ) : Option (PositiveIndex z) → Type
  | none => Fin (q + 1)
  | some p => W p.1

def negativeTailType (q : ℕ) : Option (NegativeIndex z) → Type
  | none => Fin (q + 1)
  | some p => W p.1

def positiveTailRoot (q : ℕ) :
    ∀ j, positiveTailType W z q j
  | none => ⟨0, by omega⟩
  | some p => root p.1

def negativeTailRoot (q : ℕ) :
    ∀ j, negativeTailType W z q j
  | none => ⟨0, by omega⟩
  | some p => root p.1

def positiveTailGraphs (q : ℕ) :
    ∀ j, SimpleGraph (positiveTailType W z q j)
  | none => SimpleGraph.pathGraph (q + 1)
  | some p => H p.1

def negativeTailGraphs (q : ℕ) :
    ∀ j, SimpleGraph (negativeTailType W z q j)
  | none => SimpleGraph.pathGraph (q + 1)
  | some p => H p.1

def positivePaddedGraph (q : ℕ) :=
    HeterogeneousWedge.graph (positiveTailGraphs W H z q)
      (positiveTailRoot W root z q)

def negativePaddedGraph (q : ℕ) :=
    HeterogeneousWedge.graph (negativeTailGraphs W H z q)
      (negativeTailRoot W root z q)

theorem positivePaddedConnected (q : ℕ) (hconn : ∀ i, (H i).Connected) :
    (positivePaddedGraph W H root z q).Connected := by
  apply HeterogeneousWedge.connected
  intro i
  cases i with
  | none => exact (SimpleGraph.isTree_pathGraph_add_one q).connected
  | some p => exact hconn p.1

theorem negativePaddedConnected (q : ℕ) (hconn : ∀ i, (H i).Connected) :
    (negativePaddedGraph W H root z q).Connected := by
  apply HeterogeneousWedge.connected
  intro i
  cases i with
  | none => exact (SimpleGraph.isTree_pathGraph_add_one q).connected
  | some p => exact hconn p.1

theorem positivePaddedOrder (q : ℕ) :
    Nat.card (HeterogeneousWedge.Vertex
       (positiveTailType W z q) (positiveTailRoot W root z q)) =
    q + Nat.card (HeterogeneousWedge.Vertex
       (fun p : PositiveIndex z => W p.1) (fun p => root p.1)) := by
  classical
  letI : ∀ j : Option (PositiveIndex z), Fintype (positiveTailType W z q j) := by
    intro j
    cases j <;> dsimp [positiveTailType] <;> infer_instance
  have h := HeterogeneousWedge.vertexCard
    (fun p : Option (PositiveIndex z) => (⊥ : SimpleGraph (positiveTailType W z q p))) (positiveTailRoot W root z q)
  rw [Fintype.sum_option] at h
  simp only [positiveTailType, Fintype.card_fin] at h
  have hbase := HeterogeneousWedge.vertexCard
    (fun p : PositiveIndex z => (⊥ : SimpleGraph (W p.1))) (fun p => root p.1)
  change Nat.card (HeterogeneousWedge.Vertex
       (positiveTailType W z q) (positiveTailRoot W root z q)) =
    1 + (q + 1 - 1 +
      ∑ p : PositiveIndex z, (Fintype.card (W p.1) - 1)) at h
  change Nat.card (HeterogeneousWedge.Vertex
       (fun p : PositiveIndex z => W p.1) (fun p => root p.1)) =
    1 + ∑ p : PositiveIndex z, (Fintype.card (W p.1) - 1) at hbase
  omega

theorem negativePaddedOrder (q : ℕ) :
    Nat.card (HeterogeneousWedge.Vertex
       (negativeTailType W z q) (negativeTailRoot W root z q)) =
    q + Nat.card (HeterogeneousWedge.Vertex
       (fun p : NegativeIndex z => W p.1) (fun p => root p.1)) := by
  classical
  letI : ∀ j : Option (NegativeIndex z), Fintype (negativeTailType W z q j) := by
    intro j
    cases j <;> dsimp [negativeTailType] <;> infer_instance
  have h := HeterogeneousWedge.vertexCard
    (fun p : Option (NegativeIndex z) => (⊥ : SimpleGraph (negativeTailType W z q p))) (negativeTailRoot W root z q)
  rw [Fintype.sum_option] at h
  simp only [negativeTailType, Fintype.card_fin] at h
  have hbase := HeterogeneousWedge.vertexCard
    (fun p : NegativeIndex z => (⊥ : SimpleGraph (W p.1))) (fun p => root p.1)
  change Nat.card (HeterogeneousWedge.Vertex
       (negativeTailType W z q) (negativeTailRoot W root z q)) =
    1 + (q + 1 - 1 +
      ∑ p : NegativeIndex z, (Fintype.card (W p.1) - 1)) at h
  change Nat.card (HeterogeneousWedge.Vertex
       (fun p : NegativeIndex z => W p.1) (fun p => root p.1)) =
    1 + ∑ p : NegativeIndex z, (Fintype.card (W p.1) - 1) at hbase
  omega


/-- **Actual prime-order connected graphs from a signed null direction.**
This closes the graph-size and connectedness portion of Step 4:
both sides are actual finite simple graphs, not formal combinations.
Their moment equality is not asserted here. -/
theorem exists_connected_prime_order_pair
    (hconn : ∀ i, (H i).Connected)
    (hmass : ∑ i : I, z i = 0)
    (hsize : ∑ i : I, z i * (Fintype.card (W i) : ℤ) = 0)
    (R : ℕ) :
    ∃ (p q : ℕ), p.Prime ∧ 2 * R + 2 ≤ q ∧
      (positivePaddedGraph W H root z q).Connected ∧
      (negativePaddedGraph W H root z q).Connected ∧
      Nat.card (HeterogeneousWedge.Vertex
        (positiveTailType W z q) (positiveTailRoot W root z q)) = p ∧
      Nat.card (HeterogeneousWedge.Vertex
        (negativeTailType W z q) (negativeTailRoot W root z q)) = p := by
  let N := Nat.card (HeterogeneousWedge.Vertex
    (fun p : PositiveIndex z => W p.1) (fun p => root p.1))
  obtain ⟨p, hp, hbound, hlong⟩ := exists_prime_padding N R
  refine ⟨p, p - N, hp, hlong,
    positivePaddedConnected W H root z (p - N) hconn,
    negativePaddedConnected W H root z (p - N) hconn, ?_, ?_⟩
  · rw [positivePaddedOrder W root z (p - N)]
    change p - N + N = p
    omega
  · rw [negativePaddedOrder W root z (p - N)]
    have heq := ActualSignedGlue.equalOrder W root z hmass hsize
    rw [← heq]
    change p - N + N = p
    omega

end Math22.P06.PrimePaddedGlue
