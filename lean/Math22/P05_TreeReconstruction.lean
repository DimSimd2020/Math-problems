import Math22.P06_ArithmeticHooks
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Branching degrees of trees

The degree classification used in §3.3 of `P05_P06_Investigation.md`.
-/

namespace Math22.P05

open Classical BigOperators SimpleGraph

/-- The multiset of degrees of vertices of degree at least three. -/
noncomputable def branchDegrees {V : Type*} [Fintype V] (G : SimpleGraph V) : Multiset ℕ :=
  (Finset.univ.filter fun v => 3 ≤ G.degree v).val.map (fun v => G.degree v)

/-- Each vertex of degree `d` contributes `(d-1)(d-2)` to the branching excess. -/
def branchExcess (b : Multiset ℕ) : ℕ := (b.map fun d => (d - 1) * (d - 2)).sum

/-- Sum of the numbers of triples of incident edges, counted at their common vertex. -/
noncomputable def clawCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ v : V, (G.degree v).choose 3

private theorem mem_branchDegrees {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} (h : d ∈ branchDegrees G) : 3 ≤ d := by
  obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp h
  exact (Finset.mem_filter.mp (Finset.mem_def.mpr hv)).2

theorem branchExcess_add_six_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hpos : ∀ v, 0 < G.degree v) :
    branchExcess (branchDegrees G) + 6 * G.edgeFinset.card =
      P06.degPowerSum G 2 + 2 * Fintype.card V := by
  have hsum : branchExcess (branchDegrees G) = ∑ v : V, (G.degree v - 1) * (G.degree v - 2) := by
    unfold branchExcess branchDegrees
    rw [Multiset.map_map]
    change (∑ v ∈ Finset.univ.filter (fun v => 3 ≤ G.degree v), _) = _
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · rfl
    · rw [show G.degree v - 2 = 0 by omega, mul_zero]
  have hlocal (x : ℕ) (hx : 0 < x) : (x - 1) * (x - 2) + 3 * x = x ^ 2 + 2 := by
    by_cases h : 2 ≤ x
    · have h' : 1 ≤ x := by omega
      zify [h, h']
      ring
    · have : x = 1 := by omega
      subst x
      decide
  calc
    _ = ∑ v : V, ((G.degree v - 1) * (G.degree v - 2) + 3 * G.degree v) := by
      rw [Finset.sum_add_distrib, ← hsum, ← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges]
      ring
    _ = ∑ v : V, ((G.degree v) ^ 2 + 2) :=
      Finset.sum_congr rfl fun v _ => hlocal _ (hpos v)
    _ = _ := by simp [Finset.sum_add_distrib, P06.degPowerSum, mul_comm]

theorem clawCount_eq_sum_branchDegrees {V : Type*} [Fintype V] (G : SimpleGraph V) :
    clawCount G = ((branchDegrees G).map fun d => d.choose 3).sum := by
  unfold clawCount branchDegrees
  rw [Multiset.map_map]
  change _ = ∑ v ∈ Finset.univ.filter (fun v => 3 ≤ G.degree v), _
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with h
  · rfl
  · exact Nat.choose_eq_zero_of_lt (by omega)

theorem branchDegrees_cases_of_excess_le_six (b : Multiset ℕ)
    (hdeg : ∀ d ∈ b, 3 ≤ d) (hexcess : branchExcess b ≤ 6) :
    b = 0 ∨ b = {3} ∨ b = {3, 3} ∨ b = {3, 3, 3} ∨ b = {4} := by
  induction b using Multiset.induction_on with
  | empty => exact Or.inl rfl
  | cons d b ih =>
    have hd := hdeg d (Multiset.mem_cons_self _ _)
    have hbound : (d - 1) * (d - 2) + branchExcess b ≤ 6 := by
      simpa [branchExcess] using hexcess
    have hd' : d < 5 := by
      by_contra! h
      have hlarge : 4 * 3 ≤ (d - 1) * (d - 2) := Nat.mul_le_mul (by omega) (by omega)
      omega
    obtain (rfl | rfl | rfl | rfl | rfl) := ih
      (fun a ha => hdeg a (Multiset.mem_cons_of_mem ha)) (by omega) <;>
      interval_cases d <;> first | decide | simp [branchExcess] at hbound

/-- The branching excess, together with the parity of the claw count, determines
the branching degrees in the four tree families of §3.3. -/
theorem branchDegrees_eq_of_excess_le_six {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : branchExcess (branchDegrees G) ≤ 6)
    (hE : branchExcess (branchDegrees G) = branchExcess (branchDegrees H))
    (hC : clawCount G % 2 = clawCount H % 2) :
    branchDegrees G = branchDegrees H := by
  have hGcases := branchDegrees_cases_of_excess_le_six _ (fun _ => mem_branchDegrees) hG
  have hHcases := branchDegrees_cases_of_excess_le_six _ (fun _ => mem_branchDegrees)
    (hE ▸ hG)
  rw [clawCount_eq_sum_branchDegrees G, clawCount_eq_sum_branchDegrees H] at hC
  rcases hGcases with h | h | h | h | h <;> rcases hHcases with h' | h' | h' | h' | h' <;>
    rw [h, h'] at hE hC ⊢
  all_goals norm_num [branchExcess] at hE
  all_goals norm_num [Nat.choose] at hC

/-- Degree-class rigidity once the order, size, second degree moment and claw parity agree. -/
theorem branchDegrees_eq_of_degree_invariants {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Nontrivial V] [Nontrivial W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Preconnected) (hH : H.Preconnected)
    (hsmall : branchExcess (branchDegrees G) ≤ 6)
    (hn : Fintype.card V = Fintype.card W) (hm : G.edgeFinset.card = H.edgeFinset.card)
    (hp : P06.degPowerSum G 2 = P06.degPowerSum H 2) (hc : clawCount G % 2 = clawCount H % 2) :
    branchDegrees G = branchDegrees H := by
  have h₁ := branchExcess_add_six_edges G (fun v => hG.degree_pos_of_nontrivial v)
  have h₂ := branchExcess_add_six_edges H (fun v => hH.degree_pos_of_nontrivial v)
  exact branchDegrees_eq_of_excess_le_six G H hsmall (by omega) hc

end Math22.P05
