import Math22.P05_HTreeGraph

/-!
A reusable acyclicity criterion for rooted graphs:
every edge changes an integer rank by exactly one, and
any vertex has at most one neighbour of smaller rank.
-/

namespace Math22.P05

theorem acyclic_of_unique_lower_neighbor {V : Type*}
    (G : SimpleGraph V) (rank : V → ℕ)
    (step : ∀ {u v}, G.Adj u v →
      rank u + 1 = rank v ∨ rank v + 1 = rank u)
    (uniqueLower : ∀ {u v w}, G.Adj u v → G.Adj w v →
      rank u < rank v → rank w < rank v → u = w) :
    G.IsAcyclic := by
  classical
  apply G.isAcyclic_iff_forall_not_isCycle.mpr
  intro v c hcycle
  have hc : c.support.toFinset.Nonempty := by
    refine ⟨v, ?_⟩
    simp
  obtain ⟨z, hz, hmax⟩ :=
    Finset.exists_max_image c.support.toFinset rank hc
  have hz' : z ∈ c.support := List.mem_toFinset.mp hz
  let q := c.rotate z hz'
  have hq : q.IsCycle := hcycle.rotate hz'
  have hn : ¬ q.Nil := hq.not_nil
  have hadj1 : G.Adj z q.snd := q.adj_snd hn
  have hadj2 : G.Adj q.penultimate z := q.adj_penultimate hn
  have hsup1 : q.snd ∈ c.support := by
    have hs : q.snd ∈ q.support.tail := q.snd_mem_tail_support hn
    exact List.mem_of_mem_tail (((c.support_rotate z hz').mem_iff).mp hs)
  have hsup2 : q.penultimate ∈ c.support := by
    have hs : q.penultimate ∈ q.support.tail :=
      q.getVert_mem_tail_support hn (show q.length - 1 ≠ 0 from by
        have := hq.three_le_length
        omega)
    exact List.mem_of_mem_tail (((c.support_rotate z hz').mem_iff).mp hs)
  have h1 := hmax q.snd (List.mem_toFinset.mpr hsup1)
  have h2 := hmax q.penultimate (List.mem_toFinset.mpr hsup2)
  have hlt1 : rank q.snd < rank z := by
    rcases step hadj1 with h | h <;> omega
  have hlt2 : rank q.penultimate < rank z := by
    rcases step hadj2.symm with h | h <;> omega
  exact hq.snd_ne_penultimate (uniqueLower hadj1.symm hadj2 hlt1 hlt2)

end Math22.P05
