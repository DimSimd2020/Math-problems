import Math22.P05_SpiderIsoTransport

namespace Math22.P05

open Classical BigOperators P04 Polynomial SimpleGraph TranspositionMoments

set_option maxHeartbeats 400000 in
/-- **Unconditional 3-spider and 4-spider reconstruction**: Any finite simple graph `H`
on the same number of vertices with the same transposition Cayley spectrum as a spider
with `3` or `4` positive arms is isomorphic to that spider. -/
theorem spider_iso_of_cayleySpectrum_eq_unconditional {ι W : Type*} [Fintype ι] [Fintype W]
    [DecidableEq W] {a : ι → ℕ} (ha : ∀ i, 0 < a i)
    (hdeg : Fintype.card ι = 3 ∨ Fintype.card ι = 4) {H : SimpleGraph W}
    (hcard : Fintype.card (Spider.Vertex a) = Fintype.card W)
    (hs : cayleySpectrum (Spider.graph a) = cayleySpectrum H) :
    Nonempty (Spider.graph a ≃g H) := by
  classical
  have hge3 : 3 ≤ Fintype.card ι := by omega
  have hbrA : branchDegrees (Spider.graph a) = {Fintype.card ι} := spider_branchDegrees a ha hge3
  have hsmall : branchExcess (branchDegrees (Spider.graph a)) ≤ 6 := by
    rw [hbrA]; unfold branchExcess
    rcases hdeg with h3 | h4
    · rw [h3]; decide
    · rw [h4]; decide
  haveI : Nontrivial (Spider.Vertex a) := by
    have hpos : 0 < Fintype.card ι := by omega
    let i : ι := Classical.choice (Fintype.card_pos_iff.mp hpos)
    exact ⟨⟨none, some ⟨i, ⟨0, ha i⟩⟩, by simp⟩⟩
  obtain ⟨hHtree, hbrEq⟩ :=
    isTree_and_branchDegrees_eq_of_cayleySpectrum_eq (Spider.graph_isTree a) hsmall hcard hs
  have hbrH : branchDegrees H = {Fintype.card ι} := hbrEq.symm.trans hbrA
  obtain ⟨b, hb, ⟨iHb⟩⟩ := tree_of_branchDegrees_singleton_iso_spider hHtree hge3 hbrH
  have hcard_arms : Fintype.card ι = Fintype.card (Fin (Fintype.card ι)) := by simp
  exact spider_iso_transport a b ha hb hge3 hcard_arms H hcard hs iHb


end Math22.P05
