import Math22.P05_LowCumulantsAndRigidity

/-! Spectral reconstruction transport through an arbitrary graph isomorphism. -/

namespace Math22.P05
open Classical SimpleGraph TranspositionMoments

theorem spider_iso_transport {ι κ W : Type*}
    [Fintype ι] [Fintype κ] [Fintype W] [DecidableEq W]
    (a : ι → ℕ) (b : κ → ℕ) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (hge3 : 3 ≤ Fintype.card ι)
    (hcard_arms : Fintype.card ι = Fintype.card κ)
    (H : SimpleGraph W)
    (hc : Fintype.card (Spider.Vertex a) = Fintype.card W)
    (hs : cayleySpectrum (Spider.graph a) = cayleySpectrum H)
    (iHb : H ≃g Spider.graph b) :
    Nonempty (Spider.graph a ≃g H) := by
  classical
  have hcard_ab : Fintype.card (Spider.Vertex a) = Fintype.card (Spider.Vertex b) :=
    hc.trans (Fintype.card_congr iHb.toEquiv)
  have hs_ab : cayleySpectrum (Spider.graph a) = cayleySpectrum (Spider.graph b) :=
    hs.trans (cayleySpectrum_eq_of_iso iHb)
  have hpair : Nonempty (Spider.graph a ≃g Spider.graph b) :=
    Spider.spider_iso_of_cayleySpectrum_eq a b hge3 hcard_arms ha hb hcard_ab hs_ab
  exact hpair.map (fun iab => iab.trans iHb.symm)

end Math22.P05
