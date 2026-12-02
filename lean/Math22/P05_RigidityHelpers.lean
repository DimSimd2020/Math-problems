import Math22.P05_SpiderSpectralReconstruction
import Math22.P05_TreeReconstruction

/-! # Small graph-isomorphism helpers (injective homomorphisms between equal-size graphs) -/

namespace Math22.P05

open Classical BigOperators P04 Polynomial SimpleGraph TranspositionMoments

theorem edgeFin_card_eq_edgeFinset_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : (edgeFin G).card = G.edgeFinset.card := by
  rw [edgeFin_eq_edgeFinset]

noncomputable def isoOfInjectiveHomCardEdge' {V W : Type*} [Fintype V] [Fintype W]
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

theorem card_edgeFin_of_isTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) : (edgeFin G).card + 1 = Fintype.card V := by
  have h1 : (edgeFin G).card = Nat.card G.edgeSet := by
    rw [edgeFin, Set.toFinset_card]
    convert Nat.card_eq_fintype_card.symm
  have h2 := (SimpleGraph.isTree_iff_connected_and_card.mp hG).2
  have hV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  omega
end Math22.P05
