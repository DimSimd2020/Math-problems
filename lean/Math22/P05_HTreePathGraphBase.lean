import Math22.P05_HTreeAcyclic

/-! Base case of the actual graph-copy path profile for H-trees. -/

namespace Math22.P05.HTree

open SimpleGraph Math22.P05.Spider

theorem edgeCount (a b s c d : ℕ) :
    Nat.card (graph a b s c d).edgeSet = a + b + s + c + d := by
  have hc := (SimpleGraph.isTree_iff_connected_and_card.mp
      (graph_isTree a b s c d)).2
  rw [show Nat.card (Vertex a b s c d) = Fintype.card (Vertex a b s c d)
    from Nat.card_eq_fintype_card, vertexCard] at hc
  omega

noncomputable def endpointPairsOneEquivDart {V : Type*}
    (G : SimpleGraph V) :
    EndpointPairs G 1 ≃ G.Dart where
  toFun := fun p => ⟨p.1, (dist_eq_one_iff_adj).mp p.2⟩
  invFun := fun d => ⟨d.toProd, (dist_eq_one_iff_adj).mpr d.adj⟩
  left_inv := by
    intro ⟨p, hp⟩
    exact Subtype.ext rfl
  right_inv := by
    intro d
    cases d
    rfl

theorem copyCount_path2_eq_edgeCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.IsTree) :
    G.copyCount (pathGraph 2) = Nat.card G.edgeSet := by
  classical
  letI : DecidableRel G.Adj := Classical.decRel _
  letI : Fintype G.edgeSet := SimpleGraph.fintypeEdgeSet G
  have h := two_mul_copyCount_pathGraph G hG (k:=1) (by omega)
  rw [Nat.card_congr (endpointPairsOneEquivDart G),
    Nat.card_eq_fintype_card, G.dart_card_eq_twice_card_edges] at h
  have hc : G.edgeFinset.card = Nat.card G.edgeSet := by
    rw [SimpleGraph.edgeFinset, Set.toFinset_card]
    exact Nat.card_eq_fintype_card.symm
  have h' : 2 * G.copyCount (pathGraph 2) =
      2 * G.edgeFinset.card := by simpa using h
  omega

theorem copyCount_path2 (a b s c d : ℕ) :
    (graph a b s c d).copyCount (pathGraph 2) =
      a + b + s + c + d := by
  rw [copyCount_path2_eq_edgeCount _ (graph_isTree a b s c d), edgeCount]

theorem copyCount_path2_eq_slots (a b s c d : ℕ) :
    (graph a b s c d).copyCount (pathGraph 2) =
      Math22.P05.HTreePairings.hFinitePathSlots a b s c d 1 := by
  rw [copyCount_path2]
  unfold Math22.P05.HTreePairings.hFinitePathSlots
  simp [Math22.P05.HTreePairings.crossArmCount_eq_interval]

end Math22.P05.HTree
