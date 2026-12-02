import Math22.P05_HTreeDiagonal

/-!
# H-tree diagonal discrepancies tied to the pair-sum counts.

An exact algebraic version of the unique-discrepant-spider classification
used in Step 5 of §3.4. These identities are for the truncated branch
profiles, before translating them into graph subgraph-copy counts.
-/

namespace Math22.P05.HTreePairings

/-- An A/B pairing discrepancy on the first possible diagonal is either
zero everywhere or exactly one unit at (a+1,b+1). The coefficient is the
corresponding difference of the pair-sum indicators. -/
theorem AB_diagonal_eq_pairSum_coefficient {a b c d m y z : ℕ}
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (hm : m ≤ a + b) (hyz : y ≤ z) (hs : y + z = m + 2) :
    pairingA a b c d y z - pairingB a b c d y z =
      (pairSumA a b c d m - pairSumB a b c d m) *
        (if y = a + 1 ∧ z = b + 1 then 1 else 0) := by
  rw [diagonal_AB hab hbc hcd hm hyz hs, pairSum_AB hab hbc hcd hm]
  split_ifs <;> norm_num at * <;> omega

theorem AC_diagonal_eq_pairSum_coefficient {a b c d m y z : ℕ}
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (hm : m ≤ a + b) (hyz : y ≤ z) (hs : y + z = m + 2) :
    pairingA a b c d y z - pairingC a b c d y z =
      (pairSumA a b c d m - pairSumC a b c d m) *
        (if y = a + 1 ∧ z = b + 1 then 1 else 0) := by
  rw [diagonal_AC hab hbc hcd hm hyz hs, pairSum_AC hab hbc hcd hm]
  split_ifs <;> norm_num at * <;> omega

theorem BC_diagonal_eq_pairSum_coefficient {a b c d m y z : ℕ}
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (hm : m ≤ a + c) (hyz : y ≤ z) (hs : y + z = m + 2) :
    pairingB a b c d y z - pairingC a b c d y z =
      (pairSumB a b c d m - pairSumC a b c d m) *
        (if y = a + 1 ∧ z = c + 1 then 1 else 0) := by
  rw [diagonal_BC hab hbc hcd hm hyz hs, pairSum_BC hab hbc hcd hm]
  split_ifs <;> norm_num at * <;> omega

end Math22.P05.HTreePairings
