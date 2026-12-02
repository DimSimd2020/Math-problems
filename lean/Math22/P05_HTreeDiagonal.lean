import Math22.P05_HTreePairings

/-! # Exact first-difference diagonal of the H-tree pairing profiles (§3.4, steps 3 and 5). -/

namespace Math22.P05.HTreePairings

def pairSumHit (a b m : ℕ) : ℤ := if a + b = m then 1 else 0

def pairSumA (a b c d m : ℕ) : ℤ :=
  pairSumHit a b m + pairSumHit c d m

def pairSumB (a b c d m : ℕ) : ℤ :=
  pairSumHit a c m + pairSumHit b d m

def pairSumC (a b c d m : ℕ) : ℤ :=
  pairSumHit a d m + pairSumHit b c m

theorem pairingA_sub_pairingB_first {a b c d : ℕ} (hab : a ≤ b)
    (hbc : b < c) (hcd : c ≤ d) :
    pairingA a b c d (a + 1) (b + 1) -
      pairingB a b c d (a + 1) (b + 1) = 1 := by
  rw [pairingA_sub_pairingB hab hbc.le hcd]
  unfold intervalHit
  split_ifs <;> norm_num at * <;> omega

theorem pairingB_sub_pairingC_first {a b c d : ℕ} (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) :
    pairingB a b c d (a + 1) (c + 1) -
      pairingC a b c d (a + 1) (c + 1) = 1 := by
  rw [pairingB_sub_pairingC hab.le hcd.le]
  unfold intervalHit
  split_ifs <;> norm_num at * <;> omega

/-- Agreement below the first-difference diagonal forces the A-B threshold. -/
theorem threshold_AB {a b c d m : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hbc : b < c) (hcd : c ≤ d) (hd : d ≤ m)
    (heq : ∀ y z : ℕ, 2 ≤ y → y ≤ z → z ≤ m → y + z ≤ m + 1 →
      pairingA a b c d y z = pairingB a b c d y z) :
    m ≤ a + b := by
  by_contra! h
  have he := heq (a + 1) (b + 1) (by omega) (by omega) (by omega) (by omega)
  have hw := pairingA_sub_pairingB_first hab hbc hcd
  omega

theorem threshold_AC {a b c d m : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hbc : b < c) (hcd : c ≤ d) (hd : d ≤ m)
    (heq : ∀ y z : ℕ, 2 ≤ y → y ≤ z → z ≤ m → y + z ≤ m + 1 →
      pairingA a b c d y z = pairingC a b c d y z) :
    m ≤ a + b := by
  apply threshold_AB ha hab hbc hcd hd
  intro y z hy hyz hz hsum
  obtain ⟨hl, hr⟩ := pairingC_le_pairingB_le_pairingA hab hbc.le hcd y z
  have := heq y z hy hyz hz hsum
  omega

theorem threshold_BC {a b c d m : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) (hd : d ≤ m)
    (heq : ∀ y z : ℕ, 2 ≤ y → y ≤ z → z ≤ m → y + z ≤ m + 1 →
      pairingB a b c d y z = pairingC a b c d y z) :
    m ≤ a + c := by
  by_contra! h
  have he := heq (a + 1) (c + 1) (by omega) (by omega) (by omega) (by omega)
  have hw := pairingB_sub_pairingC_first hab hbc hcd
  omega

/-- The diagonal A-B difference has at most one nonzero entry, even on y = z. -/
theorem diagonal_AB {a b c d m y z : ℕ} (hab : a ≤ b)
    (hbc : b < c) (hcd : c ≤ d) (hm : m ≤ a + b)
    (hyz : y ≤ z) (hs : y + z = m + 2) :
    pairingA a b c d y z - pairingB a b c d y z =
      if a + b = m ∧ y = a + 1 ∧ z = b + 1 then 1 else 0 := by
  rw [pairingA_sub_pairingB hab hbc.le hcd]
  unfold intervalHit
  split_ifs <;> norm_num at * <;> omega

theorem diagonal_BC {a b c d m y z : ℕ} (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) (hm : m ≤ a + c)
    (hyz : y ≤ z) (hs : y + z = m + 2) :
    pairingB a b c d y z - pairingC a b c d y z =
      if a + c = m ∧ y = a + 1 ∧ z = c + 1 then 1 else 0 := by
  rw [pairingB_sub_pairingC hab.le hcd.le]
  unfold intervalHit
  split_ifs <;> norm_num at * <;> omega

theorem diagonal_BC_zero {a b c d m y z : ℕ} (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (hm : m < a + c)
    (hyz : y ≤ z) (hs : y + z = m + 2) :
    pairingB a b c d y z = pairingC a b c d y z := by
  apply sub_eq_zero.mp
  rw [pairingB_sub_pairingC hab hcd]
  unfold intervalHit
  split_ifs <;> norm_num at * <;> omega

theorem diagonal_AC {a b c d m y z : ℕ} (hab : a ≤ b)
    (hbc : b < c) (hcd : c ≤ d) (hm : m ≤ a + b)
    (hyz : y ≤ z) (hs : y + z = m + 2) :
    pairingA a b c d y z - pairingC a b c d y z =
      if a + b = m ∧ y = a + 1 ∧ z = b + 1 then 1 else 0 := by
  rw [← diagonal_BC_zero hab hbc.le hcd (by omega : m < a + c) hyz hs]
  exact diagonal_AB hab hbc hcd hm hyz hs

theorem pairSum_AB {a b c d m : ℕ} (hab : a ≤ b)
    (hbc : b < c) (hcd : c ≤ d) (hm : m ≤ a + b) :
    pairSumA a b c d m - pairSumB a b c d m =
      if a + b = m then 1 else 0 := by
  unfold pairSumA pairSumB pairSumHit
  split_ifs <;> omega

theorem pairSum_AC {a b c d m : ℕ} (hab : a ≤ b)
    (hbc : b < c) (hcd : c ≤ d) (hm : m ≤ a + b) :
    pairSumA a b c d m - pairSumC a b c d m =
      if a + b = m then 1 else 0 := by
  unfold pairSumA pairSumC pairSumHit
  split_ifs <;> omega

theorem pairSum_BC {a b c d m : ℕ} (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) (hm : m ≤ a + c) :
    pairSumB a b c d m - pairSumC a b c d m =
      if a + c = m then 1 else 0 := by
  unfold pairSumB pairSumC pairSumHit
  split_ifs <;> omega

end Math22.P05.HTreePairings
