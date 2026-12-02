import Math22.P06_RootedWedge

/-!
Prime-order padding arithmetic for §2 of Theorem 2.1.
This discharges the number-theoretic existence step of the construction,
not yet the graph-theoretic operation of attaching a long pendant path.
-/

namespace Math22.P06

/-- For any glued vertex count N and moment cutoff R there is a prime p
with a residual path of length at least 2R+2. -/
theorem exists_prime_padding (N R : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N + 2 * R + 2 ≤ p ∧ 2 * R + 2 ≤ p - N := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (N + 2 * R + 2)
  exact ⟨p, hprime, hp, by omega⟩

end Math22.P06
