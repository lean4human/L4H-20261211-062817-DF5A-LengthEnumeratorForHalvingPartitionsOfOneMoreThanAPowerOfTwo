import Mathlib

-- Source (note.tex, Section 1, Definition 1 of Alekseyev): a halving chain from
-- predecessor `prev` is a list of positive integers p_1, ..., p_ℓ with
-- p_0 = prev and p_i ∈ {⌊p_{i-1}/2⌋, ⌈p_{i-1}/2⌉}.
def IsHalvingChain : ℕ → List ℕ → Prop
  | _, [] => True
  | prev, p :: ps => 0 < p ∧ (p = prev / 2 ∨ p = (prev + 1) / 2) ∧ IsHalvingChain p ps

-- a(n): number of halving partitions of n.
noncomputable def halvingCount (n : ℕ) : ℕ :=
  {l : List ℕ | IsHalvingChain n l ∧ l.sum = n}.ncard

-- a_ℓ(n): number of halving partitions of n of length ℓ.
noncomputable def halvingCountLen (n ℓ : ℕ) : ℕ :=
  {l : List ℕ | IsHalvingChain n l ∧ l.sum = n ∧ l.length = ℓ}.ncard

-- Source (Section 2): T_r = 2^r + r + 1, R_m = card {r ≥ 1 : T_r ≤ m}
-- (T_r ≤ m forces r ≤ m, so filtering Icc 1 m is exact).
def Rm (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter (fun r => 2 ^ r + r + 1 ≤ m)).card

-- Lemma 2: for m ≥ 2, Σ_ℓ a_ℓ(2^m+1) z^ℓ = z^m(1+z+z^2) + Σ_{r=1}^{R_m} z^{m-r},
-- and b_m = a(2^m+1) = 3 + R_m.
def wishpool_target_prop : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (∀ ℓ : ℕ, halvingCountLen (2 ^ m + 1) ℓ =
      ((Polynomial.X ^ m * (1 + Polynomial.X + Polynomial.X ^ 2)
          + ∑ r ∈ Finset.Icc 1 (Rm m), Polynomial.X ^ (m - r) : Polynomial ℕ)).coeff ℓ) ∧
    halvingCount (2 ^ m + 1) = 3 + Rm m
