import Mathlib

open scoped BigOperators

def wishpool_target_prop : Prop :=
  let kronecker28 (n : ℕ) : ℤ :=
    let r := n % 28
    if r ∈ ({1, 3, 9, 19, 25, 27} : Finset ℕ) then 1
    else if r ∈ ({5, 11, 13, 15, 17, 23} : Finset ℕ) then -1
    else 0
  ∀ x : ℝ, (629819 : ℝ) ≤ x →
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (-1 : ℤ) ^ (n - n.primeFactorsList.length) * kronecker28 n) < 0
