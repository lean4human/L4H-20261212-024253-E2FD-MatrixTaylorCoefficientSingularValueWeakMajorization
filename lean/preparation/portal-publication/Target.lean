import Mathlib

open Matrix
open scoped BigOperators

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (A B : Matrix (Fin n) (Fin n) ℂ)
      (hA : A.IsHermitian) (hB : B.IsHermitian) (k : ℕ), 3 ≤ k →
      let Q : Matrix (Fin n) (Fin n) ℂ :=
        ∑ p ∈ Finset.range (k + 1), ((k.choose p : ℕ) : ℂ) • (A ^ p * B ^ (k - p))
      let hH : ((A + B) ^ k).IsHermitian := (hA.add hB).pow k
      let hGram : (Qᴴ * Q).IsHermitian := by
        change (Qᴴ * Q)ᴴ = Qᴴ * Q
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      ∀ r : ℕ, 1 ≤ r → r ≤ n →
        (∑ i : Fin (Fintype.card (Fin n)),
          if i.val < r then hH.eigenvalues₀ i else 0) ≤
        (∑ i : Fin (Fintype.card (Fin n)),
          if i.val < r then Real.sqrt (hGram.eigenvalues₀ i) else 0)
