import Mathlib

/-!
# A135406: Sum of squares of gaps between consecutive semiprimes.

Source: https://oeis.org/A135406 (© OEIS Foundation, CC BY-SA 4.0)
Credit: @Zauberio

The source defines the sequence as the cumulative sum of squared gaps between consecutive
semiprimes (A001358; semiprimes counted with multiplicity, so 4 = 2·2 is a semiprime), at offset 1:

    a(n) = Σ_{k=1..n} (A001358(k+1) − A001358(k))²        (%F in the source, with its typo `n` read as `k`)

so a(1) = (6 − 4)² = 4 and, as the source's example confirms,
a(10) = 2² + 3² + 1² + 4² + 1² + 6² + 1² + 3² + 1² + 7² = 127.

The source then asks "what is the semiprime analog" of Heath-Brown's conjecture
Σ_{prime(n) ≤ N} (prime(n) − prime(n−1))² ~ 2·N·log N and Marek Wolf's conjecture
Σ_{prime(n) < N} (prime(n) − prime(n−1))² = 2·N²/π(N) + error term(N).
Both displayed formulas are about ordinary primes; the entry proposes no semiprime main term or
error order, so none is stated here (inventing one would change the problem; see desk note #508319).
What this file states, faithfully to the source, is the object that question asks about: the n-th
term of the sequence, defined from the strictly increasing enumeration of the semiprimes.
-/

namespace OMA.S_oeis_a135406

/-- The number of prime factors of `m`, counted with multiplicity (the analogue of OEIS A001222):
the sum of the exponents in the prime factorization of `m`. -/
def bigOmega (m : ℕ) : ℕ := ∑ p ∈ (Nat.factorization m).support, Nat.factorization m p

/-- The semiprimes: positive integers with exactly two prime factors counted with multiplicity
(the source's A001358 lists 4 = 2² as its first term). -/
def IsSemiprime (m : ℕ) : Prop := bigOmega m = 2

/-- The strictly increasing enumeration of the semiprimes at offset 1, as in the source:
`semiprimeAt 1 = 4`, `semiprimeAt 2 = 6`, `semiprimeAt 3 = 9`. -/
def semiprimeAt (n : ℕ) : ℕ :=
  ((Finset.range (n * (n + 10) ^ 2)).filter (fun m => bigOmega m = 2)).sort (fun a b : ℕ => a ≤ b) |>.getD (n - 1) 0

/-- A135406: the sum of squares of the gaps between consecutive semiprimes,
`a(n) = Σ_{k=1..n} (A001358(k+1) − A001358(k))²`, at offset 1; bundled with the assertions that
the enumeration it is built from really enumerates the semiprimes in strictly increasing order. -/
theorem main :
    ∃ a : ℕ → ℕ,
      (∀ n : ℕ, 1 ≤ n →
        a n = (Finset.range n).sum (fun k => (semiprimeAt (k + 2) - semiprimeAt (k + 1)) ^ 2)) ∧
      (∀ m : ℕ, IsSemiprime m → ∃ n : ℕ, 1 ≤ n ∧ m = semiprimeAt n) ∧
      (∀ n : ℕ, 1 ≤ n → semiprimeAt n < semiprimeAt (n + 1)) ∧
      semiprimeAt 1 = 4 := by
  sorry

end OMA.S_oeis_a135406
