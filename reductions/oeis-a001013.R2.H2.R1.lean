import OMAReductions.R_oeis_a001013_R2

/-!
# Consecutive integers with a Jordan–Pólya product

A gap-two witness gives a product of factorials equal to `k * (k-1)`.
If one endpoint is a prime power, the upper endpoint is exactly one of
`2, 3, 4, 9, 16`. For odd primes we use `(p!)^t ∣ N` whenever `p^t ∣ N`.
For powers of two we bound the 3-adic valuation of either neighbor by
`1 + v₃(t)` using `4^t - 1`, then check a finite set in the kernel.
The remaining endpoints are coprime and each has at least two prime divisors.
Their product therefore has a prime divisor at least 7 and is divisible by 7!.
The even endpoint is a multiple of 16. When the upper endpoint is odd the
remaining assertion is an impossibility. When it is even only its membership
in the Jordan–Pólya numbers is needed.

This builds on @hafidh561's gap reduction and @Andachten's consecutive-pair analysis.
-/

namespace OMA.R_oeis_a001013_R2_H2_R1

open OMA.S_oeis_a001013

private theorem prime_factorial_dvd {N p : ℕ} (hN : IsJordanPolya N) (hp : p.Prime)
    (hd : p ∣ N) : p.factorial ∣ N := by
  obtain ⟨s, _, rfl⟩ := hN
  obtain ⟨j, hj, hjp⟩ := hp.prime.exists_mem_multiset_map_dvd hd
  exact (Nat.factorial_dvd_factorial ((Nat.Prime.dvd_factorial hp).1 hjp)).trans
    (Multiset.dvd_prod (Multiset.mem_map_of_mem _ hj))

private theorem cancel_factorial {n m : ℕ} {s : Multiset ℕ} (hmn : m ≤ n)
    (hprod : (s.map Nat.factorial).prod = n.factorial) (hm : m ∈ s) :
    ((s.erase m).map Nat.factorial).prod = n.descFactorial (n - m) := by
  have hfac := Nat.descFactorial_mul_descFactorial (n := n) (k := n - m) (m := n) (by omega)
  simp only [Nat.sub_sub_self hmn, Nat.descFactorial_self] at hfac
  have heq := (Multiset.prod_map_erase (f := Nat.factorial) hm).trans hprod
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m) (heq.trans hfac.symm)

private theorem jordan_block_of_factorization {n m : ℕ} {s : Multiset ℕ}
    (hs : ∀ i ∈ s, 2 ≤ i ∧ i < n) (hprod : (s.map Nat.factorial).prod = n.factorial)
    (hm : m ∈ s) : IsJordanPolya (n.descFactorial (n - m)) :=
  ⟨s.erase m, fun i hi => (hs i (Multiset.mem_of_mem_erase hi)).1,
    cancel_factorial (hs m hm).2.le hprod hm⟩
private theorem not_jordan_of_odd {n : ℕ} (hn : 1 < n) (hodd : ¬ 2 ∣ n) :
    ¬ IsJordanPolya n := by
  rintro ⟨s, hs, hprod⟩
  induction s using Multiset.induction with
  | empty => simp at hprod; omega
  | cons j s _ =>
    have hj := hs j (Multiset.mem_cons_self _ _)
    have hdvd := (Nat.dvd_factorial (by decide : 0 < 2) hj).trans
      (Multiset.dvd_prod (Multiset.mem_map_of_mem Nat.factorial (Multiset.mem_cons_self j s)))
    exact hodd (hprod ▸ hdvd)
private theorem factorial_product_ne_zero (s : Multiset ℕ) : (s.map Nat.factorial).prod ≠ 0 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons j s ih => simp [Multiset.map_cons, Multiset.prod_cons, Nat.factorial_ne_zero, ih]
private theorem factorial_pow_dvd_factorial_mul (a b : ℕ) : a.factorial ^ b ∣ (a * b).factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, Nat.mul_succ]
    have h := Nat.factorial_mul_factorial_dvd_factorial (Nat.le_add_right (a * b) a)
    rw [Nat.add_sub_cancel_left] at h
    exact (mul_dvd_mul ih (dvd_refl _)).trans h

private theorem predecessor_factorial_pow_dvd_product {p : ℕ} [Fact p.Prime] (s : Multiset ℕ) :
    (p - 1).factorial ^ padicValNat p (s.map Nat.factorial).prod ∣ (s.map Nat.factorial).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons j s ih =>
    have hle : (p - 1) * padicValNat p j.factorial ≤ j := by
      rw [sub_one_mul_padicValNat_factorial]
      exact Nat.sub_le ..
    have hj := (factorial_pow_dvd_factorial_mul (p - 1) (padicValNat p j.factorial)).trans
      (Nat.factorial_dvd_factorial hle)
    rw [Multiset.map_cons, Multiset.prod_cons,
      padicValNat.mul (Nat.factorial_ne_zero j) (factorial_product_ne_zero s), pow_add]
    exact mul_dvd_mul hj ih

/-- Each copy of a prime in a Jordan–Pólya number forces a copy of its entire factorial. -/
theorem factorial_pow_dvd_of_prime_pow_dvd {N p e : ℕ} (hJ : IsJordanPolya N) (hp : p.Prime)
    (hd : p ^ e ∣ N) : p.factorial ^ e ∣ N := by
  let prime : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, _, rfl⟩ := hJ
  have he := (padicValNat_dvd_iff_le (factorial_product_ne_zero s)).1 hd
  have hl := (pow_dvd_pow _ he).trans (predecessor_factorial_pow_dvd_product (p := p) s)
  have hc : Nat.Coprime p (p - 1).factorial := hp.coprime_iff_not_dvd.2 fun h =>
    (not_lt_of_ge ((Nat.Prime.dvd_factorial hp).1 h)) (by have := hp.pos; omega)
  have hdiv := (hc.pow e e).mul_dvd_of_dvd_of_dvd hd hl
  have hfac : p.factorial = p * (p - 1).factorial := by
    have hsucc : p - 1 + 1 = p := by have := hp.pos; omega
    simpa only [hsucc] using Nat.factorial_succ (p - 1)
  simpa only [hfac, mul_pow] using hdiv

private theorem neighbor_factorial_power_dvd {p e b : ℕ} (hp : p.Prime)
    (hJ : IsJordanPolya (p ^ e * b)) : (p - 1).factorial ^ e ∣ b := by
  have h := factorial_pow_dvd_of_prime_pow_dvd hJ hp (dvd_mul_right (p ^ e) b)
  have hfac : p.factorial = p * (p - 1).factorial := by
    have hsucc : p - 1 + 1 = p := by have := hp.pos; omega
    simpa only [hsucc] using Nat.factorial_succ (p - 1)
  rw [hfac, mul_pow] at h
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) h

private theorem no_adjacent_large_prime_power {p e b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e)
    (hadjacent : b + 1 = p ^ e ∨ p ^ e + 1 = b) : ¬ IsJordanPolya (p ^ e * b) := by
  intro hJ
  have hp2 : 3 ≤ p - 2 := by omega
  have hfac : p + 1 < (p - 1).factorial := by
    calc
      p + 1 < (p - 1) * 6 := by omega
      _ ≤ (p - 1) * (p - 2).factorial :=
        Nat.mul_le_mul_left _ (Nat.factorial_le hp2)
      _ = (p - 1).factorial := by
        have h : p - 2 + 1 = p - 1 := by omega
        simpa only [h] using (Nat.factorial_succ (p - 2)).symm
  have hlarge := Nat.pow_lt_pow_left hfac he.ne'
  have hplus : p ^ e < (p + 1) ^ e := Nat.pow_lt_pow_left (by omega) he.ne'
  have hpp : 1 < p ^ e := Nat.one_lt_pow he.ne' hp.one_lt
  have hb : 0 < b := by rcases hadjacent with h | h <;> omega
  have hle := Nat.le_of_dvd hb (neighbor_factorial_power_dvd hp hJ)
  rcases hadjacent with h | h <;> omega

private theorem jordan_of_erase_part {s : Multiset ℕ} {j N : ℕ} (hj : j ∈ s)
    (hs : ∀ i ∈ s, 2 ≤ i) (hprod : (s.map Nat.factorial).prod = j.factorial * N) : IsJordanPolya N := by
  have h := (Multiset.prod_map_erase (f := Nat.factorial) hj).trans hprod
  exact ⟨s.erase j, fun i hi => hs i (Multiset.mem_of_mem_erase hi),
    Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos j) h⟩

private theorem not_jordan_6480 : ¬ IsJordanPolya 6480 := by
  rintro ⟨s, hs, hprod⟩
  have hp5 : Nat.Prime 5 := by decide
  have hdiv : 5 ∣ (s.map Nat.factorial).prod := by rw [hprod]; decide
  obtain ⟨j, hj, hjd⟩ := hp5.prime.exists_mem_multiset_map_dvd hdiv
  have hj5 := (Nat.Prime.dvd_factorial hp5).1 hjd
  have hj7 : j < 7 := by
    by_contra! h
    have hjfac : j.factorial ∣ 6480 := hprod ▸ Multiset.dvd_prod (Multiset.mem_map_of_mem _ hj)
    exact (by decide : ¬ Nat.factorial 7 ∣ 6480) ((Nat.factorial_dvd_factorial h).trans hjfac)
  obtain rfl | rfl : j = 5 ∨ j = 6 := by omega
  · have hJ := jordan_of_erase_part hj hs (hprod.trans (by decide : 6480 = Nat.factorial 5 * 54))
    exact (by decide : ¬ (Nat.factorial 3) ^ 3 ∣ 54)
      (factorial_pow_dvd_of_prime_pow_dvd hJ Nat.prime_three (by decide : 3 ^ 3 ∣ 54))
  · have hJ := jordan_of_erase_part hj hs (hprod.trans (by decide : 6480 = Nat.factorial 6 * 9))
    exact not_jordan_of_odd (by decide) (by decide) hJ

private theorem three_pow_mod_eight_even {e : ℕ} (he : Even e) : 3 ^ e ≡ 1 [MOD 8] := by
  rcases he with ⟨k, rfl⟩
  rw [← two_mul, pow_mul]
  simpa only [one_pow] using (show 3 ^ 2 ≡ 1 [MOD 8] by decide).pow k

private theorem three_pow_mod_eight_odd {e : ℕ} (he : Odd e) : 3 ^ e ≡ 3 [MOD 8] := by
  rcases he with ⟨k, rfl⟩
  rw [pow_add, pow_mul, pow_one]
  simpa only [one_pow, one_mul] using ((show 3 ^ 2 ≡ 1 [MOD 8] by decide).pow k).mul_right 3

private theorem two_mul_le_two_power (e : ℕ) : 2 * e ≤ 2 ^ e := by
  induction e with
  | zero => decide
  | succ e ih =>
    cases e with
    | zero => decide
    | succ e => rw [pow_succ]; omega

private theorem small_three_exponent {e b : ℕ} (he : 0 < e) (hdiv : 2 ^ e ∣ b)
    (hadjacent : b + 1 = 3 ^ e ∨ 3 ^ e + 1 = b) : e = 1 ∨ e = 2 ∨ e = 4 := by
  let primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h3e : 1 < 3 ^ e := Nat.one_lt_pow he.ne' (by decide)
  have hb : 0 < b := by rcases hadjacent with h | h <;> omega
  rcases Nat.even_or_odd e with hEven | hOdd
  · have he2 : 2 ≤ e := by obtain ⟨a, h⟩ := hEven; omega
    rcases hadjacent with h | h
    · have hminus : 3 ^ e - 1 = b := by omega
      have hval := padicValNat.pow_two_sub_one (x := 3) (by decide) (by decide) he.ne' hEven
      have hv4 : padicValNat 2 4 = 2 := padicValNat.prime_pow 2
      have hv2 : padicValNat 2 2 = 1 := padicValNat.prime_pow 1
      simp only [hminus, Nat.reduceAdd, Nat.reduceSub, hv4, hv2] at hval
      have hle := (padicValNat_dvd_iff_le hb.ne').1 hdiv
      have hbound := (two_mul_le_two_power (padicValNat 2 e)).trans (Nat.le_of_dvd he pow_padicValNat_dvd)
      obtain ⟨a, h⟩ := hEven
      omega
    · have h4 : 4 ∣ b := (pow_dvd_pow 2 he2).trans hdiv
      have h0 := Nat.modEq_zero_iff_dvd.2 h4
      have h2 : b ≡ 2 [MOD 4] := h ▸ ((three_pow_mod_eight_even hEven).of_dvd (by decide : 4 ∣ 8)).add_right 1
      exact ((by decide : ¬ (0 ≡ 2 [MOD 4])) (h0.symm.trans h2)).elim
  · by_cases h : e = 1
    · exact Or.inl h
    · have he3 : 3 ≤ e := by obtain ⟨a, ha⟩ := hOdd; omega
      have h8 : 8 ∣ b := (pow_dvd_pow 2 he3).trans hdiv
      have h0 := Nat.modEq_zero_iff_dvd.2 h8
      have h3 := three_pow_mod_eight_odd hOdd
      rcases hadjacent with h | h
      · have hb1 : b + 1 ≡ 1 [MOD 8] := h0.add_right 1
        exact ((by decide : ¬ (1 ≡ 3 [MOD 8])) (hb1.symm.trans (h ▸ h3))).elim
      · have hb4 : b ≡ 4 [MOD 8] := h ▸ h3.add_right 1
        exact ((by decide : ¬ (0 ≡ 4 [MOD 8])) (h0.symm.trans hb4)).elim

/-- A Jordan–Pólya product of consecutive integers with an odd prime power as one
factor comes from one of the pairs `(2,3)`, `(3,4)` or `(8,9)`. -/
theorem adjacent_odd_prime_power_classification {p e b : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : 0 < e) (hadjacent : b + 1 = p ^ e ∨ p ^ e + 1 = b) (hJ : IsJordanPolya (p ^ e * b)) :
    p = 3 ∧ ((e = 1 ∧ (b = 2 ∨ b = 4)) ∨ (e = 2 ∧ b = 8)) := by
  have hlt : p < 5 := by
    by_contra! h
    exact no_adjacent_large_prime_power hp h he hadjacent hJ
  have hp3' : p = 3 := by
    by_contra h
    have h4 : p = 4 := by omega
    exact (by decide : ¬ Nat.Prime 4) (h4 ▸ hp)
  subst p
  refine ⟨rfl, ?_⟩
  have hdiv := neighbor_factorial_power_dvd Nat.prime_three hJ
  change 2 ^ e ∣ b at hdiv
  rcases small_three_exponent he hdiv hadjacent with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, by norm_num at hadjacent; omega⟩
  · have hb : b = 8 ∨ b = 10 := by norm_num at hadjacent; omega
    rcases hb with rfl | rfl
    · exact Or.inr ⟨rfl, rfl⟩
    · exact ((by decide : ¬ Nat.factorial 5 ∣ 90)
        (prime_factorial_dvd hJ (by decide : Nat.Prime 5) (by decide))).elim
  · have hb : b = 80 ∨ b = 82 := by norm_num at hadjacent; omega
    rcases hb with rfl | rfl
    · exact (not_jordan_6480 hJ).elim
    · exact ((by decide : ¬ (2 : ℕ) ^ 4 ∣ 82) hdiv).elim
private theorem factorial_le_pow_valuation {p j r : ℕ} (hp : p.Prime) (hpj : p ≤ j) (hjr : j ≤ r) :
    j.factorial ≤ r ^ (2 * p * padicValNat p j.factorial) := by
  let prime : Fact p.Prime := ⟨hp⟩
  have hdf := (factorial_pow_dvd_factorial_mul p (j / p)).trans
    (Nat.factorial_dvd_factorial (Nat.mul_div_le j p))
  have hd := (pow_dvd_pow_of_dvd ((Nat.Prime.dvd_factorial hp).2 le_rfl) (j / p)).trans hdf
  have hv := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero j)).1 hd
  have hmod := (Nat.mod_lt j hp.pos).le.trans
    (Nat.le_mul_of_pos_right p (Nat.div_pos hpj hp.pos))
  have hle : j ≤ 2 * p * (j / p) := by
    have he := Nat.div_add_mod j p
    rw [Nat.mul_assoc, two_mul]
    omega
  exact (Nat.factorial_le_pow j).trans ((Nat.pow_le_pow_left hjr _).trans
    (Nat.pow_le_pow_right (by have := hp.pos; omega) (hle.trans (Nat.mul_le_mul_left _ hv))))

private theorem large_factorial_product_le {p r : ℕ} (hp : p.Prime) (s : Multiset ℕ)
    (hs : ∀ j ∈ s, p ≤ j ∧ j ≤ r) :
    (s.map Nat.factorial).prod ≤ r ^ (2 * p * padicValNat p (s.map Nat.factorial).prod) := by
  let prime : Fact p.Prime := ⟨hp⟩
  induction s using Multiset.induction with
  | empty => simp
  | cons j s ih =>
    obtain ⟨hj, hjr⟩ := hs j (Multiset.mem_cons_self _ _)
    rw [Multiset.map_cons, Multiset.prod_cons,
      padicValNat.mul (Nat.factorial_ne_zero j) (factorial_product_ne_zero s), Nat.mul_add, pow_add]
    exact Nat.mul_le_mul (factorial_le_pow_valuation hp hj hjr)
      (ih fun i hi => hs i (Multiset.mem_cons_of_mem hi))

/-- A divisor coprime to all factorials below p forces p-adic valuation in its
factorial product. This applies to the neighbor of a term divisible by all primes below p. -/
theorem rough_divisor_le_pow_valuation {p r C : ℕ} (hp : p.Prime) (hr : 0 < r)
    (s : Multiset ℕ) (hs : ∀ j ∈ s, j ≤ r) (hd : C ∣ (s.map Nat.factorial).prod)
    (hc : ∀ j < p, C.Coprime j.factorial) :
    C ≤ r ^ (2 * p * padicValNat p (s.map Nat.factorial).prod) := by
  let prime : Fact p.Prime := ⟨hp⟩
  let big := s.filter (p ≤ ·)
  let small := s.filter (fun j => ¬ p ≤ j)
  have hsplit : (big.map Nat.factorial).prod * (small.map Nat.factorial).prod =
      (s.map Nat.factorial).prod := by
    rw [← Multiset.prod_add, ← Multiset.map_add, show big + small = s from Multiset.filter_add_not _ _]
  have hcop : C.Coprime (small.map Nat.factorial).prod := by
    apply Nat.coprime_multiset_prod_right_iff.2
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hx
    exact hc j (lt_of_not_ge (Multiset.mem_filter.mp hj).2)
  have hbig : C ∣ (big.map Nat.factorial).prod := hcop.dvd_of_dvd_mul_right (hsplit.symm ▸ hd)
  have hprod := large_factorial_product_le hp big fun j hj =>
    ⟨(Multiset.mem_filter.mp hj).2, hs j (Multiset.mem_filter.mp hj).1⟩
  have hwhole : (big.map Nat.factorial).prod ∣ (s.map Nat.factorial).prod := hsplit ▸ dvd_mul_right _ _
  have hval := (padicValNat_dvd_iff_le (factorial_product_ne_zero s)).1
    ((pow_padicValNat_dvd (p := p)).trans hwhole)
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (factorial_product_ne_zero big)) hbig).trans
    (hprod.trans (Nat.pow_le_pow_right hr (Nat.mul_le_mul_left _ hval)))
private theorem binary_card_bounds {r : ℕ} (s : Multiset ℕ)
    (hs : ∀ j ∈ s, 2 ≤ j ∧ j ≤ r) :
    2 ^ s.card ∣ (s.map Nat.factorial).prod ∧
      (s.map Nat.factorial).prod ∣ r.factorial ^ s.card := by
  induction s using Multiset.induction with
  | empty => simp
  | cons j s ih =>
    have hj := hs j (Multiset.mem_cons_self _ _)
    obtain ⟨hlo, hhi⟩ := ih (fun i hi => hs i (Multiset.mem_cons_of_mem hi))
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ']
    exact ⟨mul_dvd_mul (Nat.dvd_factorial (by decide : 0 < 2) hj.1) hlo,
      mul_dvd_mul (Nat.factorial_dvd_factorial hj.2) hhi⟩

private theorem binary_index_cap (w : ℕ) : 3*(w+4)+2 ≤ 2^(w+4) := by
  induction w with
  | zero => decide
  | succ w ih => rw [show w+1+4 = (w+4)+1 by omega, pow_succ]; omega

private theorem binary_exp_cap (w : ℕ) : 6*(w+6)^2+1 < 3^(w+5) := by
  induction w with
  | zero => decide
  | succ w ih => rw [show w+1+5 = (w+5)+1 by omega, pow_succ (3 : ℕ) (w+5)]; nlinarith [Nat.zero_le (w*w)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem binary_neighbor_certificate : ∀ t : Fin 152, ∀ r : Fin 18, 0 < t.val →
    ((r.val.factorial ∣ 2^t.val * (2^t.val-1) → 2^t.val-1 ∣ r.val.factorial^t.val →
        t.val = 1 ∨ t.val = 2 ∨ t.val = 4) ∧
     (r.val.factorial ∣ 2^t.val * (2^t.val+1) → 2^t.val+1 ∣ r.val.factorial^t.val →
        t.val = 1 ∨ t.val = 3)) := by
  decide +kernel

/-- All positive consecutive pairs with a power of two as one member and a
Jordan–Pólya product. The proof uses the 3-adic valuation of 4^t-1. -/
theorem binary_neighbor_classification {t B : ℕ} (ht : 0 < t)
    (hadj : B + 1 = 2^t ∨ 2^t + 1 = B) (hJ : IsJordanPolya (2^t * B)) :
    (B+1 = 2^t ∧ (t=1 ∨ t=2 ∨ t=4)) ∨ (2^t+1 = B ∧ (t=1 ∨ t=3)) := by
  have twoD : 2 ∣ 2^t := dvd_pow (dvd_refl 2) ht.ne'
  have twoL : 1 < 2^t := Nat.one_lt_pow ht.ne' (by decide)
  have hB : 0 < B := by rcases hadj with h | h <;> omega
  have oddB : ¬ 2 ∣ B := by rcases hadj with h | h <;> omega
  have h2B : 2^t ≤ 2*B := by rcases hadj with h | h <;> omega
  have hQ : 2^t * B ≠ 0 := by positivity
  have h4 : 1 < 4^t := Nat.one_lt_pow ht.ne' (by decide)
  have heq : (2^t-1)*(2^t+1)+1 = 4^t := by
    rw [show (4:ℕ) = 2*2 by decide, mul_pow]
    generalize (2:ℕ)^t = z at twoL ⊢
    cases z with
    | zero => omega
    | succ z => simp only [Nat.succ_sub_one]; ring
  have hd : B ∣ 4^t-1 := by
    rw [show 4^t-1 = (2^t-1)*(2^t+1) by omega]
    rcases hadj with h | h
    · exact (show 2^t-1 = B by omega) ▸ dvd_mul_right (2^t-1) (2^t+1)
    · exact h ▸ dvd_mul_left (2^t+1) (2^t-1)
  let v := 1 + padicValNat 3 t
  have hv : padicValNat 3 (2^t*B) ≤ v := by
    have hl := padicValNat.pow_sub_pow (p := 3) (by decide : Odd 3)
      (by decide : 1 < 4) (by decide : 3 ∣ 4-1) (by decide : ¬ 3 ∣ 4) ht.ne'
    have h3 : padicValNat 3 (4^t-1) = v := by
      simpa only [one_pow, Nat.reduceSub, padicValNat_self, v] using hl
    have hs := (padicValNat_dvd_iff_le (p := 3) (by omega : 4^t-1 ≠ 0)).1
      (pow_padicValNat_dvd.trans hd)
    simpa [padicValNat.mul (by positivity : 2^t ≠ 0) hB.ne', padicValNat.pow,
      padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), h3] using hs
  have htlow : 3^(v-1) ≤ t := by
    simpa [v] using (Nat.le_of_dvd ht (pow_padicValNat_dvd (p := 3) (n := t)))
  obtain ⟨s, hs, hprod⟩ := hJ
  have hne : s ≠ 0 := by
    rintro rfl
    simp at hprod
    nlinarith
  obtain ⟨r, hr, hmax⟩ := Multiset.exists_max_image (fun a : ℕ => a) hne
  have hrdiv : r.factorial ∣ 2^t*B := hprod ▸ Multiset.dvd_prod (Multiset.mem_map_of_mem _ hr)
  have hrcost : r / 3 ≤ padicValNat 3 (2^t*B) := by
    have hdiv := (Nat.factorial_dvd_factorial (Nat.mul_div_le r 3)).trans hrdiv
    have h := (padicValNat_dvd_iff_le (p := 3) hQ).1 (pow_padicValNat_dvd.trans hdiv)
    rw [padicValNat_factorial_mul] at h
    omega
  have hrbound : r ≤ 3*v+2 := by omega
  have hcop (j : ℕ) (hj : j < 3) : B.Coprime j.factorial := by
    interval_cases j
    · simp
    · simp
    · change B.Coprime 2
      exact (Nat.prime_two.coprime_iff_not_dvd.2 oddB).symm
  have hrough := rough_divisor_le_pow_valuation Nat.prime_three (by omega : 0 < 3*v+2) s
    (fun j hj => (hmax j hj).trans hrbound) (hprod.symm ▸ dvd_mul_left B (2^t)) hcop
  rw [hprod] at hrough
  have hsize : B ≤ (3*v+2)^(6*v) :=
    hrough.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hvsmall : v ≤ 5 := by
    by_contra! hbig
    have hbase := binary_index_cap (v-4)
    rw [show v-4+4=v by omega] at hbase
    have hb' := hsize.trans (Nat.pow_le_pow_left hbase _)
    rw [← pow_mul] at hb'
    have hpow : 2^t ≤ 2^(6*v^2+1) := by
      rw [pow_succ, show 6*v^2=v*(6*v) by ring]
      omega
    have ht' := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 hpow
    have hcontra := binary_exp_cap (v-6)
    rw [show v-6+6=v by omega, show v-6+5=v-1 by omega] at hcontra
    omega
  have h17 : r ≤ 17 := by omega
  have hshort := hsize.trans ((Nat.pow_le_pow_left (by omega : 3*v+2 ≤ 17) _).trans
    (Nat.pow_le_pow_right (by decide : 0 < 17) (by omega : 6*v ≤ 30)))
  have ht151 : t ≤ 151 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1
    (h2B.trans ((Nat.mul_le_mul_left 2 hshort).trans (by decide : 2*17^30 ≤ 2^151)))
  obtain ⟨hcard, hwhole⟩ := binary_card_bounds s (fun j hj => ⟨hs j hj, hmax j hj⟩)
  rw [hprod] at hcard hwhole
  have hct := (padicValNat_dvd_iff_le (p := 2) hQ).1 hcard
  rw [padicValNat.mul (by positivity) hB.ne', padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd oddB, add_zero] at hct
  have hbr := ((dvd_mul_left B (2^t)).trans hwhole).trans (pow_dvd_pow r.factorial hct)
  obtain ⟨hminus,hplus⟩ := binary_neighbor_certificate ⟨t,by omega⟩ ⟨r,by omega⟩ ht
  rcases hadj with h | h
  · have hb : 2^t-1 = B := by omega
    exact Or.inl ⟨h, hminus (hb.symm ▸ hrdiv) (hb.symm ▸ hbr)⟩
  · exact Or.inr ⟨h, hplus (h.symm ▸ hrdiv) (h.symm ▸ hbr)⟩

/-- The upper endpoint of a consecutive prime-power pair with a factorial product. -/
private theorem prime_power_pair_max {p t B : ℕ} (hp : p.Prime) (ht : 0 < t)
    (hadj : B + 1 = p ^ t ∨ p ^ t + 1 = B) (hJ : IsJordanPolya (p ^ t * B)) :
    max (p ^ t) B = 2 ∨ max (p ^ t) B = 3 ∨ max (p ^ t) B = 4 ∨
    max (p ^ t) B = 9 ∨ max (p ^ t) B = 16 := by
  by_cases hp2 : p = 2
  · subst p
    rcases binary_neighbor_classification ht hadj hJ with ⟨hb, h | h | h⟩ | ⟨hb, h | h⟩ <;>
      subst t <;> norm_num at hb ⊢ <;> omega
  · obtain ⟨rfl, h⟩ := adjacent_odd_prime_power_classification hp (by have := hp.two_le; omega) ht hadj hJ
    rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- The converse includes factorial witnesses for all five products. -/
theorem consecutive_prime_power_iff {k : ℕ} (hk : 2 ≤ k)
    (hpp : IsPrimePow k ∨ IsPrimePow (k - 1)) :
    IsJordanPolya (k * (k - 1)) ↔ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 9 ∨ k = 16 := by
  constructor
  · intro hJ
    rcases hpp with h | h
    · obtain ⟨p, t, hp, ht, he⟩ := (isPrimePow_nat_iff _).1 h
      have hm := prime_power_pair_max hp ht (B := k - 1) (Or.inl (by omega)) (he ▸ hJ)
      rwa [he, max_eq_left (Nat.sub_le ..)] at hm
    · obtain ⟨p, t, hp, ht, he⟩ := (isPrimePow_nat_iff _).1 h
      have hj' : IsJordanPolya (p ^ t * k) := by rwa [he, mul_comm]
      have hm := prime_power_pair_max hp ht (B := k) (Or.inr (by omega)) hj'
      rwa [he, max_eq_right (Nat.sub_le ..)] at hm
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨{2}, by simp, by decide⟩
    · exact ⟨{3}, by simp, by decide⟩
    · exact ⟨{3, 2}, by simp, by decide⟩
    · exact ⟨{3, 3, 2}, by simp, by decide⟩
    · exact ⟨{5, 2}, by simp, by decide⟩

private theorem seven_factorial_dvd {k : ℕ} (hk : 3 ≤ k) (hJ : IsJordanPolya (k * (k-1)))
    (h1 : ¬ IsPrimePow k) (h2 : ¬ IsPrimePow (k-1)) : (7 : ℕ).factorial ∣ k*(k-1) := by
  have hc : k.Coprime (k-1) := by
    have h : (k - 1 + 1).Coprime (k - 1) := Nat.coprime_self_add_left.2 (by simp)
    exact (show k - 1 + 1 = k by omega) ▸ h
  have hcard := Finset.one_lt_card_iff_nontrivial.2 ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2 ≤ k)).1 h1)
  have hcard' := Finset.one_lt_card_iff_nontrivial.2 ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2 ≤ k-1)).1 h2)
  by_contra hno
  have hsub : (k*(k-1)).primeFactors ⊆ ({2, 3, 5} : Finset ℕ) := by
    intro p hp
    have ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.1 hp
    have hlt : p < 7 := by
      by_contra! hge
      exact hno ((Nat.factorial_dvd_factorial hge).trans (prime_factorial_dvd hJ hpr hd))
    interval_cases p <;> first | decide | norm_num at hpr
  have hu := Finset.card_le_card hsub
  rw [hc.primeFactors_mul, Finset.card_union_of_disjoint hc.disjoint_primeFactors] at hu
  have hthree : ({2, 3, 5} : Finset ℕ).card = 3 := by decide
  omega

/-- An odd upper endpoint greater than one cannot be a Jordan–Pólya number. -/
def H1 : Prop := ∀ a : ℕ, 0 < a → ¬ IsPrimePow (16*a) → ¬ IsPrimePow (16*a+1) →
  (7 : ℕ).factorial ∣ (16*a)*(16*a+1) → ¬ IsJordanPolya ((16*a)*(16*a+1))

/-- With even upper endpoint, the OEIS claim only asks for a factorial product for that endpoint. -/
def H2 : Prop := ∀ a : ℕ, 0 < a → ¬ IsPrimePow (16*a) → ¬ IsPrimePow (16*a-1) →
  (7 : ℕ).factorial ∣ (16*a)*(16*a-1) → IsJordanPolya ((16*a)*(16*a-1)) → IsJordanPolya (16*a)

theorem main : H1 → H2 → OMA.R_oeis_a001013_R2.H2 := by
  intro hplus hminus k s hk h9 _ hs hfact _ hpart
  have hk4 : 4 ≤ k := by have := (hs _ hpart).1; omega
  have hJ := jordan_block_of_factorization hs hfact hpart
  rw [show k-(k-2)=2 by omega] at hJ
  have heq : k.descFactorial 2 = k*(k-1) := by simp [Nat.descFactorial_succ, mul_comm]
  rw [heq] at hJ
  by_cases hpp : IsPrimePow k ∨ IsPrimePow (k-1)
  · rcases (consecutive_prime_power_iff (by omega) hpp).1 hJ with h | h | h | h | h
    · omega
    · omega
    · subst k; exact ⟨{2, 2}, by simp, by decide⟩
    · omega
    · subst k; exact ⟨{2, 2, 2, 2}, by simp, by decide⟩
  · have h1 : ¬ IsPrimePow k := fun h => hpp (Or.inl h)
    have h2 : ¬ IsPrimePow (k-1) := fun h => hpp (Or.inr h)
    have hfac := seven_factorial_dvd hk hJ h1 h2
    have hd : 2^4 ∣ k*(k-1) := (by decide : 2^4 ∣ (7 : ℕ).factorial).trans hfac
    by_cases hpar : 2 ∣ k
    · have hodd : ¬ 2 ∣ k-1 := by omega
      have h16 := ((Nat.prime_two.coprime_iff_not_dvd.2 hodd).pow_left 4).dvd_of_dvd_mul_right hd
      obtain ⟨a, ha⟩ := h16
      change k = 16*a at ha
      rw [ha] at h1 h2 hfac hJ ⊢
      exact hminus a (by omega) h1 h2 hfac hJ
    · have h16 := ((Nat.prime_two.coprime_iff_not_dvd.2 hpar).pow_left 4).dvd_of_dvd_mul_left hd
      obtain ⟨a, ha⟩ := h16
      change k-1 = 16*a at ha
      have hk' : k = 16*a+1 := by omega
      have hfac' : (7 : ℕ).factorial ∣ (16*a)*(16*a+1) := by rw [← hk', ← ha, mul_comm]; exact hfac
      have hJ' : IsJordanPolya ((16*a)*(16*a+1)) := by rw [← hk', ← ha, mul_comm]; exact hJ
      exact (hplus a (by omega) (ha ▸ h2) (hk' ▸ h1) hfac' hJ').elim

end OMA.R_oeis_a001013_R2_H2_R1
