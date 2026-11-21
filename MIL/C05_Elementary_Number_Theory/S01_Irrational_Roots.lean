module
public import MIL.Common
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic

#print Nat.Coprime

example (m n : Nat) (h : m.Coprime n) : m.gcd n = 1 :=
  h

example (m n : Nat) (h : m.Coprime n) : m.gcd n = 1 := by
  rw [Nat.Coprime] at h
  exact h

example : Nat.Coprime 12 7 := by norm_num

example : Nat.gcd 12 8 = 4 := by norm_num

#check Nat.prime_def_lt

example (p : ℕ) (prime_p : Nat.Prime p) : 2 ≤ p ∧ ∀ m : ℕ, m < p → m ∣ p → m = 1 := by
  rwa [Nat.prime_def_lt] at prime_p

#check Nat.Prime.eq_one_or_self_of_dvd

example (p : ℕ) (prime_p : Nat.Prime p) : ∀ m : ℕ, m ∣ p → m = 1 ∨ m = p :=
  prime_p.eq_one_or_self_of_dvd

example : Nat.Prime 17 := by norm_num

-- commonly used
example : Nat.Prime 2 :=
  Nat.prime_two

example : Nat.Prime 3 :=
  Nat.prime_three

#check Nat.Prime.dvd_mul
#check Nat.Prime.dvd_mul Nat.prime_two
#check Nat.prime_two.dvd_mul

theorem even_of_even_sqr {m : ℕ} (h : 2 ∣ m ^ 2) : 2 ∣ m := by
  rw [pow_two, Nat.prime_two.dvd_mul] at h
  cases h <;> assumption

example {m : ℕ} (h : 2 ∣ m ^ 2) : 2 ∣ m :=
  Nat.Prime.dvd_of_dvd_pow Nat.prime_two h

example (a b c : Nat) (h : a * b = a * c) (h' : a ≠ 0) : b = c :=
  -- apply? suggests the following:
  (mul_right_inj' h').mp h

example {m n : ℕ} (coprime_mn : m.Coprime n) : m ^ 2 ≠ 2 * n ^ 2 := by
  intro sqr_eq
  have : 2 ∣ m := by
    apply even_of_even_sqr
    apply dvd_of_mul_right_eq
    symm
    exact sqr_eq
  obtain ⟨k, meq⟩ := dvd_iff_exists_eq_mul_left.mp this
  have : 2 * (2 * k ^ 2) = 2 * n ^ 2 := by
    rw [← sqr_eq, meq]
    ring
  have : 2 * k ^ 2 = n ^ 2 := by
    apply (mul_right_inj' _).mp this
    norm_num
  have : 2 ∣ n := by
    apply even_of_even_sqr
    apply dvd_of_mul_right_eq
    exact this
  have : 2 ∣ m.gcd n := by
    expose_names
    exact Nat.dvd_gcd this_1 this
  have : 2 ∣ 1 := by
    rw [coprime_mn] at this
    exact this
  norm_num at this

example {m n p : ℕ} (coprime_mn : m.Coprime n) (prime_p : p.Prime) : m ^ 2 ≠ p * n ^ 2 := by
  intro sqr_eq
  have : p ∣ m ^ 2 := by
    apply dvd_of_mul_right_eq (n ^ 2)
    symm
    exact sqr_eq
  have : p ∣ m  := Nat.Prime.dvd_of_dvd_pow prime_p this
  obtain ⟨k, meq⟩ := dvd_iff_exists_eq_mul_left.mp this
  have : p * (p * k ^ 2) = p * n ^ 2 := by
    rw [← sqr_eq, meq]
    ring
  have : p * k ^ 2 = n ^ 2 := by
    apply (mul_right_inj' _).mp this
    exact Nat.ne_zero_of_lt (Nat.Prime.two_le prime_p)
  have : p ∣ n ^ 2 := by
    apply dvd_of_mul_right_eq (k ^ 2)
    exact this
  have : p ∣ n  := Nat.Prime.dvd_of_dvd_pow prime_p this
  have : p ∣ m.gcd n := by
    expose_names
    exact Nat.dvd_gcd this_2 this
  have : p ∣ 1 := by
    rw [coprime_mn] at this
    exact this
  have : p ≤ 1 := by
    apply Nat.le_of_dvd
    apply one_pos
    exact this
  have : p ≥ 2 := Nat.Prime.two_le prime_p
  have : 2 ≤ 1 := by
    expose_names
    exact Nat.le_trans this this_9
  norm_num at this

#check Nat.primeFactorsList
#check Nat.prime_of_mem_primeFactorsList
#check Nat.prod_primeFactorsList
#check Nat.primeFactorsList_unique

theorem factorization_mul' {m n : ℕ} (mnez : m ≠ 0) (nnez : n ≠ 0) (p : ℕ) :
    (m * n).factorization p = m.factorization p + n.factorization p := by
  rw [Nat.factorization_mul mnez nnez]
  rfl

theorem factorization_pow' (n k p : ℕ) :
    (n ^ k).factorization p = k * n.factorization p := by
  rw [Nat.factorization_pow]
  rfl

theorem Nat.Prime.factorization' {p : ℕ} (prime_p : p.Prime) :
    p.factorization p = 1 := by
  rw [prime_p.factorization]
  simp

example {m n p : ℕ} (nnz : n ≠ 0) (prime_p : p.Prime) : m ^ 2 ≠ p * n ^ 2 := by
  intro sqr_eq
  let np := (p * n ^ 2).factorization p
  have h: 2 ∣ (m ^ 2).factorization p := by
    have := factorization_pow' m 2 p
    rw [this]
    apply Nat.dvd_mul_right 2 (m.factorization p)
  have h': ¬ 2 ∣ (m ^ 2).factorization p := by
    intro neq
    rw [sqr_eq] at neq
    have nnez : n ^ 2 ≠ 0 := pow_ne_zero 2 nnz
    have pnez :p ≠ 0 := Nat.Prime.ne_zero prime_p
    have := factorization_mul' pnez nnez p
    rw [Nat.Prime.factorization' prime_p] at this
    rw [factorization_pow'] at this
    rw [this] at neq
    omega

  exact h' h

example {m n k r : ℕ} (nnz : n ≠ 0) (pow_eq : m ^ k = r * n ^ k) {p : ℕ} :
    k ∣ r.factorization p := by
  by_cases r0 : r = 0
  . rw [r0]
    simp
  have eq1 : (m ^ k).factorization p = k * m.factorization p := by
    apply factorization_pow'
  have nk_nez : n ^ k  ≠ 0 := pow_ne_zero k nnz
  have eq2 : (r * n ^ k).factorization p = r.factorization p + k * n.factorization p := by
    rw [← factorization_pow' n k, ← factorization_mul' r0 nk_nez p]
  have : k * m.factorization p % k = (r.factorization p + k * n.factorization p) % k := by
    rw [← eq1, pow_eq, eq2]
  rw [Nat.add_mul_mod_self_left, Nat.mul_mod_right, eq_comm] at this
  exact Nat.dvd_of_mod_eq_zero this

#check multiplicity
