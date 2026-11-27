module
public import Mathlib.Data.Nat.Prime.Basic
public import MIL.Common

open BigOperators

namespace C05S03

theorem two_le {m : ℕ} (h0 : m ≠ 0) (h1 : m ≠ 1) : 2 ≤ m := by
  cases m; contradiction
  case succ m =>
    cases m; contradiction
    repeat apply Nat.succ_le_succ
    apply zero_le

example {m : ℕ} (h0 : m ≠ 0) (h1 : m ≠ 1) : 2 ≤ m := by
  by_contra h
  push Not at h
  interval_cases m <;> contradiction

example {m : ℕ} (h0 : m ≠ 0) (h1 : m ≠ 1) : 2 ≤ m := by
  by_contra h
  push Not at h
  revert h0 h1
  revert h m
  decide

theorem exists_prime_factor {n : Nat} (h : 2 ≤ n) : ∃ p : Nat, p.Prime ∧ p ∣ n := by
  by_cases np: Nat.Prime n
  . use n
  induction' n using Nat.strong_induction_on with n ih
  rw [Nat.prime_def_lt] at np
  push Not at np
  rcases np h with ⟨m, mltn, mdvdn, mne1⟩
  by_cases mp: Nat.Prime m
  . use m
  have mne0: m ≠ 0 := by
    apply Nat.ne_zero_iff_zero_lt.mpr
    apply Nat.pos_of_dvd_of_pos mdvdn
    exact Nat.zero_lt_of_lt h
  have mge2: m ≥ 2 := two_le mne0 mne1
  have := ih m mltn mge2 mp
  rcases this with ⟨p, pp, pdvdm⟩
  use p, pp
  exact Nat.dvd_trans pdvdm mdvdn

theorem primes_infinite : ∀ n, ∃ p > n, Nat.Prime p := by
  intro n
  have mge2 : Nat.factorial n + 1 ≥ 2 := by
    induction' n with n ih
    . rw [Nat.factorial]
    rw [Nat.factorial_succ]
    simp at *
    apply le_trans ih
    apply Nat.le_mul_of_pos_left n.factorial
    norm_num

  have := exists_prime_factor mge2
  rcases this with ⟨p, pp, pdvdm⟩
  use p
  constructor
  . by_contra! plen
    have : p ∣ n.factorial := by
      apply Nat.dvd_factorial _ plen
      apply Nat.Prime.pos pp
    have : p = 1 := by
      have := Nat.dvd_sub pdvdm this
      simp at this
      exact this
    rw [Nat.prime_def_lt] at pp
    linarith

  exact pp

open Finset

section
variable {α : Type*} [DecidableEq α] (r s t : Finset α)

example : r ∩ (s ∪ t) ⊆ r ∩ s ∪ r ∩ t := by
  rw [subset_iff]
  rintro x
  rw [mem_inter, mem_union, mem_union, mem_inter, mem_inter]
  tauto

example : r ∩ (s ∪ t) ⊆ r ∩ s ∪ r ∩ t := by
  simp [subset_iff]
  intro x
  tauto

example : r ∩ s ∪ r ∩ t ⊆ r ∩ (s ∪ t) := by
  simp [subset_iff]
  intro x
  tauto

example : r ∩ s ∪ r ∩ t = r ∩ (s ∪ t) := by
  ext x
  simp
  tauto

end

section
variable {α : Type*} [DecidableEq α] (r s t : Finset α)

example : (r ∪ s) ∩ (r ∪ t) = r ∪ s ∩ t := by
  ext x
  simp
  tauto

example : (r \ s) \ t = r \ (s ∪ t) := by
  ext x
  simp
  tauto

end

example (s : Finset ℕ) (n : ℕ) (h : n ∈ s) : n ∣ ∏ i ∈ s, i :=
  Finset.dvd_prod_of_mem _ h

theorem _root_.Nat.Prime.eq_of_dvd_of_prime {p q : ℕ}
      (prime_p : Nat.Prime p) (prime_q : Nat.Prime q) (h : p ∣ q) :
    p = q := by
  rcases Nat.Prime.eq_one_or_self_of_dvd prime_q p h  with hp | hp
  . have := Nat.Prime.ne_one prime_p
    exact absurd hp this
  exact hp

theorem mem_of_dvd_prod_primes {s : Finset ℕ} {p : ℕ} (prime_p : p.Prime) :
    (∀ n ∈ s, Nat.Prime n) → (p ∣ ∏ n ∈ s, n) → p ∈ s := by
  rintro h0 h1
  induction' s using Finset.induction_on with a s ans ih
  . simp at h1
    linarith [prime_p.two_le]
  simp at *
  rcases h0 with ⟨prime_a, sprimes⟩
  simp [Finset.prod_insert ans, prime_p.dvd_mul] at h1

  rcases h1 with h1 | h1
  . left
    apply _root_.Nat.Prime.eq_of_dvd_of_prime prime_p prime_a h1
  . right
    exact ih sprimes h1

example (s : Finset ℕ) (x : ℕ) : x ∈ s.filter Nat.Prime ↔ x ∈ s ∧ x.Prime :=
  mem_filter

theorem primes_infinite' : ∀ s : Finset Nat, ∃ p, Nat.Prime p ∧ p ∉ s := by
  intro s
  set P := s.filter Nat.Prime with p_def
  set prod := (∏ n ∈ P, n) with prod_def

  have : prod + 1 ≥ 2 := by
    simp
    apply Finset.one_le_prod
    simp [p_def]
    intro _ _ ppi
    exact Nat.Prime.one_le ppi

  rcases exists_prime_factor this with ⟨p, pp, pdvdprod1⟩
  use p, pp
  intro ps

  have : p ∈ P := by
    apply mem_filter.mpr
    use ps
  have : p ∣ prod := by
    simp [prod_def]
    exact dvd_prod_of_mem id this
  have : p = 1 := by
    have := Nat.dvd_sub pdvdprod1 this
    simp at this
    exact this

  rw [Nat.prime_def_lt] at pp
  linarith

theorem bounded_of_ex_finset (Q : ℕ → Prop) :
    (∃ s : Finset ℕ, ∀ k, Q k → k ∈ s) → ∃ n, ∀ k, Q k → k < n := by
  rintro ⟨s, hs⟩
  use s.sup id + 1
  intro k Qk
  apply Nat.lt_succ_of_le
  show id k ≤ s.sup id
  apply le_sup
  exact hs k Qk


theorem ex_finset_of_bounded (Q : ℕ → Prop) [DecidablePred Q] :
    (∃ n, ∀ k, Q k → k ≤ n) → ∃ s : Finset ℕ, ∀ k, Q k ↔ k ∈ s := by
  rintro ⟨n, hn⟩
  use (range (n + 1)).filter Q
  intro k
  simpa using hn k

example : 27 % 4 = 3 := by norm_num

example (n : ℕ) : (4 * n + 3) % 4 = 3 := by
  rw [add_comm, Nat.add_mul_mod_self_left]

theorem mod_4_eq_3_or_mod_4_eq_3 {m n : ℕ} (h : m * n % 4 = 3) : m % 4 = 3 ∨ n % 4 = 3 := by
  revert h
  rw [Nat.mul_mod]
  have : m % 4 < 4 := by
    apply Nat.mod_lt; norm_num
  interval_cases m % 4 <;> simp [-Nat.mul_mod_mod]
  have : n % 4 < 4 := by
    apply Nat.mod_lt; norm_num
  interval_cases n % 4 <;> simp

theorem two_le_of_mod_4_eq_3 {n : ℕ} (h : n % 4 = 3) : 2 ≤ n := by
  apply two_le
  . intro n; simp [n] at h
  . intro n; simp [n] at h

theorem aux {m n : ℕ} (h₀ : m ∣ n) (h₁ : 2 ≤ m) (h₂ : m < n) : n / m ∣ n ∧ n / m < n := by
  constructor
  . exact Nat.div_dvd_of_dvd h₀
  apply Nat.div_lt_self <;> linarith

theorem exists_prime_factor_mod_4_eq_3 {n : Nat} (h : n % 4 = 3) :
    ∃ p : Nat, p.Prime ∧ p ∣ n ∧ p % 4 = 3 := by
  induction' n using Nat.strong_induction_on with n ih
  by_cases np : n.Prime
  . use n
  have nge2 := two_le_of_mod_4_eq_3 h
  rw [Nat.prime_def_lt] at np
  push Not at np
  rcases np nge2 with ⟨m, mltn, mdvdn, mne1⟩

  have mne0 : m ≠ 0 := by
    apply Nat.ne_zero_iff_zero_lt.mpr
    apply Nat.pos_of_dvd_of_pos mdvdn
    exact Nat.zero_lt_of_lt nge2

  rcases aux mdvdn (two_le mne0 mne1) mltn with ⟨npdvdn, npltn⟩

  have : m * (n / m) % 4 = 3 := by
    rw [Nat.mul_div_cancel' mdvdn, h]
  rcases mod_4_eq_3_or_mod_4_eq_3 this with h' | h'
  . rcases ih m mltn h' with ⟨p', _, pdvdnp, _⟩
    have : p' ∣ n := dvd_trans pdvdnp mdvdn
    use p'
  rcases ih (n/m) npltn h' with ⟨p', _, pdvdnp, _⟩
  have : p' ∣ n := dvd_trans pdvdnp npdvdn
  use p'

example (m n : ℕ) (s : Finset ℕ) (h : m ∈ erase s n) : m ≠ n ∧ m ∈ s := by
  rwa [mem_erase] at h

example (m n : ℕ) (s : Finset ℕ) (h : m ∈ erase s n) : m ≠ n ∧ m ∈ s := by
  simp at h
  assumption

theorem primes_mod_4_eq_3_infinite' : ∀ s : Finset Nat, ∃ p, Nat.Prime p ∧ p % 4 = 3 ∧ p ∉ s := by
  intro s
  let P := s.filter (fun p => Nat.Prime p ∧ p % 4 = 3)
  let P_no_3 := erase P 3
  let prod := ∏ x ∈ P_no_3, x

  have prod_mod: (4 * prod + 3) % 4 = 3 := by
    simp

  rcases exists_prime_factor_mod_4_eq_3 prod_mod with ⟨p, p_prime, p_dvd, p_mod⟩
  use p, p_prime, p_mod
  intro ps

  by_cases p3 : p = 3
  . have : 3 ∣ prod := by
      simp [p3] at p_dvd
      apply Nat.Coprime.dvd_of_dvd_mul_left (by norm_num: Nat.Coprime 3 4) p_dvd

    have : 3 ∈ P_no_3 := by
      apply mem_of_dvd_prod_primes _ _ this
      . norm_num
      intro n np
      simp [P_no_3, P] at np
      exact np.2.2.1

    simp [P_no_3] at this

  have : p ∈ P_no_3 := by
    simp [P_no_3, P]
    constructor
    . exact p3
    use ps

  have : p ∣ prod := dvd_prod_of_mem id this
  have : p ∣ 3 := by
    have : p ∣ 4 * prod := by apply Nat.dvd_mul_left_of_dvd this 4
    have := Nat.dvd_sub p_dvd this
    simp at this
    exact this
  have : p = 3 := by
    apply _root_.Nat.Prime.eq_of_dvd_of_prime p_prime
    norm_num
    exact this

  contradiction

theorem primes_mod_4_eq_3_infinite : ∀ n, ∃ p > n, Nat.Prime p ∧ p % 4 = 3 := by
  intro n
  let s := (range (n + 1)).filter (fun p => Nat.Prime p ∧ p % 4 = 3)
  rcases primes_mod_4_eq_3_infinite' s with ⟨p, prime_p, p_mod, pnins⟩
  have : p > n := by
    by_contra! plen
    have : p ∈ s := by
      simp [s]
      use plen
    contradiction
  use p
