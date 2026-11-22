module
public import Mathlib.Data.Nat.GCD.Basic
public import MIL.Common

example (n : Nat) : n.succ ≠ Nat.zero :=
  Nat.succ_ne_zero n

example (m n : Nat) (h : m.succ = n.succ) : m = n :=
  Nat.succ.inj h

def fac : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * fac n

example : fac 0 = 1 :=
  rfl

example : fac 0 = 1 := by
  rw [fac]

example : fac 0 = 1 := by
  simp [fac]

#check Nat.factorial

example : fac 3 = 6 := by rfl

example (n : ℕ) : fac (n + 1) = (n + 1) * fac n :=
  rfl

example (n : ℕ) : fac (n + 1) = (n + 1) * fac n := by
  rw [fac]

example (n : ℕ) : fac (n + 1) = (n + 1) * fac n := by
  simp [fac]

theorem fac_pos (n : ℕ) : 0 < fac n := by
  induction' n with n ih
  . rw [fac]
    norm_num
  rw [fac]
  apply Nat.mul_pos
  . norm_num
  assumption

theorem dvd_fac {i n : ℕ} (ipos : 0 < i) (ile : i ≤ n) : i ∣ fac n := by
  induction' n with n ih
  . have := Nat.not_lt.mpr ile
    contradiction
  rw [fac]
  rcases Nat.of_le_succ ile with h | h
  . apply dvd_mul_of_dvd_right (ih h)
  rw [h]
  apply dvd_mul_right

theorem pow_two_le_fac (n : ℕ) : 2 ^ (n - 1) ≤ fac n := by
  rcases n with _ | n
  · simp [fac]
  induction' n with n ih
  . simp [fac]
  simp at *
  rw [pow_succ']
  apply mul_le_mul _ ih <;> norm_num

section

variable {α : Type*} (s : Finset ℕ) (f : ℕ → ℕ) (n : ℕ)

#check Finset.sum s f
#check Finset.prod s f

open BigOperators
open Finset

example : s.sum f = ∑ x ∈ s, f x :=
  rfl

example : s.prod f = ∏ x ∈ s, f x :=
  rfl

example : (range n).sum f = ∑ x ∈ range n, f x :=
  rfl

example : (range n).prod f = ∏ x ∈ range n, f x :=
  rfl

example (f : ℕ → ℕ) : ∑ x ∈ range 0, f x = 0 :=
  Finset.sum_range_zero f

example (f : ℕ → ℕ) (n : ℕ) : ∑ x ∈ range n.succ, f x = ∑ x ∈ range n, f x + f n :=
  Finset.sum_range_succ f n

example (f : ℕ → ℕ) : ∏ x ∈ range 0, f x = 1 :=
  Finset.prod_range_zero f

example (f : ℕ → ℕ) (n : ℕ) : ∏ x ∈ range n.succ, f x = (∏ x ∈ range n, f x) * f n :=
  Finset.prod_range_succ f n

example (n : ℕ) : fac n = ∏ i ∈ range n, (i + 1) := by
  induction' n with n ih
  . rw [Finset.prod_range_zero, fac]
  simp [Finset.prod_range_succ, fac, ih, mul_comm]

example (a b c d e f : ℕ) : a * (b * c * f * (d * e)) = d * (a * f * e) * (c * b) := by
  simp [mul_comm, mul_left_comm]

theorem sum_id (n : ℕ) : ∑ i ∈ range (n + 1), i = n * (n + 1) / 2 := by
  symm
  apply Nat.div_eq_of_eq_mul_right
  . norm_num
  induction' n with n ih
  . simp
  rw [Finset.sum_range_succ, mul_add 2, ← ih]
  ring

theorem sum_sqr (n : ℕ) : ∑ i ∈ range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) / 6 := by
  symm
  apply Nat.div_eq_of_eq_mul_right
  . norm_num
  induction' n with n ih
  . simp
  rw [Finset.sum_range_succ, mul_add 6, ← ih]
  ring

end

inductive MyNat where
  | zero : MyNat
  | succ : MyNat → MyNat

namespace MyNat

def add : MyNat → MyNat → MyNat
  | x, zero => x
  | x, succ y => succ (add x y)

def mul : MyNat → MyNat → MyNat
  | _, zero => zero
  | x, succ y => add (mul x y) x

theorem zero_add (n : MyNat) : add zero n = n := by
  induction' n with n ih
  . simp [add]
  rw [add, ih]

theorem succ_add (m n : MyNat) : add (succ m) n = succ (add m n) := by
  induction' n with n ih
  . rw [add, add]
  simp [add, ih]

theorem add_comm (m n : MyNat) : add m n = add n m := by
  induction' n with n ih
  . rw [zero_add, add]
  rw [add, ih, succ_add]

theorem add_succ (m n : MyNat) : add m (succ n) = succ (add m n) := by
  rw [add_comm m, succ_add, add_comm]

theorem add_assoc (m n k : MyNat) : add (add m n) k = add m (add n k) := by
  induction' k with k ih
  . rw [add, add]
  have h1: (m.add n).add k.succ = ((m.add n).add k).succ := by
    rw [add_succ]
  have h2: m.add (n.add k.succ) = (m.add (n.add k)).succ := by
    rw [add_succ, add_succ]
  simp [h1, h2, ih]

theorem mul_add (m n k : MyNat) : mul m (add n k) = add (mul m n) (mul m k) := by
  induction' k with k ih
  . rw [mul, add, add]
  rw [add_succ, mul, mul, ih, add_assoc]

theorem zero_mul (n : MyNat) : mul zero n = zero := by
  induction' n with n ih
  . rw [mul]
  rw [mul, ih, add]

theorem succ_mul (m n : MyNat) : mul (succ m) n = add (mul m n) n := by
  induction' n with n ih
  . rw [mul, mul, add]
  rw [mul, add_succ, add_succ, ih, mul, add_assoc, add_assoc, add_comm m n]

theorem mul_comm (m n : MyNat) : mul m n = mul n m := by
  induction' n with n ih
  . rw [zero_mul, mul]
  rw [mul, succ_mul, ih]
end MyNat
