module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Tactic

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β] (s t : Finset α) (f : α → β)

example : #(s ×ˢ t) = #s * #t := by rw [card_product]
example : #(s ×ˢ t) = #s * #t := by simp

example : #(s ∪ t) = #s + #t - #(s ∩ t) := by rw [card_union]

example (h : Disjoint s t) : #(s ∪ t) = #s + #t := by rw [card_union_of_disjoint h]
example (h : Disjoint s t) : #(s ∪ t) = #s + #t := by simp [h]

example (h : Function.Injective f) : #(s.image f) = #s := by rw [card_image_of_injective _ h]

example (h : Set.InjOn f s) : #(s.image f) = #s := by rw [card_image_of_injOn h]

section
open Fintype

variable {α β : Type*} [Fintype α] [Fintype β]

example : card (α × β) = card α * card β := by simp

example : card (α ⊕ β) = card α + card β := by simp

example (n : ℕ) : card (Fin n → α) = (card α)^n := by simp

variable {n : ℕ} {γ : Fin n → Type*} [∀ i, Fintype (γ i)]

example : card ((i : Fin n) → γ i) = ∏ i, card (γ i) := by simp

example : card (Σ i, γ i) = ∑ i, card (γ i) := by simp

end

#check Disjoint

example (m n : ℕ) (h : m ≥ n) :
    card (range n ∪ (range n).image (fun i ↦ m + i)) = 2 * n := by
  rw [card_union_of_disjoint]
  . rw [card_range, card_image_of_injective, card_range]
    . omega
    . apply add_right_injective
  . simp [disjoint_iff_ne]
    omega

def triangle (n : ℕ) : Finset (ℕ × ℕ) := {p ∈ range (n+1) ×ˢ range (n+1) | p.1 < p.2}

example (n : ℕ) : #(triangle n) = (n + 1) * n / 2 := by
  have : triangle n = (range (n+1)).biUnion (fun j ↦ (range j).image (., j)) := by
    ext ⟨p1, p2⟩
    simp [triangle]
    rintro p1ltp2 p2len
    exact le_trans (le_of_lt p1ltp2) p2len
  rw [this, card_biUnion]; swap
  . intro x _ y _ xney
    simp [disjoint_iff_ne, xney]
  transitivity (∑ i ∈ range (n + 1), i)
  . congr; ext i
    rw [card_image_of_injective, card_range]
    . intro i1 i2; simp
  rw [sum_range_id]
  simp

example (n : ℕ) : #(triangle n) = (n + 1) * n / 2 := by
  have : triangle n ≃ Σ i : Fin (n + 1), Fin i.val :=
  {
    toFun := by
      rintro ⟨⟨i, j⟩, hp⟩
      have : (i ≤ n ∧ j ≤ n) ∧ i < j := by simpa [triangle] using hp
      exact ⟨⟨j, by linarith⟩, ⟨i, by linarith⟩⟩
    invFun := by
      rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
      use ⟨i, j⟩
      simp [triangle]
      have h1: j ≤ n := by linarith
      have h2: i < j := by linarith
      omega
    left_inv := by intro i; rfl
    right_inv := by intro i; rfl
  }
  rw [← Fintype.card_coe]
  trans;
  apply (Fintype.card_congr this)
  rw [Fintype.card_sigma, sum_fin_eq_sum_range]
  convert! Finset.sum_range_id (n + 1)
  simp_all

example (n : ℕ) : #(triangle n) = (n + 1) * n / 2 := by
  apply Nat.eq_div_of_mul_eq_right (by norm_num)
  let turn (p : ℕ × ℕ) : ℕ × ℕ := (n - 1 - p.1, n - p.2)
  calc 2 * #(triangle n)
      = #(triangle n) + #(triangle n) := by
          rw [two_mul]
    _ = #(triangle n) + #(triangle n |>.image turn) := by
          have : #(triangle n) =  #(triangle n |>.image turn) := by
            simp [triangle, turn]
            rw [Finset.card_image_iff.mpr]
            intro ⟨x1, y1⟩ hp1 ⟨x2, y2⟩ hp2
            simp_all
            omega
          rw [this]
    _ = #(range n ×ˢ range (n + 1)) := by
          rw [← card_union_of_disjoint]
          . congr; ext i
            constructor
            . rintro h
              rcases Finset.mem_union.mp h with h | h
              . simp [triangle] at *
                omega
              simp [triangle, turn] at *
              rcases h with ⟨a, b, ⟨h1, h2, heq⟩⟩
              omega
            simp
            rintro i1 i2
            by_cases h: i.1 < i.2
            . left
              simp [triangle]
              omega
            right
            push Not at h
            simp [triangle, turn]
            use (n - 1 - i.1), (n - i.2)
            constructor
            . omega
            ext <;> omega
          simp [disjoint_iff_ne, triangle, turn]
          omega
    _ = (n + 1) * n := by
          simp
          rw [mul_comm]

def triangle' (n : ℕ) : Finset (ℕ × ℕ) := {p ∈ range n ×ˢ range n | p.1 ≤ p.2}

example (n : ℕ) : #(triangle' n) = #(triangle n) := by
  let turn (p : ℕ × ℕ) : ℕ × ℕ := (n - p.2, n - 1 - p.1)
  symm;
  calc #(triangle n) = #(triangle n |>.image turn) := by
        simp [triangle, turn]
        rw [Finset.card_image_iff.mpr]
        intro ⟨x1, y1⟩ hp1 ⟨x2, y2⟩ hp2
        simp_all
        omega
     _ = #(triangle' n) := by
        simp [triangle, turn, triangle']
        congr; ext x; simp
        constructor
        . rintro ⟨_, _, _, hx⟩
          subst hx
          omega
        rintro _
        use n - 1 - x.2, n - x.1
        constructor
        . omega
        ext <;> omega

section
open Classical
variable (s t : Finset ℕ) (a b : ℕ)

theorem doubleCounting {α β : Type*} (s : Finset α) (t : Finset β)
    (r : α → β → Prop)
    (h_left : ∀ a ∈ s, 3 ≤ #{b ∈ t | r a b})
    (h_right : ∀ b ∈ t, #{a ∈ s | r a b} ≤ 1) :
    3 * #(s) ≤ #(t) := by
    calc
      3 * #(s) = 3 * ∑ a ∈ s, 1 := by
        congr 1;
        apply card_eq_sum_ones
      _ = ∑ a ∈ s, 3 := mul_sum s (fun i ↦ 1) 3
      _ ≤ ∑ a ∈ s, #{b ∈ t | r a b } := sum_le_sum h_left
      _ = ∑ a ∈ s, ∑ b ∈ t, if r a b then 1 else 0 := by simp
      _ = ∑ b ∈ t, ∑ a ∈ s, if r a b then 1 else 0 := sum_comm
      _ = ∑ b ∈ t, #{a ∈ s | r a b } := by simp
      _ ≤ ∑ b ∈ t, 1 := sum_le_sum h_right
      _ = #(t) := by
        symm;
        apply card_eq_sum_ones

example (m k : ℕ) (h : m ≠ k) (h' : m / 2 = k / 2) : m = k + 1 ∨ k = m + 1 := by omega

example {n : ℕ} (A : Finset ℕ)
    (hA : #(A) = n + 1)
    (hA' : A ⊆ range (2 * n)) :
    ∃ m ∈ A, ∃ k ∈ A, Nat.Coprime m k := by

  have hf : ∀ x ∈ A, x / 2 ∈ range n := by
    intro x xA
    rw [mem_range, ]
    apply Nat.div_lt_of_lt_mul
    exact mem_range.mp (hA' xA)

  have hn : #(range n) * 1 < #(A) := by
    simp [hA]
  have h := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hn
  rcases h with ⟨y, yn, hy⟩
  simp only [one_lt_card, mem_filter] at hy

  rcases hy with ⟨m, hm, k, hk, hmk⟩
  have : m = k + 1 ∨ k = m + 1 := by omega
  use m, hm.1, k, hk.1
  rcases this with h | h <;> simp [h]
