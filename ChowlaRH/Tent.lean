/-
Bhattacharjee's tent and the one-half bound along progressions.

* `tent_bound`: if two ±1 sequences (the rod and `λ`) are compared at the legs
  `n + i`, `i ∈ s`, the finite correlation sums differ by at most twice the number
  of disagreements at the legs.
* `prog_prod_mul_shift`: the product of `λ` along a progression times its shift by
  `d` equals `λ(n) λ(n + k d)`.
* `half_bound`: for every sign `σ`, `σ (Σ A + Σ B) ≤ X + Σ A B` for ±1 sequences.
* `half_bound_prog`: the finite form of the one-half bound for progressions.
-/
import Mathlib
import ChowlaRH.FixedShift

open ArithmeticFunction Finset

namespace ChowlaRH

/-- A product of `±1` values is `±1`. -/
theorem prod_sign {ι : Type*} (s : Finset ι) (f : ι → ℤ) (hf : ∀ i ∈ s, f i = 1 ∨ f i = -1) :
    (∏ i ∈ s, f i) = 1 ∨ (∏ i ∈ s, f i) = -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    have h1 := hf a (mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (mem_insert_of_mem hi))
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

/-- Termwise tent estimate. -/
theorem tent_term (f g : ℕ → ℤ) (hf : ∀ n, f n = 1 ∨ f n = -1) (hg : ∀ n, g n = 1 ∨ g n = -1)
    (s : Finset ℕ) (n : ℕ) :
    |(∏ i ∈ s, f (n + i)) - ∏ i ∈ s, g (n + i)| ≤
      2 * ∑ i ∈ s, (if f (n + i) ≠ g (n + i) then (1 : ℤ) else 0) := by
  classical
  by_cases hall : ∀ i ∈ s, f (n + i) = g (n + i)
  · rw [prod_congr rfl hall, sub_self, abs_zero]
    apply mul_nonneg (by norm_num)
    exact sum_nonneg (fun i _ => by split_ifs <;> norm_num)
  · push Not at hall
    obtain ⟨i, hi, hne⟩ := hall
    have hF := prod_sign s (fun i => f (n + i)) (fun i _ => hf (n + i))
    have hG := prod_sign s (fun i => g (n + i)) (fun i _ => hg (n + i))
    have habs : |(∏ i ∈ s, f (n + i)) - ∏ i ∈ s, g (n + i)| ≤ 2 := by
      rcases hF with hF | hF <;> rcases hG with hG | hG <;> simp [hF, hG]
    have hone : (1 : ℤ) ≤ ∑ j ∈ s, (if f (n + j) ≠ g (n + j) then (1 : ℤ) else 0) := by
      have := single_le_sum (f := fun j => if f (n + j) ≠ g (n + j) then (1 : ℤ) else 0)
        (fun j _ => by split_ifs <;> norm_num) hi
      simpa [hne] using this
    linarith

/-- **Bhattacharjee's tent** (finite form). -/
theorem tent_bound (f g : ℕ → ℤ) (hf : ∀ n, f n = 1 ∨ f n = -1) (hg : ∀ n, g n = 1 ∨ g n = -1)
    (s : Finset ℕ) (X : ℕ) :
    |(∑ n ∈ range X, ∏ i ∈ s, f (n + i)) - ∑ n ∈ range X, ∏ i ∈ s, g (n + i)| ≤
      2 * ∑ i ∈ s, (((range X).filter (fun n => f (n + i) ≠ g (n + i))).card : ℤ) := by
  classical
  rw [← sum_sub_distrib]
  calc |∑ n ∈ range X, ((∏ i ∈ s, f (n + i)) - ∏ i ∈ s, g (n + i))|
      ≤ ∑ n ∈ range X, |(∏ i ∈ s, f (n + i)) - ∏ i ∈ s, g (n + i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ range X, 2 * ∑ i ∈ s, (if f (n + i) ≠ g (n + i) then (1 : ℤ) else 0) :=
        sum_le_sum (fun n _ => tent_term f g hf hg s n)
    _ = 2 * ∑ i ∈ s, (((range X).filter (fun n => f (n + i) ≠ g (n + i))).card : ℤ) := by
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl (fun i _ => ?_)
        rw [card_filter]
        push_cast
        rfl

/-- The pointwise inequality behind the one-half bound. -/
theorem half_term (σ a b : ℤ) (hσ : σ = 1 ∨ σ = -1) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    σ * (a + b) ≤ 1 + a * b := by
  rcases hσ with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- **One-half bound**, finite form: `σ (Σ A + Σ B) ≤ X + Σ A B`. -/
theorem half_bound (A B : ℕ → ℤ) (hA : ∀ n, A n = 1 ∨ A n = -1) (hB : ∀ n, B n = 1 ∨ B n = -1)
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (X : ℕ) :
    σ * ((∑ n ∈ range X, A n) + ∑ n ∈ range X, B n) ≤ X + ∑ n ∈ range X, A n * B n := by
  rw [← sum_add_distrib, mul_sum]
  have : (X : ℤ) = ∑ _n ∈ range X, (1 : ℤ) := by simp
  rw [this, ← sum_add_distrib]
  exact sum_le_sum (fun n _ => half_term σ (A n) (B n) hσ (hA n) (hB n))

/-- Product of `λ` along a progression. -/
noncomputable def progProd (k d n : ℕ) : ℤ := ∏ j ∈ range k, liouville (n + j * d)

theorem progProd_sign (k d n : ℕ) (hn : n ≠ 0) : progProd k d n = 1 ∨ progProd k d n = -1 :=
  prod_sign _ _ (fun j _ => liouville_eq_or (by omega))

/-- `A(n) A(n + d) = λ(n) λ(n + k d)` for the progression product `A`. -/
theorem prog_prod_mul_shift (k d n : ℕ) (hn : n ≠ 0) :
    progProd (k + 1) d n * progProd (k + 1) d (n + d) =
      liouville n * liouville (n + (k + 1) * d) := by
  unfold progProd
  rw [prod_range_succ' (fun j => liouville (n + j * d)), prod_range_succ
    (fun j => liouville (n + d + j * d))]
  have hshift : ∏ j ∈ range k, liouville (n + (j + 1) * d) =
      ∏ j ∈ range k, liouville (n + d + j * d) :=
    prod_congr rfl (fun j _ => by congr 1; ring)
  rw [hshift]
  have hsq : (∏ j ∈ range k, liouville (n + d + j * d)) *
      (∏ j ∈ range k, liouville (n + d + j * d)) = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one (fun j _ => liouville_sq_eq_one (by omega))
  have e1 : n + 0 * d = n := by ring
  have e2 : n + d + k * d = n + (k + 1) * d := by ring
  rw [e1, e2]
  calc (∏ j ∈ range k, liouville (n + d + j * d)) * liouville n *
        ((∏ j ∈ range k, liouville (n + d + j * d)) * liouville (n + (k + 1) * d))
      = ((∏ j ∈ range k, liouville (n + d + j * d)) *
          (∏ j ∈ range k, liouville (n + d + j * d))) *
          (liouville n * liouville (n + (k + 1) * d)) := by ring
    _ = liouville n * liouville (n + (k + 1) * d) := by rw [hsq, one_mul]

/-- **One-half bound along progressions**, finite form (sums over `1 ≤ n ≤ X`):
`σ (Σ A(n) + Σ A(n + d)) ≤ X + Σ λ(n) λ(n + k d)`. -/
theorem half_bound_prog (k d X : ℕ) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    σ * ((∑ n ∈ range X, progProd (k + 1) d (n + 1)) +
        ∑ n ∈ range X, progProd (k + 1) d (n + 1 + d)) ≤
      X + ∑ n ∈ range X, liouville (n + 1) * liouville (n + 1 + (k + 1) * d) := by
  have h := half_bound (fun n => progProd (k + 1) d (n + 1))
    (fun n => progProd (k + 1) d (n + 1 + d))
    (fun n => progProd_sign _ _ _ (by omega)) (fun n => progProd_sign _ _ _ (by omega)) σ hσ X
  have hc : ∀ n ∈ range X, progProd (k + 1) d (n + 1) * progProd (k + 1) d (n + 1 + d) =
      liouville (n + 1) * liouville (n + 1 + (k + 1) * d) :=
    fun n _ => prog_prod_mul_shift k d (n + 1) (by omega)
  rwa [sum_congr rfl hc] at h

end ChowlaRH
