import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1

/-! Enclose pi by Machin's formula with integer-rounded alternating sums.
Credit: @xmx-114514. -/

open Finset Filter
open scoped Topology

namespace PiEnclosure

def den (d i : ℕ) := d ^ (2*i+1) * (2*i+1)

def block (s d b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => block s d b n + s / den d (2*n+b)

lemma roundTerm (s d i : ℕ) (hd : 1 < d) :
    (↑(s / den d i) : ℝ) ≤ (s : ℝ) / den d i ∧
    (s : ℝ) / den d i ≤ (↑(s / den d i) : ℝ) + 1 := by
  have hp : 0 < den d i := by unfold den; positivity
  have hr : (0 : ℝ) < den d i := by exact_mod_cast hp
  rw [le_div_iff₀ hr, div_le_iff₀ hr]
  constructor
  · exact_mod_cast Nat.div_mul_le_self s (den d i)
  · exact_mod_cast (Nat.lt_div_mul_add hp (a := s)).le.trans
      (by rw [Nat.add_mul, one_mul])

lemma roundSum (s d : ℕ) (hd : 1 < d) (k : ℕ) :
    let x := ∑ i ∈ range (2*k), (-1 : ℝ)^i * ((s : ℝ) / den d i)
    (block s d 0 k : ℝ) - block s d 1 k - k ≤ x ∧
      x ≤ (block s d 0 k : ℝ) - block s d 1 k + k := by
  dsimp only
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by ring, sum_range_succ, sum_range_succ,
      pow_succ, show (-1 : ℝ)^(2*k) = 1 by simp]
    simp only [block, Nat.add_zero, Nat.cast_add, Nat.cast_succ]
    have h₁ := roundTerm s d (2*k) hd
    have h₂ := roundTerm s d (2*k+1) hd
    constructor <;> linarith

lemma bounds (s d k : ℕ) (hd : 1 < d) (hk : s ≤ den d (2*k)) :
    (block s d 0 k : ℝ) - block s d 1 k - k ≤ s * Real.arctan (d : ℝ)⁻¹ ∧
    s * Real.arctan (d : ℝ)⁻¹ ≤ (block s d 0 k : ℝ) - block s d 1 k + k + 1 := by
  let f (i : ℕ) : ℝ := (s : ℝ) / den d i
  have ha : Antitone f := by
    intro i j hij
    have hpos : 0 < den d i := by unfold den; positivity
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg s) (by exact_mod_cast hpos)
    apply Nat.cast_le.mpr
    unfold den
    gcongr
    exact hd.le
  have hx : ‖(d : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hd)
  have hs : Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ)^i * f i) atTop
      (𝓝 (s * Real.arctan (d : ℝ)⁻¹)) := by
    have h := ((Real.hasSum_arctan hx).mul_left (s : ℝ)).tendsto_sum_nat
    convert h using 1
    funext n
    refine sum_congr rfl fun i _ => ?_
    simp only [f, den, Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      inv_pow, div_eq_mul_inv, mul_inv_rev]
    ring
  have lo := ha.alternating_series_le_tendsto hs k
  have hi := ha.tendsto_le_alternating_series hs k
  rw [sum_range_succ, show (-1 : ℝ)^(2*k) = 1 by simp, one_mul] at hi
  have last : f (2*k) ≤ 1 := by
    have hp : 0 < den d (2*k) := by unfold den; positivity
    exact (div_le_one (by exact_mod_cast hp : (0 : ℝ) < den d (2*k))).mpr
      (by exact_mod_cast hk)
  exact ⟨(roundSum s d hd k).1.trans lo,
    hi.trans (add_le_add (roundSum s d hd k).2 last)⟩

lemma certify (s p : ℕ) (h₅ : 10*s ≤ den 5 (2*270)) (h₂ : 10*s ≤ den 239 (2*80))
    (lo : 10*p + 16*(block (10*s) 5 1 270 + 270) + 4*(block (10*s) 239 0 80 + 81) ≤
      16*block (10*s) 5 0 270 + 4*block (10*s) 239 1 80)
    (hi : 16*(block (10*s) 5 0 270 + 271) + 4*(block (10*s) 239 1 80 + 80) ≤
      10*(p+9376) + 16*block (10*s) 5 1 270 + 4*block (10*s) 239 0 80) :
    (p : ℝ) ≤ (s : ℝ) * Real.pi ∧ (s : ℝ) * Real.pi ≤ ((p+9376 : ℕ) : ℝ) := by
  obtain ⟨a,b⟩ := bounds (10*s) 5 270 (by decide) h₅
  obtain ⟨c,d⟩ := bounds (10*s) 239 80 (by decide) h₂
  have hm := congrArg (fun x : ℝ => (s : ℝ) * x) Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have hl := (Nat.cast_le (α := ℝ)).mpr lo
  have hu := (Nat.cast_le (α := ℝ)).mpr hi
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at a b c d hl hu ⊢
  constructor
  · linarith only [a,d,hm,hl]
  · linarith only [b,c,hm,hu]

end PiEnclosure

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  apply PiEnclosure.certify
  all_goals decide +kernel
