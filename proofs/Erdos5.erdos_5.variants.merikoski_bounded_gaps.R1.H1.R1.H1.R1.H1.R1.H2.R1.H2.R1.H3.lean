import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-! A truncated Mobius divisor sum for the Merikoski bounded gaps reduction. -/

-- Step Erdos5.erdos_5.variants.merikoski_bounded_gaps.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3: hypothesis H3 of reduction Erdos5.erdos_5.variants.merikoski_bounded_gaps.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1
-- Credit: @xmx-114514
-- H3 := ∀ (u : ℝ) (n : ℕ), 1 < n → 0 < u →     (∑ d ∈ n.divisors, if (d : ℝ) ≤ u then       (ArithmeticFunction.moebius d : ℝ) * Real.log (u / d) else 0) =     ArithmeticFunction.vonMangoldt n +       ∑ d ∈ n.divisors, if u < (d : ℝ) then         (ArithmeticFunction.moebius d : ℝ) * Real.log ((d : ℝ) / u) else 0

open ArithmeticFunction in
theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro u n hn hu
  have hmu : (∑ d ∈ n.divisors, (moebius d : ℝ)) = 0 := by
    change (∑ d ∈ n.divisors, (moebius : ArithmeticFunction ℝ) d) = 0
    rw [← coe_mul_zeta_apply, coe_moebius_mul_coe_zeta, one_apply_ne hn.ne']
  apply sub_eq_iff_eq_add.mp
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ d ∈ n.divisors, ((moebius d : ℝ) * Real.log u -
        (moebius d : ℝ) * ArithmeticFunction.log d) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd' : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
      rw [log_apply, ← mul_sub]
      by_cases h : (d : ℝ) ≤ u
      · rw [if_pos h, if_neg (not_lt.mpr h), sub_zero, Real.log_div hu.ne' hd'.ne']
      · rw [if_neg h, if_pos (lt_of_not_ge h), zero_sub, Real.log_div hd'.ne' hu.ne',
          ← mul_neg, neg_sub]
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hmu, zero_mul,
        sum_moebius_mul_log_eq, zero_sub, neg_neg]
