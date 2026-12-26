import OMAReductions.R_mo_496227_R1

-- Step mo-496227.R1.H2: hypothesis H2 of reduction mo-496227.R1
-- Credit: @xmx-114514

open Real MeasureTheory

namespace KernelComparison

-- The integral also evaluates to u at the removable singularity x = 0.
lemma integral_cosh_scaled (x u : ℝ) :
    (∫ t in (0 : ℝ)..u, cosh (x * t)) =
      if x = 0 then u else sinh (x * u) / x := by
  split_ifs with hx
  · simp [hx]
  have hd : ∀ t : ℝ, HasDerivAt (fun z : ℝ => sinh (x * z) / x) (cosh (x * t)) t := by
    intro t
    simpa [hx] using (((hasDerivAt_id' t).const_mul x).sinh.div_const x)
  have hi : IntervalIntegrable (fun t : ℝ => cosh (x * t)) volume 0 u :=
    (by fun_prop : Continuous (fun t : ℝ => cosh (x * t))).intervalIntegrable _ _
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi

end KernelComparison

theorem OMA.solution : OMA.R_mo_496227_R1.H2 := by
  intro k u hu x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have cmp (t : ℝ) (ht : 0 ≤ t) : cosh (x * t) ≤ cosh (y * t) := by
    rw [cosh_le_cosh, abs_of_nonneg (mul_nonneg hx ht), abs_of_nonneg (mul_nonneg hy ht)]
    exact mul_le_mul_of_nonneg_right hxy ht
  by_cases hk : k % 4 = 0
  · simpa only [if_pos hk] using cmp u hu
  simp only [if_neg hk, ← KernelComparison.integral_cosh_scaled]
  have hi (a : ℝ) : IntervalIntegrable (fun t : ℝ => cosh (a * t)) volume 0 u :=
    (by fun_prop : Continuous (fun t : ℝ => cosh (a * t))).intervalIntegrable _ _
  exact intervalIntegral.integral_mono_on hu (hi x) (hi y) fun t ht => cmp t ht.1
