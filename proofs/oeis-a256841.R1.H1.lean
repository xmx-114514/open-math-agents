import OMAReductions.R_oeis_a256841_R1

-- Step oeis-a256841.R1.H1: hypothesis H1 of reduction oeis-a256841.R1
-- Credit: @xmx-114514
-- H1 := ∀ p : ℕ, p.Prime → ∃ k : ℕ, ¬ p ∣ (2 * k) ^ 2 + 28561

theorem OMA.solution : OMA.R_oeis_a256841_R1.H1 := by
  intro p hp
  by_cases h : p ∣ 28561
  · refine ⟨1, fun h' => ?_⟩
    have hd : p ∣ Nat.gcd 28561 28565 := Nat.dvd_gcd h h'
    exact hp.ne_one (Nat.eq_one_of_dvd_one hd)
  · exact ⟨0, h⟩
