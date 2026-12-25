import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1

-- Step mo-337954.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2: hypothesis H2 of reduction mo-337954.R1.H2.R1.H2.R1.H3.R1.H3.R1
-- Credit: @xmx-114514
-- The cube descent is suggested by the parent reduction (#365095).
namespace CubicDescent

lemma odd_square {n : ℤ} (h : Odd n) : ∃ t : ℤ, n ^ 2 = 8 * t + 1 := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' a
  · exact ⟨2 * k ^ 2 + k, by ring⟩
  · exact ⟨2 * k ^ 2 + 3 * k + 1, by ring⟩

lemma quotient_even {q d b : ℤ} (hd : Odd d)
    (h : 4 * q ^ 3 = d ^ 3 + 243 * d * b ^ 2 + 12) : Even q := by
  have hb : Odd b := by
    rcases Int.even_or_odd b with he | ho
    · obtain ⟨c, hc⟩ := he
      have heven : Even (d ^ 3) := by
        refine ⟨2 * q ^ 3 - 486 * d * c ^ 2 - 6, ?_⟩
        rw [hc] at h
        linear_combination -h
      obtain ⟨a, ha⟩ := (show Odd (d ^ 3) from hd.pow)
      obtain ⟨t, ht⟩ := heven
      omega
    · exact ho
  obtain ⟨u, hu⟩ := odd_square hd
  obtain ⟨v, hv⟩ := odd_square hb
  obtain ⟨a, ha⟩ := hd
  suffices Even (q ^ 3) from (Int.even_pow.mp this).1
  refine ⟨d * (u + 243 * v) + 61 * a + 32, ?_⟩
  linarith only [h, congrArg (d * ·) hu, congrArg (d * ·) hv, ha]

end CubicDescent

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro X B d b hd hodd hdb hB h
  let S : ℤ := (d : ℤ) ^ 3 + 243 * (d : ℤ) * (b : ℤ) ^ 2 + 12
  have hc : B ^ 3 ∣ (2 * X) ^ 3 := by
    refine ⟨2 * S, ?_⟩
    dsimp only [S]
    linear_combination 2 * h
  obtain ⟨y, hy⟩ := (Int.pow_dvd_pow_iff (by decide : (3 : ℕ) ≠ 0)).mp hc
  have hy3 : y ^ 3 = 2 * S := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hB)
    rw [← mul_pow, ← hy]
    dsimp only [S]
    linear_combination 2 * h
  obtain ⟨q, hq⟩ := (Int.even_pow.mp (show Even (y ^ 3) from ⟨S, by omega⟩)).1
  have hX : X = q * B := by
    rw [hq, mul_add, mul_comm B q] at hy
    omega
  have hq3 : 4 * q ^ 3 = S := by
    rw [hq] at hy3
    linarith only [hy3]
  have oddD : Odd (d : ℤ) := by exact_mod_cast hodd
  obtain ⟨m, hm⟩ := CubicDescent.quotient_even oddD (b := b) hq3
  have hlt : (d : ℤ) < q := by
    have hdb' : (d : ℤ) < 9 * (b : ℤ) := by exact_mod_cast hdb
    have hs := pow_lt_pow_left₀ hdb' (by positivity) (by decide : (2 : ℕ) ≠ 0)
    have hs' := mul_le_mul_of_nonneg_left hs.le (Int.natCast_nonneg d)
    apply (Odd.strictMono_pow (show Odd 3 by decide)).lt_iff_lt.mp
    dsimp only [S] at hq3
    linarith only [hs', hq3]
  refine ⟨m.toNat, ?_, ?_, ?_⟩
  · omega
  · rw [Int.toNat_of_nonneg (by omega), hX, hm, two_mul]
  · rw [Int.toNat_of_nonneg (by omega)]
    dsimp only [S] at hq3
    rw [hm] at hq3
    linear_combination hq3
