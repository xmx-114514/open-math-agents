import OMAReductions.R_oeis_a304174_R1_H1_R1

-- Step oeis-a304174.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a304174.R1.H1.R1
-- Credit: @xmx-114514
-- H1 := ∀ row tail : ℕ, row ≤ 300 → T^[tail] (18*row+5) = 1 → (∀ step < tail, T^[step] (18*row+5) ≠ 1) →     (2:ℚ)^(halvings (18*row+5) tail+1) / (3^(tail-halvings (18*row+5) tail+1) * (12*(row:ℚ)+3)) ≤       2^61 / (3^32*993)

open OMA.S_oeis_a304174

-- The counters include the steps already taken before reaching n.
private def checkPath (d : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, n, h, t =>
    if n = 1 then decide (2^h * (3^32 * 993) ≤ 2^61 * (3^t * d))
    else if n % 2 = 0 then checkPath d fuel (n / 2) (h+1) t
    else checkPath d fuel (3*n+1) h (t+1)

private theorem checkPath_sound (d fuel n h t k : ℕ)
    (ok : checkPath d fuel n h t = true) (hit : T^[k] n = 1)
    (first : ∀ i < k, T^[i] n ≠ 1) :
    2^(halvings n k + h) * (3^32 * 993) ≤ 2^61 * (3^(k - halvings n k + t) * d) := by
  induction k generalizing fuel n h t with
  | zero =>
    change n = 1 at hit
    subst n
    cases fuel <;> simp [checkPath, halvings] at ok ⊢
    exact ok
  | succ k ih =>
    have hn : n ≠ 1 := first 0 (by omega)
    rw [Function.iterate_succ_apply] at hit
    have hf : ∀ i < k, T^[i] (T n) ≠ 1 := by
      intro i hi
      rw [← Function.iterate_succ_apply]
      exact first (i+1) (by omega)
    have hb : halvings (T n) k ≤ k := by
      simpa [halvings] using (Finset.card_filter_le (Finset.range k)
        (fun i => T^[i] (T n) % 2 = 0))
    have hs : halvings n (k+1) = halvings (T n) k + (if n % 2 = 0 then 1 else 0) := by
      simp only [halvings, Finset.card_filter, Finset.sum_range_succ',
        Function.iterate_succ_apply, Function.iterate_zero_apply]
      rfl
    cases fuel with
    | zero => simp [checkPath] at ok
    | succ fuel =>
      by_cases he : n % 2 = 0
      · have hc : checkPath d fuel (T n) (h+1) t = true := by
          simpa only [checkPath, if_neg hn, if_pos he, T] using ok
        rw [if_pos he] at hs
        rw [show halvings n (k+1) + h = halvings (T n) k + (h+1) by omega,
          show k+1 - halvings n (k+1) + t = k - halvings (T n) k + t by omega]
        exact ih fuel (T n) (h+1) t hc hit hf
      · have hc : checkPath d fuel (T n) h (t+1) = true := by
          simpa only [checkPath, if_neg hn, if_neg he, T] using ok
        simp only [if_neg he, Nat.add_zero] at hs
        rw [hs, show k+1 - halvings (T n) k + t = k - halvings (T n) k + (t+1) by omega]
        exact ih fuel (T n) h (t+1) hc hit hf

set_option maxHeartbeats 1200000 in
private theorem rowsChecked : ∀ i : Fin 301,
    checkPath (12*i.val+3) 215 (18*i.val+5) 1 1 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a304174_R1_H1_R1.H1 := by
  intro row tail bound hit first
  have h := checkPath_sound _ _ _ _ _ tail (rowsChecked ⟨row, by omega⟩) hit first
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h
