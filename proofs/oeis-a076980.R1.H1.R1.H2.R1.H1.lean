import OMAReductions.R_oeis_a076980_R1_H1_R1_H2_R1

-- Step oeis-a076980.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a076980.R1.H1.R1.H2.R1
-- Credit: @xmx-114514
-- H1: its statement is in reductions/oeis-a076980.R1.H1.R1.H2.R1.lean

-- The rational slope proposes a cutoff. Both sides are checked exactly.
private theorem bracket : ∀ i : Fin 201,
    let k := i.val + 100
    let t := 1183294 * k / 1000000
    7^t + t^7 < 10^k ∧ 10^k + k^10 ≤ 7^(t+1) + (t+1)^7 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a076980_R1_H1_R1_H2_R1.H1 := by
  intro k y hi lo _ _ _ _ hy
  have hb := bracket ⟨k - 100, by omega⟩
  dsimp only at hb
  rw [Nat.sub_add_cancel lo] at hb
  have mono : Monotone (fun z : ℕ => 7^z + z^7) := fun _ _ h =>
    Nat.add_le_add (Nat.pow_le_pow_right (by decide) h) (Nat.pow_le_pow_left h _)
  rcases Nat.lt_or_ge (1183294 * k / 1000000) y with h | h
  · exact hb.2.trans (mono h)
  · exact (not_lt_of_ge hy ((mono h).trans_lt hb.1)).elim
