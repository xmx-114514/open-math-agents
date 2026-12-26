import OMAReductions.R_OeisA67720_prime_add_one_of_a_R2_H3_R1_H3_R1

-- Step OeisA67720.prime_add_one_of_a.R2.H3.R1.H3.R1.H1: hypothesis H1 of reduction OeisA67720.prime_add_one_of_a.R2.H3.R1.H3.R1
-- Credit: @xmx-114514
-- H1: its statement is in reductions/OeisA67720.prime_add_one_of_a.R2.H3.R1.H3.R1.lean

/-!
For A067720, the common prime square and the divisibility by 64 leave
only k = 32 up to 300. Only this last check needs the larger totient.
-/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma sieve :
    (Finset.Icc 3 300).filter (fun k : ℕ =>
      64 ∣ k * (k + 1).totient ∧
      25 ≤ Nat.gcd (k ^ 2 + 1) ((k + 1).totient ^ 2)) = {32} := by
  decide +kernel

set_option maxRecDepth 8192 in
private lemma exception : (32 ^ 2 + 1 : ℕ).totient ≠ 32 * (32 + 1 : ℕ).totient := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA67720_prime_add_one_of_a_R2_H3_R1_H3_R1.H1 := by
  intro k p hk hlo _ heq _ _ _ hp hmod hsq hdiv _ _ _ _ h64 _
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  have common : p ^ 2 ∣ Nat.gcd (k ^ 2 + 1) ((k + 1).totient ^ 2) :=
    Nat.dvd_gcd hsq (pow_dvd_pow_of_dvd hdiv 2)
  have lower : 25 ≤ Nat.gcd (k ^ 2 + 1) ((k + 1).totient ^ 2) :=
    le_trans (Nat.pow_le_pow_left hp5 2)
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) common)
  have hm : k ∈ ({32} : Finset ℕ) := by
    rw [← sieve]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hk⟩, dvd_mul_of_dvd_right h64 k, lower⟩
  have := Finset.mem_singleton.mp hm
  subst k
  exact exception heq
