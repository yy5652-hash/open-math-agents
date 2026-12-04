import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R1_H2_R3

theorem L1 : ∀ (a : ℕ), 0 < a → 2 ∣ (2 : ℕ) ^ a := by
  intro a ha
  cases a with
  | zero => omega
  | succ n =>
    rw [pow_succ']
    exact dvd_mul_right 2 (2 ^ n)

theorem L2 : ∀ (c a : ℕ), Odd c → (2 ^ a * c).factorization 2 = a := by
  intro c a hc
  obtain ⟨k, hk⟩ := hc
  have hc_ne : c ≠ 0 := by omega
  have hc_ndvd : ¬ (2 : ℕ) ∣ c := by
    rintro ⟨m, hm⟩
    omega
  have hc_fac : c.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hc_ndvd
  have hpow : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero a (by decide)
  rw [Nat.factorization_mul hpow hc_ne, Nat.factorization_pow]
  simp [Finsupp.add_apply, Finsupp.smul_apply, Nat.prime_two.factorization,
    nsmul_eq_mul, hc_fac]

theorem L3 : ∀ (c a : ℕ), Odd c → 0 < a → 2 ^ a + 1 ∣ (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) := by
  intro c a hc ha
  have hc0 : c ≠ 0 := by
    rcases hc with ⟨k, hk⟩
    omega
  have hn : 2 ^ a * c ≠ 0 :=
    mul_ne_zero (pow_ne_zero a (by decide : (2 : ℕ) ≠ 0)) hc0
  have hmem : 2 ∈ (2 ^ a * c).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_left (L1 a ha) c, hn⟩
  have hprod := Finset.dvd_prod_of_mem
    (fun p : ℕ => 1 + p ^ (2 ^ a * c).factorization p) hmem
  simpa only [L2 c a hc, Nat.add_comm] using hprod

theorem L4 : ∀ (a m : ℕ), 0 < a → (2 ^ a + 1 ∣ (2 * 2 ^ a) * m) → 2 ^ a + 1 ∣ m := by
  intro a m ha hm
  have hnot : ¬ (2 : ℕ) ∣ 2 ^ a + 1 := by
    obtain ⟨k, hk⟩ := L1 a ha
    rintro ⟨l, hl⟩
    omega
  have htwo : Nat.Coprime (2 ^ a + 1) 2 := by
    apply Nat.Coprime.symm
    rw [Nat.prime_two.coprime_iff_not_dvd]
    exact hnot
  have hpow : Nat.Coprime (2 ^ a + 1) (2 * 2 ^ a) := by
    rw [← pow_succ']
    apply Nat.Coprime.pow_right
    exact htwo
  exact hpow.dvd_of_dvd_mul_left hm

theorem L5 : ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) → (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) → 2 ^ a + 1 ∣ c * (∏ p ∈ S, p) := by
  intro c a S hc ha _ hbal
  have ha_pos : 0 < a := by omega
  have hd := dvd_mul_of_dvd_left (L3 c a hc ha_pos) (∏ p ∈ S, (1 + p))
  rw [hbal] at hd
  refine L4 a (c * (∏ p ∈ S, p)) ha_pos ?_
  simpa only [Nat.mul_assoc] using hd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R1_H2_R3.H2 := by
  exact L5
