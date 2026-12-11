import Target

open PowerSeries

/-- `q = X^2 + X^3` has zero constant coefficient, so substitution into it is well defined. -/
lemma wp_q_hasSubst : HasSubst ((X : PowerSeries ℤ) ^ 2 + X ^ 3) :=
  HasSubst.of_constantCoeff_zero' (by simp)

/-- Coefficients of `(1 + X)^k` are binomial coefficients. -/
lemma wp_coeff_one_add_X_pow (k i : ℕ) :
    coeff i (((1 : PowerSeries ℤ) + X) ^ k) = (Nat.choose k i : ℤ) := by
  have h : ((1 : PowerSeries ℤ) + X) ^ k
      = (((1 : Polynomial ℤ) + Polynomial.X) ^ k).toPowerSeries := by
    simp
  rw [h, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

/-- Coefficients of `q^k = X^(2k) (1+X)^k`. -/
lemma wp_coeff_q_pow (k j : ℕ) :
    coeff j (((X : PowerSeries ℤ) ^ 2 + X ^ 3) ^ k) =
      if 2 * k ≤ j then (Nat.choose k (j - 2 * k) : ℤ) else 0 := by
  have hq : ((X : PowerSeries ℤ) ^ 2 + X ^ 3) = X ^ 2 * (1 + X) := by ring
  rw [hq, mul_pow, ← pow_mul, coeff_X_pow_mul']
  split_ifs with h
  · exact wp_coeff_one_add_X_pow k (j - 2 * k)
  · rfl

/-- The key statement: `3 ∣ a_{3n+2}` for every `n ≥ 1`, by strong induction, using the
coefficient of `x^{3n+4}` in the functional equation and Lucas' theorem modulo `3`. -/
lemma wp_key (A : PowerSeries ℤ)
    (hA : A.subst ((X : PowerSeries ℤ) ^ 2 + X ^ 3) = X ^ 2 * (1 + A)) :
    ∀ n : ℕ, 1 ≤ n → (3 : ℤ) ∣ coeff (3 * n + 2) A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  have h1 := congrArg (coeff (3 * n + 4)) hA
  rw [coeff_subst' wp_q_hasSubst, coeff_X_pow_mul', if_pos (by omega)] at h1
  have h2 : coeff (3 * n + 4 - 2) (1 + A) = coeff (3 * n + 2) A := by
    rw [show 3 * n + 4 - 2 = 3 * n + 2 by omega, map_add, coeff_one, if_neg (by omega),
      zero_add]
  rw [← h2, ← h1]
  apply finsum_induction (fun x => (3 : ℤ) ∣ x) (dvd_zero _) (fun _ _ => dvd_add)
  intro k
  rw [wp_coeff_q_pow, smul_eq_mul]
  split_ifs with hk
  · have hl := @Choose.choose_modEq_choose_mod_mul_choose_div_nat k (3 * n + 4 - 2 * k) 3
      ⟨by norm_num⟩
    by_cases hr : k % 3 = 2
    · obtain ⟨u, rfl⟩ : ∃ u, k = 3 * u + 2 := ⟨k / 3, by omega⟩
      rcases Nat.eq_zero_or_pos u with hu | hu
      · subst hu
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
      · exact Dvd.dvd.mul_right (ih u (by omega) hu) _
    · apply Dvd.dvd.mul_left
      have hc : Nat.choose (k % 3) ((3 * n + 4 - 2 * k) % 3) = 0 := by
        have h3 : (k % 3 = 0 ∧ (3 * n + 4 - 2 * k) % 3 = 1) ∨
            (k % 3 = 1 ∧ (3 * n + 4 - 2 * k) % 3 = 2) := by omega
        rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4] <;> rfl
      rw [hc, zero_mul] at hl
      have h5 : 3 ∣ Nat.choose k (3 * n + 4 - 2 * k) := (Nat.modEq_zero_iff_dvd).mp hl
      exact_mod_cast h5
  · simp

theorem wishpool_solution : wishpool_target_prop := by
  intro A _ _ hA n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show 3 * (m + 2) - 1 = 3 * (m + 1) + 2 by omega]
  exact wp_key A hA (m + 1) (by omega)
