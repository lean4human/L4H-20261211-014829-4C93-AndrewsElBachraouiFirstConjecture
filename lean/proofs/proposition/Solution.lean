import Target

open PowerSeries

noncomputable def AE.geom (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun t => if d ∣ t then 1 else 0

def AE.R (N : ℕ) (f g : PowerSeries ℤ) : Prop := (X : PowerSeries ℤ) ^ N ∣ f - g

theorem AE.R.refl (N : ℕ) (f : PowerSeries ℤ) : AE.R N f f := by
  simp [AE.R]

theorem AE.R.mul {N : ℕ} {a a' b b' : PowerSeries ℤ} (h1 : AE.R N a a') (h2 : AE.R N b b') :
    AE.R N (a * b) (a' * b') := by
  unfold AE.R at *
  have e : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_left h1 _)

theorem AE.R.sq {N : ℕ} {a a' : PowerSeries ℤ} (h : AE.R N a a') : AE.R N (a ^ 2) (a' ^ 2) := by
  simpa [pow_two] using h.mul h

theorem AE.R.prod {N : ℕ} (f g : ℕ → PowerSeries ℤ) (n : ℕ) (h : ∀ i < n, AE.R N (f i) (g i)) :
    AE.R N (∏ i ∈ Finset.range n, f i) (∏ i ∈ Finset.range n, g i) := by
  induction n with
  | zero => simpa using AE.R.refl N 1
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact (ih fun i hi => h i (by omega)).mul (h n (by omega))

theorem AE.R.coeff {N : ℕ} {f g : PowerSeries ℤ} (h : AE.R N f g) {m : ℕ} (hm : m < N) :
    coeff m f = coeff m g := by
  have := (PowerSeries.X_pow_dvd_iff).mp h m hm
  rw [map_sub, sub_eq_zero] at this
  exact this

theorem AE.R.one_sub {N m : ℕ} (h : N ≤ m) : AE.R N (1 - X ^ m) 1 := by
  unfold AE.R
  rw [show (1 : PowerSeries ℤ) - X ^ m - 1 = -(X ^ m) by ring]
  exact (dvd_neg).mpr (pow_dvd_pow X h)

theorem AE.geom_eq (d : ℕ) (hd : 0 < d) : AE.geom d = 1 + X ^ d * AE.geom d := by
  ext t
  rw [map_add, coeff_X_pow_mul', coeff_one]
  simp only [AE.geom, coeff_mk]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [Nat.not_le.mpr hd]
  · by_cases hdt : d ≤ t
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hdt
      simp [Nat.dvd_add_right (dvd_refl d)]
      omega
    · have hnd : ¬ d ∣ t := fun hdv => by
        have := Nat.eq_zero_of_dvd_of_lt hdv (Nat.lt_of_not_le hdt)
        omega
      simp [hnd, hdt, Nat.pos_iff_ne_zero.mp ht]

theorem AE.R.geom {N d : ℕ} (h : N ≤ d) (hd : 0 < d) : AE.R N (AE.geom d) 1 := by
  unfold AE.R
  have e := AE.geom_eq d hd
  have : AE.geom d - 1 = X ^ d * AE.geom d := by linear_combination e
  rw [this]
  exact dvd_mul_of_dvd_left (pow_dvd_pow X h) _

theorem AE.R.geom3 : AE.R 5 (AE.geom 3) (1 + X ^ 3) := by
  unfold AE.R
  have e := AE.geom_eq 3 (by norm_num)
  have : AE.geom 3 - (1 + X ^ 3) = X ^ 5 * (X * AE.geom 3) := by
    linear_combination (1 + X ^ 3) * e
  rw [this]
  exact dvd_mul_right _ _

theorem AE.R.factor {N a b c : ℕ} (ha : N ≤ a) (hb : N ≤ b) (hc : N ≤ c) (hc0 : 0 < c) :
    AE.R N ((1 - X ^ a) * (1 - X ^ b) * AE.geom c ^ 2) 1 := by
  simpa using ((AE.R.one_sub ha).mul (AE.R.one_sub hb)).mul (AE.R.geom hc hc0).sq

noncomputable def AE.P (j : ℕ) : PowerSeries ℤ :=
  ∏ i ∈ Finset.range (7 + 1),
    ((1 - X ^ (2 * j + 2 + 2 * i)) * (1 - X ^ (2 * j + 2 * 0 + 2 * i)) *
      AE.geom (2 * j + 1 + 2 * i) ^ 2)

theorem AE.c0 : coeff 6 (AE.P 0) = 0 := by
  have : AE.P 0 = 0 := Finset.prod_eq_zero (i := 0) (by simp) (by simp)
  rw [this, map_zero]

theorem AE.c2 : coeff 2 (AE.P 2) = 0 := by
  have h : AE.R 3 (AE.P 2) (∏ i ∈ Finset.range (7 + 1), (fun _ => (1 : PowerSeries ℤ)) i) :=
    AE.R.prod _ _ _ fun i _ => AE.R.factor (by omega) (by omega) (by omega) (by omega)
  rw [h.coeff (by norm_num)]
  simp [coeff_one]

theorem AE.c3 : coeff 0 (AE.P 3) = 1 := by
  have h : AE.R 1 (AE.P 3) (∏ i ∈ Finset.range (7 + 1), (fun _ => (1 : PowerSeries ℤ)) i) :=
    AE.R.prod _ _ _ fun i _ => AE.R.factor (by omega) (by omega) (by omega) (by omega)
  rw [h.coeff (by norm_num)]
  simp [coeff_one]

noncomputable def AE.g1 (i : ℕ) : PowerSeries ℤ :=
  if i = 0 then (1 - X ^ 4) * (1 - X ^ 2) * (1 + X ^ 3) ^ 2 else if i = 1 then 1 - X ^ 4 else 1

theorem AE.c1 : coeff 4 (AE.P 1) = -2 := by
  have h : AE.R 5 (AE.P 1) (∏ i ∈ Finset.range (7 + 1), AE.g1 i) := by
    apply AE.R.prod
    intro i hi
    rcases Nat.lt_or_ge i 2 with h2 | h2
    · interval_cases i
      · show AE.R 5 ((1 - X ^ 4) * (1 - X ^ 2) * AE.geom 3 ^ 2) _
        simp only [AE.g1, if_pos rfl]
        exact ((AE.R.refl _ _).mul (AE.R.refl _ _)).mul AE.R.geom3.sq
      · show AE.R 5 ((1 - X ^ 6) * (1 - X ^ 4) * AE.geom 5 ^ 2) _
        simp only [AE.g1, if_neg (by norm_num : (1 : ℕ) ≠ 0), if_pos rfl]
        simpa using ((AE.R.one_sub (by norm_num : 5 ≤ 6)).mul (AE.R.refl 5 (1 - X ^ 4))).mul
          (AE.R.geom (by norm_num : 5 ≤ 5) (by norm_num)).sq
    · simp only [AE.g1, if_neg (by omega : i ≠ 0), if_neg (by omega : i ≠ 1)]
      exact AE.R.factor (by omega) (by omega) (by omega) (by omega)
  have hp : ∏ i ∈ Finset.range (7 + 1), AE.g1 i =
      (1 - X ^ 4) * (1 - X ^ 2) * (1 + X ^ 3) ^ 2 * (1 - X ^ 4) := by
    simp [Finset.prod_range_succ, AE.g1]
  have hT : AE.R 5 ((1 - X ^ 4) * (1 - X ^ 2) * (1 + X ^ 3) ^ 2 * (1 - X ^ 4))
      (1 - X ^ 2 + X ^ 3 + X ^ 3 - X ^ 4 - X ^ 4) :=
    Dvd.intro (-X ^ 11 + X ^ 9 - 2 * X ^ 8 + 2 * X ^ 7 + 2 * X ^ 6 - 3 * X ^ 5 + 4 * X ^ 4 -
      4 * X ^ 2 + 3 * X - 2) (by ring)
  rw [h.coeff (by norm_num), hp, hT.coeff (by norm_num)]
  simp [coeff_X_pow, coeff_one]

theorem AE.c3' : constantCoeff (AE.P 3) = 1 := by
  simpa using AE.c3

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro H
  have h := H 0 7
  have key : coeff 7 (∑ j ∈ Finset.range (7 + 1), X ^ (2 * j + 1) * AE.P j) = -1 := by
    rw [map_sum]
    simp only [coeff_X_pow_mul', Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    rw [AE.c0, AE.c1, AE.c2, AE.c3']
    norm_num
  have : (0 : ℤ) ≤ -1 := key ▸ h
  norm_num at this
