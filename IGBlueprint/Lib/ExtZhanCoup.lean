import IGBlueprint.Lib.ExtZhanCmp

/-! # Comparison of the tilted flow with the limit process -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.ExtZhan

variable {κ l l0 K : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {W : ℝ → ℝ}

/-- The constants. -/
def cM (κ K : ℝ) : ℝ := (1 + 2 * K) * (1 + |1 - 4 / κ|)
def cZ (κ K : ℝ) : ℝ := 1 / (4 * cM κ K)
def cE' (κ K : ℝ) : ℝ := κ * K + 4 * κ * cM κ K

theorem cM_ge (hK : 0 ≤ K) : 1 ≤ cM κ K := by
  have := abs_nonneg (1 - 4 / κ); unfold cM; nlinarith

omit [Fintype ι] [DecidableEq ι] in
/-- Decomposition of the drift. -/
theorem drift_dec (hκ : 0 < κ) (hl : lc κ ≤ l) (hK : 0 ≤ K) (hlK : |l| ≤ K) {a b : ι} {y : ι → ℝ}
    (ha : 0 < y a) (hb : 0 < y b) (hz : y a ≤ cZ κ K * y b) (hz1 : y a < y b) :
    |κ * Dr κ l a b y - κ * l / y a| ≤ cE' κ K / y b := by
  have hM := cM_ge (κ := κ) hK
  set M := cM κ K with hMd
  set z := y a / y b with hzd
  have hz0 : 0 < z := div_pos ha hb
  have hzs : z ≤ 1 / (4 * M) := by rw [hzd, div_le_iff₀ hb]; exact hz
  have hz2 : z < 1 := (div_lt_one hb).2 hz1
  have hKM : (1 + |2 * l|) * (1 + |1 - 4 / κ|) ≤ M := by
    rw [hMd, cM, abs_mul, abs_two]
    have := abs_nonneg (1 - 4 / κ); gcongr
  obtain ⟨n1, n2⟩ := near_zero (cf_c hl) hKM hz0.le (by
    calc z * (4 * M) ≤ 1 / (4 * M) * (4 * M) := by gcongr
      _ = 1 := by field_simp)
  change |Fl κ l z - 1| ≤ 1 / 2 at n1
  change |ps (da (cf κ l)) z| ≤ 2 * M at n2
  have hF : 1 / 2 ≤ Fl κ l z := by have := (abs_le.1 n1).1; linarith
  have hF0 : 0 < Fl κ l z := by linarith
  have hzl : 0 < z ^ l := Real.rpow_pos_of_pos hz0 l
  have e1 : z ^ (l - 1) = z ^ l / z := by rw [Real.rpow_sub hz0, Real.rpow_one]
  have e2 : κ * Dr κ l a b y - κ * l / y a =
      (-(κ * l) + κ * ((1 - z) * (ps (da (cf κ l)) z / Fl κ l z))) / y b := by
    have hya : y a = z * y b := by rw [hzd]; field_simp
    rw [Dr, ← hzd, hh1, hh, e1, hya]
    field_simp
    ring
  rw [e2, abs_div, abs_of_pos hb]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hb.le
  rw [abs_neg, abs_mul, abs_mul, abs_of_pos hκ, cE', ← hMd]
  have h3 : |(1 - z) * (ps (da (cf κ l)) z / Fl κ l z)| ≤ 1 * (2 * M / (1 / 2)) := by
    rw [abs_mul, abs_div, abs_of_pos hF0]
    have : |1 - z| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    gcongr
  have := mul_le_mul_of_nonneg_left hlK hκ.le
  have := mul_le_mul_of_nonneg_left h3 hκ.le
  linarith

/-- **Coupling of the tilted flow with the limit.** -/
theorem couple (h : Alive W) (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l) (hK : 0 ≤ K) (hlK : |l| ≤ K)
    {a b : ι} {x : ι → ℝ} (hx : x ∈ Cfg a b) {U0 W0 : ℝ → ℝ} {T S J A : ℝ} (hT : 0 ≤ T)
    (hU0 : ∀ t ∈ Icc 0 T, 0 ≤ U0 t) (hU0' : ∀ᵐ s, s ∈ Ioc 0 T → 0 < U0 s)
    (i0 : IntervalIntegrable (fun s => 1 / U0 s) volume 0 T)
    (eqU : ∀ t ∈ Icc 0 T, U0 t = -Wh κ l a b x W t + (2 + κ * l0) * ∫ s in (0 : ℝ)..t, 1 / U0 s)
    (eqW : ∀ t ∈ Icc 0 T, W0 t = 2 * (∫ s in (0 : ℝ)..t, 1 / U0 s) - U0 t)
    (hS : ∀ t ∈ Icc 0 T, |W0 t| ≤ S ∧ U0 t ≤ S) (hJ : ∫ s in (0 : ℝ)..T, 1 / U0 s ≤ J)
    (hA : x a + κ * |l - l0| * J + 2 * cE' κ K * T / x b ≤ A) (hA1 : A ≤ 1)
    (hL1 : 2 * (S + 2 + 8 / κ) < x b) (hL2 : 2 * (S + 1) < cZ κ K * x b) :
    ∀ t ∈ Icc 0 T, |W t - W0 t| ≤ (2 + 8 / κ) * A := by
  have hx0 := Cfg.pos hx
  have ha := hx0 a
  have hb := hx0 b
  have hM := cM_ge (κ := κ) hK
  have hZ : 0 < cZ κ K := by unfold cZ; positivity
  have hE : 0 ≤ cE' κ K := by unfold cE'; positivity
  have hρ : κ / 2 ≤ 2 + κ * l := by
    have h1 : κ / 2 - 2 = κ * lc κ := by rw [lc]; field_simp
    have := mul_le_mul_of_nonneg_left hl.le hκ.le
    linarith
  set U := X W (x a) with hUd
  set Y := X W (x b) with hYd
  have hUp : ∀ t, 0 ≤ t → 0 < U t := fun t ht => h.X_pos ha ht
  have hYp : ∀ t, 0 ≤ t → 0 < Y t := fun t ht => h.X_pos hb ht
  have iU : IntervalIntegrable (fun s => 1 / U s) volume 0 T := by
    simpa using intervalIntegrable_of_Ici (h.contOn_div ha 1 1) le_rfl hT
  have iY : IntervalIntegrable (fun s => 2 / Y s) volume 0 T := by
    simpa using intervalIntegrable_of_Ici (h.contOn_div hb 2 1) le_rfl hT
  have iD : IntervalIntegrable (fun s => Dr κ l a b (Xv W x s)) volume 0 T :=
    intervalIntegrable_of_Ici (h.contOn_comp' hx0 (contOn_Dr hκ hκ4 hl hx)) le_rfl hT
  let g : ℝ → ℝ := fun s => κ * (l - l0) * (1 / U0 s) +
    (κ * Dr κ l a b (Xv W x s) + (-(κ * l)) * (1 / U s))
  have ig : IntervalIntegrable g volume 0 T :=
    (i0.const_mul _).add ((iD.const_mul _).add (iU.const_mul _))
  have hd : ∀ t ∈ Icc 0 T, U t - U0 t = x a +
      ∫ s in (0 : ℝ)..t, ((2 + κ * l) * (1 / U s - 1 / U0 s) + g s) := by
    intro t ht
    have j0 := (sub_int i0 le_rfl ht.1 ht.2).1
    have jU := (sub_int iU le_rfl ht.1 ht.2).1
    have jD := (sub_int iD le_rfl ht.1 ht.2).1
    have e : (fun s => (2 + κ * l) * (1 / U s - 1 / U0 s) + g s) =
        fun s => 2 * (1 / U s) + ((-(2 + κ * l0)) * (1 / U0 s) + κ * Dr κ l a b (Xv W x s)) := by
      funext s; simp only [g]; ring
    rw [e, intervalIntegral.integral_add (jU.const_mul _) ((j0.const_mul _).add (jD.const_mul _)),
      intervalIntegral.integral_add (j0.const_mul _) (jD.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, eqU t ht, Wh, acc, hUd, h.X_eq ha ht.1]
    have e2 : (∫ s in (0 : ℝ)..t, 2 / X W (x a) s) = 2 * ∫ s in (0 : ℝ)..t, 1 / X W (x a) s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ => by ring
    rw [e2]; ring
  -- the estimate while the configuration is good
  have est : ∀ t ∈ Icc 0 T, (∀ s ∈ Ico 0 t, 0 < min (Y s - x b / 2) (cZ κ K * Y s - U s)) →
      |U t - U0 t| ≤ A ∧ |W t - W0 t| ≤ (2 + 8 / κ) * A := by
    intro t ht hgood
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have j0 := (sub_int i0 le_rfl ht.1 ht.2).1
    have jU := (sub_int iU le_rfl ht.1 ht.2).1
    have jg := (sub_int ig le_rfl ht.1 ht.2).1
    have hc := compare (c := 2 + κ * l) (u := x a) (T := t) (by linarith) ha.le
      (fun s hs => hUp s hs.1) (fun s hs => hU0 s (hsub hs)) (by
        filter_upwards [hU0'] with s hs hs' using hs ⟨hs'.1, hs'.2.trans ht.2⟩) jU j0 jg
      (fun s hs => hd s (hsub hs)) t ⟨ht.1, le_rfl⟩
    have hgi : ∫ s in (0 : ℝ)..t, |g s| ≤ κ * |l - l0| * J + 2 * cE' κ K * T / x b := by
      have h1 : ∫ s in (0 : ℝ)..t, |g s| ≤
          ∫ s in (0 : ℝ)..t, (κ * |l - l0| * (1 / U0 s) + 2 * cE' κ K / x b) := by
        refine intervalIntegral.integral_mono_ae_restrict ht.1 jg.abs
          ((j0.const_mul _).add intervalIntegrable_const) ?_
        rw [← restrict_Ico_eq_restrict_Icc]
        refine (ae_restrict_iff' measurableSet_Ico).2 (ae_of_all _ fun s hs => ?_)
        obtain ⟨g1, g2⟩ := lt_min_iff.1 (hgood s hs)
        have p1 := hUp s hs.1
        have p2 := hYp s hs.1
        have hUY : U s < Y s := h.X_lt ha hx.2.1 hs.1
        have hdec := drift_dec (ι := ι) (y := Xv W x s) hκ hl.le hK hlK p1 p2
          (show U s ≤ cZ κ K * Y s by linarith) hUY
        change |κ * Dr κ l a b (Xv W x s) - κ * l / U s| ≤ cE' κ K / Y s at hdec
        have h3 : cE' κ K / Y s ≤ 2 * cE' κ K / x b := by
          rw [div_le_div_iff₀ p2 hb]; nlinarith
        have h4 : 0 ≤ 1 / U0 s := one_div_nonneg.2 (hU0 s ⟨hs.1, hs.2.le.trans ht.2⟩)
        have e : κ * Dr κ l a b (Xv W x s) + (-(κ * l)) * (1 / U s) =
            κ * Dr κ l a b (Xv W x s) - κ * l / U s := by ring
        simp only [g]
        rw [e]
        refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) (hdec.trans h3))
        rw [abs_mul, abs_mul, abs_of_pos hκ, abs_of_nonneg h4]
      refine h1.trans ?_
      rw [intervalIntegral.integral_add (j0.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      have h5 : ∫ s in (0 : ℝ)..t, 1 / U0 s ≤ J := by
        refine le_trans ?_ hJ
        refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_ i0
        exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs =>
          one_div_nonneg.2 (hU0 s ⟨hs.1.le, hs.2⟩))
      have h6 : t * (2 * cE' κ K / x b) ≤ 2 * cE' κ K * T / x b := by
        rw [mul_div_assoc', mul_comm]; gcongr; exact ht.2
      have := mul_le_mul_of_nonneg_left h5 (mul_nonneg hκ.le (abs_nonneg (l - l0)))
      linarith
    have hUA : |U t - U0 t| ≤ A := by linarith
    refine ⟨hUA, ?_⟩
    have hdt := hd t ht
    rw [intervalIntegral.integral_add ((jU.sub j0).const_mul _) jg, intervalIntegral.integral_const_mul]
      at hdt
    set Q := ∫ s in (0 : ℝ)..t, (1 / U s - 1 / U0 s) with hQ
    have hgA : |∫ s in (0 : ℝ)..t, g s| ≤ A - x a :=
      (intervalIntegral.abs_integral_le_integral_abs ht.1).trans (by linarith)
    have hA0 : 0 ≤ A := (abs_nonneg _).trans hUA
    have hQA : |Q| ≤ 4 / κ * A := by
      have h1 : (2 + κ * l) * Q = (U t - U0 t) - x a - ∫ s in (0 : ℝ)..t, g s := by linarith
      have h2 : |(2 + κ * l) * Q| ≤ 2 * A := by
        rw [h1]
        refine (abs_sub _ _).trans ?_
        have : |(U t - U0 t) - x a| ≤ A + x a := (abs_sub _ _).trans (by rw [abs_of_pos ha]; linarith)
        linarith
      rw [abs_mul, abs_of_pos (by linarith : 0 < 2 + κ * l)] at h2
      have h3 : κ / 2 * |Q| ≤ 2 * A := (mul_le_mul_of_nonneg_right hρ (abs_nonneg _)).trans h2
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ]; linarith
    have hW : W t - W0 t = x a - (U t - U0 t) + 2 * Q := by
      have e1 := h.X_eq ha ht.1
      have e2 : (∫ s in (0 : ℝ)..t, 2 / X W (x a) s) = 2 * ∫ s in (0 : ℝ)..t, 1 / X W (x a) s := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ => by ring
      rw [e2] at e1
      rw [hQ, intervalIntegral.integral_sub jU j0, eqW t ht]
      simp only [hUd] at *
      linarith
    rw [hW]
    have h7 : x a ≤ A := by linarith [(abs_nonneg _).trans hgA]
    calc _ ≤ |x a - (U t - U0 t)| + |2 * Q| := abs_add_le _ _
      _ ≤ (x a + A) + 2 * (4 / κ * A) := by
          refine add_le_add ((abs_sub _ _).trans (by rw [abs_of_pos ha]; linarith)) ?_
          rw [abs_mul, abs_two]; linarith
      _ ≤ _ := by
          have : 2 * (4 / κ * A) = 8 / κ * A := by ring
          rw [this, add_mul]; linarith
  have hgood := bootstrap (φ := fun s => min (Y s - x b / 2) (cZ κ K * Y s - U s)) (T := T)
    ((((h.contOn hb).sub continuousOn_const).inf ((continuousOn_const.mul (h.contOn hb)).sub
      (h.contOn ha))).mono Icc_subset_Ici_self) fun t ht hprev => by
      obtain ⟨h1, h2⟩ := est t ht hprev
      obtain ⟨s1, s2⟩ := hS t ht
      have hA0 : 0 ≤ A := (abs_nonneg _).trans h1
      have h8 : (2 + 8 / κ) * A ≤ 2 + 8 / κ := mul_le_of_le_one_right (by positivity) hA1
      have hWt : W t ≤ S + (2 + 8 / κ) := by
        have := (abs_le.1 h2).2; have := (abs_le.1 s1).2; linarith
      have hYt : x b / 2 < Y t := by
        have e := h.X_eq hb ht.1
        have : 0 ≤ ∫ s in (0 : ℝ)..t, 2 / X W (x b) s :=
          intervalIntegral.integral_nonneg ht.1 fun s hs => (div_pos two_pos (h.X_pos hb hs.1)).le
        simp only [hYd]; linarith
      have hUt : U t ≤ S + 1 := by have := (abs_le.1 h1).2; linarith
      refine lt_min (by linarith) ?_
      have := mul_lt_mul_of_pos_left hYt hZ
      linarith
  exact fun t ht => (est t ht fun s hs => hgood s ⟨hs.1, hs.2.le.trans ht.2⟩).2

end IGBlueprint.Lib.ExtZhan
