import IGBlueprint.Lib.N9_2Flow

/-!
# Node 9.2: the opening image

`Uo W t s` is the infimum over the points `y > 0` with a forward real solution on `[0, t]` of
`g_s(y) - W_s`: the right opening image `R - W` of IG.tex 3578, read through unswallowed points.

* `approach_QR`: on the approach event, `Q = g'(x)/H` with `H = g(x) - R` is large: in product
  form, `c₀/(h x) · (g_t(x) - R_t) ≤ g_t'(x)` (IG.tex 3590-3597, with `N9_2Flow.approach_Q`).
* `Uo_spec`: when every `y > 0` is unswallowed on `[0, t]`, the opening image solves the passive
  Loewner equation `U_s = -W_s + ∫₀ˢ 2/U` with an integrable reciprocal, and `U > 0` almost
  everywhere (monotone convergence as `y ↓ 0`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N9_2Open

open IGBlueprint IGBlueprint.Lib.N9_2Unhit IGBlueprint.Lib.N9_2Flow

variable {W : ℝ → ℝ} {x y t : ℝ}

/-- Forward real solutions keep their weak order. -/
theorem fwd_le (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) {ux uy : ℝ → ℝ}
    (hy : FwdSol W y t uy) (hx : FwdSol W x t ux) (hyx : y ≤ x) : uy t ≤ ux t := by
  by_contra hcon
  have hlt : ux t < uy t := not_le.1 hcon
  have h := QuantumZipper.RealLine.isRealRevSol_lt (N9_2Ext.continuous_rev hW t) ht (hx.rev ht)
    (hy.rev ht) hlt
  simp only [sub_self] at h
  rw [hx.zero hW0 ht, hy.zero hW0 ht] at h
  linarith

/-- A real forward solution is Leo's forward solution. -/
theorem isForwardSol_of_fwdSol {u : ℝ → ℝ} (h : FwdSol W x t u) :
    QuantumZipper.IsForwardSol W (x : ℂ) t (fun s => ((u s : ℝ) : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.comp_continuousOn h.1, fun s hs => ⟨?_, ?_⟩⟩
  · show ((u s : ℝ) : ℂ) ≠ 0
    exact_mod_cast (h.2 s hs).1
  · show ((u s : ℝ) : ℂ) = (x : ℂ) - (W s : ℂ) + ∫ r in (0 : ℝ)..s, 2 / ((u r : ℝ) : ℂ)
    have e : (∫ r in (0 : ℝ)..s, (2 : ℂ) / ((u r : ℝ) : ℂ)) =
        (((∫ r in (0 : ℝ)..s, 2 / u r) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun r _ => ?_
      show (2 : ℂ) / ((u r : ℝ) : ℂ) = (((2 / u r) : ℝ) : ℂ)
      rw [Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [e, ← Complex.ofReal_sub, ← Complex.ofReal_add, ← (h.2 s hs).2]

/-! ### The opening image -/

/-- The opening image `R_s - W_s`, through the points unswallowed on `[0, t]`. -/
def Uo (W : ℝ → ℝ) (t s : ℝ) : ℝ :=
  sInf {r | ∃ y > 0, ∃ u : ℝ → ℝ, FwdSol W y t u ∧ r = u s}

theorem bdd_Uo (hW0 : W 0 = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    BddBelow {r | ∃ y > 0, ∃ u : ℝ → ℝ, FwdSol W y t u ∧ r = u s} :=
  ⟨0, by
    rintro _ ⟨y, hy, u, hu, rfl⟩
    exact (pos_on hW0 hy hu s hs).le⟩

theorem Uo_le (hW0 : W 0 = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (hy : 0 < y) {u : ℝ → ℝ}
    (hu : FwdSol W y t u) : Uo W t s ≤ u s :=
  csInf_le (bdd_Uo hW0 hs) ⟨y, hy, u, hu, rfl⟩

theorem Uo_nonneg (hW0 : W 0 = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) : 0 ≤ Uo W t s :=
  Real.sInf_nonneg (by
    rintro _ ⟨y, hy, u, hu, rfl⟩
    exact (pos_on hW0 hy hu s hs).le)

/-! ### The approach event in terms of the opening image -/

/-- **On the approach event `Q` is large**: `c₀/(h x) · (g_t(x) - R_t) ≤ g_t'(x)`. -/
theorem approach_QR {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {x h : ℝ} (hx : 0 < x) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hc : (a.path.finiteTrace ∩ ball (x : ℂ) (h * |x|)).Nonempty) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ ∀ ux : ℝ → ℝ, FwdSol a.realDriver x t ux →
      QuantumZipper.CA.Koebe.koebeCovConst / (h * x) * (ux t - Uo a.realDriver t t) ≤
        Real.exp (-∫ s in (0 : ℝ)..t, 2 / (ux s) ^ 2) := by
  obtain ⟨t, ht, hk⟩ := approach_Q hg hW hW0 hx hh0 hh1 hc
  refine ⟨t, ht, fun ux hux => ?_⟩
  have hcont := N9_2Track.continuous_realDriver hW
  have hW0' := N9_2Track.realDriver_zero hW0
  have hEp := Real.exp_pos (-∫ s in (0 : ℝ)..t, 2 / (ux s) ^ 2)
  have hc0 : 0 < QuantumZipper.CA.Koebe.koebeCovConst / (h * x) :=
    div_pos QuantumZipper.CA.Koebe.koebeCovConst_pos (mul_pos hh0 hx)
  have key : ∀ y : ℝ, 0 < y → ∀ uy : ℝ → ℝ, FwdSol a.realDriver y t uy →
      ux t - Real.exp (-∫ s in (0 : ℝ)..t, 2 / (ux s) ^ 2) /
        (QuantumZipper.CA.Koebe.koebeCovConst / (h * x)) ≤ uy t := by
    intro y hy uy huy
    rcases lt_or_ge y x with hyx | hxy
    · have h1 := hk y _ _ hy hyx (isForwardSol_of_fwdSol hux) (isForwardSol_of_fwdSol huy)
      simp only [Complex.ofReal_re] at h1
      have hD : 0 < ux t - uy t := sub_pos.2 (FwdSol.lt hcont hW0' t.2 huy hux hyx)
      rw [lt_div_iff₀ hD] at h1
      rw [sub_le_comm, le_div_iff₀ hc0]
      linarith
    · exact (sub_le_self _ (div_pos hEp hc0).le).trans (fwd_le hcont hW0' t.2 hux huy hxy)
  have hUo : ux t - Real.exp (-∫ s in (0 : ℝ)..t, 2 / (ux s) ^ 2) /
      (QuantumZipper.CA.Koebe.koebeCovConst / (h * x)) ≤ Uo a.realDriver t t :=
    le_csInf ⟨ux t, x, hx, ux, hux, rfl⟩ fun r hr => by
      obtain ⟨y, hy, uy, huy, rfl⟩ := hr
      exact key y hy uy huy
  have hUo' : ux t - Uo a.realDriver t t ≤ Real.exp (-∫ s in (0 : ℝ)..t, 2 / (ux s) ^ 2) /
      (QuantumZipper.CA.Koebe.koebeCovConst / (h * x)) := sub_le_comm.1 hUo
  calc QuantumZipper.CA.Koebe.koebeCovConst / (h * x) * (ux t - Uo a.realDriver t t)
      ≤ QuantumZipper.CA.Koebe.koebeCovConst / (h * x) *
          (Real.exp (-∫ s in (0 : ℝ)..t, 2 / (ux s) ^ 2) /
            (QuantumZipper.CA.Koebe.koebeCovConst / (h * x))) :=
        mul_le_mul_of_nonneg_left hUo' hc0.le
    _ = Real.exp (-∫ s in (0 : ℝ)..t, 2 / (ux s) ^ 2) := by
        have h1 := QuantumZipper.CA.Koebe.koebeCovConst_pos.ne'
        have h2 := hh0.ne'
        have h3 := hx.ne'
        field_simp

/-! ### The equation of the opening image -/

/-- The points `1/(n+1)`. -/
def yn (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem yn_pos (n : ℕ) : 0 < yn n := by
  unfold yn
  positivity

theorem yn_lt {m n : ℕ} (h : m < n) : yn n < yn m := by
  unfold yn
  have hmn : (m : ℝ) < n := Nat.cast_lt.2 h
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

theorem tendsto_yn : Tendsto yn atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Chosen solutions from the points `1/(n+1)`. -/
def us (hall : ∀ y : ℝ, 0 < y → ∃ u : ℝ → ℝ, FwdSol W y t u) (n : ℕ) : ℝ → ℝ :=
  Classical.choose (hall (yn n) (yn_pos n))

theorem us_spec (hall : ∀ y : ℝ, 0 < y → ∃ u : ℝ → ℝ, FwdSol W y t u) (n : ℕ) :
    FwdSol W (yn n) t (us hall n) :=
  Classical.choose_spec (hall (yn n) (yn_pos n))

theorem us_pos (hW0 : W 0 = 0) (hall : ∀ y : ℝ, 0 < y → ∃ u : ℝ → ℝ, FwdSol W y t u) (n : ℕ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) : 0 < us hall n s :=
  pos_on hW0 (yn_pos n) (us_spec hall n) s hs

theorem us_anti (hW : Continuous W) (hW0 : W 0 = 0)
    (hall : ∀ y : ℝ, 0 < y → ∃ u : ℝ → ℝ, FwdSol W y t u) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    Antitone fun n => us hall n s := by
  intro m n hmn
  rcases hmn.lt_or_eq with h | rfl
  · exact (lt_on hW hW0 (us_spec hall m) (us_spec hall n) (yn_lt h) s hs).le
  · exact le_rfl

theorem Uo_eq_iInf (hW : Continuous W) (hW0 : W 0 = 0)
    (hall : ∀ y : ℝ, 0 < y → ∃ u : ℝ → ℝ, FwdSol W y t u) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    Uo W t s = ⨅ n, us hall n s := by
  have hbdd : BddBelow (range fun n => us hall n s) :=
    ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact (us_pos hW0 hall n hs).le⟩
  apply le_antisymm
  · exact le_ciInf fun n => Uo_le hW0 hs (yn_pos n) (us_spec hall n)
  · refine le_csInf ⟨us hall 0 s, yn 0, yn_pos 0, us hall 0, us_spec hall 0, rfl⟩ ?_
    rintro _ ⟨y, hy, u, hu, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hy
    exact (ciInf_le hbdd n).trans (lt_on hW hW0 hu (us_spec hall n) hn s hs).le

theorem tendsto_us (hW : Continuous W) (hW0 : W 0 = 0)
    (hall : ∀ y : ℝ, 0 < y → ∃ u : ℝ → ℝ, FwdSol W y t u) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    Tendsto (fun n => us hall n s) atTop (𝓝 (Uo W t s)) := by
  rw [Uo_eq_iInf hW hW0 hall hs]
  exact tendsto_atTop_ciInf (us_anti hW hW0 hall hs)
    ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact (us_pos hW0 hall n hs).le⟩

/-- **The passive Loewner equation of the opening image.** -/
theorem Uo_spec (hW : Continuous W) (hW0 : W 0 = 0)
    (hall : ∀ y : ℝ, 0 < y → ∃ u : ℝ → ℝ, FwdSol W y t u) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    IntervalIntegrable (fun r => 2 / Uo W t r) volume 0 s ∧
      (∀ᵐ r ∂volume.restrict (Ioc 0 s), 0 < Uo W t r) ∧
      Uo W t s = -W s + ∫ r in (0 : ℝ)..s, 2 / Uo W t r := by
  have hsub : Ioc 0 s ⊆ Icc (0 : ℝ) t := fun r hr => ⟨hr.1.le, hr.2.trans hs.2⟩
  have hFm : ∀ n, AEMeasurable (fun r => ENNReal.ofReal (2 / us hall n r))
      (volume.restrict (Ioc 0 s)) := fun n =>
    (((continuousOn_div (us_spec hall n) 2).mono hsub).aemeasurable
      measurableSet_Ioc).ennreal_ofReal
  have hmono' : ∀ r ∈ Ioc (0 : ℝ) s, Monotone fun n => ENNReal.ofReal (2 / us hall n r) :=
    fun r hr m n hmn => ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left zero_le_two
      (us_pos hW0 hall n (hsub hr)) (us_anti hW hW0 hall (hsub hr) hmn))
  have hmono : ∀ᵐ r ∂volume.restrict (Ioc 0 s),
      Monotone fun n => ENNReal.ofReal (2 / us hall n r) :=
    ae_restrict_of_forall_mem measurableSet_Ioc hmono'
  have hFi : ∀ n, ∫⁻ r, ENNReal.ofReal (2 / us hall n r) ∂volume.restrict (Ioc 0 s) =
      ENNReal.ofReal (us hall n s - yn n + W s) := by
    intro n
    have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).1 (ii (us_spec hall n) hs 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_restrict_of_forall_mem measurableSet_Ioc
      fun r hr => (div_pos two_pos (us_pos hW0 hall n (hsub hr))).le)]
    congr 1
    rw [← intervalIntegral.integral_of_le hs.1, ((us_spec hall n).2 s hs).2]
    ring
  have hlim : Tendsto (fun n => us hall n s - yn n + W s) atTop (𝓝 (Uo W t s + W s)) := by
    have h := ((tendsto_us hW hW0 hall hs).sub tendsto_yn).add_const (W s)
    simpa using h
  have hG : ∫⁻ r, (⨆ n, ENNReal.ofReal (2 / us hall n r)) ∂volume.restrict (Ioc 0 s) =
      ENNReal.ofReal (Uo W t s + W s) := by
    rw [lintegral_iSup' hFm hmono]
    refine iSup_eq_of_tendsto (fun m n hmn => lintegral_mono_ae (hmono.mono fun r hr => hr hmn))
      ?_
    simp_rw [hFi]
    exact ENNReal.tendsto_ofReal hlim
  have htop : ∀ r ∈ Ioc (0 : ℝ) s, Uo W t r = 0 →
      (⨆ n, ENNReal.ofReal (2 / us hall n r)) = ⊤ := by
    intro r hr h0
    have h1 : Tendsto (fun n => us hall n r) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => us_pos hW0 hall n (hsub hr)⟩
      rw [← h0]
      exact tendsto_us hW hW0 hall (hsub hr)
    have h2 : Tendsto (fun n => 2 / us hall n r) atTop atTop := by
      have h3 := h1.inv_tendsto_nhdsGT_zero.const_mul_atTop two_pos
      simpa [div_eq_mul_inv] using h3
    exact iSup_eq_of_tendsto (hmono' r hr) (ENNReal.tendsto_ofReal_atTop.comp h2)
  have hGm : AEMeasurable (fun r => ⨆ n, ENNReal.ofReal (2 / us hall n r))
      (volume.restrict (Ioc 0 s)) := AEMeasurable.iSup hFm
  have hGfin : ∀ᵐ r ∂volume.restrict (Ioc 0 s), (⨆ n, ENNReal.ofReal (2 / us hall n r)) < ⊤ :=
    ae_lt_top' hGm (by rw [hG]; exact ENNReal.ofReal_ne_top)
  have hpos : ∀ᵐ r ∂volume.restrict (Ioc 0 s), 0 < Uo W t r := by
    filter_upwards [hGfin, ae_restrict_mem measurableSet_Ioc] with r h1 hr
    rcases (Uo_nonneg hW0 (hsub hr)).lt_or_eq with h | h
    · exact h
    · rw [htop r hr h.symm] at h1
      exact absurd h1 (lt_irrefl _)
  have hval : ∀ r ∈ Ioc (0 : ℝ) s, 0 < Uo W t r →
      (⨆ n, ENNReal.ofReal (2 / us hall n r)) = ENNReal.ofReal (2 / Uo W t r) := fun r hr h =>
    iSup_eq_of_tendsto (hmono' r hr) (ENNReal.tendsto_ofReal
      (tendsto_const_nhds.div (tendsto_us hW hW0 hall (hsub hr)) h.ne'))
  have hUm : AEMeasurable (Uo W t) (volume.restrict (Ioc 0 s)) :=
    aemeasurable_of_tendsto_metrizable_ae'
      (fun n => ((us_spec hall n).1.mono hsub).aemeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => tendsto_us hW hW0 hall (hsub hr))
  have hL : ∫⁻ r, ENNReal.ofReal (2 / Uo W t r) ∂volume.restrict (Ioc 0 s) =
      ENNReal.ofReal (Uo W t s + W s) := by
    rw [← hG]
    refine lintegral_congr_ae ?_
    filter_upwards [hpos, ae_restrict_mem measurableSet_Ioc] with r h hr
    exact (hval r hr h).symm
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 s)] fun r => 2 / Uo W t r :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun r hr =>
      div_nonneg zero_le_two (Uo_nonneg hW0 (hsub hr))
  have hsm : AEStronglyMeasurable (fun r => 2 / Uo W t r) (volume.restrict (Ioc 0 s)) :=
    (aemeasurable_const.div hUm).aestronglyMeasurable
  have hInt : IntegrableOn (fun r => 2 / Uo W t r) (Ioc 0 s) :=
    ⟨hsm, (hasFiniteIntegral_iff_ofReal hnn).2 (by rw [hL]; exact ENNReal.ofReal_lt_top)⟩
  have hc0 : 0 ≤ Uo W t s + W s := by
    refine ge_of_tendsto' hlim fun n => ?_
    have e := ((us_spec hall n).2 s hs).2
    have hi : 0 ≤ ∫ r in (0 : ℝ)..s, 2 / us hall n r :=
      intervalIntegral.integral_nonneg hs.1 fun r hr =>
        (div_pos two_pos (us_pos hW0 hall n ⟨hr.1, hr.2.trans hs.2⟩)).le
    linarith
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).2 hInt, hpos, ?_⟩
  rw [intervalIntegral.integral_of_le hs.1, integral_eq_lintegral_of_nonneg_ae hnn hsm, hL,
    ENNReal.toReal_ofReal hc0]
  ring

end IGBlueprint.Lib.N9_2Open
