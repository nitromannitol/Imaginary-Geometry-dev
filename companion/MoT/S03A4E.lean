import MoT.S03A4A
import MoT.S03A4D
import MoT.S03A2F
import MoT.S03A1AH
import MoT.Sk03Def

/-!
# A4, part E: the densities in the new chart, and the area

Area and length together, by the scheme `S03A2.Sch`: `sch_cmp` compares the densities, `sch_chart` gives the limit in the new chart.
"The change of variable in the base measure and the factor in the ordinary approximant are exactly accounted for by `λQ = d + b/2`."
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A4

open MoT.S03A3 MoT.S03A2 MoT.S03A1B MoT.Anc

variable {T : Type} [MetricSpace T] [ProperSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
variable {S : Sch T} {μ₀ : Measure T} [IsFiniteMeasureOnCompacts μ₀] [SFinite μ₀] {U V : Window}

/-- The density of the scheme with values in `[0,∞]`. -/
def den' (S : Sch T) (h : Fld U) (s : ℝ) (t : T) : ℝ≥0∞ := ENNReal.ofReal (S.D h s t)

theorem meas_den' (h : Fld U) : Measurable fun p : ℝ × T => den' S h p.1 p.2 := (S.meas_D h).ennreal_ofReal

theorem hasAvg {h : Fld U} {A : Set T} {m : ℕ → Measure T} (hA : S.Fits U A) (hm : Rep S μ₀ h A m) : HasAvg μ₀ A m (den' S h) := by
  intro K hK hKA
  filter_upwards [ev_scale (hA.2 K hK hKA) 0] with j hj F hF
  have hcast : (((2 ^ j : ℕ) : ℝ)) = 2 ^ j := by push_cast; rfl
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have hle : (2 : ℝ) ^ j ≤ 2 * 2 ^ j := by linarith
  rw [hm K hK hKA j, lintegral_withDensity_eq_lintegral_mul _ (S.meas_den h _).ennreal_ofReal hF]
  refine setLIntegral_congr_fun hK.measurableSet fun t ht => ?_
  have hi : IntervalIntegrable (fun s => S.D h s t) volume (2 ^ j) (2 * 2 ^ j) := S.int_D h fun s hs => by
    rw [uIcc_of_le hle] at hs; exact hj s (by linarith [hs.1]) t ht
  have e : ENNReal.ofReal (S.den h (2 ^ j) t) = avg (den' S h) j t := by
    unfold Sch.den avg den'
    rw [hcast, ENNReal.ofReal_mul (by positivity), intervalIntegral.integral_of_le hle,
      ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hi) (ae_of_all _ fun s => S.D_nonneg h s t),
      restrict_Ioc_eq_restrict_Icc, ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_pow (by norm_num)]
    norm_num
  simp only [Pi.mul_apply, e, mul_comm]

/-- What is needed near the point `t₀`: a holomorphic chart, and the uniform test estimate of the old field. -/
def LocData (S : Sch T) (φ : ℂ → ℝ) (ψ : ℂ → ℂ) (V U : Window) (h : Fld U) (A' : Set T) (τ : T → T) (L : T → ℝ) (t₀ : T) : Prop :=
  ∃ (Ψ : ℂ → ℂ) (ρ C r C₀ : ℝ), 0 < r ∧ LChart ψ V U Ψ (S.e t₀) ρ C ∧ OT h (Ψ (S.e t₀)) r C₀ ∧
    ∀ t ∈ A', S.e t ∈ Metric.ball (S.e t₀) ρ → Ψ (S.e t) = S.e (τ t) ∧ Real.log ‖deriv Ψ (S.e t)‖ = L t ∧
      ∀ u, φ (deriv Ψ (S.e t) / ‖deriv Ψ (S.e t)‖ * u) = φ u

theorem ofReal_fac {a j e : ℝ} {δ : ℝ≥0} (hj : 0 ≤ j) (h : a ≤ (1 + δ) * (j * e)) :
    ENNReal.ofReal a ≤ (1 + δ) * (ENNReal.ofReal j * ENNReal.ofReal e) := by
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hj, ENNReal.ofReal_add zero_le_one δ.coe_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]

theorem ofReal_fac' {a j e : ℝ} {δ : ℝ≥0} (hj : 0 ≤ j) (h : j * e ≤ (1 + δ) * a) :
    ENNReal.ofReal j * ENNReal.ofReal e ≤ (1 + δ) * ENNReal.ofReal a := by
  rw [← ENNReal.ofReal_mul hj]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one δ.coe_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]

/-- **The densities in the new chart.** -/
theorem sch_cmp {γ : ℝ} {φ : ℂ → ℝ} (hφ : IsAvg φ) (hS : ∀ s t, atScale S.φ (S.y s t) (s + S.a) = atScale φ (S.e t) s) {A A' : Set T}
    {ψ : ℂ → ℂ} {h : Fld U} (hV : S.Fits V A') (hU : S.Fits U A) {τ : T → T} {L : T → ℝ} (hτ : MapsTo τ A' A) (hc : ContinuousOn τ A')
    (hL : ContinuousOn L A') {b I d : ℝ} (hSc : ∀ s, S.c s = Real.exp (-b * (s + I))) (hq : S.lam * Q γ = d + b)
    (hloc : ∀ t₀ ∈ A', LocData S φ ψ V U h A' τ L t₀) :
    Cmp A' τ (fun t => ENNReal.ofReal (Real.exp (d * L t))) L (den' S h) (den' S (chg γ V ψ h)) := by
  intro K hK hKA δ hδ
  have hKc : IsCompact (τ '' K) := hK.image_of_continuousOn (hc.mono hKA)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hL.mono hKA)
  have hUs : ∀ᶠ s : ℝ in atTop, ∀ t ∈ K, (s - L t, τ t) ∈ S.ok U := by
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hU.2 _ hKc ((image_mono hKA).trans hτ.image_subset))
    filter_upwards [eventually_ge_atTop (s₀ + M)] with s hs t ht
    have := (le_abs_self _).trans (hM t ht)
    exact hs₀ _ (by linarith) _ (mem_image_of_mem τ ht)
  obtain ⟨η, hη, hexp⟩ := exp_factor S.lam hδ
  -- the error in the field value, uniformly on `K`
  have key : ∀ᶠ s : ℝ in atTop, ∀ t ∈ K, (s, t) ∈ S.ok V → (s - L t, τ t) ∈ S.ok U →
      |chg γ V ψ h (S.test V s t) - (h (S.test U (s - L t) (τ t)) + Q γ * L t)| ≤ η := by
    refine hK.induction_on (p := fun K => ∀ᶠ s : ℝ in atTop, ∀ t ∈ K, (s, t) ∈ S.ok V → (s - L t, τ t) ∈ S.ok U →
      |chg γ V ψ h (S.test V s t) - (h (S.test U (s - L t) (τ t)) + Q γ * L t)| ≤ η) (by simp)
      (fun K₁ K₂ h12 h2 => h2.mono fun s hs t ht => hs t (h12 ht))
      (fun K₁ K₂ h1 h2 => by
        filter_upwards [h1, h2] with s hs1 hs2 t ht using ht.elim (hs1 t) (hs2 t)) fun t₀ ht₀ => ?_
    obtain ⟨Ψ, ρ, C, r, C₀, hr, H, hO, hloc⟩ := hloc t₀ (hKA ht₀)
    obtain ⟨r₁, hr₁, hr₁ρ, hcmp⟩ := cmp_val γ H hr hO hφ
    refine ⟨S.e ⁻¹' Metric.ball (S.e t₀) r₁ ∩ K, ?_, ?_⟩
    · exact inter_mem (mem_nhdsWithin_of_mem_nhds (S.cont_e.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr₁))) self_mem_nhdsWithin
    filter_upwards [hcmp η hη] with s hs t ht h1 h2
    obtain ⟨g1, g2, g3⟩ := hloc t (hKA ht.2) (Metric.ball_subset_ball hr₁ρ ht.1)
    have e1 : S.test V s t = asTest V (atScale φ (S.e t) s) := by rw [← hS]; rfl
    have e2 : S.test U (s - L t) (τ t) = asTest U (atScale φ (Ψ (S.e t)) (s - Real.log ‖deriv Ψ (S.e t)‖)) := by rw [g1, g2, ← hS]; rfl
    have s1 : tsupport (atScale φ (S.e t) s) ⊆ points V := by rw [← hS]; exact (S03A1A.atScale_tsupport S.moll _ _).trans h1
    have s2 : tsupport (atScale φ (Ψ (S.e t)) (s - Real.log ‖deriv Ψ (S.e t)‖)) ⊆ points U := by
      rw [g1, g2, ← hS]; exact (S03A1A.atScale_tsupport S.moll _ _).trans h2
    have := hs (S.e t) ht.1 g3 s1 s2
    rwa [← e1, ← e2, g2] at this
  filter_upwards [key, hV.2 K hK hKA, hUs] with s h1 h2 h3 t ht
  have p1 := h2 t ht
  have p2 := h3 t ht
  have h4 := h1 t ht p1 p2
  have h5 := dens_factor (b := b) (I := I) (s := s) (δ := δ) hq ⟨hexp _ _ h4, hexp _ _ (by rw [abs_sub_comm]; exact h4)⟩
  unfold den'
  rw [S.D_ok _ p1, S.D_ok _ p2, hSc, hSc]
  exact ⟨ofReal_fac (Real.exp_pos _).le h5.1, ofReal_fac' (Real.exp_pos _).le h5.2⟩

theorem bd_iff {h : Fld U} {A : Set T} : Bd S μ₀ h A ↔ ∀ M K, IsCompact K → K ⊆ A → Tendsto (band μ₀ (den' S h) M K) atTop (𝓝 0) := Iff.rfl

/-! ## Area -/

theorem isAvg_bulk : IsAvg bulkBump :=
  ⟨S03A1A.isMoll_bulkBump.smooth, S03A1A.isMoll_bulkBump.nonneg, S03A1A.isMoll_bulkBump.mass, S03A1A.isMoll_bulkBump.supp⟩

theorem rot_bulk {a : ℂ} (ha : a ≠ 0) (u : ℂ) : bulkBump (a / ‖a‖ * u) = bulkBump u := by
  have h1 : ‖a / ‖a‖‖ = 1 := by rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 ha)]
  exact S03A1A.isMoll_bulkBump.radial ⟨a / ‖a‖, mem_sphere_zero_iff_norm.2 h1⟩ u

theorem gamma_Q {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : γ * Q γ = 2 + γ ^ 2 / 2 := by
  have := hγ.1.ne'
  unfold Q QuantumZipper.Qc
  field_simp

theorem conf_opn {ψ : ℂ → ℂ} (hψ : Conf ψ V U) (B : Set ℂ) (hB : B ⊆ points V) (ho : IsOpen B) : IsOpen (ψ '' B) :=
  SmallGammaGeodesics.CC.isOpen_image_conf ho (hψ.diff.mono hB) (hψ.inj.mono hB)

theorem area_isChart {ψ : ℂ → ℂ} (hψ : Conf ψ V U) :
    Chart volume (points V) (points U) ψ (fun z => ENNReal.ofReal (Real.exp (2 * Real.log ‖deriv ψ z‖))) fun z => Real.log ‖deriv ψ z‖ where
  openV := V.isOpen
  maps := hψ.maps
  cont := hψ.diff.continuousOn
  inj := hψ.inj
  opn := conf_opn hψ
  contL := ((hψ.diff.deriv V.isOpen).continuousOn.norm).log fun z hz => norm_ne_zero_iff.2 (hψ.deriv_ne hz)
  jac := fun B hB hBm F _ => by
    have hd : ∀ z ∈ B, DifferentiableAt ℂ ψ z := fun z hz => hψ.diff.differentiableAt (V.isOpen.mem_nhds (hB hz))
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hBm
      (fun z hz => ((hd z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt) (hψ.inj.mono hB)]
    refine setLIntegral_congr_fun hBm fun z hz => ?_
    have hp : 0 < ‖deriv ψ z‖ := norm_pos_iff.2 (hψ.deriv_ne (hB hz))
    have e : Real.exp (2 * Real.log ‖deriv ψ z‖) = ‖deriv ψ z‖ ^ 2 := by
      rw [two_mul, Real.exp_add, Real.exp_log hp, sq]
    rw [QuantumZipper.abs_det_fderiv_eq_normSq (hd z hz), e]

theorem locData_area (γ : ℝ) {ψ : ℂ → ℂ} (hψ : Conf ψ V U) {h : Fld U} (H : Sk03.LocTest h) {z₀ : ℂ} (hz : z₀ ∈ points V) :
    LocData (areaS γ) bulkBump ψ V U h (points V) ψ (fun z => Real.log ‖deriv ψ z‖) z₀ := by
  obtain ⟨ρ₀, C, hN⟩ := exists_nice (hψ.diff.analyticAt (V.isOpen.mem_nhds hz)) (hψ.deriv_ne hz)
  obtain ⟨ρ₁, hρ₁, hb⟩ := Metric.isOpen_iff.1 V.isOpen z₀ hz
  have hle : Metric.ball z₀ (min ρ₀ ρ₁) ⊆ points V := (Metric.ball_subset_ball (min_le_right _ _)).trans hb
  obtain ⟨r, hr, hW, hT⟩ := H (ψ z₀) (hψ.maps hz)
  obtain ⟨C₀, hO⟩ := OT_of_unif hW (p := ψ z₀) (r := r) subset_rfl inter_subset_right hT
  exact ⟨ψ, min ρ₀ ρ₁, C, r, C₀, hr, ⟨hψ, hN.mono (lt_min hN.pos hρ₁) (min_le_left _ _), fun _ _ _ => rfl,
    fun w hw hn => (hn (hle hw)).elim⟩, hO, fun z hz' _ => ⟨rfl, rfl, rot_bulk (hψ.deriv_ne hz')⟩⟩

theorem locTest_chg (γ : ℝ) {ψ : ℂ → ℂ} (hψ : Conf ψ V U) {h : Fld U} (H : Sk03.LocTest h) : Sk03.LocTest (chg γ V ψ h) := by
  intro z₀ hz
  obtain ⟨Ψ, ρ, C, r, C₀, hr, hL, hO, -⟩ := locData_area γ hψ H hz
  obtain ⟨r', hr', -, C', hO'⟩ := chg_OT γ hL hr hO
  obtain ⟨ρ₁, hρ₁, hb⟩ := Metric.isOpen_iff.1 V.isOpen z₀ hz
  refine ⟨min r' ρ₁, lt_min hr' hρ₁, (Metric.ball_subset_ball (min_le_right _ _)).trans hb, ?_⟩
  exact unif_of_OT ((Metric.ball_subset_ball (min_le_right _ _)).trans hb) (Metric.ball_subset_ball (min_le_left _ _)) hO'

/-- **Change of chart for the area**, from the three properties of the field. -/
theorem area_main {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {h : Fld U} (h1 : Vg (points U) (areaSeq γ h) (qArea γ h))
    (h2 : Bd (areaS γ) volume h (points U)) (h3 : Sk03.LocTest h) {ψ : ℂ → ℂ} (hψ : Conf ψ V U) :
    Vg (points V) (areaSeq γ (chg γ V ψ h)) (qArea γ (chg γ V ψ h)) ∧ Bd (areaS γ) volume (chg γ V ψ h) (points V) ∧
      ∀ B ⊆ points V, MeasurableSet B → qArea γ (chg γ V ψ h) B = qArea γ h (ψ '' B) := by
  have hc := area_isChart hψ
  have hFV := areaS_fits γ V
  have hFU := areaS_fits γ U
  have hS : ∀ s t, atScale (areaS γ).φ ((areaS γ).y s t) (s + (areaS γ).a) = atScale bulkBump ((areaS γ).e t) s := fun s t => by
    show atScale (bmp 2) t (s + 0) = atScale bulkBump t s
    rw [add_zero, bmp_two]
  have H := sch_cmp (γ := γ) (d := 2) (b := γ ^ 2 / 2) (I := logEnergy bulkBump) isAvg_bulk hS hFV hFU hc.maps hc.cont hc.contL
    (fun s => rfl) (gamma_Q hγ) fun t₀ ht₀ => locData_area γ hψ h3 ht₀
  obtain ⟨ν, hν, hB⟩ := limit_chart hc (meas_den' h) (meas_den' _) H (bd_iff.1 h2) ((area_rep γ h).locFin hFU) (hasAvg hFU (area_rep γ h))
    (hasAvg hFV (area_rep γ (chg γ V ψ h))) h1
  have e := qArea_unique hν
  rw [e]
  exact ⟨hν, bd_iff.2 (bands_chart hc (meas_den' h) (meas_den' _) H (bd_iff.1 h2)), hB⟩

end MoT.S03A4
