import MoT.SrfGroup
import MoT.Sk03Bridge

/-!
# 3.A6b, part A: a band of the lateral field is carried to the band at position `0`

For ONE field, without probability. `lat_comp`: the lateral field read in the chart `z ↦ a z`. `area_bound`, `edge_bound`: the mass of
the band at `x` of the dilated field is at most a constant times the mass of the band at `0` of the field itself (3.A4a, 3.A4b for the
chart, 3.A2c, 3.A2d for the addition `-Q log |z|`, which is bounded on the band at `0`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A6B

open MoT.Anc MoT.Sk03

variable {γ : ℝ} {U : Window}

/-- The dilation by `a > 0`. -/
def dil (a : ℝ) (z : ℂ) : ℂ := (a : ℂ) * z

theorem norm_dil {a : ℝ} (ha : 0 < a) (z : ℂ) : ‖dil a z‖ = a * ‖z‖ := by
  rw [dil, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]

theorem deriv_dil (a : ℝ) (z : ℂ) : deriv (dil a) z = a := by
  have : HasDerivAt (dil a) ((a : ℂ) * 1) z := (hasDerivAt_id z).const_mul (a : ℂ)
  rw [this.deriv, mul_one]

theorem conf_dil {a : ℝ} (ha : 0 < a) (h : ∀ z ∈ points U, dil a z ∈ points U) : Conf (dil a) U U where
  diff := (differentiable_id.const_mul (a : ℂ)).differentiableOn
  inj := (mul_right_injective₀ (Complex.ofReal_ne_zero.2 ha.ne')).injOn
  maps z hz := h z hz

/-- The addition `-Q log |z|` of `latField`. -/
def lg (γ : ℝ) (z : ℂ) : ℝ := 0 - Q γ * Real.log ‖z‖

theorem latField_eq (Y : Fld U) : latField γ Y = Y + regular U (lg γ) := rfl

theorem lg_cont {A : Set ℂ} (h0 : (0 : ℂ) ∉ A) : ContinuousOn (lg γ) A :=
  continuousOn_const.sub (continuousOn_const.mul (ContinuousOn.log continuous_norm.continuousOn fun _ hz =>
    norm_ne_zero_iff.2 fun h => h0 (h ▸ hz)))

theorem lat_comp (h0 : (0 : ℂ) ∉ points U) {a : ℝ} (ha : 0 < a) (hc : Conf (dil a) U U) (Y : Fld U) :
    latField γ (S03F1.comp U (dil a) Y) = chg γ U (dil a) (latField γ Y) := by
  have h1 : ContinuousOn (lg γ) (points U) := lg_cont h0
  have h2 : ContinuousOn (fun z => lg γ (dil a z)) (points U) := h1.comp hc.diff.continuousOn hc.maps
  rw [latField_eq, latField_eq, S03S2.chg_add γ hc Y h1, S03S2.chg_eq γ hc, add_assoc,
    ← S03S2.reg_add (S03S2.loc_cont (hc.corr_cont γ)) (S03S2.loc_cont h2)]
  congr 1
  refine S03S2.reg_congr fun z hz => ?_
  have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 fun h => h0 (h ▸ hz)
  simp only [lg, corr, deriv_dil, norm_dil ha, Complex.norm_real, Real.norm_of_nonneg ha.le]
  rw [Real.log_mul ha.ne' hz0]
  ring

theorem measurableSet_band (x : ℝ) : MeasurableSet (Anc.band x) := measurable_norm measurableSet_Icc

theorem dil_band {x : ℝ} {z : ℂ} (hz : z ∈ Anc.band x) : dil (Real.exp (-x)) z ∈ Anc.band 0 := by
  have h : Real.exp x ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp (x + 1) := hz
  show ‖dil _ z‖ ∈ Icc _ _
  rw [norm_dil (Real.exp_pos _)]
  have e1 : Real.exp 0 = Real.exp (-x) * Real.exp x := by rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (0 + 1) = Real.exp (-x) * Real.exp (x + 1) := by rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (Real.exp_pos _).le, mul_le_mul_of_nonneg_left h.2 (Real.exp_pos _).le⟩

theorem log_unit {t : ℝ} (h1 : Real.exp 0 ≤ t) (h2 : t ≤ Real.exp (0 + 1)) : 0 ≤ Real.log t ∧ Real.log t ≤ 1 := by
  have h0 : 0 < t := (Real.exp_pos _).trans_le h1
  refine ⟨(Real.le_log_iff_exp_le h0).2 h1, ?_⟩
  have := (Real.log_le_iff_le_exp h0).2 h2
  linarith

theorem lg_le {z : ℂ} (h1 : Real.exp 0 ≤ ‖z‖) (h2 : ‖z‖ ≤ Real.exp (0 + 1)) : lg γ z ≤ |Q γ| := by
  obtain ⟨h3, h4⟩ := log_unit h1 h2
  have : |Q γ * Real.log ‖z‖| ≤ |Q γ| * 1 := by
    rw [abs_mul, abs_of_nonneg h3]; exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
  have := (abs_le.1 this).1
  unfold lg; linarith

/-- The factor lost by the addition. -/
def fac (lam γ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (lam * |Q γ|))

theorem fac_lt (lam : ℝ) : fac lam γ < ⊤ := ENNReal.ofReal_lt_top

theorem dens_le {X : Type} [MeasurableSpace X] {μ : Measure X} {S : Set X} (hS : MeasurableSet S) {f : X → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ x ∈ S, f x ≤ c) : μ.withDensity f S ≤ c * μ S := by
  rw [withDensity_apply _ hS, ← setLIntegral_const]
  exact setLIntegral_mono measurable_const h

/-- The band at `x` of the dilated field against the band at `0`. -/
theorem area_bound (hγ : γ ∈ Ioo 0 2) (h0 : (0 : ℂ) ∉ points U) {x : ℝ} (hc : Conf (dil (Real.exp (-x))) U U) {Y : Fld U}
    (H : AreaGood γ Y) :
    qArea γ (latField γ (S03F1.comp U (dil (Real.exp (-x))) Y)) (Anc.band x) ≤ fac γ γ * qArea γ Y (Anc.band 0 ∩ points U) := by
  obtain ⟨G, hG⟩ := MoT.S03A2M.area_add hγ H (lg_cont (γ := γ) h0)
  rw [← latField_eq] at G hG
  obtain ⟨G', hG'⟩ := MoT.S03A4.area_chart hγ G hc
  have hm : MeasurableSet (Anc.band x ∩ points U) := (measurableSet_band x).inter U.isOpen.measurableSet
  have hm' : MeasurableSet (Anc.band 0 ∩ points U) := (measurableSet_band 0).inter U.isOpen.measurableSet
  rw [lat_comp h0 (Real.exp_pos _) hc]
  have hz : qArea γ (chg γ U (dil (Real.exp (-x))) (latField γ Y)) (points U)ᶜ = 0 := G'.lim.1
  calc _ ≤ qArea γ (chg γ U (dil (Real.exp (-x))) (latField γ Y)) (Anc.band x ∩ points U) := by
        refine (measure_mono (t := (Anc.band x ∩ points U) ∪ (points U)ᶜ) fun z hz => ?_).trans
          ((measure_union_le _ _).trans (by rw [hz, add_zero]))
        by_cases h : z ∈ points U
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr h
    _ = qArea γ (latField γ Y) (dil (Real.exp (-x)) '' (Anc.band x ∩ points U)) := hG' _ inter_subset_right hm
    _ ≤ qArea γ (latField γ Y) (Anc.band 0 ∩ points U) := by
        refine measure_mono ?_
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨dil_band hz.1, hc.maps hz.2⟩
    _ ≤ _ := by
        rw [hG]
        refine dens_le hm' fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        exact mul_le_mul_of_nonneg_left (lg_le hz.1.1 hz.1.2) hγ.1.le

/-! ## The edge -/

/-- The unit interval at position `x` of the bank `s`, on the real line. -/
def ebd (s : Side) (x : ℝ) : Set ℝ := {t | s.sign * t ∈ Icc (Real.exp x) (Real.exp (x + 1))}

theorem measurableSet_ebd (s : Side) (x : ℝ) : MeasurableSet (ebd s x) := (measurable_const_mul _) measurableSet_Icc

theorem ebd_abs {s : Side} {x t : ℝ} (h : t ∈ ebd s x) : Real.exp x ≤ ‖(t : ℂ)‖ ∧ ‖(t : ℂ)‖ ≤ Real.exp (x + 1) := by
  have h' : Real.exp x ≤ s.sign * t ∧ s.sign * t ≤ Real.exp (x + 1) := h
  have h1 : |s.sign * t| = |t| := by cases s <;> simp [Side.sign]
  rw [Complex.norm_real, Real.norm_eq_abs, ← h1, abs_of_pos ((Real.exp_pos _).trans_le h'.1)]
  exact h'

theorem ebd_ne (s : Side) (x : ℝ) : ebd s x ⊆ {0}ᶜ := by
  intro t ht h
  have h1 := (ebd_abs ht).1
  rw [show t = 0 from h] at h1
  simp only [Complex.ofReal_zero, norm_zero] at h1
  exact absurd h1 (not_le.2 (Real.exp_pos _))

theorem dil_ebd {s : Side} {x t : ℝ} (ht : t ∈ ebd s x) : Real.exp (-x) * t ∈ ebd s 0 := by
  have h : Real.exp x ≤ s.sign * t ∧ s.sign * t ≤ Real.exp (x + 1) := ht
  show s.sign * (Real.exp (-x) * t) ∈ Icc _ _
  have e1 : Real.exp 0 = Real.exp (-x) * Real.exp x := by rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (0 + 1) = Real.exp (-x) * Real.exp (x + 1) := by rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2, mul_left_comm]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (Real.exp_pos _).le, mul_le_mul_of_nonneg_left h.2 (Real.exp_pos _).le⟩

theorem flat0 : FlatEdge hWin {0}ᶜ :=
  ⟨isOpen_compl_singleton, fun _ _ => ⟨1, one_pos, by ext z; exact and_comm⟩⟩

theorem half_ne0 : (0 : ℂ) ∉ points hWin ∪ onLine {0}ᶜ := by
  rintro (h | ⟨t, ht, h⟩)
  · have := S03F1.mem_half.1 h
    simp at this
  · exact ht (Complex.ofReal_eq_zero.1 h)

theorem conf_half {a : ℝ} (ha : 0 < a) : Conf (dil a) hWin hWin := conf_mul_half ha

theorem chart_half {a : ℝ} (ha : 0 < a) : EdgeChart (dil a) hWin hWin {0}ᶜ {0}ᶜ (fun t => a * t) := by
  refine ⟨conf_half ha, flat0, fun t ht => ⟨mul_ne_zero ha.ne' ht, ?_⟩⟩
  have h : Tendsto (dil a) (𝓝 (t : ℂ)) (𝓝 (dil a t)) := (continuous_const.mul continuous_id).tendsto _
  have e : dil a t = ((a * t : ℝ) : ℂ) := by unfold dil; push_cast; rfl
  rw [e] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem bank_le (h : HField) (s : Side) (x : ℝ) :
    bankLen γ h s (Icc (Real.exp x) (Real.exp (x + 1))) ≤ edgeLen γ {0}ᶜ h (ebd s x) := by
  rw [edgeLen_half]
  unfold bankLen
  refine (Measure.restrict_apply_le _ _).trans ?_
  rw [Measure.map_apply (measurable_const_mul _) measurableSet_Icc]
  rfl

theorem edge_bound (hγ : γ ∈ Ioo 0 2) (s : Side) (x : ℝ) {Y : HField} (H : EdgeGood γ {0}ᶜ Y) :
    bankLen γ (latField γ (S03F1.comp hWin (dil (Real.exp (-x))) Y)) s (Icc (Real.exp x) (Real.exp (x + 1))) ≤
      fac (γ / 2) γ * edgeLen γ {0}ᶜ Y (ebd s 0) := by
  obtain ⟨G, hG⟩ := MoT.Sk03.A2d_of hγ flat0 H (lg_cont (γ := γ) half_ne0)
  rw [← latField_eq] at G hG
  obtain ⟨-, -, -, hG'⟩ := MoT.S03A4.edge_chart hγ flat0 G (chart_half (Real.exp_pos (-x)))
  refine (bank_le _ s x).trans ?_
  rw [lat_comp (fun h => half_ne0 (Or.inl h)) (Real.exp_pos _) (conf_half (Real.exp_pos _)), hG' _ (ebd_ne s x) (measurableSet_ebd s x)]
  refine (measure_mono (t := ebd s 0) ?_).trans ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact dil_ebd ht
  · rw [hG]
    refine dens_le (measurableSet_ebd s 0) fun t ht => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_left (lg_le (ebd_abs ht).1 (ebd_abs ht).2) (by linarith [hγ.1])

end MoT.S03A6B
