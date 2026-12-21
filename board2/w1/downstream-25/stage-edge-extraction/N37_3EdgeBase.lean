import IGBlueprint.Lib.N6_1Curve
import IGBlueprint.Lib.PathMeasurable

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N37_3Ed
open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.PathMeasurable
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
local notation "I" => unitInterval

/-! ### The stopped path is the segment -/

/-- The reparametrization `v ↦ v / (1 + s (1 − v))` of `[0, 1]`. -/
def psiE (s : ℝ≥0) (v : I) : I :=
  ⟨(v : ℝ) / (1 + s * (1 - v)), by
    have hv0 := v.2.1
    have hv1 := v.2.2
    have hs := s.2
    have hd : 0 < 1 + (s : ℝ) * (1 - v) := by nlinarith
    refine ⟨div_nonneg hv0 hd.le, (div_le_one hd).2 ?_⟩
    nlinarith⟩

theorem psi_den_pos (s : ℝ≥0) (v : I) : 0 < 1 + (s : ℝ) * (1 - v) := by
  have hv1 := v.2.2
  have hs := s.2
  nlinarith

theorem continuous_psiE (s : ℝ≥0) : Continuous (psiE s) := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.div continuous_subtype_val
    (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_subtype_val)))
    fun v => (psi_den_pos s v).ne'

theorem monotone_psi (s : ℝ≥0) : Monotone (psiE s) := by
  intro v w hvw
  show (v : ℝ) / (1 + s * (1 - v)) ≤ (w : ℝ) / (1 + s * (1 - w))
  rw [div_le_div_iff₀ (psi_den_pos s v) (psi_den_pos s w)]
  have hvw' : (v : ℝ) ≤ w := hvw
  have hs := s.2
  nlinarith

theorem psi_zero (s : ℝ≥0) : psiE s 0 = 0 := Subtype.ext (by simp [psiE])

theorem psi_one (s : ℝ≥0) : psiE s 1 = 1 := Subtype.ext (by simp [psiE])

/-- The raw curve of the segment of a stage with continuous trace. -/
def segRaw (a : Stage) (hc : Continuous a.η) (s : ℝ≥0) : RawCurve :=
  ⟨fun u => pt (a.η ((s : ℝ) * u).toNNReal), (OnePoint.continuous_coe (X := ℂ)).comp (hc.comp
    (continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val)))⟩

/-- **The path stopped on its first visit of `U` is the segment up to that time.** -/
theorem through_eq_segment {a : Stage} (ha : a ∈ good) {U : Set Sph} {s : ℝ≥0}
    (hsU : pt (a.η s) ∈ U) (hbefore : ∀ r < s, pt (a.η r) ∉ U) :
    a.path.through U = a.segment s := by
  have hs0 : (0 : ℝ) ≤ s := s.2
  have h1s : (0 : ℝ) < 1 + s := by linarith
  set τ : I := ⟨(s : ℝ) / (1 + s), div_nonneg hs0 h1s.le,
    (div_le_one h1s).2 (by linarith)⟩ with hτdef
  have hτ1 : (τ : ℝ) < 1 := by
    show (s : ℝ) / (1 + s) < 1
    rw [div_lt_one h1s]; linarith
  have htime : ∀ u : I, (u : ℝ) ≤ τ → (u : ℝ) < 1 ∧
      ((u : ℝ) / (1 - u)).toNNReal ≤ s := by
    intro u hu
    have hu1 : (u : ℝ) < 1 := lt_of_le_of_lt hu hτ1
    refine ⟨hu1, ?_⟩
    rw [Real.toNNReal_le_iff_le_coe, div_le_iff₀ (by linarith)]
    have : (u : ℝ) ≤ s / (1 + s) := hu
    rw [le_div_iff₀ h1s] at this
    linarith
  have hτs : ((τ : ℝ) / (1 - τ)).toNNReal = s := by
    have e : (τ : ℝ) / (1 - τ) = s := by
      show (s : ℝ) / (1 + s) / (1 - s / (1 + s)) = s
      field_simp
      ring
    rw [e, Real.toNNReal_coe]
  have hA : ∀ u : I, u < τ → raw a u ∉ U := by
    intro u hu
    obtain ⟨hu1, hus⟩ := htime u hu.le
    rw [raw_apply, if_pos ha, N6_1.fromTime_lt a hu1]
    refine hbefore _ (lt_of_le_of_ne hus fun he => ?_)
    have : (u : ℝ) / (1 - u) = s := by
      rw [← he, Real.coe_toNNReal _ (div_nonneg u.2.1 (by linarith))]
    have hne : (1 : ℝ) - u ≠ 0 := by linarith
    rw [div_eq_iff hne] at this
    have hu' : (u : ℝ) = s / (1 + s) := by
      rw [eq_div_iff h1s.ne']
      linarith
    exact (ne_of_lt hu) (Subtype.ext hu')
  have hB : raw a τ ∈ U := by
    rw [raw_apply, if_pos ha, N6_1.fromTime_lt a hτ1, hτs]
    exact hsU
  rw [path_eq_raw ha, N6_1.through_ofRaw _ hA (Or.inl hB)]
  have hseg : a.segment s = Curve.ofRaw (segRaw a ha.1 s) :=
    N1_2.ofFun_eq_ofRaw fun _ => rfl
  have hcut : N6_1C.cut.curry (raw a, τ) = N6_1.compRaw (segRaw a ha.1 s) (continuous_psiE s) := by
    ext v
    show raw a (N6_1C.tmul τ v) = pt (a.η ((s : ℝ) * (psiE s v : ℝ)).toNNReal)
    have hv := v.2
    have htv : ((N6_1C.tmul τ v : I) : ℝ) = s / (1 + s) * v := rfl
    have htv1 : ((N6_1C.tmul τ v : I) : ℝ) < 1 :=
      lt_of_le_of_lt (N6_1.tmul_le τ v) hτ1
    rw [raw_apply, if_pos ha, N6_1.fromTime_lt a htv1, htv]
    congr 3
    show s / (1 + s) * (v : ℝ) / (1 - s / (1 + s) * v) = s * ((v : ℝ) / (1 + s * (1 - v)))
    have hd := psi_den_pos s v
    have hd' : (1 : ℝ) - s / (1 + s) * v ≠ 0 := by
      rw [div_mul_eq_mul_div, one_sub_div h1s.ne']
      exact div_ne_zero (by nlinarith) h1s.ne'
    have hd2 : (1 : ℝ) + s - s * v ≠ 0 := by nlinarith
    have hd3 : (1 : ℝ) + s * (1 - v) ≠ 0 := hd.ne'
    rw [div_mul_eq_mul_div, one_sub_div h1s.ne', div_div_div_cancel_right₀ h1s.ne',
      mul_div_assoc']
    congr 1
    ring
  rw [hcut, N6_1.ofRaw_compRaw (continuous_psiE s) (monotone_psi s) (psi_zero s) (psi_one s), hseg]

end IGBlueprint.Lib.N37_3Ed
