import IGBlueprint.Lib.N5_2FinA
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N4_5J
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N14_1LocalField

/-!
# Node 5.2, final assembly, part E: the field read from two launches

* `shiftField y`: the field read in the chart `z ↦ z - y`; `eq_shiftField`: the fields of two roots
  `u`, `v` at one angle differ by `shiftField (v - u)`;
* `read_eq`: if `p.chart (E z + x₀) = Q z + y₀`, then the field read through `Q` at `y₀` is the
  pocket field read through `E` at `x₀`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2Fin

open IGBlueprint

/-- The field in the chart `z ↦ z - y`. -/
def shiftField (y : ℝ) (h : HField) : HField :=
  coordField hWin (fun z => z + (y : ℂ)) (fun _ => 0) 1 h

theorem shift_mapsTo (y : ℝ) : MapsTo (fun z : ℂ => z + (y : ℂ)) (points hWin) (points hWin) := by
  intro z hz
  have h : (0 : ℝ) < z.im := hz
  show (0 : ℝ) < (z + (y : ℂ)).im
  simpa using h

theorem shift_diff (y : ℝ) : Differentiable ℂ fun z : ℂ => z + (y : ℂ) :=
  differentiable_id.add_const _

theorem shift_injOn (y : ℝ) : InjOn (fun z : ℂ => z + (y : ℂ)) (points hWin) :=
  fun _ _ _ _ h => add_right_cancel h

theorem deriv_shift (y : ℝ) (z : ℂ) : deriv (fun z : ℂ => z + (y : ℂ)) z = 1 := by
  rw [deriv_add_const]
  exact deriv_id z

theorem coordField_scale (V : Window) (f : ℂ → ℂ) (σ : ℝ) (h : HField) :
    coordField V f (fun _ => 0) σ h = coordField V f (fun _ => 0) 1 h := by
  unfold coordField
  congr 1
  funext z
  simp

theorem measurable_shiftField (y : ℝ) : Measurable (shiftField y) := by
  unfold shiftField coordField
  exact N4_1.measurable_pullAdd (shift_diff y).differentiableOn (shift_injOn y) (shift_mapsTo y)
    (fun z _ => by rw [deriv_shift]; exact one_ne_zero) (by fun_prop)

theorem test_zero {U : Window} (φ : Test U) {z : ℂ} (hz : z ∉ points U) : φ z = 0 := by
  by_contra h
  exact hz (φ.tsupport_subset (subset_tsupport _ h))

/-- The shifted test. -/
theorem shift_rule (y : ℝ) : ∃ P : HTest → HTest,
    (∀ (h : HField) (φ : HTest), shiftField y h φ = h (P φ)) ∧
      ∀ (φ : HTest) (z : ℂ), P φ (z + (y : ℂ)) = φ z := by
  obtain ⟨P, -, h2, -, h4⟩ := N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin)
    (b := fun z => -(1 : ℝ) * 0) (shift_diff y).differentiableOn (shift_injOn y) (shift_mapsTo y)
    continuousOn_const
  refine ⟨P, fun h φ => ?_, fun φ z => ?_⟩
  · have := h2 h φ
    simp only [mul_zero, zero_mul, integral_zero, add_zero] at this
    unfold shiftField coordField
    simp only [mul_zero]
    exact this
  · by_cases hz : z ∈ points hWin
    · have := h4 φ z hz
      rw [deriv_shift] at this
      simpa using this
    · rw [test_zero φ hz]
      refine test_zero _ fun h => hz ?_
      have h1 : (0 : ℝ) < (z + (y : ℂ)).im := h
      show (0 : ℝ) < z.im
      simpa using h1

/-- **The fields of two roots at one angle.** -/
theorem eq_shiftField {u v a : ℝ} {h h' h'' : HField}
    (h1 : InteractingSLE.IsTranslateAddConst u a h h')
    (h2 : InteractingSLE.IsTranslateAddConst v a h h'') : h'' = shiftField (v - u) h' := by
  obtain ⟨P, hP, hP'⟩ := shift_rule (v - u)
  obtain ⟨R, -, hR'⟩ := shift_rule v
  refine DFunLike.ext _ _ fun φ => ?_
  rw [hP, h2 (R φ) φ fun z => (hR' φ z).symm]
  have e : ∀ z : ℂ, P φ z = R φ (z + (u : ℂ)) := by
    intro z
    have e1 := hP' φ (z - ((v - u : ℝ) : ℂ))
    have e2 := hR' φ (z - ((v - u : ℝ) : ℂ))
    rw [sub_add_cancel] at e1
    rw [e1, ← e2]
    congr 1
    push_cast
    ring
  rw [h1 (R φ) (P φ) e]
  congr 2
  have e3 : ∀ z : ℂ, φ z = P φ (z + ((v - u : ℝ) : ℂ)) := fun z => (hP' φ z).symm
  calc ∫ z, φ z = ∫ z, P φ (z + ((v - u : ℝ) : ℂ)) := by simp only [← e3]
    _ = ∫ z, P φ z := integral_add_right_eq_self (fun z => P φ z) _

/-- The open half disc. -/
theorem isOpen_hball (R : ℝ) : IsOpen (IGBlueprint.H ∩ ball (0 : ℂ) R) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball

theorem preconnected_hball (R : ℝ) : IsPreconnected (IGBlueprint.H ∩ ball (0 : ℂ) R) :=
  ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected

theorem neBot_hball {R : ℝ} (hR : 0 < R) : (𝓝[IGBlueprint.H ∩ ball (0 : ℂ) R] 0).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  have hm : 0 < min (ε / 2) (R / 2) := lt_min (by linarith) (by linarith)
  refine ⟨((min (ε / 2) (R / 2) : ℝ) : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
  · show (0 : ℝ) < (((min (ε / 2) (R / 2) : ℝ) : ℂ) * Complex.I).im
    simpa using hm
  · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg hm.le]
    exact (min_le_right _ _).trans_lt (by linarith)
  · rw [dist_eq_norm, zero_sub, norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg hm.le]
    exact (min_le_left _ _).trans_lt (by linarith)

theorem lift_mono {U V : Set ℂ} {f : ℂ → ℂ} {a : ℂ → ℝ} (h : Lift U f a) (hVU : V ⊆ U) :
    Lift V f a := ⟨h.1.mono hVU, fun z hz => h.2 z (hVU hz)⟩

/-- A lift only sees the function on the open set. -/
theorem lift_congr {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ} {a : ℂ → ℝ} (h : Lift U f a)
    (hfg : EqOn f g U) : Lift U g a := by
  refine ⟨h.1, fun z hz => ?_⟩
  have he : g =ᶠ[𝓝 z] f := mem_of_superset (hU.mem_nhds hz) fun w hw => (hfg hw).symm
  rw [he.deriv_eq]
  exact h.2 z hz

/-- **The arguments of the two launches.** -/
theorem arg_eq {p : Pocket} {c : Curve} (hp : p.ofChord c) {R : ℝ} {Q E : ℂ → ℂ}
    (hQ : Sym R Q) (hE : Sym R E) {aQ aE : ℂ → ℝ} (hlQ : Lift (ball 0 R) Q aQ)
    (hlE : Lift (ball 0 R) E aE) (h0Q : aQ 0 = 0) (h0E : aE 0 = 0) {x₀ y₀ : ℝ}
    (hx₀ : x₀ ∈ p.side.ray)
    (hrel : ∀ z ∈ IGBlueprint.H ∩ ball (0 : ℂ) R,
      localCoord p.chart (E z + (x₀ : ℂ)) = Q z + (y₀ : ℂ)) :
    EqOn (fun z => p.arg (E z + (x₀ : ℂ)) + aE z) aQ (IGBlueprint.H ∩ ball (0 : ℂ) R) := by
  set D := IGBlueprint.H ∩ ball (0 : ℂ) R with hD
  have hDo : IsOpen D := isOpen_hball R
  have hHo : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  have hcal : p.calibrated := hp.2.2.2.2.2.2.2.2.2
  have hf := N4_5J.pocket_facts hp
  have hEm : MapsTo (fun z => E z + (x₀ : ℂ)) D IGBlueprint.H := fun z hz =>
    shift_mapsTo x₀ (hE.up z hz.2 hz.1)
  have hEd : DifferentiableOn ℂ (fun z => E z + (x₀ : ℂ)) D :=
    (hE.diff.mono inter_subset_right).add_const _
  have hlE' : Lift D (fun z => E z + (x₀ : ℂ)) aE := by
    refine ⟨hlE.1.mono inter_subset_right, fun z hz => ?_⟩
    rw [deriv_add_const]
    exact hlE.2 z hz.2
  have h1 : Lift D (localCoord p.chart ∘ fun z => E z + (x₀ : ℂ))
      (fun z => p.arg (E z + (x₀ : ℂ)) + aE z) :=
    N14_1.lift_comp_on hDo hHo hf.1 hEd hEm hcal.1 hlE'
  have h2 : Lift D (fun z => Q z + (y₀ : ℂ)) aQ := by
    refine ⟨hlQ.1.mono inter_subset_right, fun z hz => ?_⟩
    rw [deriv_add_const]
    exact hlQ.2 z hz.2
  have h3 := lift_congr hDo h1 (g := fun z => Q z + (y₀ : ℂ)) hrel
  have := neBot_hball hQ.pos
  have hb0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hQ.pos
  have t1 : Tendsto aQ (𝓝[D] 0) (𝓝 0) := by
    have := (hlQ.1.continuousAt (isOpen_ball.mem_nhds hb0)).tendsto
    rw [h0Q] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto aE (𝓝[D] 0) (𝓝 0) := by
    have := (hlE.1.continuousAt (isOpen_ball.mem_nhds hb0)).tendsto
    rw [h0E] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t3 : Tendsto (fun z => E z + (x₀ : ℂ)) (𝓝[D] 0) (𝓝[IGBlueprint.H] (x₀ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((hE.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hb0)).add_const
        (x₀ : ℂ)).tendsto
      simp only [hE.zero, zero_add] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using hEm hz
  have t4 : Tendsto (fun z => p.arg (E z + (x₀ : ℂ)) + aE z) (𝓝[D] 0) (𝓝 0) := by
    have := ((hcal.2 x₀ hx₀).comp t3).add t2
    simpa using this
  exact N14_1.lift_eq_of_common_limit (preconnected_hball R) h3 h2 t4 t1

/-- **The field read from the two launches.** -/
theorem read_eq {p : Pocket} {c : Curve} (hp : p.ofChord c) {R : ℝ} {Q E : ℂ → ℂ}
    (hQ : Sym R Q) (hE : Sym R E) {aQ aE : ℂ → ℝ} (hlQ : Lift (ball 0 R) Q aQ)
    (hlE : Lift (ball 0 R) E aE) (h0Q : aQ 0 = 0) (h0E : aE 0 = 0) {x₀ y₀ : ℝ}
    (hx₀ : x₀ ∈ p.side.ray)
    (hrel : ∀ z ∈ IGBlueprint.H ∩ ball (0 : ℂ) R,
      localCoord p.chart (E z + (x₀ : ℂ)) = Q z + (y₀ : ℂ))
    {V : Window} (hV : points V ⊆ IGBlueprint.H ∩ ball (0 : ℂ) R) (k : ℝ) (h : HField) :
    coordField V Q aQ (chi k) (shiftField y₀ h) =
      coordField V E aE (chi k) (shiftField x₀ (p.inPocket k h)) := by
  have hf := N4_5J.pocket_facts hp
  have e1 : ∀ (y : ℝ) (g : HField), shiftField y g =
      coordField hWin (fun z => z + (y : ℂ)) (fun _ => 0) (chi k) g := fun y g =>
    (coordField_scale hWin _ (chi k) g).symm
  have hEmV : MapsTo E (points V) (points hWin) := fun z hz => hE.up z (hV hz).2 (hV hz).1
  have hQmV : MapsTo Q (points V) (points hWin) := fun z hz => hQ.up z (hV hz).2 (hV hz).1
  have hVb : points V ⊆ ball 0 R := hV.trans inter_subset_right
  -- the ambient side
  have h1 : coordField V Q aQ (chi k) (shiftField y₀ h) =
      coordField V (fun z => Q z + (y₀ : ℂ)) aQ (chi k) h := by
    rw [e1]
    exact N14_1.coordField_comp_on (chi k) (shift_diff y₀).differentiableOn (shift_injOn y₀)
      (shift_mapsTo y₀) continuousOn_const (hQ.diff.mono hVb) (hQ.inj.mono hVb) hQmV
      (hlQ.1.mono hVb) (fun _ _ => rfl) (fun z _ => zero_add _) h
  -- the pocket side, in two steps
  have h2 : shiftField x₀ (p.inPocket k h) =
      coordField hWin (fun z => localCoord p.chart (z + (x₀ : ℂ)))
        (fun z => p.arg (z + (x₀ : ℂ))) (chi k) h := by
    rw [e1]
    exact N14_1.coordField_comp_on (chi k) hf.1 hf.2.2.1 hf.2.1 hf.2.2.2.2
      (shift_diff x₀).differentiableOn (shift_injOn x₀) (shift_mapsTo x₀) continuousOn_const
      (fun _ _ => rfl) (fun z _ => add_zero _) h
  have h3 : coordField V E aE (chi k) (shiftField x₀ (p.inPocket k h)) =
      coordField V (fun z => Q z + (y₀ : ℂ)) aQ (chi k) h := by
    rw [h2]
    refine N14_1.coordField_comp_on (U := hWin) (chi k)
      (hf.1.comp (shift_diff x₀).differentiableOn (shift_mapsTo x₀))
      (hf.2.2.1.comp (shift_injOn x₀) (shift_mapsTo x₀)) (hf.2.1.comp (shift_mapsTo x₀))
      (hf.2.2.2.2.comp (shift_diff x₀).continuous.continuousOn (shift_mapsTo x₀))
      (hE.diff.mono hVb) (hE.inj.mono hVb) hEmV (hlE.1.mono hVb) (fun z hz => hrel z (hV hz)) ?_ h
    exact fun z hz => arg_eq hp hQ hE hlQ hlE h0Q h0E hx₀ hrel (hV hz)
  rw [h1, h3]

end IGBlueprint.Lib.N5_2Fin
