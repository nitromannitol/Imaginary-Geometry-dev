import IGBlueprint.Lib.N29_7WallsBase
import IGBlueprint.Lib.N37_4FinPck
import IGBlueprint.Lib.N40_3FinWall
import IGBlueprint.Lib.N80_1ZClkB
import MoT.S09D2H
import MoT.Sk08e
import MoT.S08KB
import MoT.S03S2F
import MoT.S04L5B
import MoT.S09D2C

/-!
# Piece 9d2, part I: the limit for one sample

`one_sample`: if `F k` are identical to `f` off balls about `0` which shrink to `0`, and the areas of these balls tend to zero, then the fields of
the slit plane in their area-one charts converge on every test. The area of the half-disk of radius `x` in the chart is, for `f`, finite,
continuous, strictly increasing and unbounded; for `F k` it converges to that of `f`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09D2

open Anc Anc6 Anc7 Anc8 Sk09 S08G

variable {γ : ℝ}

/-- The chart of the slit plane, read on `ℍ`. -/
def onHalf (ψ : ℂ → ℂ) : ℂ → ℂ := ψ ∘ Complex.log

theorem conf_slit {a : PlaneRay} {ψ : ℂ → ℂ} (c : SlitChart a ψ) : Conf ψ quantumStrip deletedPlane :=
  ⟨c.diff, c.bij.injOn, fun _ hz => mem_deleted.2 (c.bij.mapsTo hz).1⟩

theorem conf_half {a : PlaneRay} {ψ : ℂ → ℂ} (c : SlitChart a ψ) : Conf (onHalf ψ) hWin deletedPlane := (conf_slit c).comp Sk08.conf_log

theorem field_half {a : PlaneRay} {ψ : ℂ → ℂ} (c : SlitChart a ψ) (p : PlaneField) :
    ofStrip γ (chg γ quantumStrip ψ p) = chg γ hWin (onHalf ψ) p :=
  chg_comp γ (⟨c.diff, c.bij.injOn, fun _ _ => trivial⟩ : Conf ψ quantumStrip ⊤) Sk08.conf_log p

theorem unit_eq (h : HField) : unitChart γ .area h = dl γ (scaleOf (fun r => qArea γ h (Metric.ball 0 r)) ⊤ 1) h := by
  unfold unitChart rescale
  rw [shift_zero, show Gauge.area.size γ univ h = fun r => qArea γ h (Metric.ball 0 r) from funext (size_eq h)]
  rfl

theorem meas_image {θ : ℂ → ℂ} (hθ : Conf θ hWin deletedPlane) {B : Set ℂ} (hB : MeasurableSet B) : MeasurableSet (θ '' (B ∩ points hWin)) :=
  (hB.inter hWin.isOpen.measurableSet).image_of_continuousOn_injOn (hθ.diff.continuousOn.mono inter_subset_right) (hθ.inj.mono inter_subset_right)

/-- The area in the chart is the area of the image. -/
theorem area_half (hγ : γ ∈ Ioo 0 2) {p : PlaneField} (H : Sk03.AreaGood γ (restrictField deletedPlane p)) {θ : ℂ → ℂ}
    (hθ : Conf θ hWin deletedPlane) {B : Set ℂ} (hB : MeasurableSet B) :
    qArea γ (chg γ hWin θ p) B = planeArea γ p (θ '' (B ∩ points hWin)) := by
  rw [qArea_inter, ← S03S2.chg_rest γ hθ le_top p]
  exact (S03A4.area_chart hγ H hθ).2 _ inter_subset_right (hB.inter hWin.isOpen.measurableSet)

theorem log_re {z : ℂ} (hz : z ∈ points hWin) : Complex.log z ∈ S ∧ (Complex.log z).re = Real.log ‖z‖ ∧ 0 < ‖z‖ :=
  ⟨Sk08.conf_log.maps hz, Complex.log_re z, norm_pos_iff.2 (S03S2.half_nz hz)⟩

/-- The slit plane has all the area. -/
theorem slit_area {a : PlaneRay} {f : PlaneField} (ht : planeArea γ f (Sk08.inTrace a) = 0) (hu : planeArea γ f univ = ⊤) :
    planeArea γ f (slitPlane a) = ⊤ := by
  have h0 : planeArea γ f {0} = 0 := by
    have := qArea_compl (γ := γ) (restrictField deletedPlane f)
    exact measure_mono_null (fun z hz => fun h => mem_deleted.1 h (mem_singleton_iff.1 hz)) this
  refine top_le_iff.1 (hu ▸ (measure_mono (t := slitPlane a ∪ (Sk08.inTrace a ∪ {0})) fun z _ => ?_).trans
    ((measure_union_le _ _).trans (by rw [measure_union_null ht h0, add_zero])))
  by_cases h1 : z = 0
  · exact Or.inr (Or.inr h1)
  · by_cases h2 : z⁻¹ ∈ range a.η
    · exact Or.inr (Or.inl (S08K.inTrace_iff.2 h2))
    · exact Or.inl ⟨h1, h2⟩

/-- **The area of the half-disks in the chart of the slit plane.** -/
theorem grows_slit (hγ : γ ∈ Ioo 0 2) {f : PlaneField} (H : Sk03.AreaGood γ (restrictField deletedPlane f)) {a : PlaneRay} {ψ : ℂ → ℂ}
    (c : SlitChart a ψ) (hb : ∀ x : ℝ, Bornology.IsBounded (ψ '' {z ∈ S | z.re ≤ x}))
    (hfin : ∀ r : ℝ, planeArea γ f (Metric.ball 0 r) < ⊤) (hu : planeArea γ f univ = ⊤) (ht : planeArea γ f (Sk08.inTrace a) = 0)
    (hpos : ∀ B ⊆ points deletedPlane, IsOpen B → B.Nonempty → 0 < planeArea γ f B)
    (hs : ∀ x : ℝ, planeArea γ f (ψ '' {z ∈ S | z.re = x}) = 0) :
    S04L5.Rad ((qArea γ (chg γ hWin (onHalf ψ) f)).map fun z => ‖z‖) := by
  have hθ := conf_half c
  have hm : Measurable fun z : ℂ => ‖z‖ := measurable_norm
  have circ : ∀ x : ℝ, qArea γ (chg γ hWin (onHalf ψ) f) ((fun z : ℂ => ‖z‖) ⁻¹' {x}) = 0 := fun x => by
    rw [area_half hγ H hθ (hm (measurableSet_singleton x))]
    refine measure_mono_null ?_ (hs (Real.log x))
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    obtain ⟨h3, h4, -⟩ := log_re h2
    exact ⟨_, ⟨h3, h4.trans (congrArg Real.log h1)⟩, rfl⟩
  refine ⟨?_, fun x => ?_, fun p q hp hpq => ?_, fun n => ?_, ?_⟩
  · rw [Measure.map_apply hm measurableSet_Iic]
    refine measure_mono_null (fun z hz => ?_) (circ 0)
    exact le_antisymm hz (norm_nonneg z)
  · rw [Measure.map_apply hm (measurableSet_singleton x)]; exact circ x
  · rw [Measure.map_apply hm measurableSet_Ioo, area_half hγ H hθ (hm measurableSet_Ioo)]
    have ho : IsOpen ((fun z : ℂ => ‖z‖) ⁻¹' Ioo p q ∩ points hWin) := (isOpen_Ioo.preimage continuous_norm).inter hWin.isOpen
    refine hpos _ ?_ (QuantumZipper.CA.isOpen_image_of_injOn' ho (hθ.diff.mono inter_subset_right) (hθ.inj.mono inter_subset_right)) ?_
    · rintro _ ⟨z, hz, rfl⟩; exact hθ.maps hz.2
    · refine Nonempty.image _ ⟨(((p + q) / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
      · show ‖(((p + q) / 2 : ℝ) : ℂ) * Complex.I‖ ∈ Ioo p q
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        constructor <;> linarith
      · show 0 < ((((p + q) / 2 : ℝ) : ℂ) * Complex.I).im
        rw [Complex.im_ofReal_mul, Complex.I_im]; linarith
  · rw [Measure.map_apply hm measurableSet_Ioc, area_half hγ H hθ (hm measurableSet_Ioc)]
    obtain ⟨r, hr⟩ := (hb n).subset_ball 0
    refine (measure_mono (Subset.trans ?_ hr)).trans_lt (hfin r)
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    obtain ⟨h3, h4, h5⟩ := log_re h2
    refine ⟨_, ⟨h3, ?_⟩, rfl⟩
    rw [h4]
    exact (Real.log_le_log h5 h1.2).trans (Real.log_exp _).le
  · rw [Measure.map_apply hm MeasurableSet.univ, area_half hγ H hθ (hm MeasurableSet.univ), preimage_univ, univ_inter]
    have e : onHalf ψ '' points hWin = slitPlane a := by
      have h1 : Complex.log '' points hWin = S := by
        refine Subset.antisymm (image_subset_iff.2 Sk08.conf_log.maps) fun z hz => ?_
        have hz' := Sk08.mem_strip.1 hz
        refine ⟨Complex.exp z, ?_, Complex.log_exp (by linarith [hz'.1, Real.pi_pos]) hz'.2.le⟩
        show 0 < (Complex.exp z).im
        rw [Complex.exp_im]
        exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz'.1 hz'.2)
      unfold onHalf
      rw [image_comp, h1, c.bij.image_eq]
    rw [e]; exact slit_area ht hu

/-- **The limit for one sample.** -/
theorem one_sample (hγ : γ ∈ Ioo 0 2) {f : PlaneField} {F : ℕ → PlaneField} {d : ℕ → ℝ} (N : Near γ f F d) {a : PlaneRay} {ψ : ℂ → ℂ}
    (c : SlitChart a ψ) (hb : ∀ x : ℝ, Bornology.IsBounded (ψ '' {z ∈ S | z.re ≤ x}))
    (hfin : ∀ r : ℝ, planeArea γ f (Metric.ball 0 r) < ⊤) (hu : planeArea γ f univ = ⊤) (ht : planeArea γ f (Sk08.inTrace a) = 0)
    (hpos : ∀ B ⊆ points deletedPlane, IsOpen B → B.Nonempty → 0 < planeArea γ f B)
    (hs : ∀ (k : ℕ) (x : ℝ), planeArea γ (F k) (ψ '' {z ∈ S | z.re = x}) = 0) (φ : Test hWin) :
    Tendsto (fun k => unitChart γ .area (ofStrip γ (chg γ quantumStrip ψ (F k))) φ) atTop
      (𝓝 (unitChart γ .area (ofStrip γ (chg γ quantumStrip ψ f)) φ)) := by
  have hθ := conf_half c
  have hS : MeasurableSet S := quantumStrip.isOpen.measurableSet
  have msec : ∀ x : ℝ, MeasurableSet (ψ '' {z ∈ S | z.re = x}) := fun x =>
    (hS.inter (Complex.measurable_re (measurableSet_singleton x))).image_of_continuousOn_injOn
      (c.diff.continuousOn.mono inter_subset_left) (c.bij.injOn.mono inter_subset_left)
  have G := (grows_slit hγ N.good c hb hfin hu ht hpos fun x => N.null (msec x) fun k => hs k x).grows_ball
  simp only [field_half c, unit_eq]
  set A : ℝ → ℝ≥0∞ := fun x => qArea γ (chg γ hWin (onHalf ψ) f) (Metric.ball 0 x) with hA
  -- the scale of the limit
  obtain ⟨s, hs0, hs1⟩ : ∃ s : ℝ, 0 < s ∧ A s = 1 := by
    obtain ⟨p, hp, hp0⟩ := ((G.zero.eventually (gt_mem_nhds one_pos)).and self_mem_nhdsWithin).exists
    obtain ⟨q, hq, hpq⟩ := ((G.top.eventually (lt_mem_nhds ENNReal.one_lt_top)).and (eventually_ge_atTop p)).exists
    obtain ⟨s, h1, h2⟩ := intermediate_value_Icc hpq (G.cont.mono fun u hu => lt_of_lt_of_le hp0 hu.1) ⟨hp.le, hq.le⟩
    exact ⟨s, lt_of_lt_of_le hp0 h1.1, h2⟩
  have hl : ∀ x : ℝ, Tendsto (fun k => qArea γ (chg γ hWin (onHalf ψ) (F k)) (Metric.ball 0 x)) atTop (𝓝 (A x)) := fun x => by
    simp only [hA, area_half hγ N.good hθ measurableSet_ball, area_half hγ (N.goods _) hθ measurableSet_ball]
    exact N.area_lim (meas_image hθ measurableSet_ball)
  have hsc := scale_lim (B := fun k x => qArea γ (chg γ hWin (onHalf ψ) (F k)) (Metric.ball 0 x)) G.mono hs0 hs1
    (fun k x y hxy => measure_mono (Metric.ball_subset_ball hxy)) (by
      filter_upwards [(hl (2 * s)).eventually (gt_mem_nhds (G.fin (2 * s)))] with k hk
      refine cont_ball hk fun r _ => ?_
      rw [area_half hγ (N.goods k) hθ Metric.isClosed_sphere.measurableSet]
      refine measure_mono_null ?_ (hs k (Real.log r))
      rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
      obtain ⟨h3, h4, -⟩ := log_re h2
      exact ⟨_, ⟨h3, h4.trans (congrArg Real.log (mem_sphere_zero_iff_norm.1 h1))⟩, rfl⟩) fun x _ => hl x
  rw [scale_one G.mono hs0 hs1]
  exact N.pair_lim hθ φ hs0 hsc

end MoT.S09D2
