import IGBlueprint.Lib.N4_1Adapt
import IGBlueprint.Lib.N6_1Input
import IGBlueprint.Lib.N4_1DiffInt

/-!
# Node 4.1, the law of the image: adaptedness of what is read at a clock

`c` is a continuous nondecreasing adapted clock from `0`, and `w` is a continuous process whose
value at the clock is adapted.

* `measurable_stop_at_clock`: `w (v ∧ c t)` is measurable at time `t`;
* `measurable_right_clock`, `measurable_left_clock`: so are the geometric images of a point under
  the path of `w`, at the clock.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Image
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N6_1
open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow

variable {Ω : Type} {mΩ : MeasurableSpace Ω}

section Plain

/-- Evaluation of a continuous process at a random time, for a fixed σ-algebra. -/
theorem measurable_eval {m : MeasurableSpace Ω} {Y : ℝ≥0 → Ω → ℝ} (hYc : ∀ ω, Continuous (Y · ω))
    (hY : ∀ t, Measurable[m] (Y t)) {T : Ω → ℝ≥0} (hT : Measurable[m] T) :
    Measurable[m] fun ω => Y (T ω) ω := by
  have h := measurable_uncurry_of_continuous_of_measurable hYc hY
  exact h.comp (hT.prodMk measurable_id)

theorem measurableSet_le_of {m : MeasurableSpace Ω} {f g : Ω → ℝ≥0} (hf : Measurable[m] f)
    (hg : Measurable[m] g) : MeasurableSet[m] {ω | f ω ≤ g ω} := measurableSet_le hf hg

/-- Evaluation at a random time before `t` of a continuous process measurable before `t`. -/
theorem measurable_eval_le {m : MeasurableSpace Ω} {Y : ℝ≥0 → Ω → ℝ} (hYc : ∀ ω, Continuous (Y · ω))
    {t : ℝ≥0} (hY : ∀ u ≤ t, Measurable[m] (Y u)) {T : Ω → ℝ≥0} (hT : Measurable[m] T)
    (hTt : ∀ ω, T ω ≤ t) : Measurable[m] fun ω => Y (T ω) ω := by
  have h := measurable_eval (m := m) (Y := fun u ω => Y (min u t) ω)
    (fun ω => (hYc ω).comp (continuous_id.min continuous_const)) (fun u => hY _ (min_le_right _ _)) hT
  simpa only [min_eq_left (hTt _)] using h

/-- The geometric image of a point at a random time, for a fixed σ-algebra. -/
theorem measurable_right_eval {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {w : ℝ≥0 → Ω → ℝ}
    (hwc : ∀ ω, Continuous (w · ω)) (hw : ∀ u, Measurable[m] (w u)) (p : ℝ) {T : Ω → ℝ≥0}
    (hT : Measurable[m] T) :
    Measurable[m] fun ω => rightImg (Bessel.realPath w ω) p (T ω) := by
  refine measurable_eval (m := m) (Y := fun u ω => rightImg (Bessel.realPath w ω) p u)
    (fun ω => continuous_rightImg_nn (Bessel.continuous_realPath hwc ω) p) (fun u => ?_) hT
  exact MartChar.measurable_rightImg_realPath (𝓕 := Filtration.const ℝ≥0 m hm) (W := w) hw hwc p u

end Plain

section Clock

variable {𝓗 : Filtration ℝ≥0 mΩ} {c : ℝ≥0 → Ω → ℝ≥0} {w Y : ℝ≥0 → Ω → ℝ}

theorem measurable_stop_at_clock (hcc : ∀ ω, Continuous (c · ω)) (hcm : ∀ ω, Monotone (c · ω))
    (hc0 : ∀ ω, c 0 ω = 0) (hca : ∀ t, Measurable[𝓗 t] (c t)) (hYc : ∀ ω, Continuous (Y · ω))
    (hYa : ∀ t, Measurable[𝓗 t] (Y t)) (hwY : ∀ t ω, w (c t ω) ω = Y t ω) (t v : ℝ≥0) :
    Measurable[𝓗 t] fun ω => w (min v (c t ω)) ω := by
  have hs := fun ω => N4_1Adapt.inv_spec (hcc ω) (hcm ω) (hc0 ω) t v
  have e : (fun ω => w (min v (c t ω)) ω) = fun ω => Y (N4_1Adapt.inv (c · ω) t v) ω := by
    funext ω
    rw [← hwY, (hs ω).2.1]
  rw [e]
  refine measurable_eval_le hYc (fun u hu => (hYa u).mono (𝓗.mono hu) le_rfl) ?_ fun ω => (hs ω).1
  refine measurable_of_Iic (mδ := 𝓗 t) fun r => ?_
  rcases le_total t r with h | h
  · have : (fun ω => N4_1Adapt.inv (c · ω) t v) ⁻¹' Iic r = univ :=
      eq_univ_of_forall fun ω => (hs ω).1.trans h
    rw [this]; exact @MeasurableSet.univ _ (𝓗 t)
  · have : (fun ω => N4_1Adapt.inv (c · ω) t v) ⁻¹' Iic r = {ω | min v (c t ω) ≤ c r ω} := by
      ext ω; exact (hs ω).2.2 r
    rw [this]
    exact measurableSet_le_of (m := 𝓗 t) (Measurable.min measurable_const (hca t))
      ((hca r).mono (𝓗.mono h) le_rfl)

theorem measurable_right_clock (hcc : ∀ ω, Continuous (c · ω)) (hcm : ∀ ω, Monotone (c · ω))
    (hc0 : ∀ ω, c 0 ω = 0) (hca : ∀ t, Measurable[𝓗 t] (c t)) (hYc : ∀ ω, Continuous (Y · ω))
    (hYa : ∀ t, Measurable[𝓗 t] (Y t)) (hwc : ∀ ω, Continuous (w · ω))
    (hwY : ∀ t ω, w (c t ω) ω = Y t ω) (p : ℝ) (t : ℝ≥0) :
    Measurable[𝓗 t] fun ω => rightImg (Bessel.realPath w ω) p (c t ω) := by
  have h := measurable_right_eval (𝓗.le t) (w := fun u ω => w (min u (c t ω)) ω)
    (fun ω => (hwc ω).comp (continuous_id.min continuous_const))
    (fun u => measurable_stop_at_clock hcc hcm hc0 hca hYc hYa hwY t u) p (hca t)
  convert h using 1
  funext ω
  refine Supp8.GB6.rightImg_congr (Bessel.continuous_realPath
    (B := fun u ω => w (min u (c t ω)) ω)
    (fun ω => (hwc ω).comp (continuous_id.min continuous_const)) ω) (NNReal.coe_nonneg _)
    fun r hr => ?_
  show w r.toNNReal ω = w (min r.toNNReal (c t ω)) ω
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr.2)]

theorem measurable_left_clock (hcc : ∀ ω, Continuous (c · ω)) (hcm : ∀ ω, Monotone (c · ω))
    (hc0 : ∀ ω, c 0 ω = 0) (hca : ∀ t, Measurable[𝓗 t] (c t)) (hYc : ∀ ω, Continuous (Y · ω))
    (hYa : ∀ t, Measurable[𝓗 t] (Y t)) (hwc : ∀ ω, Continuous (w · ω))
    (hwY : ∀ t ω, w (c t ω) ω = Y t ω) (p : ℝ) (t : ℝ≥0) :
    Measurable[𝓗 t] fun ω => limg (Bessel.realPath w ω) p (c t ω) := by
  have h := measurable_right_clock (w := fun u ω => -w u ω) (Y := fun u ω => -Y u ω) hcc hcm hc0 hca
    (fun ω => (hYc ω).neg) (fun t => (hYa t).neg) (fun ω => (hwc ω).neg)
    (fun t ω => by rw [hwY]) (-p) t
  exact h.neg

end Clock

end IGBlueprint.Lib.N4_1Image
