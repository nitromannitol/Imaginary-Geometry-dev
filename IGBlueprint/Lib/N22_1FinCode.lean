import IGBlueprint.Lib.N22_1FinExit
import IGBlueprint.Lib.N22_1FinMeas

/-!
# Node 22.1: a standard code for rays with continuous coordinates

* `rayCode`, `rayDecode`: rays of `Good` are coded by three continuous paths. Hence every finite
  law on `ExitPair U` which charges only `Good` is almost standard (`stdAe_pair`).
* `aemeasurable_exitRestrict`, `aemeasurable_history`: the restriction to a smaller window and the
  history at a measurable time are measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint

abbrev RayPath := C(ℝ, ℝ) × C(ℝ, ℝ) × C(ℝ, ℂ)

instance : StandardBorelSpace RayPath := inferInstance

def rayDecode (s : RayPath) : PlaneRay := ⟨s.1, s.2.1, s.2.2⟩

def rayCode (e : PlaneRay) : RayPath :=
  if h : e ∈ Good then (⟨e.U, h.1⟩, ⟨e.X, h.2.2⟩, ⟨e.η, h.2.1⟩) else default

theorem rayDecode_good (s : RayPath) : rayDecode s ∈ Good :=
  ⟨s.1.continuous, s.2.2.continuous, s.2.1.continuous⟩

theorem rayDecode_rayCode {e : PlaneRay} (h : e ∈ Good) : rayDecode (rayCode e) = e := by
  unfold rayCode rayDecode
  rw [dite_eq_left h]; rfl

theorem measurable_rayDecode : Measurable rayDecode := by
  refine measurable_planeRay_of (fun t => ?_) (fun t => ?_) (fun t => ?_) ?_ ?_
  · exact (ContinuousMap.measurable_eval t).comp measurable_fst
  · exact (ContinuousMap.measurable_eval t).comp (measurable_fst.comp measurable_snd)
  · exact (ContinuousMap.measurable_eval t).comp (measurable_snd.comp measurable_snd)
  · have : (fun s : RayPath => decide (Continuous (rayDecode s).U ∧ Continuous (rayDecode s).η)) =
        fun _ => true := funext fun s => decide_eq_true ⟨(rayDecode_good s).1, (rayDecode_good s).2.1⟩
    rw [this]; exact measurable_const
  · have : (fun s : RayPath => decide (Continuous (rayDecode s).X)) =
        fun _ => true := funext fun s => decide_eq_true (rayDecode_good s).2.2
    rw [this]; exact measurable_const

theorem measurable_rayCode : Measurable rayCode := by
  refine Measurable.dite (s := Good) (f := fun e : Good =>
    ((⟨e.1.U, e.2.1⟩, ⟨e.1.X, e.2.2.2⟩, ⟨e.1.η, e.2.2.1⟩) : RayPath)) (g := fun _ => default)
    ?_ measurable_const measurableSet_good
  refine Measurable.prodMk (ContinuousMap.measurable_iff_eval.2 fun t => ?_) (Measurable.prodMk
    (ContinuousMap.measurable_iff_eval.2 fun t => ?_)
    (ContinuousMap.measurable_iff_eval.2 fun t => ?_))
  · exact (measurable_rayU t).comp measurable_subtype_coe
  · exact (measurable_rayX t).comp measurable_subtype_coe
  · exact (measurable_rayη t).comp measurable_subtype_coe

variable {U : Window}

/-- **Laws on exit pairs with continuous rays are almost standard.** -/
theorem stdAe_pair {J : Measure (ExitPair U)} (h : ∀ᵐ x ∂J, x.1 ∈ Good) : StdAe J := by
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  refine ⟨RayPath × Fld U, inferInstance, inferInstance, fun x => (rayCode x.1, x.2),
    fun s => (rayDecode s.1, s.2), (measurable_rayCode.comp measurable_fst).prodMk measurable_snd,
    (measurable_rayDecode.comp measurable_fst).prodMk measurable_snd, ?_⟩
  filter_upwards [h] with x hx
  exact Prod.ext (rayDecode_rayCode hx) rfl

theorem stdAe_ray {P : Measure PlaneRay} (h : ∀ᵐ x ∂P, x ∈ Good) : StdAe P :=
  ⟨RayPath, inferInstance, inferInstance, rayCode, rayDecode, measurable_rayCode,
    measurable_rayDecode, h.mono fun _ hx => rayDecode_rayCode hx⟩

/-- A function measurable on `Good` has a measurable version. -/
def onGood {α : Type} [Inhabited α] (f : PlaneRay → α) (e : PlaneRay) : α :=
  if e ∈ Good then f e else default

theorem measurable_onGood {α : Type} [MeasurableSpace α] [Inhabited α] {f : PlaneRay → α}
    (h : Measurable fun e : Good => f e.1) : Measurable (onGood f) :=
  Measurable.dite (s := Good) (f := fun e : Good => f e.1) (g := fun _ => default) h
    measurable_const measurableSet_good

theorem onGood_eq {α : Type} [Inhabited α] {f : PlaneRay → α} {e : PlaneRay} (h : e ∈ Good) :
    onGood f e = f e := ite_eq_left h

/-- The measurable version of the restriction to a window. -/
def restr (V : Window) (x : ExitPair U) : ExitPair U := (onGood (fun e => e.exitRay V) x.1, x.2)

theorem measurable_restr (V : Window) : Measurable (restr (U := U) V) :=
  ((measurable_onGood (measurable_exitRay V)).comp measurable_fst).prodMk measurable_snd

theorem restr_eq (V : Window) {x : ExitPair U} (h : x.1 ∈ Good) : restr V x = exitRestrict V x :=
  Prod.ext (onGood_eq (f := fun e => e.exitRay V) h) rfl

theorem aemeasurable_exitRestrict {J : Measure (ExitPair U)} (h : ∀ᵐ x ∂J, x.1 ∈ Good)
    (V : Window) : AEMeasurable (exitRestrict (U := U) V) J :=
  ⟨restr V, measurable_restr V, h.mono fun _ hx => (restr_eq V hx).symm⟩

theorem map_exitRestrict {J : Measure (ExitPair U)} (h : ∀ᵐ x ∂J, x.1 ∈ Good) (V : Window) :
    J.map (exitRestrict V) = J.map (restr V) :=
  Measure.map_congr (h.mono fun _ hx => (restr_eq V hx).symm)

theorem good_absolute {e : PlaneRay} (h : e ∈ Good) (t : ℝ) : e.absolute t ∈ Good := by
  have hm : Continuous (min t) := continuous_const.min continuous_id
  exact ⟨h.1.comp hm, h.2.1.comp hm, h.2.2.comp hm⟩

/-- The history at a measurable time is measurable. -/
theorem aemeasurable_absolute {P : Measure PlaneRay} (h : ∀ᵐ x ∂P, x ∈ Good) {τ : PlaneRay → ℝ}
    (hτ : AEMeasurable τ P) : AEMeasurable (fun e => e.absolute (τ e)) P := by
  refine ⟨onGood fun e => e.absolute (hτ.mk τ e), measurable_onGood ?_, ?_⟩
  · have hT : ∀ t, Measurable fun e : Good => min (hτ.mk τ e.1) t := fun t =>
      (hτ.measurable_mk.comp measurable_subtype_coe).min measurable_const
    refine measurable_planeRay_of (fun t => ?_) (fun t => ?_) (fun t => ?_) ?_ ?_
    · exact measurable_at_time (u := fun e => e.U) (fun e => e.2.1) measurable_rayU (hT t)
    · exact measurable_at_time (u := fun e => e.X) (fun e => e.2.2.2) measurable_rayX (hT t)
    · exact measurable_at_time (u := fun e => e.η) (fun e => e.2.2.1) measurable_rayη (hT t)
    · have : (fun e : Good => decide (Continuous (e.1.absolute (hτ.mk τ e.1)).U ∧
          Continuous (e.1.absolute (hτ.mk τ e.1)).η)) = fun _ => true :=
        funext fun e => decide_eq_true ⟨(good_absolute e.2 _).1, (good_absolute e.2 _).2.1⟩
      rw [this]; exact measurable_const
    · have : (fun e : Good => decide (Continuous (e.1.absolute (hτ.mk τ e.1)).X)) =
          fun _ => true := funext fun e => decide_eq_true (good_absolute e.2 _).2.2
      rw [this]; exact measurable_const
  · filter_upwards [h, hτ.ae_eq_mk] with e he he'
    rw [onGood_eq he, he']

theorem ae_fst {J : Measure (ExitPair U)} {p : PlaneRay → Prop}
    (h : ∀ᵐ e ∂J.map Prod.fst, p e) : ∀ᵐ x ∂J, p x.1 :=
  ae_of_ae_map measurable_fst.aemeasurable h

theorem ae_map_fst {J : Measure (ExitPair U)} [IsFiniteMeasure J] (hg : ∀ᵐ x ∂J, x.1 ∈ Good)
    {p : PlaneRay → Prop} (h : ∀ᵐ x ∂J, p x.1) : ∀ᵐ e ∂J.map Prod.fst, p e := by
  have hg' : ∀ᵐ e ∂J.map Prod.fst, e ∈ Good :=
    (ae_map_iff measurable_fst.aemeasurable measurableSet_good).2 hg
  exact ae_map_of_ae' measurable_fst (stdAe_pair hg) (stdAe_ray hg') h

end IGBlueprint.Lib.N22_1Fin
