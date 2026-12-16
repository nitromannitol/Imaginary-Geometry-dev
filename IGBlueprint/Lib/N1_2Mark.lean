import IGBlueprint.Lib.N1_2Path

/-!
# Clause 1 of node 1.2: first reductions

`inChart` of a point mass is the point mass at the mapped curve. If the axis has a constant-clock
representative (`HasRep axisCurve`), the chart `s.toRight` (identity or the mirror `z ↦ -z̄`)
fixes the axis, so `MarkedFamily s (fun _ => geodesic)` is the right family of the constant
law `dirac axisCurve`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N1_2

open IGBlueprint

theorem ae_dirac_of_meas {α : Type} [MeasurableSpace α] {a : α}
    (hm : MeasurableSet ({a} : Set α)) {p : α → Prop} (h : p a) :
    ∀ᵐ x ∂(Measure.dirac a), p x := by
  have h0 : Measure.dirac a ({a}ᶜ) = 0 := by
    rw [Measure.dirac_apply' _ hm.compl]
    simp
  refine ae_iff.2 (measure_mono_null (fun x hx => ?_) h0)
  intro hEq
  rw [Set.mem_singleton_iff.1 hEq] at hx
  exact hx h

/-- `inChart` of a point mass. -/
theorem inChart_dirac (f : SphereMap) (c : Curve) :
    inChart f (Measure.dirac c) = Measure.dirac (c.map f) := by
  have hae : (fun d : Curve => d.map f) =ᵐ[Measure.dirac c] fun _ => c.map f :=
    ae_dirac_of_meas (measurableSet_singleton_curve c) (p := fun d => d.map f = c.map f) rfl
  unfold inChart
  rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]

/-! ### Curves with a constant-clock representative -/

/-- `c` has a constant-clock representative (the property `Curve.rep` chooses). -/
def HasRep (c : Curve) : Prop :=
  ∃ p : RawCurve, Curve.ofRaw p = c ∧ ∀ t, Curve.clock p t = (t : ℝ) * Curve.clock p 1

theorem ofRaw_rep {c : Curve} (h : HasRep c) : Curve.ofRaw c.rep = c :=
  (Classical.epsilon_spec h).1

theorem run_eq_rep (c : Curve) (u : unitInterval) : c.run u = c.rep u := by
  rw [Curve.run, dif_pos u.2]

theorem continuousOn_run (c : Curve) : ContinuousOn c.run unitInterval := by
  rw [continuousOn_iff_continuous_restrict]
  exact c.rep.continuous.congr fun u => (run_eq_rep c u).symm

theorem ofFun_congr {f g : ℝ → Sph} (h : ∀ u ∈ unitInterval, f u = g u) :
    Curve.ofFun f = Curve.ofFun g := by
  have : (fun p : RawCurve => ∀ u : unitInterval, p u = f u) =
      fun p : RawCurve => ∀ u : unitInterval, p u = g u :=
    funext fun p => propext (forall_congr' fun u => by rw [h u u.2])
  show Curve.ofRaw (Classical.epsilon fun p : RawCurve => ∀ u : unitInterval, p u = f u) =
    Curve.ofRaw (Classical.epsilon fun p : RawCurve => ∀ u : unitInterval, p u = g u)
  rw [this]

theorem ofFun_run {c : Curve} (h : HasRep c) : Curve.ofFun c.run = c := by
  have hs := ofFun_spec (continuousOn_run c)
  have he : (Classical.epsilon fun p : RawCurve => ∀ u : unitInterval, p u = c.run u) = c.rep :=
    ContinuousMap.ext fun u => (hs u).trans (run_eq_rep c u)
  show Curve.ofRaw (Classical.epsilon fun p : RawCurve => ∀ u : unitInterval, p u = c.run u) = c
  rw [he]
  exact ofRaw_rep h

/-- A map fixing every point of a curve (with a representative) fixes the curve. -/
theorem map_eq_self {c : Curve} (h : HasRep c) {f : SphereMap}
    (hf : ∀ u ∈ unitInterval, f (c.run u) = c.run u) : c.map f = c :=
  (ofFun_congr fun u hu => hf u hu).trans (ofFun_run h)

/-! ### The charts `s.toRight` fix the axis -/

theorem mirror_onAxis {p : Sph} (hp : OnAxis p) : mirror p = p := by
  rcases sph_cases p with rfl | ⟨z, rfl⟩
  · rfl
  · obtain ⟨hre, -⟩ := onAxis_pt.1 hp
    show pt (-(star z)) = pt z
    congr 1
    apply Complex.ext <;> simp [hre]

theorem onAxis_axisFun {u : ℝ} (hu : u ∈ unitInterval) :
    OnAxis ((fun t : ℝ => if t < 1 then north (t / (1 - t)) else pole) u) := by
  by_cases h1 : u < 1
  · simp only [if_pos h1, north]
    refine onAxis_pt.2 ⟨axis_re _, ?_⟩
    rw [axis_im]
    exact div_nonneg hu.1 (sub_nonneg.2 h1.le)
  · simp only [if_neg h1]
    exact onAxis_pole

theorem onAxis_run_axis (h : HasRep axisCurve) (u : ℝ) (hu : u ∈ unitInterval) :
    OnAxis (axisCurve.run u) := by
  have hq : Quot.mk (fun f g : RawCurve => matchCost f g = 0) axisCurve.rep =
      Quot.mk _ (Classical.epsilon fun p : RawCurve =>
        ∀ u : unitInterval, p u = (fun t : ℝ => if t < 1 then north (t / (1 - t)) else pole) u) :=
    ofRaw_rep h
  have hall := (onAxis_of_quot hq).2 fun v => by
    rw [ofFun_spec continuousOn_axisFun v]
    exact onAxis_axisFun v.2
  rw [show axisCurve.run u = axisCurve.rep ⟨u, hu⟩ from run_eq_rep axisCurve ⟨u, hu⟩]
  exact hall ⟨u, hu⟩

theorem toRight_axis (s : Side) (h : HasRep axisCurve) : axisCurve.map s.toRight = axisCurve := by
  refine map_eq_self h fun u hu => ?_
  cases s
  · exact mirror_onAxis (onAxis_run_axis h u hu)
  · rfl

/-- **Reduction of clause 1.** With a constant-clock representative of the axis, the marked
family of the geodesic on either side is the right family of the constant law
`dirac axisCurve`. -/
theorem marked_geodesic_eq (s : Side) (h : HasRep axisCurve) :
    inChart s.toRight (Measure.dirac axisCurve) = Measure.dirac axisCurve := by
  rw [inChart_dirac, toRight_axis s h]

end IGBlueprint.Lib.N1_2
