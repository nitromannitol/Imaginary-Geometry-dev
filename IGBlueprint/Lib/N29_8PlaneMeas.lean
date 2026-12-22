import IGBlueprint.Lib.N29_8PlaneMeasRel
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N27_1FinRdF
import IGBlueprint.Lib.N24_2FinPath

/-!
# Node 29.8, from the plane to the fibres: the bad sets are measurable up to null sets

`meas_fld`: the field in the coordinate of a code is a measurable function of the field and the code, on the Borel
set of codes with an injective holomorphic map. `badNull`: a bad set is the projection of a Borel set.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Plane
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N29_5Fin
  IGBlueprint.Lib.N29_7Fin

/-- The codes whose map is holomorphic with an injective projection. -/
def Conf : Set Cd := {c | DifferentiableOn ℂ (ext0 c.1.1) H ∧
  ∀ z w : Hs, z ≠ w → Complex.exp (c.1.1 z) ≠ Complex.exp (c.1.1 w)}

theorem measurableSet_conf : MeasurableSet Conf := measurableSet_setOfPred.2 (meas_diff.and meas_inj)

theorem continuousOn_ext0 {E : Type} [Zero E] [TopologicalSpace E] (f : C(Hs, E)) : ContinuousOn (ext0 f) H := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact f.continuous.congr fun z => (ext0_eq f z.2).symm

/-- **The field in the coordinate of a code is measurable.** -/
theorem meas_fld (p : Seed) (φ : ℝ) :
    Measurable fun q : PlaneField × Conf => fld p φ (toCode q.2.1) q.1 := by
  have hpt : points hWin = H := rfl
  have hF : ∀ z (hz : z ∈ H), Measurable fun c : Conf => ext0 c.1.1.1 z := fun z hz => by
    have h : Measurable fun c : Cd => c.1.1 ⟨z, hz⟩ :=
      (by fun_prop : Continuous fun c : Cd => c.1.1 ⟨z, hz⟩).measurable
    convert h.comp (measurable_subtype_coe (p := (· ∈ Conf))) using 2 with c
    exact ext0_eq _ hz
  have hA : ∀ z (hz : z ∈ H), Measurable fun c : Conf => ext0 c.1.1.2 z := fun z hz => by
    have h : Measurable fun c : Cd => c.1.2 ⟨z, hz⟩ :=
      (by fun_prop : Continuous fun c : Cd => c.1.2 ⟨z, hz⟩).measurable
    convert h.comp (measurable_subtype_coe (p := (· ∈ Conf))) using 2 with c
    exact ext0_eq _ hz
  refine N29_2.measurable_pullAdd_chartFamily (U := ⊤) (V := hWin)
    (fun c : Conf => fun z => Complex.exp (ext0 c.1.1.1 z))
    (fun c : Conf => fun z => φ * p.σ - (p.A + p.σ) * (ext0 c.1.1.1 z).im - p.b * (ext0 c.1.1.1 z).re -
      p.σ * ext0 c.1.1.2 z) ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun c => c.2.1.cexp
  · intro c z hz w hw h
    rw [hpt] at hz hw
    by_contra hzw
    refine c.2.2 ⟨z, hz⟩ ⟨w, hw⟩ (fun h1 => hzw (congrArg Subtype.val h1)) ?_
    have h' : Complex.exp (ext0 c.1.1.1 z) = Complex.exp (ext0 c.1.1.1 w) := h
    rwa [ext0_eq _ hz, ext0_eq _ hw] at h'
  · exact fun _ _ _ => trivial
  · exact fun z hz => Complex.measurable_exp.comp (hF z hz)
  · intro c
    have h1 : ContinuousOn (ext0 c.1.1.1) (points hWin) := continuousOn_ext0 _
    have h2 : ContinuousOn (ext0 c.1.1.2) (points hWin) := continuousOn_ext0 _
    exact ((continuousOn_const.sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1))).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1))).sub (continuousOn_const.mul h2)
  · intro z hz
    exact ((measurable_const.sub ((Complex.measurable_im.comp (hF z hz)).const_mul _)).sub
      ((Complex.measurable_re.comp (hF z hz)).const_mul _)).sub ((hA z hz).const_mul _)

/-- The field in the coordinate of a code, zero for the codes off `Conf`. -/
def fld0 (p : Seed) (φ : ℝ) (q : PlaneField × Cd) : HField :=
  open Classical in if _h : q.2 ∈ Conf then fld p φ (toCode q.2) q.1 else 0

theorem measurable_fld0 (p : Seed) (φ : ℝ) : Measurable (fld0 p φ) := by
  classical
  have hW : MeasurableSet {q : PlaneField × Cd | q.2 ∈ Conf} := measurable_snd measurableSet_conf
  let g : {q : PlaneField × Cd | q.2 ∈ Conf} → PlaneField × Conf := fun q => (q.1.1, ⟨q.1.2, q.2⟩)
  have hg : Measurable g := (measurable_fst.comp measurable_subtype_coe).prodMk
    ((measurable_snd.comp measurable_subtype_coe).subtype_mk)
  have h2 := Measurable.dite (s := {q : PlaneField × Cd | q.2 ∈ Conf}) ((meas_fld p φ).comp hg)
    (g := fun _ => (0 : HField)) measurable_const hW
  convert h2 using 2 with q
  unfold fld0
  split_ifs with h h' h'
  · rfl
  · exact (h' h).elim
  · exact (h h').elim
  · rfl

theorem fld0_eq (p : Seed) (φ : ℝ) {c : Cd} (hc : c ∈ Conf) (g : PlaneField) :
    fld0 p φ (g, c) = fld p φ (toCode c) g := dite_eq_left hc

section

attribute [-instance] curveTopology

theorem measurable_ofRaw : Measurable (Curve.ofRaw : RawCurve → Curve) := by
  let _ := CurveBorel.sphMetric
  exact CurveBorel.continuous_ofRaw.measurable

end

/-- The points and codes in the relation with a wrong path. -/
def badR (p : Seed) (φ : ℝ) (G : HField → Curve) (n j : ℕ) (k : ℤ) : Set ((RayPath × Fib) × Cd) :=
  {z | Rel n j k z.1.1 z.1.2.1 (toCode z.2) ∧ Curve.ofRaw z.2.2.2.1 ≠ G (fld0 p φ (z.1.2.2.1, z.2))}

theorem measurableSet_badR (p : Seed) (φ : ℝ) {G : HField → Curve} (hG : Measurable G) (n j : ℕ) (k : ℤ) :
    MeasurableSet (badR p φ G n j k) := by
  have hr : Measurable fun z : (RayPath × Fib) × Cd => Curve.ofRaw z.2.2.2.1 := by
    have h2 : Measurable fun c : Cd => c.2.2.1 := (by fun_prop : Continuous fun c : Cd => c.2.2.1).measurable
    exact measurable_ofRaw.comp (h2.comp measurable_snd)
  have h3 : Measurable fun z : (RayPath × Fib) × Cd => (z.1.2.2.1, z.2) :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd
  have h4 : Measurable fun z : (RayPath × Fib) × Cd => G (fld0 p φ (z.1.2.2.1, z.2)) :=
    hG.comp ((measurable_fld0 p φ).comp h3)
  have h5 : Measurable fun z : (RayPath × Fib) × Cd => ((z.1.1, z.1.2.1), z.2) :=
    ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd
  have h6 : Measurable fun z : (RayPath × Fib) × Cd => Rel n j k z.1.1 z.1.2.1 (toCode z.2) :=
    (meas_rel n j k).comp h5
  exact (measurableSet_setOfPred.2 h6).inter (measurableSet_eq_fun hr h4).compl

/-- **The bad sets are measurable up to null sets.** -/
theorem badNull : BadNull := by
  intro p φ G hG n j k Q hQ
  have h1 := N27_1Fin.proj_null (N24_2Fin.stdAe_std Q) (measurableSet_badR p φ hG n j k)
  have e : bad p φ G n j k = {x | ∃ c, (x, c) ∈ badR p φ G n j k} := by
    ext x
    refine exists_congr fun c => and_congr_right fun h => ?_
    rw [fld0_eq p φ (show c ∈ Conf from ⟨h.chart.diff, h.chart.inj⟩)]
    rfl
  rw [e]; exact h1

end IGBlueprint.Lib.N29_8Plane
