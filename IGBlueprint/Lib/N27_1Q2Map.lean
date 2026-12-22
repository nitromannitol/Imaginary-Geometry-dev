import IGBlueprint.Arrivals
import IGBlueprint.Lib.N27_1FinRdF

/-!
# Node 27.1, piece Q2: the Polish space of flattenings

`Par`: a map of the plane, its inverse and a lift of its divided differences off the diagonal. The
flattenings with a pair lift are the points of the closed set `flat` (`isClosed_flat`, `toF`, `ofF`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1Q2

open IGBlueprint IGBlueprint.Lib

/-- pairs of different points -/
abbrev Off := {p : ℂ × ℂ // p.1 ≠ p.2}

theorem isOpen_off : IsOpen {p : ℂ × ℂ | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd

instance : LocallyCompactSpace Off := isOpen_off.isOpenEmbedding_subtypeVal.locallyCompactSpace

instance : PolishSpace C(ℂ, ℂ) := LQGMetric.polishSpace_continuousMap _ _

instance : PolishSpace C(Off, ℝ) := LQGMetric.polishSpace_continuousMap _ _

/-- a map, its inverse, and a lift of the divided differences -/
abbrev Par := (C(ℂ, ℂ) × C(ℂ, ℂ)) × C(Off, ℝ)

def Off.swap (p : Off) : Off := ⟨(p.1.2, p.1.1), p.2.symm⟩

/-- the lift as a function on all pairs -/
def lv (L : C(Off, ℝ)) (z w : ℂ) : ℝ := if h : z ≠ w then L ⟨(z, w), h⟩ else 0

theorem lv_eq (L : C(Off, ℝ)) {z w : ℂ} (h : z ≠ w) : lv L z w = L ⟨(z, w), h⟩ := dite_eq_left h

/-- the divided difference -/
def dq (F : ℂ → ℂ) (p : ℂ × ℂ) : ℂ := (F p.2 - F p.1) / (p.2 - p.1)

/-- the parameters of flattenings with a pair lift -/
def flat : Set Par := {y | (∀ z, y.1.2 (y.1.1 z) = z) ∧ (∀ z, y.1.1 (y.1.2 z) = z) ∧
  ∀ p : Off, dq y.1.1 p.1 = (‖dq y.1.1 p.1‖ : ℂ) * cis (y.2 p) ∧ y.2 p = y.2 p.swap}

theorem continuous_ev {X : Type*} [TopologicalSpace X] {f : X → C(ℂ, ℂ)} {g : X → ℂ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => f x (g x) := continuous_eval.comp (hf.prodMk hg)

theorem isClosed_all {X ι : Type*} [TopologicalSpace X] {q : ι → X → Prop} (h : ∀ i, IsClosed {x | q i x}) :
    IsClosed {x | ∀ i, q i x} := by
  rw [show {x | ∀ i, q i x} = ⋂ i, {x | q i x} by ext; simp]
  exact isClosed_iInter h

theorem isClosed_flat : IsClosed flat := by
  have h1 : Continuous fun y : Par => y.1.1 := continuous_fst.fst
  have h2 : Continuous fun y : Par => y.1.2 := continuous_fst.snd
  have hd : ∀ p : ℂ × ℂ, Continuous fun y : Par => dq y.1.1 p := fun p =>
    ((continuous_ev h1 continuous_const).sub (continuous_ev h1 continuous_const)).div_const _
  have hL : ∀ p : Off, Continuous fun y : Par => y.2 p := fun p =>
    (continuous_eval_const p).comp continuous_snd
  refine IsClosed.inter (isClosed_all fun z => ?_) (IsClosed.inter (isClosed_all fun z => ?_)
    (isClosed_all fun p => IsClosed.inter ?_ ?_))
  · exact isClosed_eq (continuous_ev h2 (continuous_ev h1 continuous_const)) continuous_const
  · exact isClosed_eq (continuous_ev h1 (continuous_ev h2 continuous_const)) continuous_const
  · refine isClosed_eq (hd _) ((Complex.continuous_ofReal.comp (hd _).norm).mul ?_)
    exact N21_2.continuous_cis.comp (hL p)
  · exact isClosed_eq (hL p) (hL _)

/-- the flattening of a parameter -/
def toF (y : Par) (h : y ∈ flat) : Flattening where
  F := { toFun := y.1.1, invFun := y.1.2, left_inv := h.1, right_inv := h.2.1,
         continuous_toFun := y.1.1.continuous, continuous_invFun := y.1.2.continuous }
  L := lv y.2

theorem toF_apply (y : Par) (h : y ∈ flat) (z : ℂ) : (toF y h).F z = y.1.1 z := rfl

theorem toF_lift (y : Par) (h : y ∈ flat) : PairLift univ (toF y h).F (toF y h).L := by
  constructor
  · have h1 : ContinuousOn (Function.uncurry (lv y.2)) {p : ℂ × ℂ | p.1 ≠ p.2} := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine y.2.continuous.congr fun p => ?_
      exact (lv_eq y.2 p.2).symm
    exact h1.mono fun p hp => hp.2.2
  · intro z _ w _ hzw
    obtain ⟨h1, h2⟩ := h.2.2 ⟨(z, w), hzw⟩
    have hne : dq y.1.1 (z, w) ≠ 0 := by
      refine div_ne_zero (sub_ne_zero.2 fun h3 => hzw ?_) (sub_ne_zero.2 hzw.symm)
      rw [← h.1 z, ← h.1 w]
      exact congrArg y.1.2 h3.symm
    show ArgOf (lv y.2 z w) (dq y.1.1 (z, w)) ∧ lv y.2 z w = lv y.2 w z
    rw [lv_eq _ hzw, lv_eq _ hzw.symm]
    exact ⟨⟨hne, h1⟩, h2⟩

/-- the parameter of a flattening -/
theorem ofF (f : Flattening) (h : PairLift univ f.F f.L) : ∃ y ∈ flat, (∀ z, y.1.1 z = f.F z) ∧
    ∀ z w, z ≠ w → lv y.2 z w = f.L z w := by
  have hc : Continuous fun p : Off => f.L p.1.1 p.1.2 :=
    continuousOn_iff_continuous_domRestrict.1 (h.1.mono fun p (hp : p.1 ≠ p.2) => ⟨trivial, trivial, hp⟩)
  refine ⟨((⟨f.F, f.F.continuous⟩, ⟨f.F.symm, f.F.symm.continuous⟩), ⟨_, hc⟩), ⟨fun z => f.F.symm_apply_apply z,
    fun z => f.F.apply_symm_apply z, fun p => ?_⟩, fun _ => rfl, fun z w hzw => lv_eq _ hzw⟩
  obtain ⟨h1, h2⟩ := h.2 p.1.1 trivial p.1.2 trivial p.2
  exact ⟨h1.2, h2⟩

/-! ### Evaluation is Borel -/

section Meas

variable {X : Type} [MeasurableSpace X]

theorem meas_ev {f : X → C(ℂ, ℂ)} {g : X → ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x (g x) :=
  (continuous_eval (X := ℂ) (Y := ℂ) (F := C(ℂ, ℂ))).measurable.comp (hf.prodMk hg)

theorem meas_lv {f : X → C(Off, ℝ)} {g g' : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hg' : Measurable g') : Measurable fun x => lv (f x) (g x) (g' x) := by
  have hs : MeasurableSet {x | g x ≠ g' x} := (measurableSet_eq_fun hg hg').compl
  refine Measurable.dite (s := {x | g x ≠ g' x})
    (f := fun x => f x.1 ⟨(g x.1, g' x.1), x.2⟩) (g := fun _ => (0 : ℝ)) ?_ measurable_const hs
  refine (continuous_eval (X := Off) (Y := ℝ) (F := C(Off, ℝ))).measurable.comp
    ((hf.comp measurable_subtype_coe).prodMk (Measurable.subtype_mk ?_))
  exact (hg.comp measurable_subtype_coe).prodMk (hg'.comp measurable_subtype_coe)

end Meas

end IGBlueprint.Lib.N27_1Q2
