import IGBlueprint.LensFields
import IGBlueprint.Lib.N29_8NameChart
import IGBlueprint.Lib.N29_8NameRay
import IGBlueprint.Lib.N29_8LensTurn

/-!
# Node 34.4: the Borel candidate set of a marked lens between two walls

A candidate is a closed chart, its lift, a divided-difference argument, two independent lines for
the two walls and the witnesses of the wall, side, naming, point and calibration conditions.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N29_8

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

local instance : LocallyCompactSpace Dm :=
  (isClosed_closure.isLocallyClosed.inter
    isOpen_compl_singleton.isLocallyClosed).locallyCompactSpace

local instance : LocallyCompactSpace Om :=
  (isOpen_ne_fun continuous_fst continuous_snd : IsOpen {p : Dm × Dm | p.1 ≠ p.2}).locallyCompactSpace

local instance : LocallyCompactSpace H := N1_1.isOpen_H.locallyCompactSpace
local instance : PolishSpace H := N1_1.isOpen_H.polishSpace

local instance : MeasurableSpace C(Dm, ℂ) := borel _
local instance : BorelSpace C(Dm, ℂ) := ⟨rfl⟩
local instance : MeasurableSpace C(Om, ℝ) := borel _
local instance : BorelSpace C(Om, ℝ) := ⟨rfl⟩
local instance : MeasurableSpace C(ℝ, ℂ) := borel _
local instance : BorelSpace C(ℝ, ℂ) := ⟨rfl⟩
local instance : MeasurableSpace C(unitInterval, ℂ) := borel _
local instance : BorelSpace C(unitInterval, ℂ) := ⟨rfl⟩
local instance : MeasurableSpace BankMap := borel _
local instance : BorelSpace BankMap := ⟨rfl⟩

theorem real_mem_dm {x : ℝ} (hx : x ≠ 0) : (x : ℂ) ∈ closure H \ {0} := by
  refine ⟨?_, fun h => hx (Complex.ofReal_eq_zero.1 h)⟩
  change (x : ℂ) ∈ closure {z : ℂ | 0 < z.im}
  rw [Complex.closure_setOfPred_lt_im]
  simp

/-- A nonzero real point of the punctured closed half plane. -/
def rayPt (x : ℝ) (hx : x ≠ 0) : Dm := ⟨(x : ℂ), real_mem_dm hx⟩

theorem rayPt_ne {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≠ y) : rayPt x hx ≠ rayPt y hy :=
  fun e => h (Complex.ofReal_injective (congrArg Subtype.val e))

/-- The marked pair on the right ray. -/
def pr : Om := ⟨(rayPt 1 one_ne_zero, rayPt 2 two_ne_zero),
  rayPt_ne (x := 1) (y := 2) one_ne_zero two_ne_zero (by norm_num)⟩

/-- The marked pair on the left ray. -/
def pl : Om := ⟨(rayPt (-2) (neg_ne_zero.2 two_ne_zero), rayPt (-1) (neg_ne_zero.2 one_ne_zero)),
  rayPt_ne (x := -2) (y := -1) (neg_ne_zero.2 two_ne_zero) (neg_ne_zero.2 one_ne_zero)
    (by norm_num)⟩

/-- The rational values of the two lines. -/
abbrev Code := (ℚ → ℂ) × (ℚ → ℂ)

/-- The data as a point of a product of Polish spaces: the chart data, the second line, the point
over the given point and the four times of the marked wall points. -/
abbrev Raw2 := Raw × C(ℝ, ℂ) × H × ((ℝ × ℝ) × (ℝ × ℝ))

/-- The candidate conditions over the code `y`, for the name `i` and the point `pv`. -/
structure Cand2 (i : ℕ) (pv : ℂ) (y : Code) (w : Wit) (u : C(ℝ, ℂ)) (zv : H)
    (t : (ℝ × ℝ) × (ℝ × ℝ)) : Prop where
  code : ∀ q : ℚ, w.v q = y.1 q
  codeu : ∀ q : ℚ, u q = y.2 q
  inj : Function.Injective w.f
  hol : DifferentiableOn ℂ (upperVal (w.L.comp ⟨inD, continuous_inD⟩)) H
  val : ∀ z : Dm, w.f (bd z) = packed (w.L z)
  turn : ∀ p : Om,
    (w.L p.1.2 - w.L p.1.1) / ((p.1.2 : ℂ) - p.1.1) =
      (‖(w.L p.1.2 - w.L p.1.1) / ((p.1.2 : ℂ) - p.1.1)‖ : ℂ) * cis (w.T p)
  symm : ∀ p : Om, w.T p = w.T ⟨(p.1.2, p.1.1), fun h => p.2 h.symm⟩
  right : N29_8.Wall w.f .right (packedPath w.v) w.walls.1.1 w.walls.1.2
  left : N29_8.Wall w.f .left (packedPath u) w.walls.2.1 w.walls.2.2
  mark_norm : ‖(w.mark : ℂ)‖ = 1
  mark_val : Complex.exp (w.L (inD w.mark)) = planeList i
  first : ∀ j < i, ∀ z : H, Complex.exp (w.L (inD z)) ≠ planeList j
  off : ∀ z : H, ∀ s : ℝ, w.L (inD z) ≠ w.v s
  offu : ∀ z : H, ∀ s : ℝ, w.L (inD z) ≠ u s
  ray_up : ∀ s : ℝ, ∀ r : ℝ, (w.height : ℝ) ≤ r → w.v s ≠ r * Complex.I
  ray_down : ∀ s : ℝ, ∀ r : ℝ, r ≤ -(w.height : ℝ) → u s ≠ r * Complex.I
  up0 : w.up 0 = w.L (inD w.mark)
  up1 : w.up 1 = (w.height : ℝ) * Complex.I
  up_off : ∀ s : unitInterval, ∀ r : ℝ, w.up s ≠ w.v r
  down0 : w.down 0 = w.L (inD w.mark)
  down1 : w.down 1 = (-(w.height : ℝ) : ℝ) * Complex.I
  down_off : ∀ s : unitInterval, ∀ r : ℝ, w.down s ≠ u r
  point : Complex.exp (w.L (inD zv)) = pv
  r1 : w.v t.1.1 = w.L pr.1.1
  r2 : w.v t.1.2 = w.L pr.1.2
  rs : secantAt w.v (min t.1.1 t.1.2) (max t.1.1 t.1.2) = w.T pr
  l1 : u t.2.1 = w.L pl.1.1
  l2 : u t.2.2 = w.L pl.1.2
  ls : secantAt u (min t.2.1 t.2.2) (max t.2.1 t.2.2) = w.T pl + π

theorem measurableSet_cand2 (i : ℕ) (pv : ℂ) :
    MeasurableSet {a : Code × Raw2 |
      Cand2 i pv a.1 (mk a.2.1) a.2.2.1 a.2.2.2.1 a.2.2.2.2} := by
  let A := Code × Raw2
  have mv : Continuous fun a : A => a.2.1.1 := by fun_prop
  have mf : Continuous fun a : A => a.2.1.2.1 := by fun_prop
  have mL : Continuous fun a : A => a.2.1.2.2.1 := by fun_prop
  have mT : Continuous fun a : A => a.2.1.2.2.2.1 := by fun_prop
  have mk_ : Continuous fun a : A => a.2.1.2.2.2.2.2.1 := by fun_prop
  have mN : Continuous fun a : A => a.2.1.2.2.2.2.2.2.1 := by fun_prop
  have mU : Continuous fun a : A => a.2.1.2.2.2.2.2.2.2.1 := by fun_prop
  have mD : Continuous fun a : A => a.2.1.2.2.2.2.2.2.2.2 := by fun_prop
  have mu : Continuous fun a : A => a.2.2.1 := by fun_prop
  have mz : Continuous fun a : A => a.2.2.2.1 := by fun_prop
  have mNr : Continuous fun a : A => (a.2.1.2.2.2.2.2.2.1 : ℝ) :=
    (continuous_of_discreteTopology (f := fun n : ℕ => (n : ℝ))).comp mN
  have eL {Z : Type} [TopologicalSpace Z] {g : Z → Dm} (hg : Continuous g) :
      Continuous fun p : A × Z => p.1.2.1.2.2.1 (g p.2) :=
    continuous_eval.comp ((mL.comp continuous_fst).prodMk (hg.comp continuous_snd))
  have ev {Z : Type} [TopologicalSpace Z] {g : A × Z → ℝ} (hg : Continuous g) :
      Continuous fun p : A × Z => p.1.2.1.1 (g p) :=
    continuous_eval.comp ((mv.comp continuous_fst).prodMk hg)
  have evu {Z : Type} [TopologicalSpace Z] {g : A × Z → ℝ} (hg : Continuous g) :
      Continuous fun p : A × Z => p.1.2.2.1 (g p) :=
    continuous_eval.comp ((mu.comp continuous_fst).prodMk hg)
  have eLm : Continuous fun a : A => a.2.1.2.2.1 (inD a.2.1.2.2.2.2.2.1) :=
    continuous_eval.comp (mL.prodMk (continuous_inD.comp mk_))
  have h1 : MeasurableSet {a : A | ∀ q : ℚ, a.2.1.1 q = a.1.1 q} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun q => (isClosed_eq
      ((continuous_eval_const (q : ℝ)).comp mv)
      ((continuous_apply q).comp (continuous_fst.comp continuous_fst))).measurableSet
  have h1u : MeasurableSet {a : A | ∀ q : ℚ, a.2.2.1 q = a.1.2 q} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun q => (isClosed_eq
      ((continuous_eval_const (q : ℝ)).comp mu)
      ((continuous_apply q).comp (continuous_snd.comp continuous_fst))).measurableSet
  have h2 : MeasurableSet {a : A | Function.Injective a.2.1.2.1} :=
    bankMap_injective.preimage mf.measurable
  have h3 : MeasurableSet {a : A | DifferentiableOn ℂ
      (upperVal (a.2.1.2.2.1.comp ⟨inD, continuous_inD⟩)) H} :=
    (analytic_closed.preimage
      ((ContinuousMap.continuous_precomp (⟨inD, continuous_inD⟩ : C(H, Dm))).comp mL)).measurableSet
  have h4 : MeasurableSet {a : A | ∀ z : Dm, a.2.1.2.1 (bd z) = packed (a.2.1.2.2.1 z)} := by
    rw [setOf_forall]
    refine (isClosed_iInter fun z => isClosed_eq ((continuous_eval_const _).comp mf) ?_).measurableSet
    have e : (fun a : A => packed (a.2.1.2.2.1 z)) = fun a => pt (dia (a.2.1.2.2.1 z)) :=
      funext fun a => packed_eq _
    rw [e]
    exact OnePoint.continuous_coe.comp (continuous_dia.comp ((continuous_eval_const _).comp mL))
  have h5 : MeasurableSet {a : A | ∀ p : Om,
      (a.2.1.2.2.1 p.1.2 - a.2.1.2.2.1 p.1.1) / ((p.1.2 : ℂ) - p.1.1) =
        (‖(a.2.1.2.2.1 p.1.2 - a.2.1.2.2.1 p.1.1) / ((p.1.2 : ℂ) - p.1.1)‖ : ℂ) *
          cis (a.2.1.2.2.2.1 p)} := by
    rw [setOf_forall]
    refine (isClosed_iInter fun p => ?_).measurableSet
    have hq : Continuous fun a : A =>
        (a.2.1.2.2.1 p.1.2 - a.2.1.2.2.1 p.1.1) / ((p.1.2 : ℂ) - p.1.1) :=
      (((continuous_eval_const _).comp mL).sub ((continuous_eval_const _).comp mL)).div_const _
    have hc : Continuous cis := by
      unfold cis
      fun_prop
    exact isClosed_eq hq ((Complex.continuous_ofReal.comp hq.norm).mul
      (hc.comp ((continuous_eval_const p).comp mT)))
  have h6 : MeasurableSet {a : A | ∀ p : Om,
      a.2.1.2.2.2.1 p = a.2.1.2.2.2.1 ⟨(p.1.2, p.1.1), fun h => p.2 h.symm⟩} := by
    rw [setOf_forall]
    exact (isClosed_iInter fun p => isClosed_eq ((continuous_eval_const _).comp mT)
      ((continuous_eval_const _).comp mT)).measurableSet
  have h7 := wall_measurable (A := A) .right mf.measurable mv.measurable
    (σ := fun a => a.2.1.2.2.2.2.1.1.1) (τ := fun a => a.2.1.2.2.2.2.1.1.2) (by fun_prop)
    (by fun_prop)
  have h8 := wall_measurable (A := A) .left mf.measurable mu.measurable
    (σ := fun a => a.2.1.2.2.2.2.1.2.1) (τ := fun a => a.2.1.2.2.2.2.1.2.2) (by fun_prop)
    (by fun_prop)
  have h10 : MeasurableSet {a : A | ‖(a.2.1.2.2.2.2.2.1 : ℂ)‖ = 1} :=
    (isClosed_eq (continuous_subtype_val.comp mk_).norm continuous_const).measurableSet
  have h11 : MeasurableSet {a : A |
      Complex.exp (a.2.1.2.2.1 (inD a.2.1.2.2.2.2.2.1)) = planeList i} :=
    (isClosed_eq (Complex.continuous_exp.comp eLm) continuous_const).measurableSet
  have h12 : MeasurableSet {a : A | ∀ j < i, ∀ z : H,
      Complex.exp (a.2.1.2.2.1 (inD z)) ≠ planeList j} := by
    simp only [setOf_forall]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    rw [← setOf_forall]
    exact meas_never (f := fun (a : A) (z : H) => Complex.exp (a.2.1.2.2.1 (inD z)))
      (g := fun _ _ => planeList j) (Complex.continuous_exp.comp (eL continuous_inD))
      continuous_const
  have h13 : MeasurableSet {a : A | ∀ z : H, ∀ s : ℝ, a.2.1.2.2.1 (inD z) ≠ a.2.1.1 s} := by
    have h := meas_never (A := A) (Z := H × ℝ) (f := fun a z => a.2.1.2.2.1 (inD z.1))
      (g := fun a z => a.2.1.1 z.2) (eL (continuous_inD.comp continuous_fst)) (ev (by fun_prop))
    simpa only [Prod.forall] using h
  have h14 : MeasurableSet {a : A | ∀ z : H, ∀ s : ℝ, a.2.1.2.2.1 (inD z) ≠ a.2.2.1 s} := by
    have h := meas_never (A := A) (Z := H × ℝ) (f := fun a z => a.2.1.2.2.1 (inD z.1))
      (g := fun a z => a.2.2.1 z.2) (eL (continuous_inD.comp continuous_fst)) (evu (by fun_prop))
    simpa only [Prod.forall] using h
  have h15 : MeasurableSet {a : A | ∀ s : ℝ, ∀ r : ℝ,
      (a.2.1.2.2.2.2.2.2.1 : ℝ) ≤ r → a.2.1.1 s ≠ r * Complex.I} := by
    have hcl : IsClosed {p : A × (ℝ × ℝ) | (p.1.2.1.2.2.2.2.2.2.1 : ℝ) ≤ p.2.2 ∧
        p.1.2.1.1 p.2.1 = (p.2.2 : ℂ) * Complex.I} :=
      (isClosed_le (mNr.comp continuous_fst) (by fun_prop)).inter
        (isClosed_eq (ev (by fun_prop)) (by fun_prop))
    convert (meas_proj hcl).compl using 1
    ext a
    simp only [mem_setOf_eq, mem_compl_iff, Prod.exists, not_exists, not_and, ne_eq]
  have h16 : MeasurableSet {a : A | ∀ s : ℝ, ∀ r : ℝ,
      r ≤ -(a.2.1.2.2.2.2.2.2.1 : ℝ) → a.2.2.1 s ≠ r * Complex.I} := by
    have hcl : IsClosed {p : A × (ℝ × ℝ) | p.2.2 ≤ -(p.1.2.1.2.2.2.2.2.2.1 : ℝ) ∧
        p.1.2.2.1 p.2.1 = (p.2.2 : ℂ) * Complex.I} :=
      (isClosed_le (by fun_prop) (mNr.comp continuous_fst).neg).inter
        (isClosed_eq (evu (by fun_prop)) (by fun_prop))
    convert (meas_proj hcl).compl using 1
    ext a
    simp only [mem_setOf_eq, mem_compl_iff, Prod.exists, not_exists, not_and, ne_eq]
  have h17 : MeasurableSet {a : A |
      a.2.1.2.2.2.2.2.2.2.1 0 = a.2.1.2.2.1 (inD a.2.1.2.2.2.2.2.1)} :=
    (isClosed_eq ((continuous_eval_const _).comp mU) eLm).measurableSet
  have h18 : MeasurableSet {a : A |
      a.2.1.2.2.2.2.2.2.2.1 1 = (a.2.1.2.2.2.2.2.2.1 : ℝ) * Complex.I} :=
    (isClosed_eq ((continuous_eval_const _).comp mU)
      ((Complex.continuous_ofReal.comp mNr).mul continuous_const)).measurableSet
  have h19 : MeasurableSet {a : A | ∀ s : unitInterval, ∀ r : ℝ,
      a.2.1.2.2.2.2.2.2.2.1 s ≠ a.2.1.1 r} := by
    have h := meas_never (A := A) (Z := unitInterval × ℝ)
      (f := fun a z => a.2.1.2.2.2.2.2.2.2.1 z.1) (g := fun a z => a.2.1.1 z.2)
      (continuous_eval.comp ((mU.comp continuous_fst).prodMk (by fun_prop))) (ev (by fun_prop))
    simpa only [Prod.forall] using h
  have h20 : MeasurableSet {a : A |
      a.2.1.2.2.2.2.2.2.2.2 0 = a.2.1.2.2.1 (inD a.2.1.2.2.2.2.2.1)} :=
    (isClosed_eq ((continuous_eval_const _).comp mD) eLm).measurableSet
  have h21 : MeasurableSet {a : A |
      a.2.1.2.2.2.2.2.2.2.2 1 = (-(a.2.1.2.2.2.2.2.2.1 : ℝ) : ℝ) * Complex.I} :=
    (isClosed_eq ((continuous_eval_const _).comp mD)
      ((Complex.continuous_ofReal.comp mNr.neg).mul continuous_const)).measurableSet
  have h22 : MeasurableSet {a : A | ∀ s : unitInterval, ∀ r : ℝ,
      a.2.1.2.2.2.2.2.2.2.2 s ≠ a.2.2.1 r} := by
    have h := meas_never (A := A) (Z := unitInterval × ℝ)
      (f := fun a z => a.2.1.2.2.2.2.2.2.2.2 z.1) (g := fun a z => a.2.2.1 z.2)
      (continuous_eval.comp ((mD.comp continuous_fst).prodMk (by fun_prop))) (evu (by fun_prop))
    simpa only [Prod.forall] using h
  have h23 : MeasurableSet {a : A | Complex.exp (a.2.1.2.2.1 (inD a.2.2.2.1)) = pv} :=
    (isClosed_eq (Complex.continuous_exp.comp
      (continuous_eval.comp (mL.prodMk (continuous_inD.comp mz)))) continuous_const).measurableSet
  have mt {g : A → ℝ} (hg : Continuous g) : Continuous fun a : A => a.2.1.1 (g a) :=
    continuous_eval.comp (mv.prodMk hg)
  have mtu {g : A → ℝ} (hg : Continuous g) : Continuous fun a : A => a.2.2.1 (g a) :=
    continuous_eval.comp (mu.prodMk hg)
  have h24 : MeasurableSet {a : A | a.2.1.1 a.2.2.2.2.1.1 = a.2.1.2.2.1 pr.1.1} :=
    (isClosed_eq (mt (by fun_prop)) ((continuous_eval_const _).comp mL)).measurableSet
  have h25 : MeasurableSet {a : A | a.2.1.1 a.2.2.2.2.1.2 = a.2.1.2.2.1 pr.1.2} :=
    (isClosed_eq (mt (by fun_prop)) ((continuous_eval_const _).comp mL)).measurableSet
  have h26 : MeasurableSet {a : A |
      secantAt a.2.1.1 (min a.2.2.2.2.1.1 a.2.2.2.2.1.2) (max a.2.2.2.2.1.1 a.2.2.2.2.1.2) =
        a.2.1.2.2.2.1 pr} := by
    refine measurableSet_eq_fun ?_ ((continuous_eval_const _).comp mT).measurable
    have m1 : Continuous fun a : A => a.2.2.2.2.1.1 := by fun_prop
    have m2 : Continuous fun a : A => a.2.2.2.2.1.2 := by fun_prop
    exact measurable_secantAt (v := fun a : A => a.2.1.1)
      (fun u hu => (continuous_eval (X := ℝ) (Y := ℂ)).measurable.comp (mv.measurable.prodMk hu))
      (m1.min m2).measurable (m1.max m2).measurable
  have h27 : MeasurableSet {a : A | a.2.2.1 a.2.2.2.2.2.1 = a.2.1.2.2.1 pl.1.1} :=
    (isClosed_eq (mtu (by fun_prop)) ((continuous_eval_const _).comp mL)).measurableSet
  have h28 : MeasurableSet {a : A | a.2.2.1 a.2.2.2.2.2.2 = a.2.1.2.2.1 pl.1.2} :=
    (isClosed_eq (mtu (by fun_prop)) ((continuous_eval_const _).comp mL)).measurableSet
  have h29 : MeasurableSet {a : A |
      secantAt a.2.2.1 (min a.2.2.2.2.2.1 a.2.2.2.2.2.2) (max a.2.2.2.2.2.1 a.2.2.2.2.2.2) =
        a.2.1.2.2.2.1 pl + π} := by
    refine measurableSet_eq_fun ?_
      (((continuous_eval_const _).comp mT).add continuous_const).measurable
    have m1 : Continuous fun a : A => a.2.2.2.2.2.1 := by fun_prop
    have m2 : Continuous fun a : A => a.2.2.2.2.2.2 := by fun_prop
    exact measurable_secantAt (v := fun a : A => a.2.2.1)
      (fun u hu => (continuous_eval (X := ℝ) (Y := ℂ)).measurable.comp (mu.measurable.prodMk hu))
      (m1.min m2).measurable (m1.max m2).measurable
  have e : {a : A | Cand2 i pv a.1 (mk a.2.1) a.2.2.1 a.2.2.2.1 a.2.2.2.2} =
      {a : A | ∀ q : ℚ, a.2.1.1 q = a.1.1 q} ∩ ({a : A | ∀ q : ℚ, a.2.2.1 q = a.1.2 q} ∩
      ({a : A | Function.Injective a.2.1.2.1} ∩
      ({a : A | DifferentiableOn ℂ (upperVal (a.2.1.2.2.1.comp ⟨inD, continuous_inD⟩)) H} ∩
      ({a : A | ∀ z : Dm, a.2.1.2.1 (bd z) = packed (a.2.1.2.2.1 z)} ∩
      ({a : A | ∀ p : Om, (a.2.1.2.2.1 p.1.2 - a.2.1.2.2.1 p.1.1) / ((p.1.2 : ℂ) - p.1.1) =
        (‖(a.2.1.2.2.1 p.1.2 - a.2.1.2.2.1 p.1.1) / ((p.1.2 : ℂ) - p.1.1)‖ : ℂ) *
          cis (a.2.1.2.2.2.1 p)} ∩
      ({a : A | ∀ p : Om, a.2.1.2.2.2.1 p =
        a.2.1.2.2.2.1 ⟨(p.1.2, p.1.1), fun h => p.2 h.symm⟩} ∩
      ({a : A | N29_8.Wall a.2.1.2.1 .right (packedPath a.2.1.1) a.2.1.2.2.2.2.1.1.1
          a.2.1.2.2.2.2.1.1.2} ∩
      ({a : A | N29_8.Wall a.2.1.2.1 .left (packedPath a.2.2.1) a.2.1.2.2.2.2.1.2.1
          a.2.1.2.2.2.2.1.2.2} ∩
      ({a : A | ‖(a.2.1.2.2.2.2.2.1 : ℂ)‖ = 1} ∩
      ({a : A | Complex.exp (a.2.1.2.2.1 (inD a.2.1.2.2.2.2.2.1)) = planeList i} ∩
      ({a : A | ∀ j < i, ∀ z : H, Complex.exp (a.2.1.2.2.1 (inD z)) ≠ planeList j} ∩
      ({a : A | ∀ z : H, ∀ s : ℝ, a.2.1.2.2.1 (inD z) ≠ a.2.1.1 s} ∩
      ({a : A | ∀ z : H, ∀ s : ℝ, a.2.1.2.2.1 (inD z) ≠ a.2.2.1 s} ∩
      ({a : A | ∀ s : ℝ, ∀ r : ℝ,
          (a.2.1.2.2.2.2.2.2.1 : ℝ) ≤ r → a.2.1.1 s ≠ r * Complex.I} ∩
      ({a : A | ∀ s : ℝ, ∀ r : ℝ,
          r ≤ -(a.2.1.2.2.2.2.2.2.1 : ℝ) → a.2.2.1 s ≠ r * Complex.I} ∩
      ({a : A | a.2.1.2.2.2.2.2.2.2.1 0 = a.2.1.2.2.1 (inD a.2.1.2.2.2.2.2.1)} ∩
      ({a : A | a.2.1.2.2.2.2.2.2.2.1 1 = (a.2.1.2.2.2.2.2.2.1 : ℝ) * Complex.I} ∩
      ({a : A | ∀ s : unitInterval, ∀ r : ℝ, a.2.1.2.2.2.2.2.2.2.1 s ≠ a.2.1.1 r} ∩
      ({a : A | a.2.1.2.2.2.2.2.2.2.2 0 = a.2.1.2.2.1 (inD a.2.1.2.2.2.2.2.1)} ∩
      ({a : A | a.2.1.2.2.2.2.2.2.2.2 1 =
          (-(a.2.1.2.2.2.2.2.2.1 : ℝ) : ℝ) * Complex.I} ∩
      ({a : A | ∀ s : unitInterval, ∀ r : ℝ, a.2.1.2.2.2.2.2.2.2.2 s ≠ a.2.2.1 r} ∩
      ({a : A | Complex.exp (a.2.1.2.2.1 (inD a.2.2.2.1)) = pv} ∩
      ({a : A | a.2.1.1 a.2.2.2.2.1.1 = a.2.1.2.2.1 pr.1.1} ∩
      ({a : A | a.2.1.1 a.2.2.2.2.1.2 = a.2.1.2.2.1 pr.1.2} ∩
      ({a : A | secantAt a.2.1.1 (min a.2.2.2.2.1.1 a.2.2.2.2.1.2)
          (max a.2.2.2.2.1.1 a.2.2.2.2.1.2) = a.2.1.2.2.2.1 pr} ∩
      ({a : A | a.2.2.1 a.2.2.2.2.2.1 = a.2.1.2.2.1 pl.1.1} ∩
      ({a : A | a.2.2.1 a.2.2.2.2.2.2 = a.2.1.2.2.1 pl.1.2} ∩
      {a : A | secantAt a.2.2.1 (min a.2.2.2.2.2.1 a.2.2.2.2.2.2)
          (max a.2.2.2.2.2.1 a.2.2.2.2.2.2) = a.2.1.2.2.2.1 pl + π}
      ))))))))))))))))))))))))))) := by
    ext a
    exact ⟨fun h => ⟨h.code, h.codeu, h.inj, h.hol, h.val, h.turn, h.symm, h.right, h.left,
        h.mark_norm, h.mark_val, h.first, h.off, h.offu, h.ray_up, h.ray_down, h.up0, h.up1,
        h.up_off, h.down0, h.down1, h.down_off, h.point, h.r1, h.r2, h.rs, h.l1, h.l2, h.ls⟩,
      fun ⟨c1, c1u, c2, c3, c4, c5, c6, c7, c8, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
          c20, c21, c22, c23, c24, c25, c26, c27, c28, c29⟩ =>
        ⟨c1, c1u, c2, c3, c4, c5, c6, c7, c8, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
          c20, c21, c22, c23, c24, c25, c26, c27, c28, c29⟩⟩
  rw [e]
  exact h1.inter (h1u.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter
    (h8.inter (h10.inter (h11.inter (h12.inter (h13.inter (h14.inter (h15.inter (h16.inter
    (h17.inter (h18.inter (h19.inter (h20.inter (h21.inter (h22.inter (h23.inter (h24.inter
    (h25.inter (h26.inter (h27.inter (h28.inter h29)))))))))))))))))))))))))))

/-! ### The calibration on a whole ray follows from one marked pair -/

private lemma sin_sub_eq_zero {A T : ℝ} {p q : ℂ} {r : ℝ} (hA : ArgOf A p) (hT : ArgOf T q)
    (h : p = (r : ℂ) * q) : Real.sin (A - T) = 0 := by
  have hp : (0 : ℝ) < ‖p‖ := norm_pos_iff.2 hA.1
  have hq : (0 : ℝ) < ‖q‖ := norm_pos_iff.2 hT.1
  have e : (‖p‖ : ℂ) * cis A = ((r * ‖q‖ : ℝ) : ℂ) * cis T := by
    rw [← hA.2, h]
    conv_lhs => rw [hT.2]
    push_cast
    ring
  have e' : (‖p‖ : ℂ) * cis (A - T) = ((r * ‖q‖ : ℝ) : ℂ) := by
    have hsplit : cis (A - T) = cis A * cis (-T) := by
      unfold cis
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hone : cis T * cis (-T) = 1 := by
      unfold cis
      rw [← Complex.exp_add]
      have : (T : ℂ) * Complex.I + ((-T : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast
        ring
      rw [this, Complex.exp_zero]
    rw [hsplit, ← mul_assoc, e, mul_assoc, hone, mul_one]
  have him := congrArg Complex.im e'
  have hcis : (cis (A - T)).im = Real.sin (A - T) := by
    unfold cis
    exact Complex.exp_ofReal_mul_I_im _
  rw [Complex.im_ofReal_mul, Complex.ofReal_im, hcis] at him
  exact (mul_eq_zero.1 him).resolve_left hp.ne'

theorem ray_convex (s : Side) : Convex ℝ s.ray := by
  cases s
  · have e : Side.left.ray = Iio (0 : ℝ) := by
      ext x
      simp [Side.ray, Side.sign]
    rw [e]
    exact convex_Iio 0
  · have e : Side.right.ray = Ioi (0 : ℝ) := by
      ext x
      simp [Side.ray, Side.sign]
    rw [e]
    exact convex_Ioi 0

/-- On one boundary ray the difference between the secant argument of the wall and the argument of
the chart is constant, so it is fixed by one pair of points. -/
theorem agrees_of_pair {m : Lens} (hm : m.valid) {a : Passage} (ha : a.line)
    (harg : a.arg = logSecants a.I a.pos) (s : Side)
    (hLc : ContinuousOn (fun x : ℝ => m.liftMap x) s.ray)
    (hLi : InjOn (fun x : ℝ => m.liftMap x) s.ray)
    (hr : ∀ x ∈ s.ray, m.liftMap (x : ℂ) ∈ range a.pos) {x0 y0 : ℝ} (hx0 : x0 ∈ s.ray)
    (hy0 : y0 ∈ s.ray) (h0 : x0 < y0)
    (hmark : ∀ s0 t0, a.pos s0 = m.liftMap x0 → a.pos t0 = m.liftMap y0 →
      a.arg (min s0 t0) (max s0 t0) = m.turn x0 y0 + s.select π 0) :
    m.agrees a s := by
  have hv := properLine_of_line ha
  have hai : a.arg = logSecants univ a.pos := by rw [harg, ha.1]
  have hspec := N29_1.logSecants_spec hv
  rw [← hai] at hspec
  have hemb : Topology.IsClosedEmbedding a.pos := by
    refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hv.cont ha.2.2.1
      (isProperMap_iff_tendsto_cocompact.2 ⟨hv.cont, ?_⟩).isClosedMap
    rw [cocompact_eq_atBot_atTop, tendsto_sup, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded, ← tendsto_norm_atTop_iff_cobounded]
    constructor
    · refine tendsto_atTop_mono (fun t => Complex.abs_re_le_norm (a.pos t)) ?_
      exact tendsto_abs_atBot_atTop.comp hv.lo
    · refine tendsto_atTop_mono (fun t => Complex.abs_re_le_norm (a.pos t)) ?_
      exact tendsto_abs_atTop_atTop.comp hv.hi
  let τ : ℝ → ℝ := fun x => Function.invFun a.pos (m.liftMap x)
  have hτ : ∀ x ∈ s.ray, a.pos (τ x) = m.liftMap x := fun x hx =>
    Function.invFun_eq (hr x hx)
  have hτc : ContinuousOn τ s.ray :=
    hemb.isInducing.continuousOn_iff.2 (hLc.congr fun x hx => hτ x hx)
  have hτi : ∀ x ∈ s.ray, ∀ y ∈ s.ray, x ≠ y → τ x ≠ τ y := fun x hx y hy hxy h => by
    refine hxy (hLi hx hy ?_)
    change m.liftMap x = m.liftMap y
    rw [← hτ x hx, ← hτ y hy, h]
  let D : Set (ℝ × ℝ) := {p | p.1 ∈ s.ray ∧ p.2 ∈ s.ray ∧ p.1 < p.2}
  have hD : Convex ℝ D := by
    have e : D = (s.ray ×ˢ s.ray) ∩ {p : ℝ × ℝ | p.1 - p.2 < 0} := by
      ext p
      simp only [D, mem_setOf_eq, mem_inter_iff, mem_prod, sub_neg]
      tauto
    rw [e]
    refine ((ray_convex s).prod (ray_convex s)).inter ?_
    exact convex_halfSpace_lt
      (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear 0
  let G : ℝ × ℝ → ℝ := fun p =>
    a.arg (min (τ p.1) (τ p.2)) (max (τ p.1) (τ p.2)) - m.turn p.1 p.2 - s.select π 0
  have hlt : ∀ p ∈ D, min (τ p.1) (τ p.2) < max (τ p.1) (τ p.2) := fun p hp =>
    min_lt_max.2 (hτi p.1 hp.1 p.2 hp.2.1 hp.2.2.ne)
  have hne0 : ∀ x ∈ s.ray, x ≠ 0 := fun x hx h => by
    have h' : 0 < s.sign * x := hx
    rw [h, mul_zero] at h'
    exact lt_irrefl _ h'
  have hpair := hm.2.2.2.2
  have hGc : ContinuousOn G D := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => τ p.1) D :=
      hτc.comp continuousOn_fst fun p hp => hp.1
    have h2 : ContinuousOn (fun p : ℝ × ℝ => τ p.2) D :=
      hτc.comp continuousOn_snd fun p hp => hp.2.1
    have hA : ContinuousOn
        (fun p : ℝ × ℝ => a.arg (min (τ p.1) (τ p.2)) (max (τ p.1) (τ p.2))) D := by
      refine hspec.1.1.comp (f := fun p : ℝ × ℝ => (min (τ p.1) (τ p.2), max (τ p.1) (τ p.2)))
        (fun q hq => ((h1 q hq).min (h2 q hq)).prodMk_nhds ((h1 q hq).max (h2 q hq))) fun p hp => ?_
      exact ⟨mem_univ _, mem_univ _, hlt p hp⟩
    have hT : ContinuousOn (fun p : ℝ × ℝ => m.turn p.1 p.2) D := by
      refine hpair.1.comp (f := fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) (by fun_prop)
        fun p hp => ?_
      exact ⟨real_mem_dm (hne0 _ hp.1), real_mem_dm (hne0 _ hp.2.1),
        fun h => hp.2.2.ne (Complex.ofReal_injective h)⟩
    exact (hA.sub hT).sub continuousOn_const
  have hsin : ∀ p ∈ D, Real.sin (G p) = 0 := by
    intro p hp
    have hA := hspec.1.2 (min (τ p.1) (τ p.2), max (τ p.1) (τ p.2))
      ⟨mem_univ _, mem_univ _, hlt p hp⟩
    have hz : (p.1 : ℂ) ≠ (p.2 : ℂ) := fun h => hp.2.2.ne (Complex.ofReal_injective h)
    have hT := (hpair.2 p.1 (real_mem_dm (hne0 _ hp.1)) p.2 (real_mem_dm (hne0 _ hp.2.1)) hz).1
    have h0' : Real.sin (a.arg (min (τ p.1) (τ p.2)) (max (τ p.1) (τ p.2)) - m.turn p.1 p.2)
        = 0 := by
      have hsub : (p.2 : ℂ) - p.1 ≠ 0 := sub_ne_zero.2 hz.symm
      rcases le_total (τ p.1) (τ p.2) with h | h
      · refine sin_sub_eq_zero (r := p.2 - p.1) hA hT ?_
        rw [min_eq_left h, max_eq_right h, hτ _ hp.1, hτ _ hp.2.1]
        push_cast
        rw [mul_div_cancel₀ _ hsub]
      · refine sin_sub_eq_zero (r := -(p.2 - p.1)) hA hT ?_
        rw [min_eq_right h, max_eq_left h, hτ _ hp.1, hτ _ hp.2.1]
        push_cast
        rw [neg_mul, mul_div_cancel₀ _ hsub, neg_sub]
    change Real.sin (a.arg _ _ - m.turn p.1 p.2 - s.select π 0) = 0
    cases s
    · have e : Side.left.select π (0 : ℝ) = π := rfl
      rw [e, Real.sin_sub_pi, h0', neg_zero]
    · have e : Side.right.select π (0 : ℝ) = 0 := rfl
      rw [e, sub_zero, h0']
  have hG0 : G (x0, y0) = 0 := by
    have h := hmark (τ x0) (τ y0) (hτ _ hx0) (hτ _ hy0)
    change a.arg _ _ - m.turn x0 y0 - s.select π 0 = 0
    rw [h]
    ring
  have hzero : ∀ p ∈ D, G p = 0 := by
    intro p hp
    have hp0 : (x0, y0) ∈ D := ⟨hx0, hy0, h0⟩
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 (hsin p hp)
    have himg : IsPreconnected (G '' D) := hD.isPreconnected.image G hGc
    have hmid : ∀ k : ℤ, (k : ℝ) * π + π / 2 ∉ G '' D := by
      rintro k ⟨q, hq, e⟩
      have h := hsin q hq
      rw [e, Real.sin_add_pi_div_two, Real.cos_int_mul_pi] at h
      exact absurd h (zpow_ne_zero _ (by norm_num))
    have hπ := Real.pi_pos
    rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
    · refine absurd (himg.ordConnected.out (mem_image_of_mem G hp) (mem_image_of_mem G hp0)
        ?_) (hmid n)
      rw [hG0, ← hn]
      have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      constructor
      · linarith
      · nlinarith
    · rw [← hn, hn0]
      simp
    · refine absurd (himg.ordConnected.out (mem_image_of_mem G hp0) (mem_image_of_mem G hp)
        ?_) (hmid 0)
      rw [hG0, ← hn]
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      simp only [Int.cast_zero, zero_mul, zero_add]
      constructor
      · linarith
      · nlinarith
  intro u _ w _ huw x hx y hy hxu hyw
  have hτx : τ x = u := ha.2.2.1 ((hτ x hx).trans hxu)
  have hτy : τ y = w := ha.2.2.1 ((hτ y hy).trans hyw)
  have hxy : x ≠ y := fun h => by
    rw [h, hτy] at hτx
    exact huw.ne' hτx
  have key : ∀ x y : ℝ, x ∈ s.ray → y ∈ s.ray → x < y →
      a.arg (min (τ x) (τ y)) (max (τ x) (τ y)) = m.turn x y + s.select π 0 := by
    intro x y hx hy h
    have := hzero (x, y) ⟨hx, hy, h⟩
    simp only [G] at this
    linarith
  rcases lt_or_gt_of_ne hxy with h | h
  · have := key x y hx hy h
    rwa [hτx, hτy, min_eq_left huw.le, max_eq_right huw.le] at this
  · have := key y x hy hx h
    have hz : (y : ℂ) ≠ (x : ℂ) := fun e => h.ne (Complex.ofReal_injective e)
    have hsym := (hpair.2 y (real_mem_dm (hne0 _ hy)) x (real_mem_dm (hne0 _ hx)) hz).2
    rwa [hτx, hτy, min_eq_right huw.le, max_eq_left huw.le, hsym] at this

end IGBlueprint.Lib.N34_4
