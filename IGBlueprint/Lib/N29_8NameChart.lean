import IGBlueprint.Lib.N29_8NameUnique
import IGBlueprint.Lib.N29_5Curve
import IGBlueprint.Lib.N3_2ChartData
import SupercriticalConformalCovariance.Selection.JVN
import Batteries.Tactic.OpenPrivate

/-!
# Node 29.8: a measurable reading of the closed lens chart

The chart of the lens named `i` is selected from an analytic set of candidates over a countable
code of the log of the ground curve. A candidate is a closed chart, its lift to the log plane, a
divided-difference argument and the witnesses of the wall, side and naming conditions. The set is
Borel; the true lens gives a candidate, and every candidate over the code of a good path builds a
lens with the same name, so its chart is the true one.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open private liftMap_diff chart_eq lens_ends two_banks ae_ground_strip ae_sequence
  physical_nonempty from IGBlueprint.Lib.N29_8NameUnique

namespace IGBlueprint.Lib.N29_8

open IGBlueprint IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N3_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- The punctured closed half plane, on which the lift of a lens chart is continuous. -/
abbrev Dm := ↥(closure H \ {0} : Set ℂ)

/-- Distinct pairs of the punctured closed half plane. -/
abbrev Om := ↥({p : Dm × Dm | p.1 ≠ p.2})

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

/-- The point of the punctured closed half plane under an interior point. -/
def inD (z : H) : Dm :=
  ⟨z, subset_closure z.2, fun h => by
    have h0 : (z : ℂ) = 0 := h
    have : (0 : ℝ) < (z : ℂ).im := z.2
    rw [h0] at this
    simp at this⟩

@[fun_prop] theorem continuous_inD : Continuous inD := continuous_subtype_val.subtype_mk _

/-- The point of the closed chart domain over a point of the punctured half plane. -/
def bd (z : Dm) : BankDomain :=
  ⟨pt z, image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ z.2.1)⟩

@[fun_prop] theorem continuous_bd : Continuous bd :=
  (OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk _

def p0 : BankDomain := wallPt 0
def pInf : BankDomain := ⟨pole, N17_2Chart.pole_mem⟩

/-- The closed boundary ray of one side. -/
def rayK (s : Side) : Set BankDomain := closure (wallPt '' s.ray)

theorem isCompact_rayK (s : Side) : IsCompact (rayK s) := isClosed_closure.isCompact

/-- The wall clause for one side: the packed path `E` between the times `σ` and `τ` is the image of
that boundary ray. -/
def Wall (f : BankMap) (s : Side) (E : ℝ → Sph) (σ τ : ℝ) : Prop :=
  0 ≤ σ ∧ σ < τ ∧ τ ≤ 1 ∧ E σ = f p0 ∧ E τ = f pInf ∧
  (∀ q : ℚ, σ < q → (q : ℝ) < τ → E q ∈ f '' rayK s) ∧
  (∀ x : ℚ, 0 < s.sign * x → ∀ n : ℕ, ∃ q : ℚ, σ < q ∧ (q : ℝ) < τ ∧
    dist (f (wallPt x)) (E q) < 1 / ((n : ℝ) + 1))

/-- The translate by one turn. -/
def turnUp (v : C(ℝ, ℂ)) : C(ℝ, ℂ) := v + ContinuousMap.const ℝ ((2 * π : ℝ) * Complex.I)

/-- Candidate data of the chart. -/
structure Wit where
  v : C(ℝ, ℂ)
  f : BankMap
  L : C(Dm, ℂ)
  T : C(Om, ℝ)
  walls : (ℝ × ℝ) × (ℝ × ℝ)
  mark : H
  height : ℕ
  up : C(unitInterval, ℂ)
  down : C(unitInterval, ℂ)

/-- The candidate conditions over the code `y`, for the name `i`. -/
structure Cand (i : ℕ) (y : ℚ → ℂ) (w : Wit) : Prop where
  code : ∀ q : ℚ, w.v q = y q
  inj : Function.Injective w.f
  hol : DifferentiableOn ℂ (upperVal (w.L.comp ⟨inD, continuous_inD⟩)) H
  val : ∀ z : Dm, w.f (bd z) = packed (w.L z)
  turn : ∀ p : Om,
    (w.L p.1.2 - w.L p.1.1) / ((p.1.2 : ℂ) - p.1.1) =
      (‖(w.L p.1.2 - w.L p.1.1) / ((p.1.2 : ℂ) - p.1.1)‖ : ℂ) * cis (w.T p)
  symm : ∀ p : Om, w.T p = w.T ⟨(p.1.2, p.1.1), fun h => p.2 h.symm⟩
  right : Wall w.f .right (packedPath w.v) w.walls.1.1 w.walls.1.2
  left : Wall w.f .left (packedPath (turnUp w.v)) w.walls.2.1 w.walls.2.2
  mark_norm : ‖(w.mark : ℂ)‖ = 1
  mark_val : Complex.exp (w.L (inD w.mark)) = planeList i
  first : ∀ j < i, ∀ z : H, Complex.exp (w.L (inD z)) ≠ planeList j
  off : ∀ z : H, ∀ t : ℝ, w.L (inD z) ≠ w.v t
  off' : ∀ z : H, ∀ t : ℝ, w.L (inD z) ≠ turnUp w.v t
  ray_up : ∀ t : ℝ, ∀ r : ℝ, (w.height : ℝ) ≤ r → w.v t ≠ r * Complex.I
  ray_down : ∀ t : ℝ, ∀ r : ℝ, r ≤ -(w.height : ℝ) → turnUp w.v t ≠ r * Complex.I
  up0 : w.up 0 = w.L (inD w.mark)
  up1 : w.up 1 = (w.height : ℝ) * Complex.I
  up_off : ∀ s : unitInterval, ∀ t : ℝ, w.up s ≠ w.v t
  down0 : w.down 0 = w.L (inD w.mark)
  down1 : w.down 1 = (-(w.height : ℝ) : ℝ) * Complex.I
  down_off : ∀ s : unitInterval, ∀ t : ℝ, w.down s ≠ turnUp w.v t

/-! ### The candidate set is Borel -/

/-- The projection of a closed set along a sigma-compact factor is Borel. -/
theorem meas_proj {A Z : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [TopologicalSpace Z] [SigmaCompactSpace Z] {C : Set (A × Z)} (hC : IsClosed C) :
    MeasurableSet {a | ∃ z, (a, z) ∈ C} := by
  have h : {a | ∃ z, (a, z) ∈ C} =
      ⋃ n, {a | (a : A) ∈ range fun z : compactCovering Z n =>
        if (a, (z : Z)) ∈ C then a else a} ∩ {a | ∃ z ∈ compactCovering Z n, (a, z) ∈ C} := by
    ext a
    simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨n, hn⟩ := exists_mem_compactCovering z
      exact ⟨n, ⟨⟨z, hn⟩, ite_self _⟩, z, hn, hz⟩
    · rintro ⟨n, -, z, -, hz⟩
      exact ⟨z, hz⟩
  have hc (n : ℕ) : IsClosed {a : A | ∃ z ∈ compactCovering Z n, (a, z) ∈ C} := by
    haveI : CompactSpace (compactCovering Z n) :=
      isCompact_iff_compactSpace.mp (isCompact_compactCovering Z n)
    have hcl : IsClosed ((fun p : A × compactCovering Z n => (p.1, (p.2 : Z))) ⁻¹' C) :=
      hC.preimage (by fun_prop)
    have := isClosedMap_fst_of_compactSpace (X := A) (Y := compactCovering Z n) _ hcl
    convert this using 1
    ext a
    constructor
    · rintro ⟨z, hz, h⟩
      exact ⟨(a, ⟨z, hz⟩), h, rfl⟩
    · rintro ⟨⟨b, z⟩, h, rfl⟩
      exact ⟨z, z.2, h⟩
  have h' : {a | ∃ z, (a, z) ∈ C} = ⋃ n, {a : A | ∃ z ∈ compactCovering Z n, (a, z) ∈ C} := by
    ext a
    simp only [mem_iUnion, mem_setOf_eq]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨n, hn⟩ := exists_mem_compactCovering z
      exact ⟨n, z, hn, hz⟩
    · rintro ⟨n, z, -, hz⟩
      exact ⟨z, hz⟩
  rw [h']
  exact MeasurableSet.iUnion fun n => (hc n).measurableSet

/-- Never equal along a sigma-compact parameter is Borel. -/
theorem meas_never {A Z Y : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] [TopologicalSpace Z] [SigmaCompactSpace Z] [TopologicalSpace Y]
    [T2Space Y] {f g : A → Z → Y} (hf : Continuous fun p : A × Z => f p.1 p.2)
    (hg : Continuous fun p : A × Z => g p.1 p.2) :
    MeasurableSet {a | ∀ z, f a z ≠ g a z} := by
  have h := meas_proj (A := A) (Z := Z) (C := {p | f p.1 p.2 = g p.1 p.2}) (isClosed_eq hf hg)
  convert h.compl using 1
  ext a
  simp

/-- The data as a point of a product of Polish spaces. -/
abbrev Raw := C(ℝ, ℂ) × BankMap × C(Dm, ℂ) × C(Om, ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) × H × ℕ ×
  C(unitInterval, ℂ) × C(unitInterval, ℂ)

def mk (r : Raw) : Wit :=
  ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1,
    r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2⟩

theorem measurable_packedPath_at (q : ℝ) : Measurable fun v : C(ℝ, ℂ) => packedPath v q := by
  unfold packedPath phi
  split_ifs
  · exact measurable_const
  · exact measurable_const
  · exact (OnePoint.continuous_coe.comp
      (continuous_dia.comp (continuous_eval_const _))).measurable

theorem measurable_packedPath :
    Measurable fun p : C(ℝ, ℂ) × ℝ => packedPath p.1 p.2 := by
  have h : (fun p : C(ℝ, ℂ) × ℝ => packedPath p.1 p.2) =
      fun p => if p.2 ≤ 0 then pt (-1) else if 1 ≤ p.2 then pt 1 else pt (dia (p.1 (logit p.2))) := by
    funext p
    unfold packedPath phi
    split_ifs <;> rfl
  rw [h]
  have hl : Measurable logit := by
    unfold logit
    fun_prop
  refine Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_const measurable_snd) measurable_const ?_)
  refine (OnePoint.continuous_coe.comp continuous_dia).measurable.comp ?_
  have he : Measurable fun p : C(ℝ, ℂ) × ℝ => p.1 p.2 :=
    (continuous_eval (X := ℝ) (Y := ℂ)).measurable
  exact he.comp (measurable_fst.prodMk (hl.comp measurable_snd))

theorem wall_measurable {A : Type*} [MeasurableSpace A] (s : Side) {f : A → BankMap}
    {v : A → C(ℝ, ℂ)} {σ τ : A → ℝ} (hf : Measurable f) (hv : Measurable v)
    (hσ : Measurable σ) (hτ : Measurable τ) :
    MeasurableSet {a | Wall (f a) s (packedPath (v a)) (σ a) (τ a)} := by
  haveI : CompactSpace (rayK s) := isCompact_iff_compactSpace.mp (isCompact_rayK s)
  have hev (b : BankDomain) : Measurable fun a => f a b :=
    (continuous_eval_const b).measurable.comp hf
  have hP {u : A → ℝ} (hu : Measurable u) : Measurable fun a => packedPath (v a) (u a) :=
    measurable_packedPath.comp (hv.prodMk hu)
  have himg : MeasurableSet {p : BankMap × Sph | p.2 ∈ p.1 '' rayK s} := by
    have h := closed_hits (X := BankMap × Sph) (Y := rayK s) (Z := Sph)
      (f := fun p b => p.1 (b : BankDomain)) (g := fun p => p.2) (by fun_prop) (by fun_prop)
    have e : {p : BankMap × Sph | p.2 ∈ p.1 '' rayK s} =
        {p : BankMap × Sph | p.2 ∈ range fun b : rayK s => p.1 (b : BankDomain)} := by
      ext p
      constructor
      · rintro ⟨b, hb, h⟩
        exact ⟨⟨b, hb⟩, h⟩
      · rintro ⟨b, h⟩
        exact ⟨b, b.2, h⟩
    rw [e]
    exact h.measurableSet
  unfold Wall
  simp only [setOf_and, setOf_forall]
  refine (measurableSet_le measurable_const hσ).inter ((measurableSet_lt hσ hτ).inter
    ((measurableSet_le hτ measurable_const).inter
      ((measurableSet_eq_fun (hP hσ) (hev p0)).inter
        ((measurableSet_eq_fun (hP hτ) (hev pInf)).inter (MeasurableSet.inter ?_ ?_)))))
  · refine MeasurableSet.iInter fun q => ?_
    have h : MeasurableSet {a | packedPath (v a) q ∈ f a '' rayK s} :=
      (hf.prodMk (hP measurable_const)) himg
    have e : {a | σ a < q → (q : ℝ) < τ a → packedPath (v a) q ∈ f a '' rayK s} =
        {a | σ a < q}ᶜ ∪ {a | (q : ℝ) < τ a}ᶜ ∪ {a | packedPath (v a) q ∈ f a '' rayK s} := by
      ext a
      simp only [mem_setOf_eq, mem_union, mem_compl_iff]
      tauto
    change MeasurableSet {a | σ a < q → (q : ℝ) < τ a → packedPath (v a) q ∈ f a '' rayK s}
    rw [e]
    exact ((measurableSet_lt hσ measurable_const).compl.union
      (measurableSet_lt measurable_const hτ).compl).union h
  · refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun n => ?_
    simp only [setOf_exists]
    refine MeasurableSet.iUnion fun q => ?_
    simp only [setOf_and]
    exact (measurableSet_lt hσ measurable_const).inter
      ((measurableSet_lt measurable_const hτ).inter
        (measurableSet_lt ((hev (wallPt x)).dist (hP measurable_const)) measurable_const))

@[fun_prop] theorem continuous_turnUp : Continuous turnUp := by
  unfold turnUp
  fun_prop

theorem measurableSet_cand (i : ℕ) :
    MeasurableSet {z : (ℚ → ℂ) × Raw | Cand i z.1 (mk z.2)} := by
  let A := (ℚ → ℂ) × Raw
  have mv : Continuous fun a : A => a.2.1 := by fun_prop
  have mf : Continuous fun a : A => a.2.2.1 := by fun_prop
  have mL : Continuous fun a : A => a.2.2.2.1 := by fun_prop
  have mT : Continuous fun a : A => a.2.2.2.2.1 := by fun_prop
  have mk_ : Continuous fun a : A => a.2.2.2.2.2.2.1 := by fun_prop
  have mN : Continuous fun a : A => a.2.2.2.2.2.2.2.1 := by fun_prop
  have mU : Continuous fun a : A => a.2.2.2.2.2.2.2.2.1 := by fun_prop
  have mD : Continuous fun a : A => a.2.2.2.2.2.2.2.2.2 := by fun_prop
  have mNr : Continuous fun a : A => (a.2.2.2.2.2.2.2.1 : ℝ) :=
    (continuous_of_discreteTopology (f := fun n : ℕ => (n : ℝ))).comp mN
  -- evaluations
  have eL {Z : Type} [TopologicalSpace Z] {g : Z → Dm} (hg : Continuous g) :
      Continuous fun p : A × Z => p.1.2.2.2.1 (g p.2) :=
    continuous_eval.comp ((mL.comp continuous_fst).prodMk (hg.comp continuous_snd))
  have ev {Z : Type} [TopologicalSpace Z] {g : A × Z → ℝ} (hg : Continuous g) :
      Continuous fun p : A × Z => p.1.2.1 (g p) :=
    continuous_eval.comp ((mv.comp continuous_fst).prodMk hg)
  have evu {Z : Type} [TopologicalSpace Z] {g : A × Z → ℝ} (hg : Continuous g) :
      Continuous fun p : A × Z => turnUp p.1.2.1 (g p) :=
    continuous_eval.comp ((continuous_turnUp.comp (mv.comp continuous_fst)).prodMk hg)
  have eLm : Continuous fun a : A => a.2.2.2.1 (inD a.2.2.2.2.2.2.1) :=
    continuous_eval.comp (mL.prodMk (continuous_inD.comp mk_))
  have h1 : MeasurableSet {a : A | ∀ q : ℚ, a.2.1 q = a.1 q} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun q => (isClosed_eq
      ((continuous_eval_const (q : ℝ)).comp mv)
      ((continuous_apply q).comp continuous_fst)).measurableSet
  have h2 : MeasurableSet {a : A | Function.Injective a.2.2.1} :=
    bankMap_injective.preimage mf.measurable
  have h3 : MeasurableSet {a : A | DifferentiableOn ℂ
      (upperVal (a.2.2.2.1.comp ⟨inD, continuous_inD⟩)) H} :=
    (analytic_closed.preimage
      ((ContinuousMap.continuous_precomp (⟨inD, continuous_inD⟩ : C(H, Dm))).comp mL)).measurableSet
  have h4 : MeasurableSet {a : A | ∀ z : Dm, a.2.2.1 (bd z) = packed (a.2.2.2.1 z)} := by
    rw [setOf_forall]
    refine (isClosed_iInter fun z => isClosed_eq ((continuous_eval_const _).comp mf) ?_).measurableSet
    have e : (fun a : A => packed (a.2.2.2.1 z)) = fun a => pt (dia (a.2.2.2.1 z)) :=
      funext fun a => packed_eq _
    rw [e]
    exact OnePoint.continuous_coe.comp (continuous_dia.comp ((continuous_eval_const _).comp mL))
  have h5 : MeasurableSet {a : A | ∀ p : Om,
      (a.2.2.2.1 p.1.2 - a.2.2.2.1 p.1.1) / ((p.1.2 : ℂ) - p.1.1) =
        (‖(a.2.2.2.1 p.1.2 - a.2.2.2.1 p.1.1) / ((p.1.2 : ℂ) - p.1.1)‖ : ℂ) *
          cis (a.2.2.2.2.1 p)} := by
    rw [setOf_forall]
    refine (isClosed_iInter fun p => ?_).measurableSet
    have hq : Continuous fun a : A =>
        (a.2.2.2.1 p.1.2 - a.2.2.2.1 p.1.1) / ((p.1.2 : ℂ) - p.1.1) :=
      (((continuous_eval_const _).comp mL).sub ((continuous_eval_const _).comp mL)).div_const _
    have hc : Continuous cis := by
      unfold cis
      fun_prop
    exact isClosed_eq hq ((Complex.continuous_ofReal.comp hq.norm).mul
      (hc.comp ((continuous_eval_const p).comp mT)))
  have h6 : MeasurableSet {a : A | ∀ p : Om,
      a.2.2.2.2.1 p = a.2.2.2.2.1 ⟨(p.1.2, p.1.1), fun h => p.2 h.symm⟩} := by
    rw [setOf_forall]
    exact (isClosed_iInter fun p => isClosed_eq ((continuous_eval_const _).comp mT)
      ((continuous_eval_const _).comp mT)).measurableSet
  have h7 := wall_measurable (A := A) .right mf.measurable mv.measurable
    (σ := fun a => a.2.2.2.2.2.1.1.1) (τ := fun a => a.2.2.2.2.2.1.1.2) (by fun_prop) (by fun_prop)
  have h8 := wall_measurable (A := A) .left mf.measurable
    (continuous_turnUp.comp mv).measurable
    (σ := fun a => a.2.2.2.2.2.1.2.1) (τ := fun a => a.2.2.2.2.2.1.2.2) (by fun_prop) (by fun_prop)
  have h10 : MeasurableSet {a : A | ‖(a.2.2.2.2.2.2.1 : ℂ)‖ = 1} :=
    (isClosed_eq (continuous_subtype_val.comp mk_).norm continuous_const).measurableSet
  have h11 : MeasurableSet {a : A |
      Complex.exp (a.2.2.2.1 (inD a.2.2.2.2.2.2.1)) = planeList i} :=
    (isClosed_eq (Complex.continuous_exp.comp eLm) continuous_const).measurableSet
  have h12 : MeasurableSet {a : A | ∀ j < i, ∀ z : H,
      Complex.exp (a.2.2.2.1 (inD z)) ≠ planeList j} := by
    simp only [setOf_forall]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    rw [← setOf_forall]
    exact meas_never (f := fun (a : A) (z : H) => Complex.exp (a.2.2.2.1 (inD z)))
      (g := fun _ _ => planeList j) (Complex.continuous_exp.comp (eL continuous_inD))
      continuous_const
  have h13 : MeasurableSet {a : A | ∀ z : H, ∀ t : ℝ, a.2.2.2.1 (inD z) ≠ a.2.1 t} := by
    have h := meas_never (A := A) (Z := H × ℝ) (f := fun a z => a.2.2.2.1 (inD z.1))
      (g := fun a z => a.2.1 z.2) (eL (continuous_inD.comp continuous_fst)) (ev (by fun_prop))
    simpa only [Prod.forall] using h
  have h14 : MeasurableSet {a : A | ∀ z : H, ∀ t : ℝ, a.2.2.2.1 (inD z) ≠ turnUp a.2.1 t} := by
    have h := meas_never (A := A) (Z := H × ℝ) (f := fun a z => a.2.2.2.1 (inD z.1))
      (g := fun a z => turnUp a.2.1 z.2) (eL (continuous_inD.comp continuous_fst)) (evu (by fun_prop))
    simpa only [Prod.forall] using h
  have h15 : MeasurableSet {a : A | ∀ t : ℝ, ∀ r : ℝ,
      (a.2.2.2.2.2.2.2.1 : ℝ) ≤ r → a.2.1 t ≠ r * Complex.I} := by
    have hcl : IsClosed {p : A × (ℝ × ℝ) | (p.1.2.2.2.2.2.2.2.1 : ℝ) ≤ p.2.2 ∧
        p.1.2.1 p.2.1 = (p.2.2 : ℂ) * Complex.I} :=
      (isClosed_le (mNr.comp continuous_fst) (by fun_prop)).inter
        (isClosed_eq (ev (by fun_prop)) (by fun_prop))
    convert (meas_proj hcl).compl using 1
    ext a
    simp only [mem_setOf_eq, mem_compl_iff, Prod.exists, not_exists, not_and, ne_eq]
  have h16 : MeasurableSet {a : A | ∀ t : ℝ, ∀ r : ℝ,
      r ≤ -(a.2.2.2.2.2.2.2.1 : ℝ) → turnUp a.2.1 t ≠ r * Complex.I} := by
    have hcl : IsClosed {p : A × (ℝ × ℝ) | p.2.2 ≤ -(p.1.2.2.2.2.2.2.2.1 : ℝ) ∧
        turnUp p.1.2.1 p.2.1 = (p.2.2 : ℂ) * Complex.I} :=
      (isClosed_le (by fun_prop) (mNr.comp continuous_fst).neg).inter
        (isClosed_eq (evu (by fun_prop)) (by fun_prop))
    convert (meas_proj hcl).compl using 1
    ext a
    simp only [mem_setOf_eq, mem_compl_iff, Prod.exists, not_exists, not_and, ne_eq]
  have h17 : MeasurableSet {a : A | a.2.2.2.2.2.2.2.2.1 0 = a.2.2.2.1 (inD a.2.2.2.2.2.2.1)} :=
    (isClosed_eq ((continuous_eval_const _).comp mU) eLm).measurableSet
  have h18 : MeasurableSet {a : A |
      a.2.2.2.2.2.2.2.2.1 1 = (a.2.2.2.2.2.2.2.1 : ℝ) * Complex.I} :=
    (isClosed_eq ((continuous_eval_const _).comp mU)
      ((Complex.continuous_ofReal.comp mNr).mul continuous_const)).measurableSet
  have h19 : MeasurableSet {a : A | ∀ s : unitInterval, ∀ t : ℝ,
      a.2.2.2.2.2.2.2.2.1 s ≠ a.2.1 t} := by
    have h := meas_never (A := A) (Z := unitInterval × ℝ) (f := fun a z => a.2.2.2.2.2.2.2.2.1 z.1)
      (g := fun a z => a.2.1 z.2)
      (continuous_eval.comp ((mU.comp continuous_fst).prodMk (by fun_prop))) (ev (by fun_prop))
    simpa only [Prod.forall] using h
  have h20 : MeasurableSet {a : A | a.2.2.2.2.2.2.2.2.2 0 = a.2.2.2.1 (inD a.2.2.2.2.2.2.1)} :=
    (isClosed_eq ((continuous_eval_const _).comp mD) eLm).measurableSet
  have h21 : MeasurableSet {a : A |
      a.2.2.2.2.2.2.2.2.2 1 = (-(a.2.2.2.2.2.2.2.1 : ℝ) : ℝ) * Complex.I} :=
    (isClosed_eq ((continuous_eval_const _).comp mD)
      ((Complex.continuous_ofReal.comp mNr.neg).mul continuous_const)).measurableSet
  have h22 : MeasurableSet {a : A | ∀ s : unitInterval, ∀ t : ℝ,
      a.2.2.2.2.2.2.2.2.2 s ≠ turnUp a.2.1 t} := by
    have h := meas_never (A := A) (Z := unitInterval × ℝ) (f := fun a z => a.2.2.2.2.2.2.2.2.2 z.1)
      (g := fun a z => turnUp a.2.1 z.2)
      (continuous_eval.comp ((mD.comp continuous_fst).prodMk (by fun_prop))) (evu (by fun_prop))
    simpa only [Prod.forall] using h
  have e : {z : A | Cand i z.1 (mk z.2)} =
      {a : A | ∀ q : ℚ, a.2.1 q = a.1 q} ∩ {a | Function.Injective a.2.2.1} ∩
      {a | DifferentiableOn ℂ (upperVal (a.2.2.2.1.comp ⟨inD, continuous_inD⟩)) H} ∩
      {a | ∀ z : Dm, a.2.2.1 (bd z) = packed (a.2.2.2.1 z)} ∩
      {a | ∀ p : Om, (a.2.2.2.1 p.1.2 - a.2.2.2.1 p.1.1) / ((p.1.2 : ℂ) - p.1.1) =
        (‖(a.2.2.2.1 p.1.2 - a.2.2.2.1 p.1.1) / ((p.1.2 : ℂ) - p.1.1)‖ : ℂ) *
          cis (a.2.2.2.2.1 p)} ∩
      {a | ∀ p : Om, a.2.2.2.2.1 p = a.2.2.2.2.1 ⟨(p.1.2, p.1.1), fun h => p.2 h.symm⟩} ∩
      {a | Wall a.2.2.1 .right (packedPath a.2.1) a.2.2.2.2.2.1.1.1 a.2.2.2.2.2.1.1.2} ∩
      {a | Wall a.2.2.1 .left (packedPath (turnUp a.2.1)) a.2.2.2.2.2.1.2.1 a.2.2.2.2.2.1.2.2} ∩
      {a | ‖(a.2.2.2.2.2.2.1 : ℂ)‖ = 1} ∩
      {a | Complex.exp (a.2.2.2.1 (inD a.2.2.2.2.2.2.1)) = planeList i} ∩
      {a | ∀ j < i, ∀ z : H, Complex.exp (a.2.2.2.1 (inD z)) ≠ planeList j} ∩
      {a | ∀ z : H, ∀ t : ℝ, a.2.2.2.1 (inD z) ≠ a.2.1 t} ∩
      {a | ∀ z : H, ∀ t : ℝ, a.2.2.2.1 (inD z) ≠ turnUp a.2.1 t} ∩
      {a | ∀ t : ℝ, ∀ r : ℝ, (a.2.2.2.2.2.2.2.1 : ℝ) ≤ r → a.2.1 t ≠ r * Complex.I} ∩
      {a | ∀ t : ℝ, ∀ r : ℝ, r ≤ -(a.2.2.2.2.2.2.2.1 : ℝ) → turnUp a.2.1 t ≠ r * Complex.I} ∩
      {a | a.2.2.2.2.2.2.2.2.1 0 = a.2.2.2.1 (inD a.2.2.2.2.2.2.1)} ∩
      {a | a.2.2.2.2.2.2.2.2.1 1 = (a.2.2.2.2.2.2.2.1 : ℝ) * Complex.I} ∩
      {a | ∀ s : unitInterval, ∀ t : ℝ, a.2.2.2.2.2.2.2.2.1 s ≠ a.2.1 t} ∩
      {a | a.2.2.2.2.2.2.2.2.2 0 = a.2.2.2.1 (inD a.2.2.2.2.2.2.1)} ∩
      {a | a.2.2.2.2.2.2.2.2.2 1 = (-(a.2.2.2.2.2.2.2.1 : ℝ) : ℝ) * Complex.I} ∩
      {a | ∀ s : unitInterval, ∀ t : ℝ, a.2.2.2.2.2.2.2.2.2 s ≠ turnUp a.2.1 t} := by
    ext a
    simp only [mem_inter_iff, mem_setOf_eq]
    constructor
    · intro h
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.code, h.inj⟩, h.hol⟩, h.val⟩, h.turn⟩, h.symm⟩, h.right⟩,
        h.left⟩, h.mark_norm⟩, h.mark_val⟩, h.first⟩, h.off⟩, h.off'⟩, h.ray_up⟩,
        h.ray_down⟩, h.up0⟩, h.up1⟩, h.up_off⟩, h.down0⟩, h.down1⟩, h.down_off⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩,
        c13⟩, c14⟩, c15⟩, c16⟩, c17⟩, c18⟩, c19⟩, c20⟩, c21⟩
      exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
        c20, c21⟩
  rw [e]
  exact ((((((((((((((((((((h1.inter h2).inter h3).inter h4).inter h5).inter h6).inter h7).inter
    h8).inter h10).inter h11).inter h12).inter h13).inter h14).inter h15).inter h16).inter
    h17).inter h18).inter h19).inter h20).inter h21).inter h22)

end IGBlueprint.Lib.N29_8
