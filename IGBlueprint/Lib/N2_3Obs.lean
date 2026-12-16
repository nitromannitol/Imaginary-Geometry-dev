import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.CurveBorel

/-!
# Node 2.3: codes of the observations

* `ae_path_coupled`: under the coupled law, the path of the stage is the measurable
  `Curve.ofRaw (raw ·)` of `PathMeasurable` (the stage is generated, hence good).
* `optCode`, `optDec`: `Option α` (with the σ-algebra `optionSigma`) is coded into `Bool × α`,
  both maps measurable, `optDec ∘ optCode = id`.
* `wcode`, `wdec`: a window is coded by the rational disks it contains, `ℚ × ℚ × ℚ → Bool`; both
  maps are measurable for the hitting σ-algebra `windowSigma`, and `wdec ∘ wcode = id`.
* `measurableSet_subset_window`: for a compact `K`, the windows containing `K` form a measurable set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_3

open IGBlueprint

/-! ### The path -/

/-- **Under the coupled law the path is the measurable read-out of `PathMeasurable`.** -/
theorem ae_path_coupled {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) :
    ∀ᵐ x ∂coupled q w, x.1.path = Curve.ofRaw (PathMeasurable.raw x.1) := by
  have hμ : IsCoupledLaw q w (coupled q w) := Classical.epsilon_spec (exists_isCoupledLaw hq hw)
  obtain ⟨e, X, h, F, B, hP, hXm, hC, hr, hμe⟩ := isCoupledLaw_data hμ
  have hφ : Measurable fun ω => (X ω, h ω) := hXm.prodMk hC.2.1
  have hG : ∀ᵐ x ∂coupled q w, x.1 ∈ PathMeasurable.good := by
    rw [hμe]
    refine (ae_map_iff (p := fun x : Stage × HField => x.1 ∈ PathMeasurable.good) hφ.aemeasurable
      (measurable_fst PathMeasurable.measurableSet_good)).2 ?_
    filter_upwards [hr] with ω hω
    exact PathMeasurable.good_of_generated hω.2.1
  filter_upwards [hG] with x hx
  exact PathMeasurable.path_eq_raw hx

/-! ### Options -/

section Opt

variable {α : Type} [MeasurableSpace α] [Inhabited α]

/-- The code of an option. -/
def optCode : Option α → Bool × α
  | none => (false, default)
  | some a => (true, a)

/-- The option of a code. -/
def optDec (y : Bool × α) : Option α := if y.1 then some y.2 else none

theorem optDec_optCode (o : Option α) : optDec (optCode o) = o := by
  cases o <;> rfl

theorem measurableSet_none_opt : MeasurableSet ({none} : Set (Option α)) :=
  MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)

theorem measurableSet_some_image {A : Set α} (hA : MeasurableSet A) :
    MeasurableSet (some '' A : Set (Option α)) :=
  MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨A, hA, rfl⟩)

theorem measurable_optCode : Measurable (optCode (α := α)) := by
  intro B hB
  have e : optCode ⁻¹' B = (if (false, (default : α)) ∈ B then {none} else ∅) ∪
      some '' {a | (true, a) ∈ B} := by
    ext o
    cases o with
    | none => by_cases h : (false, (default : α)) ∈ B <;> simp [optCode, h]
    | some a => by_cases h : (false, (default : α)) ∈ B <;> simp [optCode, h]
  rw [e]
  refine MeasurableSet.union ?_ (measurableSet_some_image (measurable_prodMk_left hB))
  split_ifs
  · exact measurableSet_none_opt
  · exact MeasurableSet.empty

theorem measurable_optDec : Measurable (optDec (α := α)) := by
  refine measurable_generateFrom ?_
  rintro t (rfl | ⟨A, hA, rfl⟩)
  · have e : optDec ⁻¹' ({none} : Set (Option α)) = {y : Bool × α | y.1 = false} := by
      ext y
      rcases y with ⟨b, a⟩
      cases b <;> simp [optDec]
    rw [e]
    exact measurable_fst (measurableSet_singleton false)
  · have e : optDec ⁻¹' (some '' A) = {y : Bool × α | y.1 = true} ∩ Prod.snd ⁻¹' A := by
      ext y
      rcases y with ⟨b, a⟩
      cases b <;> simp [optDec]
    rw [e]
    exact (measurable_fst (measurableSet_singleton true)).inter (measurable_snd hA)

end Opt

/-! ### Windows -/

/-- Indices of rational disks: real and imaginary part of the centre, radius. -/
abbrev DiskIdx : Type := ℚ × ℚ × ℚ

/-- The centre of a rational disk. -/
def dCenter (i : DiskIdx) : ℂ := ((i.1 : ℝ) : ℂ) + ((i.2.1 : ℝ) : ℂ) * Complex.I

/-- The open rational disk. -/
def dBall (i : DiskIdx) : Set ℂ := ball (dCenter i) (i.2.2 : ℝ)

/-- The closed rational disk. -/
def dCBall (i : DiskIdx) : Set ℂ := closedBall (dCenter i) (i.2.2 : ℝ)

theorem exists_dBall {z : ℂ} {ε : ℝ} (hε : 0 < ε) :
    ∃ i : DiskIdx, z ∈ dBall i ∧ dCBall i ⊆ ball z ε := by
  obtain ⟨a, ha⟩ := exists_rat_btwn (show z.re - ε / 8 < z.re + ε / 8 by linarith)
  obtain ⟨b, hb⟩ := exists_rat_btwn (show z.im - ε / 8 < z.im + ε / 8 by linarith)
  obtain ⟨r, hr⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  have hd : dist (dCenter (a, b, r)) z < ε / 4 := by
    rw [Complex.dist_eq]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [dCenter, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.add_im,
      Complex.mul_im]
    have h1 : |(a : ℝ) + ((b : ℝ) * 0 - 0 * 1) - z.re| < ε / 8 := by
      rw [abs_lt]; constructor <;> linarith [ha.1, ha.2]
    have h2 : |0 + ((b : ℝ) * 1 + 0 * 0) - z.im| < ε / 8 := by
      rw [abs_lt]; constructor <;> linarith [hb.1, hb.2]
    linarith
  refine ⟨(a, b, r), ?_, fun y hy => ?_⟩
  · show z ∈ ball (dCenter (a, b, r)) ((r : ℚ) : ℝ)
    rw [mem_ball, dist_comm]
    linarith [hr.1]
  · have hy' : dist y (dCenter (a, b, r)) ≤ (r : ℝ) := hy
    rw [mem_ball]
    linarith [dist_triangle y (dCenter (a, b, r)) z, hr.2]

/-- The code of a window: the rational disks it contains. -/
def wcode (V : Window) : DiskIdx → Bool := fun i => decide (dBall i ⊆ V)

/-- The window of a code: the union of the coded disks. -/
def wdec (c : DiskIdx → Bool) : Window :=
  ⟨⋃ i, ⋃ (_ : c i = true), dBall i,
    isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_ball⟩

theorem wdec_wcode (V : Window) : wdec (wcode V) = V := by
  ext z
  simp only [wdec, TopologicalSpace.Opens.mem_mk, mem_iUnion, wcode, decide_eq_true_eq,
    exists_prop, SetLike.mem_coe]
  constructor
  · rintro ⟨i, hi, hz⟩
    exact hi hz
  · intro hz
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 V.isOpen z hz
    obtain ⟨i, hzi, hi⟩ := exists_dBall (z := z) hε
    exact ⟨i, fun y hy => hsub (hi (ball_subset_closedBall hy)), hzi⟩

theorem measurableSet_window_hit {U : Set ℂ} (hU : IsOpen U) :
    MeasurableSet {V : Window | (U \ points V).Nonempty} :=
  MeasurableSpace.measurableSet_generateFrom ⟨U, hU, rfl⟩

theorem measurableSet_window_sub {U : Set ℂ} (hU : IsOpen U) :
    MeasurableSet {V : Window | U ⊆ points V} := by
  have e : {V : Window | U ⊆ points V} = {V : Window | (U \ points V).Nonempty}ᶜ := by
    ext V
    simp [Set.diff_eq_empty, Set.not_nonempty_iff_eq_empty]
  rw [e]
  exact (measurableSet_window_hit hU).compl

theorem measurable_wcode : Measurable wcode := by
  refine measurable_pi_iff.2 fun i => measurable_to_countable' fun b => ?_
  have e : (fun V : Window => wcode V i) ⁻¹' {b} =
      if b then {V | dBall i ⊆ points V} else {V | dBall i ⊆ points V}ᶜ := by
    ext V
    cases b <;> simp [wcode, points]
  rw [e]
  split_ifs
  · exact measurableSet_window_sub isOpen_ball
  · exact (measurableSet_window_sub isOpen_ball).compl

theorem measurableSet_cover (K : Set ℂ) (F : Finset DiskIdx) :
    MeasurableSet {c : DiskIdx → Bool | K ⊆ ⋃ i ∈ F, ⋃ (_ : c i = true), dBall i} := by
  have e : {c : DiskIdx → Bool | K ⊆ ⋃ i ∈ F, ⋃ (_ : c i = true), dBall i} =
      (fun c (i : F) => c i) ⁻¹' {r : F → Bool | K ⊆ ⋃ i : F, ⋃ (_ : r i = true), dBall i} := by
    ext c
    simp only [mem_setOf_eq, mem_preimage]
    constructor
    · intro h z hz
      obtain ⟨i, hi, hz'⟩ := mem_iUnion₂.1 (h hz)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hz'⟩
    · intro h z hz
      obtain ⟨i, hz'⟩ := mem_iUnion.1 (h hz)
      exact mem_iUnion₂.2 ⟨i.1, i.2, hz'⟩
  rw [e]
  exact (measurable_pi_iff.2 fun i => measurable_pi_apply _) (Set.to_countable _).measurableSet

theorem measurable_wdec : Measurable wdec := by
  refine measurable_generateFrom ?_
  rintro _ ⟨U, hU, rfl⟩
  set J : Set DiskIdx := {j | dCBall j ⊆ U}
  have e : wdec ⁻¹' {V : Window | (U \ points V).Nonempty} =
      (⋂ j ∈ J, ⋃ F : Finset DiskIdx,
        {c : DiskIdx → Bool | dCBall j ⊆ ⋃ i ∈ F, ⋃ (_ : c i = true), dBall i})ᶜ := by
    ext c
    simp only [mem_preimage, mem_setOf_eq, mem_compl_iff, mem_iInter, mem_iUnion]
    rw [← not_iff_not, not_not, Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty]
    constructor
    · intro hsub j hj
      have hcpt : IsCompact (dCBall j) := isCompact_closedBall _ _
      obtain ⟨t, ht⟩ := hcpt.elim_finite_subcover (fun i : DiskIdx => ⋃ (_ : c i = true), dBall i)
        (fun i => isOpen_iUnion fun _ => isOpen_ball) (hj.trans hsub)
      exact ⟨t, ht⟩
    · intro h z hz
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU z hz
      obtain ⟨j, hzj, hj⟩ := exists_dBall (z := z) hε
      obtain ⟨F, hF⟩ := h j (hj.trans hsub)
      obtain ⟨i, -, hz'⟩ := mem_iUnion₂.1 (hF (ball_subset_closedBall hzj))
      show z ∈ (⋃ i, ⋃ (_ : c i = true), dBall i)
      exact mem_iUnion.2 ⟨i, hz'⟩
  rw [e]
  refine MeasurableSet.compl ?_
  exact MeasurableSet.biInter (Set.to_countable _) fun j _ =>
    MeasurableSet.iUnion fun F => measurableSet_cover _ F

/-- **Windows containing a compact set** form a measurable set. -/
theorem measurableSet_subset_window {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet {V : Window | K ⊆ points V} := by
  have e : {V : Window | K ⊆ points V} =
      ⋃ m : ℕ, {V : Window | thickening (1 / ((m : ℝ) + 1)) K ⊆ points V} := by
    ext V
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro hKV
      obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open V.isOpen hKV
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      exact ⟨m, (thickening_mono hm.le K).trans hsub⟩
    · rintro ⟨m, hm⟩
      exact (self_subset_thickening (by positivity) K).trans hm
  rw [e]
  exact MeasurableSet.iUnion fun m => measurableSet_window_sub isOpen_thickening

end IGBlueprint.Lib.N2_3
