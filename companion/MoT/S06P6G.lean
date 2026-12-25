import IGBlueprint.Lib.N25_6TerminalLocalField
import MoT.S06P6F

/-!
# P6, part G: the level is reached, the place, and the field beyond the cut as a Borel function of the paths

`x = (b, a)` are the paths of the mixed field (`S03F5.exists_inverse`), `p = (m, α)` the observations at the cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P6

open Anc6 S03F3 S03F5 Sk06 S03F1 S04B2 S04L2

/-- The radial path and the modes of a mixed field. -/
abbrev Paths : Type := HalfPath × (ℕ → HalfPath)

/-- What is observed at the cut: `a_0(0)` and `(a_n(0))_{n ≥ 1}`. -/
abbrev Obs : Type := ℝ × (ℕ → ℝ)

/-! ## Radial part -/

/-- The level `r` is reached beyond the cut if and only if the path `fall c b` hits `-(r - m)`; the first place is the hitting time. -/
theorem level_iff {c m r : ℝ} (hm : m < r) {b : HalfPath} (h0 : b 0 = 0) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ x → f x = m + -c * x + b x.toNNReal) :
    ((∃ x : ℝ, 0 ≤ x ∧ r ≤ f x) ↔ fall c b ∈ Hits (r - m)) ∧
      (fall c b ∈ Hits (r - m) → sInf {x : ℝ | 0 ≤ x ∧ r ≤ f x} = hit (r - m) (fall c b)) := by
  have e : ∀ t : ℝ≥0, f t = m - fall c b t := fun t => by
    rw [hf t t.coe_nonneg, Real.toNNReal_coe]
    show _ = m - (c * t - b t); ring
  have z : fall c b 0 = 0 := by show c * ((0 : ℝ≥0) : ℝ) - b 0 = 0; rw [h0]; simp
  have key : ∀ t : ℝ≥0, r ≤ f t → ∃ s ≤ t, fall c b s = -(r - m) := fun t ht => by
    have h1 : -(r - m) ∈ Icc (fall c b t) (fall c b 0) := by rw [e] at ht; rw [z]; constructor <;> linarith
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc' (zero_le (a := t)) (fall c b).continuous.continuousOn h1
    exact ⟨s, hs.2, hs'⟩
  have at' : fall c b ∈ Hits (r - m) → r ≤ f (hit (r - m) (fall c b)) := fun h => by rw [e, at_hit h]; linarith
  refine ⟨⟨fun ⟨x, hx, h⟩ => ?_, fun h => ⟨_, (hit (r - m) (fall c b)).coe_nonneg, at' h⟩⟩, fun h => IsLeast.csInf_eq ⟨⟨NNReal.coe_nonneg _, at' h⟩, fun x hx => ?_⟩⟩
  · lift x to ℝ≥0 using hx
    obtain ⟨s, -, hs⟩ := key x h
    exact ⟨s, hs⟩
  · obtain ⟨hx0, hx1⟩ := hx
    lift x to ℝ≥0 using hx0
    obtain ⟨s, hs, hs'⟩ := key x hx1
    exact NNReal.coe_le_coe.2 (le_trans (csInf_le (OrderBot.bddBelow _) hs') hs)

/-! ## The data beyond the cut, with the observations as variables -/

/-- The data of the field beyond the cut, seen from `l` before the hit. -/
def dataC (c r : ℝ) (l : ℝ≥0) (p : Obs × Paths) : RadData × ModeData :=
  withModes p.1.2 l (cutData c (r - p.1.1) p.2.1, p.2.2)

theorem measurable_cutData2 (c : ℝ) : Measurable fun q : ℝ × HalfPath => cutData c q.1 q.2 := by
  have hf : Measurable fun q : ℝ × HalfPath => fall c q.2 := (measurable_fall c).comp measurable_snd
  have h1 : Measurable fun q : ℝ × HalfPath => upBy q.1 (fall c q.2) :=
    ContinuousMap.measurable_iff_eval.2 fun t => ((ContinuousMap.measurable_eval t).comp hf).add measurable_fst
  have h2 : Measurable fun q : ℝ × HalfPath => hit q.1 (fall c q.2) := measurable_hit2.comp (measurable_fst.prodMk hf)
  refine (measurable_stopP.comp h1).prodMk (ContinuousMap.measurable_iff_eval.2 fun t => ?_)
  have h3 : Measurable fun q : ℝ × HalfPath => fall c q.2 (hit q.1 (fall c q.2) + t) :=
    (continuous_eval : Continuous fun p : HalfPath × ℝ≥0 => p.1 p.2).measurable.comp (hf.prodMk (h2.add_const t))
  exact h3.sub measurable_fst.neg

theorem measurable_modes2 {X : Type} [MeasurableSpace X] {A : X → ℕ → ℝ} {u : X → ℝ≥0} {a : X → ℕ → HalfPath} (hA : Measurable A) (hu : Measurable u)
    (ha : Measurable a) : Measurable fun x => cutModes (A x) (u x) (a x) := by
  have h0 : Measurable fun x => cutModes (fun _ => 0) (u x) (a x) := (measurable_cutModes fun _ => 0).comp (hu.prodMk ha)
  have h2 : ∀ n, Measurable fun x => cutModes (fun _ => 0) (u x) (a x) n := fun n => (measurable_pi_apply n).comp h0
  have h3 : ∀ n, Measurable fun x => A x n * Real.exp (-(((n + 1 : ℕ) : ℝ) * (u x : ℝ))) := fun n =>
    ((measurable_pi_apply n).comp hA).mul (((measurable_coe_nnreal_real.comp hu).const_mul _).neg.exp)
  have e : (fun x => cutModes (A x) (u x) (a x)) = fun x n =>
      (A x n * Real.exp (-(((n + 1 : ℕ) : ℝ) * (u x : ℝ))) + (cutModes (fun _ => 0) (u x) (a x) n).1, (cutModes (fun _ => 0) (u x) (a x) n).2) := by
    funext x n
    refine Prod.ext ?_ rfl
    simp [cutModes, cutMode]
  rw [e]
  exact measurable_pi_iff.2 fun n => ((h3 n).add (h2 n).fst).prodMk (h2 n).snd

theorem measurable_with2 {X : Type} [MeasurableSpace X] {A : X → ℕ → ℝ} {R : X → RadData} {a : X → ℕ → HalfPath} (l : ℝ≥0) (hA : Measurable A)
    (hR : Measurable R) (ha : Measurable a) : Measurable fun x => withModes (A x) l (R x, a x) := by
  have h1 : Measurable fun x => (R x).1.1 - l := (hR.fst.fst).sub_const l
  exact hR.prodMk (measurable_modes2 hA h1 ha)

theorem measurable_cutObs {X : Type} [MeasurableSpace X] (c : ℝ) {m : X → ℝ} {b : X → HalfPath} (hm : Measurable m) (hb : Measurable b) :
    Measurable fun x => cutData c (m x) (b x) := by
  have h : Measurable fun x => (m x, b x) := hm.prodMk hb
  have h2 := (measurable_cutData2 c).comp h
  exact h2

theorem measurable_obsRad (r : ℝ) : Measurable fun p : Obs × Paths => r - p.1.1 := measurable_const.sub measurable_fst.fst

theorem measurable_path1 : Measurable fun p : Obs × Paths => p.2.1 := measurable_snd.fst

theorem measurable_obsMode : Measurable fun p : Obs × Paths => p.1.2 := measurable_fst.snd

theorem measurable_dataC (c r : ℝ) (l : ℝ≥0) : Measurable (dataC c r l) :=
  measurable_with2 (A := fun p : Obs × Paths => p.1.2) (R := fun p : Obs × Paths => cutData c (r - p.1.1) p.2.1) (a := fun p : Obs × Paths => p.2.2) l
    measurable_obsMode (measurable_cutObs c (measurable_obsRad r) measurable_path1) measurable_snd.snd

/-! ## Windows -/

theorem points_far (l : ℝ) : points (farStrip l) = {z | z ∈ stripArea ∧ -l < z.re} := by
  have h : IsOpen {z : ℂ | z ∈ stripArea ∧ -l < z.re} := by
    have h1 : IsOpen stripArea := by rw [← S03F5.points_strip]; exact quantumStrip.isOpen
    exact h1.inter (isOpen_lt continuous_const Complex.continuous_re)
  exact h.interior_eq

theorem far_le (l : ℝ) : farStrip l ≤ quantumStrip := by
  show points (farStrip l) ⊆ points quantumStrip
  rw [points_far, S03F5.points_strip]; exact fun z hz => hz.1

theorem conf_far {l D : ℝ} (h : l ≤ D) : Conf (fun z : ℂ => z + D) (farStrip l) rightStrip := by
  refine ⟨by fun_prop, fun z _ w _ hzw => add_right_cancel hzw, fun z hz => ?_⟩
  rw [points_far] at hz
  show z + D ∈ points rightStrip
  rw [points_right]
  refine ⟨⟨by simpa using hz.1.1, by simpa using hz.1.2⟩, ?_⟩
  have := hz.2
  simp only [Complex.add_re, Complex.ofReal_re]; linarith

theorem farPart_restrict {l D : ℝ} (h : l ≤ D) (H : Fld quantumStrip) :
    farPart l D (restrictField rightStrip H) = restrictField (farStrip l) (slide D H) := by
  have hc := conf_far h
  have h1 : farPart l D (restrictField rightStrip H) = S03F1.comp (farStrip l) (fun z => z + D) H :=
    Lib.N25_6.pullAdd_restrict_domain right_le hc.diff hc.inj hc.maps continuousOn_const H
  rw [h1, ← Lib.N21_2.pullAdd_id_restrict (far_le l)]
  have h2 := Lib.N4_6FieldCompose.pullAdd_comp (U := quantumStrip) (V := quantumStrip) (W := farStrip l) (f := fun z : ℂ => z + D) (g := id)
    (a := fun _ => (0 : ℝ)) (b := fun _ => (0 : ℝ)) (by fun_prop) (fun z _ w _ hzw => add_right_cancel hzw) (S06O2.points_shift D) continuousOn_const
    differentiableOn_id (injOn_id _) (show MapsTo id (points (farStrip l)) (points quantumStrip) from far_le l) continuousOn_const H
  refine Eq.trans ?_ h2.symm
  show pullAdd _ _ _ _ = pullAdd _ _ _ _
  congr 1; funext z; simp

/-! ## The field beyond the cut -/

/-- The values of the field from its data. -/
def vals (r l : ℝ) (φ : Test (farStrip l)) (q : RadData × ModeData) : ℝ := valR r φ q.1 + valL l φ q.2

theorem measurable_vals (r l : ℝ) (φ : Test (farStrip l)) : Measurable (vals r l φ) :=
  ((measurable_valR r φ).comp measurable_fst).add ((measurable_valL l φ).comp measurable_snd)

theorem hitT {c a : ℝ} (b : HalfPath) : (cutData c a b).1.1 = hit a (fall c b) := hitZero_upBy a _

/-- **The field beyond the cut, recentered at the hit, on `x > -l`, is read from the data.** -/
theorem cut_vals {c r : ℝ} {l : ℝ≥0} {p : Obs × Paths} {G : Fld rightStrip} (hα : coefSize p.1.2 ≠ ⊤) (h : HalfSeries p.2.1 p.2.2 G)
    (hh : fall c p.2.1 ∈ Hits (r - p.1.1)) (hl : l ≤ (dataC c r l p).1.1.1) (φ : Test (farStrip l)) :
    farPart l ((dataC c r l p).1.1.1 : ℝ) (beyond p.1.1 (-c) p.1.2 G) φ = vals r l φ (dataC c r l p) := by
  obtain ⟨B, hB, hα'⟩ := slow_of_size hα
  have hT : ((dataC c r l p).1.1.1 : ℝ) = (((dataC c r l p).1.1.1 - l : ℝ≥0) : ℝ) + l := by rw [NNReal.coe_sub hl]; ring
  have h1 := (cut_sum (V := farStrip l) (points_far l).subset hT (m := p.1.1) (d := -c) hB hα' h φ).tsum_eq
  have h2 : ∫ z, (p.1.1 + -c * (z.re + ((dataC c r l p).1.1.1 : ℝ)) + p.2.1 (z.re + ((dataC c r l p).1.1.1 : ℝ)).toNNReal) * φ z = valR r φ (dataC c r l p).1 := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : φ z = 0
    · simp [hz]
    have hz1 := test_mem φ hz
    rw [points_far] at hz1
    have hl' : (l : ℝ) ≤ ((dataC c r l p).1.1.1 : ℝ) := NNReal.coe_le_coe.2 hl
    simp only
    congr 1
    exact radOf_cut rfl hh (by have := hz1.2; show -((dataC c r l p).1.1.1 : ℝ) ≤ _; linarith)
  rw [h2] at h1
  show _ = valR r φ _ + ∑' n, _
  exact (sub_eq_iff_eq_add'.1 h1.symm)

end MoT.S06P6
