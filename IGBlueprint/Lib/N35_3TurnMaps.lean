import IGBlueprint.Lib.N35_3TurnField
import IGBlueprint.Lib.RadTransfer
import IGBlueprint.Lib.N27_1CapChart

/-!
# Node 35.3: the radial word seen after a rotation

`Splits a a' c σ`: the word `a` is the word `a'` turned through `c`, where every mark `j` of `a'`
may be split into the marks `i` of `a` with `σ i = j`.  `turnRadial` turns a radial path in the
same way, and `mean_turn35` gives the relation between the means of the two fields.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N35_3

/-- `a` is `a'` turned through `c`, with the marks of `a'` split along `σ`. -/
structure Splits (a a' : CircleWord) (c : ℝ) (σ : a.Idx → a'.Idx) : Prop where
  start : a.w = a'.w + c
  mono : Monotone σ
  gap : ∀ i, a.gap i = a'.gap (σ i)
  weight : ∀ j, a'.ρ j = ∑ i, if σ i = j then a.ρ i else 0

/-- The same path with the driver turned through `c` and the marks indexed by `a`. -/
def turnCore (a a' : CircleWord) (c : ℝ) (σ : a.Idx → a'.Idx) (r : Radial) : Radial :=
  ⟨fun t => r.W t + c,
    fun i t => if h : i < a.data.length then
      r.V (σ ⟨i,h⟩).val t + (c + a'.offset (σ ⟨i,h⟩) - a.offset ⟨i,h⟩) else 0, r.life⟩

/-- `turnCore` on the continuous paths, so that it is measurable everywhere. -/
def turnRadial (a a' : CircleWord) (c : ℝ) (σ : a.Idx → a'.Idx) (r : Radial) : Radial :=
  if r ∈ RadTransfer.Cont then turnCore a a' c σ r else default

theorem turnRadial_eq (a a' : CircleWord) (c : ℝ) (σ : a.Idx → a'.Idx) {r : Radial}
    (hr : r ∈ RadTransfer.Cont) : turnRadial a a' c σ r = turnCore a a' c σ r := ite_eq_left hr

theorem turnCore_cont (a a' : CircleWord) (c : ℝ) (σ : a.Idx → a'.Idx) {r : Radial}
    (hr : r ∈ RadTransfer.Cont) : turnCore a a' c σ r ∈ RadTransfer.Cont := by
  refine ⟨hr.1.add continuous_const, fun i => ?_⟩
  by_cases h : i < a.data.length
  · have h2 : (turnCore a a' c σ r).V i =
        fun t => r.V (σ ⟨i,h⟩).val t + (c + a'.offset (σ ⟨i,h⟩) - a.offset ⟨i,h⟩) := by
      funext t
      exact dite_eq_left h
    rw [h2]
    exact (hr.2 _).add continuous_const
  · have h2 : (turnCore a a' c σ r).V i = fun _ => 0 := by
      funext t
      exact dite_eq_right h
    rw [h2]
    exact continuous_const

theorem measurable_turnRadial (a a' : CircleWord) (c : ℝ) (σ : a.Idx → a'.Idx) :
    Measurable (turnRadial a a' c σ) := by
  have hobs := RadTransfer.measurable_obs
  have hW : Measurable fun r : Radial => r.W := measurable_fst.comp hobs
  have hV : Measurable fun r : Radial => r.V := measurable_fst.comp (measurable_snd.comp hobs)
  have hl : Measurable fun r : Radial => r.life :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hobs))
  have hVi (i : ℕ) (t : ℝ≥0) : Measurable fun r : Radial => r.V i t :=
    (measurable_pi_apply t).comp ((measurable_pi_apply i).comp hV)
  have hcoreW : Measurable fun r : Radial => (turnCore a a' c σ r).W :=
    Measurable.of_eval fun t => ((measurable_pi_apply t).comp hW).add_const c
  have hcoreV : Measurable fun r : Radial => (turnCore a a' c σ r).V := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun t => ?_
    by_cases h : i < a.data.length
    · have h2 : (fun r : Radial => (turnCore a a' c σ r).V i t) =
          fun r => r.V (σ ⟨i,h⟩).val t + (c + a'.offset (σ ⟨i,h⟩) - a.offset ⟨i,h⟩) := by
        funext r
        exact dite_eq_left h
      rw [h2]
      exact (hVi _ t).add_const _
    · have h2 : (fun r : Radial => (turnCore a a' c σ r).V i t) = fun _ => 0 := by
        funext r
        exact dite_eq_right h
      rw [h2]
      exact measurable_const
  have hset := RadTransfer.measurableSet_cont
  refine measurable_comap_iff.2 ?_
  have key : (fun r : Radial => (r.W,r.V,r.life,decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))) ∘
        turnRadial a a' c σ =
      fun r => if r ∈ RadTransfer.Cont then
        ((turnCore a a' c σ r).W,(turnCore a a' c σ r).V,(turnCore a a' c σ r).life,true)
      else ((default : Radial).W,(default : Radial).V,(default : Radial).life,
        decide (Continuous (default : Radial).W ∧ ∀ i, Continuous ((default : Radial).V i))) := by
    funext r
    by_cases h : r ∈ RadTransfer.Cont
    · have h2 := turnCore_cont a a' c σ h
      have h3 : decide (Continuous (turnCore a a' c σ r).W ∧
          ∀ i, Continuous ((turnCore a a' c σ r).V i)) = true := decide_eq_true h2
      rw [Function.comp_apply, turnRadial_eq a a' c σ h, h3, ite_eq_left h]
    · rw [Function.comp_apply, ite_eq_right h]
      unfold turnRadial
      rw [ite_eq_right h]
  rw [key]
  exact Measurable.ite hset (hcoreW.prodMk (hcoreV.prodMk (hl.prodMk measurable_const)))
    measurable_const

theorem measurable_rotField (c κ : ℝ) : Measurable (rotField c κ) := by
  refine N27_1.measurable_pullAdd_fixed (V := dWin) (W := dWin)
    (differentiable_id.const_mul _).differentiableOn ?_ ?_ continuousOn_const
  · intro a _ b _ h
    have h2 := congrArg (fun z => cis c*z) h
    simpa only [id, cis_mul_neg] using h2
  · exact fun z hz => mem_dWin.2 (rot_mem (mem_dWin.1 hz))

/-! ### The mean -/

theorem Splits.sum {a a' : CircleWord} {c : ℝ} {σ : a.Idx → a'.Idx} (h : Splits a a' c σ)
    (f : a'.Idx → ℝ) : ∑ j, a'.ρ j*f j = ∑ i, a.ρ i*f (σ i) := by
  have h1 : ∀ j, a'.ρ j*f j = ∑ i, if σ i = j then a.ρ i*f j else 0 := fun j => by
    rw [h.weight j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h2 : σ i = j
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2, zero_mul]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (σ i) (fun j _ hj => ite_eq_right fun h2 => hj h2.symm)
    fun h2 => absurd (Finset.mem_univ _) h2]
  exact ite_eq_left rfl

theorem Splits.total {a a' : CircleWord} {c : ℝ} {σ : a.Idx → a'.Idx} (h : Splits a a' c σ) :
    a'.total = a.total := by
  have h1 := h.sum fun _ => 1
  simp only [mul_one] at h1
  exact h1

theorem Splits.mark {a a' : CircleWord} {c : ℝ} {σ : a.Idx → a'.Idx} (h : Splits a a' c σ)
    (i : a.Idx) : cis (-a.v i) = cis (-c)*cis (-a'.v (σ i)) := by
  have h1 := h.gap i
  have h2 := h.start
  unfold CircleWord.gap CircleWord.offset at h1
  have h3 : -a.v i = -c + -a'.v (σ i) + 2*π*((a.turns i - a'.turns (σ i) : ℤ) : ℝ) := by
    push_cast
    linarith
  rw [h3, N21_1.cis_add, N21_1.cis_add, N21_1.cis_int, mul_one]

/-- The part of the mean which depends on the point. -/
def arcSum (a : CircleWord) (K : ℝ) (z : ℂ) : ℝ :=
  2/Real.sqrt K*(1-z*cis (-a.w)).arg + ∑ i, a.ρ i*(1/Real.sqrt K*(1-z*cis (-a.v i)).arg)

theorem harmonic_arcSum (a : CircleWord) (K C : ℝ) (z : ℂ) :
    a.harmonic K C z = C + a.harmonic K 0 0 - arcSum a K z := by
  have h1 : ∀ i, a.ρ i/Real.sqrt K*(1-z*cis (-a.v i)).arg =
      a.ρ i*(1/Real.sqrt K*(1-z*cis (-a.v i)).arg) := fun i => by ring
  unfold CircleWord.harmonic arcSum
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  simp only [zero_mul, sub_zero, Complex.arg_one, mul_zero, Finset.sum_const_zero]
  ring

theorem Splits.arcSum {a a' : CircleWord} {c : ℝ} {σ : a.Idx → a'.Idx} (h : Splits a a' c σ)
    (K : ℝ) (z : ℂ) : arcSum a K z = N35_3.arcSum a' K (cis (-c)*z) := by
  have h1 : cis (-a.w) = cis (-c)*cis (-a'.w) := by
    rw [← N21_1.cis_add, h.start]
    congr 1
    ring
  have h2 := h.sum fun j => 1/Real.sqrt K*(1-cis (-c)*z*cis (-a'.v j)).arg
  unfold N35_3.arcSum
  rw [h2, h1, show z*(cis (-c)*cis (-a'.w)) = cis (-c)*z*cis (-a'.w) by ring]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.mark i, show z*(cis (-c)*cis (-a'.v (σ i))) = cis (-c)*z*cis (-a'.v (σ i)) by ring]

theorem targetArgument_back {e : ℝ} (he : e ≠ 0) {u : ℂ} (hu : u ∈ H) :
    targetArgument e (backChart e u) = turnC u e := by
  unfold targetArgument turnC
  rw [arg_back he hu]
  rcases lt_or_gt_of_ne he with h | h
  · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le)]
    ring
  · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h]
    ring

/-- The means of the two fields on the disk. -/
theorem mean_turn35 {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {e : ℝ} (he : e ≠ 0)
    {u : ℂ} (hu : u ∈ H)
    {σ : (w.circular K u).Idx → ((w.retarget K e).circular K (backChart e u)).Idx}
    (hs : Splits (w.circular K u) ((w.retarget K e).circular K (backChart e u)) (turnC u e) σ)
    (z : ℂ) :
    (w.circular K u).harmonic K (w.diskConstant K u) z =
      ((w.retarget K e).circular K (backChart e u)).harmonic K
        ((w.retarget K e).diskConstant K (backChart e u)) (cis (-turnC u e)*z) +
          chi K*turnC u e := by
  have h1 := mean_retarget hw hK he (backChart e u) (backChart_mem he hu)
  rw [out_back he hu, targetArgument_back he hu] at h1
  rw [harmonic_arcSum, harmonic_arcSum _ _ _ (cis (-turnC u e)*z), hs.arcSum]
  unfold Word.diskConstant
  dsimp only
  linear_combination h1

end IGBlueprint.Lib.N35_3
