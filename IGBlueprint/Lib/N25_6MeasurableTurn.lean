import IGBlueprint.Lib.N25_6TerminalSecant
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Finset
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N5_3LiftDivide

/-- Read a real argument increment from sampled ratios. The arbitrary
values of the principal argument away from a valid path cause no
measurability difficulty. -/
def sampledTurn (V : ℝ→ℂ) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, Complex.arg (V ((j+1:ℕ)/(n:ℝ))/V ((j:ℝ)/(n:ℝ)))

theorem sampledTurn_eventually {V : ℝ→ℂ} {B : ℝ→ℝ}
    (hB : ContinuousOn B (Set.Icc 0 1))
    (hArg : ∀ t∈Set.Icc 0 1,ArgOf (B t) (V t)) :
    ∀ᶠ n : ℕ in atTop,sampledTurn V n=B 1-B 0 := by
  obtain ⟨ε,hε,hUC⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hB) (π/2) (by positivity)
  have hm : ∀ᶠ n : ℕ in atTop,1/(n:ℝ)<ε :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually_lt_const hε
  filter_upwards [eventually_ne_atTop 0,hm] with n hn hmesh
  have hn' : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
  let p (j : ℕ) : ℝ := j/(n:ℝ)
  have hp (j : ℕ) (hj : j≤n) : p j∈Set.Icc 0 1 := by
    refine ⟨by dsimp [p];positivity,?_⟩
    dsimp [p]
    exact (div_le_one hn').2 (by exact_mod_cast hj)
  have hinc (j : ℕ) (hj : j<n) :
      Complex.arg (V (p (j+1))/V (p j))=B (p (j+1))-B (p j) := by
    have hdist : dist (p (j+1)) (p j)<ε := by
      rw [Real.dist_eq]
      have h : p (j+1)-p j=1/(n:ℝ) := by
        simp [p,Nat.cast_add];ring
      rw [h,abs_of_nonneg (by positivity)]
      exact hmesh
    have hclose := hUC _ (hp _ hj) _ (hp _ hj.le) hdist
    rw [Real.dist_eq,abs_lt] at hclose
    exact argOf_eq_principal (argOf_quotient (hArg _ (hp _ hj)) (hArg _ (hp _ hj.le)))
      ⟨by linarith [hclose.1,Real.pi_pos],by linarith [hclose.2,Real.pi_pos]⟩
  unfold sampledTurn
  change (∑ j ∈ range n,Complex.arg (V (p (j+1))/V (p j)))=_
  rw [sum_congr rfl (fun j hj=>hinc j (mem_range.1 hj)),sum_range_sub (fun j=>B (p j))]
  simp [p,hn'.ne']

/-- A Borel real argument increment for a family of sampled paths. On
valid continuous lifted paths this agrees with the actual branch. -/
def readTurn (V : ℝ→ℂ) : ℝ := limUnder atTop (sampledTurn V)

theorem measurable_readTurn {Ω : Type} [MeasurableSpace Ω] {V : Ω→ℝ→ℂ}
    (hV : ∀ t,Measurable (fun ω=>V ω t)) :
    Measurable (fun ω=>readTurn (V ω)) := by
  unfold readTurn
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro n
  apply Measurable.stronglyMeasurable
  unfold sampledTurn
  exact Finset.measurable_sum _ (fun j _=>Complex.measurable_arg.comp
    ((hV _).div (hV _)))

theorem readTurn_eq {V : ℝ→ℂ} {B : ℝ→ℝ} (hB : ContinuousOn B (Set.Icc 0 1))
    (hArg : ∀ t∈Set.Icc 0 1,ArgOf (B t) (V t)) :
    readTurn V=B 1-B 0 := by
  apply Tendsto.limUnder_eq
  exact tendsto_const_nhds.congr' ((sampledTurn_eventually hB hArg).mono fun _ h=>h.symm)

/-- End point limit of any countable read of the actual real receiving
phase, with no choice of a random chart. -/
def readTerminal (a : ℕ→ℝ) : ℝ := limUnder atTop a

theorem measurable_readTerminal {Ω : Type} [MeasurableSpace Ω] {a : Ω→ℕ→ℝ}
    (ha : ∀ n,Measurable (fun ω=>a ω n)) :
    Measurable (fun ω=>readTerminal (a ω)) :=
  (StronglyMeasurable.limUnder fun n=>(ha n).stronglyMeasurable).measurable

end IGBlueprint.Lib.N25_6
