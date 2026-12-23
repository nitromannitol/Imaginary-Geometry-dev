import IGBlueprint.Lib.N40_4FinInv
import IGBlueprint.Lib.N40_4FinRd

/-!
# Node 40.4: the time at which a line comes to a point is a Borel function

`exists_time`: for a family of proper lines `f x` with Borel values at the rational times there is a Borel function `τ` with
`τ x = s` if `f x s = w`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)

/-- The line comes near to `w` at rational times up to `a`. -/
def Near (g : ℚ → ℂ) (w : ℂ) (a : ℚ) : Prop := ∀ m : ℕ, ∃ q : ℚ, q ≤ a ∧ dist (g q) w < 1 / ((m:ℝ) + 1)

theorem near_iff {f : ℝ → ℂ} (hf : ProperLine f) {w : ℂ} {s : ℝ} (hs : f s = w) (a : ℚ) : Near (fun q => f q) w a ↔ s ≤ a := by
  constructor
  · intro h
    choose q h1 h2 using h
    have h3 : Tendsto (fun m => f (q m)) atTop (𝓝 w) :=
      tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun m => (h2 m).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    -- the times are bounded below
    obtain ⟨A, hA⟩ := eventually_atBot.1 (hf.lo.eventually_lt_atBot (w.re - 1))
    have h4 : ∀ᶠ m in atTop, (q m : ℝ) ∈ Icc A a := by
      have h5 : ∀ᶠ m in atTop, w.re - 1 < (f (q m)).re :=
        ((Complex.continuous_re.tendsto w).comp h3).eventually_const_lt (by linarith)
      filter_upwards [h5] with m hm
      refine ⟨?_, by exact_mod_cast h1 m⟩
      by_contra h'
      exact absurd (hA _ (not_le.1 h').le) (not_lt.2 hm.le)
    obtain ⟨t, ht, φ, hφ, hl⟩ := isCompact_Icc.tendsto_subseq' h4.frequently
    have h6 : f t = w := tendsto_nhds_unique ((hf.cont.tendsto t).comp hl) (h3.comp hφ.tendsto_atTop)
    rw [hf.inj (hs.trans h6.symm)]; exact ht.2
  · intro h m
    have hpos : (0:ℝ) < 1 / ((m:ℝ) + 1) := by positivity
    obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 hf.cont.continuousAt _ hpos
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s - δ < s by linarith)
    refine ⟨q, by exact_mod_cast hq2.le.trans h, ?_⟩
    rw [← hs]
    exact h1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)

theorem exists_time {Ω : Type} [MeasurableSpace Ω] {g : Ω → ℚ → ℂ} (hg : ∀ q, Measurable fun x => g x q) (w : ℂ) :
    ∃ τ : Ω → ℝ, Measurable τ ∧ ∀ x (f : ℝ → ℂ), ProperLine f → (∀ q : ℚ, g x q = f q) → ∀ s, f s = w → τ x = s := by
  classical
  have hN (a : ℚ) : MeasurableSet {x | Near (g x) w a} := by
    have e : {x | Near (g x) w a} = ⋂ m : ℕ, ⋃ q : ℚ, ⋃ _ : q ≤ a, {x | dist (g x q) w < 1 / ((m:ℝ) + 1)} := by
      ext x; simp only [Near, mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    rw [e]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
      measurableSet_lt ((hg q).dist measurable_const) measurable_const
  let σ : Ω → EReal := fun x => ⨅ a : ℚ, if Near (g x) w a then ((a:ℝ) : EReal) else ⊤
  have hσ : Measurable σ := Measurable.iInf fun a => Measurable.ite (hN a) measurable_const measurable_const
  refine ⟨fun x => (σ x).toReal, measurable_ereal_toReal.comp hσ, fun x f hf he s hs => ?_⟩
  have hk : ∀ a : ℚ, Near (g x) w a ↔ s ≤ a := fun a => by
    rw [show g x = fun q : ℚ => f q from funext he]; exact near_iff hf hs a
  have h1 : σ x = (s : EReal) := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_) (le_iInf fun a => ?_)
    · obtain ⟨a, ha1, ha2⟩ := EReal.lt_iff_exists_rat_btwn.1 hc
      refine (iInf_le _ a).trans ?_
      rw [ite_eq_left ((hk a).2 (EReal.coe_lt_coe_iff.1 ha1).le)]; exact ha2.le
    · split_ifs with h
      · exact EReal.coe_le_coe_iff.2 ((hk a).1 h)
      · exact le_top
  show (σ x).toReal = s
  rw [h1, EReal.toReal_coe]

end IGBlueprint.Lib.N40_4Fin
