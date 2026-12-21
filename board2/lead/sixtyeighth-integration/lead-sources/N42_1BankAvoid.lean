import IGBlueprint.Lib.N14_1Avoid
import IGBlueprint.Lib.N5_1Full
import IGBlueprint.Switches

/-! Every unmarked chart point with cumulative at least the avoidance
weight is excluded simultaneously on the actual closed-lifetime run.
The turn already inserts its genuine zero-position labels, so the
closed-horizon protected interval theorem applies without adding any
new random path or auxiliary stage. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1BankAvoid

open N14_1

/-- The literal angle turn has a zero-position label on each side. -/
theorem turn_zero_sites (c : SwitchState) (k θ : ℝ) (s : Side) :
    (0:ℝ)∈(c.turn k θ).sites s := by
  cases s
  · exact ⟨-((θ-c.last)*chi k/lam k),by simp [SwitchState.turn,Word.atSide,Side.select]⟩
  · exact ⟨(θ-c.last)*chi k/lam k,by simp [SwitchState.turn,Word.atSide,Side.select]⟩

/-- Countably many actual constant-reading rational intervals cover all
unmarked protected points. This bound holds at the lifetime as well. -/
theorem ae_protected {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ordered)
    (hzero : ∀ s, (0:ℝ)∈w.sites s) {e : Experiment} {X : e.space → Stage}
    (hR : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t:ℝ≥0∞)≤(X ω).life →
      ∀ s x, x∈s.ray → x∉w.marks → avoid k≤w.cum s |x| → (X ω).η t≠(x:ℂ) := by
  have hq (s : Side) (pq : ℚ×ℚ) : ∀ᵐ ω ∂e.law,
      (∃ r, OpenReading w s (Ioo (pq.1:ℝ) pq.2) r ∧ avoid k≤r) →
      ∀ t : ℝ≥0, (t:ℝ≥0∞)≤(X ω).life →
        ∀ x∈Ioo (pq.1:ℝ) pq.2,(X ω).η t≠(x:ℂ) := by
    by_cases h : ∃ r, OpenReading w s (Ioo (pq.1:ℝ) pq.2) r ∧ avoid k≤r
    · obtain ⟨r,hr,ha⟩ := h
      cases s with
      | left => exact (N5_1Full.runs_left hk hw hr ha (hzero .left) hR).mono fun _ h _=>h
      | right => exact (N5_1Full.runs_right hk hw hr ha (hzero .right) hR).mono fun _ h _=>h
    · exact ae_of_all _ fun _ he=>(h he).elim
  filter_upwards [ae_all_iff.2 (hq .left),ae_all_iff.2 (hq .right)] with ω hLeft hRight t ht s x hxs hxm hav
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.1
    ((eventually_cum_abs hw s hxs hxm).and ((isOpen_ray s).mem_nhds hxs))
  obtain ⟨p,hp1,hp2⟩ := exists_rat_btwn (show x-ε<x by linarith)
  obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn (show x<x+ε by linarith)
  have hsub : ∀ y∈Ioo (p:ℝ) q,dist y x<ε := fun y hy=>by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [hy.1,hy.2]
  have hOR : OpenReading w s (Ioo ((p,q).1:ℝ) (p,q).2) (w.cum s |x|) :=
    ⟨isOpen_Ioo,isConnected_Ioo (show (p:ℝ)<q by linarith),
      fun y hy=>(hball (hsub y hy)).2,fun y hy=>(hball (hsub y hy)).1⟩
  cases s with
  | left => exact hLeft (p,q) ⟨_,hOR,hav⟩ t ht x ⟨hp2,hq1⟩
  | right => exact hRight (p,q) ⟨_,hOR,hav⟩ t ht x ⟨hp2,hq1⟩

end IGBlueprint.Lib.N42_1BankAvoid

#print axioms IGBlueprint.Lib.N42_1BankAvoid.turn_zero_sites
#print axioms IGBlueprint.Lib.N42_1BankAvoid.ae_protected
