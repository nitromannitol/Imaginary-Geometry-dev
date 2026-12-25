import IGBlueprint.Lib.N8_2FinGerm2
import MoT.S11S4
import MoT.S11M2YD
import MoT.S11ZA2A

/-!
# 11.P2, part B: the scale of the zoom does not depend on the gauge radius

For a field whose length exists on radius `r₁` about the root (without the root), the scale read on a smaller radius `r` is the scale read on `r₁`, as soon
as it is below `r`. Almost every field of law `lawS` has the rule of the length off `-1` and `0`, so this holds at `-1` with `r₁ = 1` and at every
`u > 0` with `r₁ = u`, for one field and all `u` at once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11P

open MoT.Anc MoT.Sk11 S11ZA2

variable {γ w : ℝ} {σ : Test hWin}

/-- The length of `h` exists on radius `r` about the root, without the root. -/
def Ex (γ r : ℝ) (h : HField) : Prop :=
  QuantumZipper.IsVagueLimitOnR (Jw (Metric.ball 0 r)) (edgeSeq γ h) (edgeLen γ (Jw (Metric.ball 0 r)) h)

theorem size_two {h : HField} {r r₁ a : ℝ} (H : Ex γ r₁ h) (hr : r ≤ r₁) (ha : a < r) (s : Side) :
    (Gauge.len s).size γ (Metric.ball 0 r) h a = (Gauge.len s).size γ (Metric.ball 0 r₁) h a := by
  have hJ := open_Jw (D := Metric.ball (0 : ℂ) r) Metric.isOpen_ball
  have hs : Jw (Metric.ball (0 : ℂ) r) ⊆ Jw (Metric.ball (0 : ℂ) r₁) := fun x hx => ⟨hx.1, Metric.ball_subset_ball hr hx.2⟩
  have h1 := S03A2.Vg.restrict H hJ hs
  rw [size_eq, size_eq, (S03A2.edgeLen_spec h1).unique hJ h1, Measure.restrict_apply (measurableSet_bk s a)]
  congr 1
  refine inter_eq_left.2 fun x hx => ⟨bk_ne hx, ?_⟩
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  exact (bk_abs hx).trans_lt ha

theorem scale_two {h : HField} {r r₁ b : ℝ} (H : Ex γ r₁ h) (hr : r ≤ r₁) (hr1 : r < 1) (s : Side)
    (hb : zoomScale γ (.len s) r b h < r) : zoomScale γ (.len s) r₁ b h = zoomScale γ (.len s) r b h := by
  set m := ENNReal.ofReal (Real.exp (-(Gauge.len s).rate γ * b)) with hm
  set S := {a : ℝ | 0 < a ∧ ENNReal.ofReal a < ENNReal.ofReal r₁ ∧ (Gauge.len s).size γ (Metric.ball 0 r₁) h a = m} with hS
  set S' := {a : ℝ | 0 < a ∧ ENNReal.ofReal a < ENNReal.ofReal r ∧ (Gauge.len s).size γ (Metric.ball 0 r) h a = m} with hS'
  have e : zoomScale γ (.len s) r₁ b h = if S.Nonempty then sInf S else 1 := rfl
  have e' : zoomScale γ (.len s) r b h = if S'.Nonempty then sInf S' else 1 := rfl
  have hne' : S'.Nonempty := by
    by_contra hn
    rw [e', ite_eq_right hn] at hb
    linarith
  have hsub : S' ⊆ S := fun a ⟨h0, ha, hA⟩ => by
    have ha' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0.le).1 ha
    exact ⟨h0, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0.le).2 (ha'.trans_le hr), by rw [← size_two H hr ha']; exact hA⟩
  have hlow : ∀ a ∈ S, a < r → a ∈ S' := fun a ⟨h0, ha, hA⟩ har =>
    ⟨h0, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0.le).2 har, by rw [size_two H hr har]; exact hA⟩
  have hbd : BddBelow S := ⟨0, fun a ha => ha.1.le⟩
  have hbd' : BddBelow S' := ⟨0, fun a ha => ha.1.le⟩
  rw [e, e', ite_eq_left hne', ite_eq_left (hne'.mono hsub)]
  rw [e', ite_eq_left hne'] at hb
  refine le_antisymm (csInf_le_csInf hbd hne' hsub) (le_csInf (hne'.mono hsub) fun x hx => ?_)
  rcases lt_or_ge x r with hxr | hxr
  · exact csInf_le hbd' (hlow x hx hxr)
  · exact hb.le.trans hxr

/-- The rule of the length gives the length about every root which is far enough from the logarithms. -/
theorem ex_root {h : HField} (H : EdgeRule γ hWin offTwo h) (x r : ℝ) (hx : ∀ t : ℝ, t ≠ 0 → |t| < r → t + x ∈ offTwo) :
    Ex γ r (atRoot γ x h) := by
  have hJ := open_Jw (D := Metric.ball (0 : ℂ) r) Metric.isOpen_ball
  have h1 := (H (fun _ => 0) continuousOn_const hWin (fun z : ℂ => z + x) (Jw (Metric.ball 0 r)) (fun t => t + x)
    (S11S4.chart_add x hJ fun t ht => hx t ht.1 (by simpa using ht.2))).1
  rw [Lib.N25_2.regular_zero, add_zero] at h1
  exact h1

/-- Almost every field of law `lawS` has the rule of the length off `-1` and `0`. -/
theorem rule_lawS (hγ : γ ∈ Ioo 0 2) (h1 : ∫ z, σ z = 1) : ∀ᵐ h ∂lawS γ w σ, EdgeRule γ hWin offTwo h := by
  have hP : IsProbabilityMeasure (lawS γ w σ) := S11M2.prob_lawS h1
  have hg := S11S4.free_of_lawS (γ := γ) (w := w) (H := id) h1 hP ⟨aemeasurable_id, Measure.map_id⟩
  filter_upwards [S11S4.good_free hγ hg] with h H1
  have HH := (((H1.sub hγ S11S4.open_offTwo (subset_univ offTwo)).1).add hγ (S11S4.cont_mean (γ := γ) (w := w))).1
  simp only [neg_add_cancel_right] at HH
  exact HH.rule hγ

end MoT.S11P
