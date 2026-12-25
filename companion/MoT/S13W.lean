import MoT.S13WD

/-!
# 13.W: continuity of the wedges at the critical weight (`15-critical.tex` 160 to 179)

All weights are taken on one sample space (`firstHit`, the same Brownian motions, the same lateral field).
For every sequence `W → k/2` a subsequence is so fast that almost surely the place at which the left length is one converges, and then the fields
converge on every test (`ae_tendsto`, S13WD).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13W

open MoT.Anc

variable {γ : ℝ}

/-- The mean of a function of finitely many tests under the unit chart law, read on the sample space. -/
theorem integral_unit (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : γ ^ 2 / 2 ≤ W) {n : ℕ} (φ : Fin n → HTest)
    (f : BoundedContinuousFunction (Fin n → ℝ) ℝ) :
    AEStronglyMeasurable (fun p => f fun i => unitChart γ (.len .left) (fieldAt' γ W p) (φ i)) (fieldSample hWin latH) ∧
    ∫ h, f (fun i => h (φ i)) ∂unitWedge γ W (.len .left) =
      ∫ p, f (fun i => unitChart γ (.len .left) (fieldAt' γ W p) (φ i)) ∂fieldSample hWin latH := by
  have h1 := (S05M4.thick_gauge hγ W (.len .left) hW).1
  have h2 := aemeasurable_fieldAt γ W
  have hg : Measurable fun h : HField => f fun i => h (φ i) :=
    f.continuous.measurable.comp (measurable_pi_iff.2 fun i => Lib.N25_2.measurable_eval (φ i))
  have h3 : AEMeasurable (fun p => unitChart γ (.len .left) (fieldAt' γ W p)) (fieldSample hWin latH) := h1.comp_aemeasurable h2
  refine ⟨(hg.comp_aemeasurable h3).aestronglyMeasurable, ?_⟩
  have e : unitWedge γ W (.len .left) = (fieldSample hWin latH).map fun p => unitChart γ (.len .left) (fieldAt' γ W p) :=
    AEMeasurable.map_map_of_aemeasurable h1 h2
  rw [e, integral_map h3 hg.aestronglyMeasurable]

/-- **13.W** (`15-critical.tex` 160 to 179: "Use `w ↓ k/2` ... Apply the continuity established after (4.3) to the surface laws in first-hit
charts. This includes convergence of lengths through the root, so applies also in the same length charts"). As `W` decreases to `k/2`, the wedge
`W_W` in the chart in which the left length of `[-1, 0]` is one converges in law, on finitely many test functions, to the critical wedge in the
same chart. The chart is a random variable. -/
theorem wedge_continuity {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (∀ W, γ ^ 2 / 2 ≤ W → AEMeasurable (unitChart γ (.len .left)) (thickField γ W)) ∧
    ∀ (n : ℕ) (φ : Fin n → HTest) (f : BoundedContinuousFunction (Fin n → ℝ) ℝ),
      Tendsto (fun W => ∫ h, f (fun i => h (φ i)) ∂unitWedge γ W (.len .left)) (𝓝[≥] (γ ^ 2 / 2))
        (𝓝 (∫ h, f (fun i => h (φ i)) ∂unitWedge γ (γ ^ 2 / 2) (.len .left))) := by
  refine ⟨fun W hW => (S05M4.thick_gauge hγ W (.len .left) hW).1, fun n φ f => ?_⟩
  have hγ0 := hγ.1
  obtain ⟨θ, hθ, hmean⟩ := tail_mean hγ
  have hN : ∀ k : ℕ, ∃ N : ℕ, k ≤ N ∧ θ N ≤ ((1 : ℝ≥0∞) / 2) ^ k := fun k =>
    ((eventually_ge_atTop k).and (hθ.eventually_le_const (by
      exact pos_iff_ne_zero.2 (pow_ne_zero k (by simp))))).exists
  choose N hN1 hN2 using hN
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hge : ∀ᶠ m in atTop, γ ^ 2 / 2 ≤ ns m := hns.eventually self_mem_nhdsWithin
  have hdr : Tendsto (fun m => wedgeDrift γ (ns m)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun W => wedgeDrift γ W) (𝓝 (γ ^ 2 / 2)) (𝓝 (wedgeDrift γ (γ ^ 2 / 2))) := by
      have : Continuous fun W => wedgeDrift γ W := by unfold wedgeDrift; fun_prop
      exact this.tendsto _
    rw [show wedgeDrift γ (γ ^ 2 / 2) = 0 by unfold wedgeDrift; simp] at h1
    exact h1.comp (hns.mono_right nhdsWithin_le_nhds)
  have hms : ∀ k : ℕ, ∃ m : ℕ, γ ^ 2 / 2 ≤ ns m ∧ wedgeDrift γ (ns m) * (N k : ℝ) ≤ 1 / ((k : ℝ) + 1) ∧
      wedgeDrift γ (ns m) ≤ 1 / ((k : ℝ) + 1) := fun k => by
    have hp : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h2 : Tendsto (fun m => wedgeDrift γ (ns m) * (N k : ℝ)) atTop (𝓝 0) := by simpa using hdr.mul_const (N k : ℝ)
    exact (hge.and ((h2.eventually_le_const hp).and (hdr.eventually_le_const hp))).exists
  choose ms h1 h2 h3 using hms
  refine ⟨ms, ?_⟩
  have hd1 : ∀ k : ℕ, wedgeDrift γ (ns (ms k)) ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨div_nonneg (sub_nonneg.2 (h1 k)) hγ0.le, (h3 k).trans (by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  have hT : ∑' k, ∫⁻ p, tailSum γ (wedgeDrift γ (ns (ms k))) (N k) p ∂fieldSample hWin latH ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k => (hmean _ (hd1 k) (N k)).trans (hN2 k))
    rw [ENNReal.tsum_geometric]
    simp
  have hae := ae_tendsto hγ h1 hN1 h2 h3 hT
  rw [(integral_unit hγ le_rfl φ f).2]
  simp only [fun k => (integral_unit hγ (h1 k) φ f).2]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun k => (integral_unit hγ (h1 k) φ f).1) (integrable_const _)
    (fun k => ae_of_all _ fun p => f.norm_coe_le_norm _) ?_
  filter_upwards [hae] with p hp
  exact (f.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun i => hp (φ i))

end MoT.S13W
