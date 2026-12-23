import IGBlueprint.Lib.N28_2P2EdgeCum
import IGBlueprint.Lib.N28_2P2Goal
import IGBlueprint.Lib.N27_4FinTests

/-!
# Node 28.2, piece P2g: the lines of a gate touch the real line only between the roots

`ae_visit`: a chord of a legal word visits real points only where the partial sum is below `avoid k`. `line_visit`:
the same for a flow line. `gate_goal : GateGoal`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer

namespace IGBlueprint.Lib.N28_2P2

open IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N42_1Fin InteractingSLE

/-- **The real points of a chord** of a legal word have partial sums below `avoid k`. -/
theorem ae_visit {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal k w, ∀ x : ℝ, x ≠ 0 → realPt x ∈ c.trace → ∃ s : Side, x ∈ s.ray ∧ w.cum s |x| < avoid k := by
  have hr := N5_2.ready_of_legal hw
  have hs := ae_strand hk hr fun s x hx => by
    have := hw.2 s _ (abs_nonneg x)
    unfold crit; linarith [hk.2]
  obtain ⟨G, hG, hmap, hae⟩ := N4_5ObservableMean.exists_stage_reader ⟨hk.1, hk.2.le⟩ hr
  have h1 : ∀ᵐ c ∂chordal k w, StrandOK k w (G c) :=
    ae_of_ae_map hG.aemeasurable (by rw [hmap]; exact hs)
  filter_upwards [hae, h1] with c h2 h3 x hx hmem
  rw [← h2.1, N9_2Path.trace_path h3.reg.gen] at hmem
  obtain ⟨u, hu, h4⟩ := hmem
  unfold Stage.fromTime at h4
  split_ifs at h4 with h5
  · have h6 : (G c).η (u / (1 - u)).toNNReal = (x : ℂ) := OnePoint.coe_injective h4
    obtain ⟨s, hs'⟩ := exists_side hx
    exact ⟨s, hs', (h3.visit _ (pos_iff_ne_zero.2 fun h8 => by
      rw [h8, h3.reg.gen.1.1] at h6
      exact hx (by exact_mod_cast h6.symm)) (by rw [h2.2.2.2.2.2.2 hw]; exact le_top) s x hs' h6).2⟩
  · rw [Stage.endPoint, ite_eq_left (h2.2.2.2.2.2.2 hw)] at h4
    exact absurd h4 (OnePoint.infty_ne_coe _)

/-- **The real points of a flow line** with a legal word. -/
theorem line_visit {k : ℝ} (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Steps} {h : Ω → HField} {x θ : ℝ} (hb : b.valid) (hh : IsGFFWithBoundaryData P h b.value b.changes)
    (hw : (b.word k x θ).legal) {Γ : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : IsFlowLine k b.value b.changes x θ P h Γ ζ) :
    ∀ᵐ ω ∂P, ∀ t > 0, 0 ≤ (Γ ω t).im ∧ ((Γ ω t).im = 0 →
      ∃ s : Side, (Γ ω t).re - x ∈ s.ray ∧ (b.word k x θ).cum s |(Γ ω t).re - x| < avoid k) := by
  have hr := N5_2.ready_of_legal hw
  have hP := (N27_4Fin.path_line hk hr hF).1
  have h0 := ae_visit hk hw
  rw [← N15_6.paired_fst hk.1 hr.1, ← hP.2] at h0
  have h1 := ae_of_ae_map hP.1 (ae_of_ae_map measurable_fst.aemeasurable h0)
  filter_upwards [h1, N27_4Fin.ae_nice hk hb hh hr hF, N27_4Fin.ae_full hk hb hh hw hF] with ω h1 h2 h3 t ht
  have hl : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ ζ ω := fun s => by rw [h3.1]; exact le_top
  refine ⟨h2.im t (hl t), fun him => ?_⟩
  have h4 : Γ ω t = ((Γ ω t).re : ℂ) := Complex.ext rfl (by rw [him, Complex.ofReal_im])
  have h5 : Γ ω t - x = (((Γ ω t).re - x : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, ← h4]
  have hreg : Regular (fun t => Γ ω t - x) (ζ ω) := by
    refine ⟨h2.reg.1.sub continuousOn_const, fun hz => ?_⟩
    have h6 : Tendsto (fun t => ‖Γ ω t - x‖) atTop atTop := by
      refine tendsto_atTop_mono (f := fun t => ‖Γ ω t‖ - ‖(x : ℂ)‖) (fun t => norm_sub_norm_le _ _) ?_
      exact tendsto_atTop_add_const_right _ _ h3.2.1.2.2.2
    exact N27_4Fin.pole_of_far.comp (tendsto_norm_atTop_iff_cobounded.1 h6)
  refine h1 _ (fun h6 => ?_) ?_
  · have h7 : Γ ω t = Γ ω 0 := by
      rw [h2.zero, h4, sub_eq_zero.1 h6]
    exact ht.ne' (h3.2.1.2.1 h7)
  · have h8 := N27_4Fin.mem_trace_ct hreg (hl t)
    rw [h5] at h8
    exact h8

/-- **The lines of a gate.** Both words are legal, and the lines touch the real line only between the roots. -/
theorem gate_goal : GateGoal := by
  intro k α β e hk hg
  obtain ⟨hw, hw'⟩ := gate_legal hk.1 hg
  refine ⟨hw, hw', fun Γ Δ ζ ξ hL => ?_⟩
  have hP : IsProbabilityMeasure (gateOf k 0 e.sign α β).steps.law := N42_1Fin.prob_law hk hg.1.1
  have hgff := N27_4Fin.gff_law hg.1.1
  have hav : avoid k < 0 := by unfold avoid; linarith [hk.2]
  have hsq := N27_4Fin.side_sq e
  filter_upwards [line_visit hk hg.1.1 hgff hw hL.first, line_visit hk hg.1.1 hgff hw' hL.second] with h h1 h2
  refine ⟨fun s hs => ⟨(h1 s hs).1, fun h0 => ?_⟩, fun t ht => ⟨(h2 t ht).1, fun h0 => ?_⟩⟩
  · obtain ⟨σ, h3, h4⟩ := (h1 s hs).2 h0
    have h3' : (Γ h s).re - 0 ∈ σ.ray := h3
    have h4' : ((gateOf k 0 e.sign α β).steps.word k 0 α).cum σ |(Γ h s).re - 0| < avoid k := h4
    rcases gate_first hk.1 hg σ (abs_nonneg ((Γ h s).re - 0)) with h5 | ⟨rfl, h5, h6, -⟩
    · linarith
    · rw [N7_2Fin.abs_ray h3'] at h5 h6
      exact ⟨h5, by nlinarith⟩
  · obtain ⟨σ, h3, h4⟩ := (h2 t ht).2 h0
    have h3' : (Δ h t).re - e.sign ∈ σ.ray := h3
    have h4' : ((gateOf k 0 e.sign α β).steps.word k e.sign β).cum σ |(Δ h t).re - e.sign| < avoid k := h4
    rcases gate_second hk.1 hg σ (abs_nonneg ((Δ h t).re - e.sign)) with h5 | ⟨rfl, h5, h6, -⟩
    · linarith
    · rw [N7_2Fin.abs_ray h3', sign_opp] at h5 h6
      exact ⟨by nlinarith, by nlinarith⟩

end IGBlueprint.Lib.N28_2P2
