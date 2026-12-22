import IGBlueprint.Lib.N27_3BoundsDefs
import IGBlueprint.Lib.N42_1Angle
import IGBlueprint.Lib.N27_4GateReady
import InteractingSLE.Frozen.Spec.IsFlowLine_start_or_terminal_of_contact_of_critical

/-! Node 27.3: the height of a gate pair is below the upper threshold, and a closed trace
contains the left limits of its points. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem closedLanding (c : Curve) {v : ℝ → Sph} {t : ℝ} {z : Sph}
    (ht : 0 < t) (hl : Tendsto v (𝓝[<] t) (𝓝 z))
    (hm : ∀ u ∈ Ioo 0 t, v u ∈ c.trace) : z ∈ c.trace := by
  have hc : IsCompact c.trace := isCompact_Icc.image (N17_2Window.continuous_run c)
  exact hc.isClosed.mem_of_tendsto hl (mem_of_superset (Ioo_mem_nhdsLT ht) hm)

/-- An interior point of a simple completed line is visited at a finite time strictly before
the end of the flow line. -/
theorem completed_interior {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : N5_2.Regular η ζ) {c : Curve}
    (hc : c = completedTrace η ζ) (hs : c.Simple) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hne : c.run t ≠ pole) :
    ∃ u : ℝ≥0, (u : ℝ≥0∞) ≤ ζ ∧ c.run t = pt (η u) ∧ (u : ℝ≥0∞) ≠ ζ := by
  have htI : t ∈ unitInterval := ⟨ht.1, ht.2.le⟩
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne
  have hzt : z ∈ c.finiteTrace := by
    show pt z ∈ c.trace
    exact ⟨t, htI, hz.symm⟩
  rw [hc, N5_2.finiteTrace_completed hr] at hzt
  obtain ⟨u, hu, huz⟩ := hzt
  refine ⟨u, hu, by rw [huz]; exact hz.symm, fun h => ?_⟩
  have hζ : ζ ≠ ⊤ := h ▸ ENNReal.coe_ne_top
  have hfin : c.run 1 = pt (η u) := by
    have hcf := N5_2.continuousOn_ctFun hr
    have h1 : (Curve.ofFun (N5_2.ctFun η ζ)).finish = N5_2.ctFun η ζ 1 := by
      unfold Curve.ofFun
      rw [N4_3Rep.finish_ofRaw]
      exact N1_2.ofFun_spec hcf 1
    rw [hc, N5_2.completedTrace_eq]
    refine h1.trans ?_
    simp only [N5_2.ctFun]
    rw [if_neg (lt_irrefl _), if_neg hζ, ← h, ENNReal.toNNReal_coe]
  have h2 : c.run t = c.run 1 := by
    rw [hfin, huz]
    exact hz.symm
  exact ht.2.ne (hs htI ⟨zero_le_one, le_rfl⟩ h2)

theorem gateUpper {k : ℝ} (hk : flowing k) (g : GatePair) (hg : g.valid k) :
    ∀ᵐ h ∂g.steps.law, ∀ e T s t, Oriented k g h e T s t →
      weightAt k g e < avoid k := by
  obtain ⟨hb, hxy, hfx, hfy⟩ := hg
  obtain ⟨η₁, ζ₁, hF₁, hL₁⟩ := ae_line_flow hk hb g.x g.α
  obtain ⟨η₂, ζ₂, hF₂, hL₂⟩ := ae_line_flow hk hb g.y g.β
  have hm := N42_1WordField.steps_mean_spec hb
  have hB : IsGFFWithBoundaryData g.steps.law id g.steps.value g.steps.changes :=
    N42_1WordField.gffLaw_boundary g.steps.changes.finite_toSet hm
  have hmi : LocallyIntegrableOn g.steps.mean (points hWin) :=
    ContinuousOn.locallyIntegrableOn
      (fun z hz => (hm.1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have : IsProbabilityMeasure g.steps.law :=
    N25_2.isProbabilityMeasure_gffLaw
      (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl) hmi
  have htr₁ := N5_2.ae_transient hk.1 (N5_2.word_ordered g.steps k g.x g.α) hF₁
  have htr₂ := N5_2.ae_transient hk.1 (N5_2.word_ordered g.steps k g.y g.β) hF₂
  -- the contact theorem for both orders of the starts
  have key : ∀ e : Side, 0 < e.sign * (g.y - g.x) → ¬ weightAt k g e < avoid k →
      ∀ᵐ h ∂g.steps.law, ∀ u v : ℝ≥0, (u : ℝ≥0∞) ≤ ζ₁ h → (v : ℝ≥0∞) ≤ ζ₂ h →
        η₁ h u = η₂ h v → (u : ℝ≥0∞) = ζ₁ h ∧ (v : ℝ≥0∞) = ζ₂ h := by
    intro e he hw
    have hlam : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)
    have hratio := N42_1Angle.chi_lam_ratio hk.1
    have hchi : Real.pi * chi k = -avoid k * lam k := by
      rw [← hratio]
      field_simp
    have hav : avoid k < 0 := by unfold avoid; linarith [hk.2]
    have hchipos : 0 < chi k := by
      have : 0 < Real.pi * chi k := hchi ▸ mul_pos (by linarith) hlam
      exact pos_of_mul_pos_right this Real.pi_pos.le
    have hgap : (avoid k + 2) * lam k ≤ e.sign * ((g.α - g.β) * chi k) := by
      have h1 := not_lt.1 hw
      unfold weightAt GatePair.height at h1
      have h2 : avoid k + 2 ≤ e.sign * ((g.α - g.β) * chi k) / lam k := by linarith
      rwa [le_div_iff₀ hlam] at h2
    have hcritv : Real.pi * k / (4 - k) * chi k = (avoid k + 2) * lam k := by
      have hs : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hk.1).ne'
      have h4 : (4 : ℝ) - k ≠ 0 := by linarith [hk.2]
      have hsq := Real.sq_sqrt hk.1.le
      unfold chi lam QuantumZipper.chiC InteractingSLE.sleLambda avoid
      field_simp
      rw [hsq]
      ring
    have hang : Real.pi * k / (4 - k) ≤ e.sign * (g.α - g.β) := by
      refine le_of_mul_le_mul_right ?_ hchipos
      rw [hcritv, mul_assoc]
      exact hgap
    have hcrit0 : 0 < Real.pi * k / (4 - k) :=
      div_pos (mul_pos Real.pi_pos hk.1) (by linarith [hk.2])
    cases e
    · simp only [Side.sign] at he hang
      have hx : g.y ≤ g.x := by linarith
      have h := InteractingSLE.IsFlowLine.start_or_terminal_of_contact_of_critical hk.1 hk.2
        g.steps.value g.steps.changes hb hx (θ₁ := g.α) (θ₂ := g.β) (by linarith) hB hF₁ hF₂
        (by linarith)
      filter_upwards [h] with ω hω u v hu hv huv
      rcases hω u v hu hv huv with ⟨h1, -⟩ | h1
      · exact absurd h1 hxy
      · exact h1
    · simp only [Side.sign] at he hang
      have hx : g.x ≤ g.y := by linarith
      have h := InteractingSLE.IsFlowLine.start_or_terminal_of_contact_of_critical hk.1 hk.2
        g.steps.value g.steps.changes hb hx (θ₁ := g.β) (θ₂ := g.α) (by linarith) hB hF₂ hF₁
        (by linarith)
      filter_upwards [h] with ω hω u v hu hv huv
      rcases hω v u hv hu huv.symm with ⟨h1, -⟩ | h1
      · exact absurd h1 hxy.symm
      · exact ⟨h1.2, h1.1⟩
  have hall : ∀ᵐ h ∂g.steps.law, ∀ e : Side, 0 < e.sign * (g.y - g.x) →
      ¬ weightAt k g e < avoid k → ∀ u v : ℝ≥0, (u : ℝ≥0∞) ≤ ζ₁ h → (v : ℝ≥0∞) ≤ ζ₂ h →
        η₁ h u = η₂ h v → (u : ℝ≥0∞) = ζ₁ h ∧ (v : ℝ≥0∞) = ζ₂ h := by
    have h1 : ∀ e : Side, ∀ᵐ h ∂g.steps.law, 0 < e.sign * (g.y - g.x) →
        ¬ weightAt k g e < avoid k → ∀ u v : ℝ≥0, (u : ℝ≥0∞) ≤ ζ₁ h → (v : ℝ≥0∞) ≤ ζ₂ h →
          η₁ h u = η₂ h v → (u : ℝ≥0∞) = ζ₁ h ∧ (v : ℝ≥0∞) = ζ₂ h := by
      intro e
      by_cases he : 0 < e.sign * (g.y - g.x)
      · by_cases hw : weightAt k g e < avoid k
        · exact ae_of_all _ fun _ _ h => absurd hw h
        · exact (key e he hw).mono fun _ h _ _ => h
      · exact ae_of_all _ fun _ h => absurd h he
    filter_upwards [h1 .left, h1 .right] with h hl hr e
    cases e
    exacts [hl, hr]
  filter_upwards [hall, hL₁, hL₂, N5_2.ae_continuousOn hF₁, N5_2.ae_continuousOn hF₂, htr₁, htr₂,
    N27_4.ae_steps_line_simple (g := g) (k := k) (x := g.x) (θ := g.α) hk hb hfx,
    N27_4.ae_steps_line_simple (g := g) (k := k) (x := g.y) (θ := g.β) hk hb hfy]
    with h hc hl₁ hl₂ hco₁ hco₂ ht₁ ht₂ hs₁ hs₂
  intro e T s t hor
  by_contra hw
  obtain ⟨he, hTa, htb, hfirst, -⟩ := hor
  obtain ⟨hTI, hsT, hsi, htfr, hpos, -⟩ := hfirst
  set cA := g.steps.line k g.x g.α h with hcA
  set cB := g.steps.line k g.y g.β h with hcB
  have hsI : s ∈ Ico (0 : ℝ) 1 := ⟨hsi.2.1.1.1.le, hsi.2.1.1.2⟩
  have htI : t ∈ Ico (0 : ℝ) 1 := ⟨htfr.2.1.1.1.le, htfr.2.1.1.2⟩
  have hsne := hs₁.2.2.2 s hsI
  have htne := hs₂.2.2.2 t htI
  obtain ⟨u, hu, hsu, hune⟩ :=
    completed_interior (η := η₁ h) (ζ := ζ₁ h) ⟨hco₁, ht₁⟩ hl₁ hs₁.1 hsI hsne
  obtain ⟨v, hv, htv, -⟩ :=
    completed_interior (η := η₂ h) (ζ := ζ₂ h) ⟨hco₂, ht₂⟩ hl₂ hs₂.1 htI htne
  have hval : value (cA.run s) = value (cB.run t) := hpos
  rw [hsu, htv] at hval
  exact hune (hc e he hw u v hu hv hval).1

end IGBlueprint.Lib.N27_3
