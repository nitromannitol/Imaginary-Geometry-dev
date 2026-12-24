import IGBlueprint.Lib.N79_1RulCryLim
import IGBlueprint.Lib.N79_1RulCryGeo
import IGBlueprint.Lib.N25_4Fin

/-!
# `CarryStep`: two means of one field have the same values at a common wall

The proof of 25.4 (`N25_4Fin.plane_case`) with the component next to the wall in place of equal windows, both windows compared with this
component, and tests in the domain of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Rul.Ray

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_4Fin IGBlueprint.Lib.N79_1Rul.Cry
open LQGMetric LQGMetric.MarkovZB N22_1Fin N2_3

theorem sub_meas {Ω : Type} [MeasurableSpace Ω] {U : Window} {T T' : Ω → Fld U} (h : Measurable T) (h' : Measurable T') :
    Measurable fun x => T x - T' x :=
  measurable_distOn_iff.2 fun φ => ((measurable_distOn_apply φ).comp h).sub ((measurable_distOn_apply φ).comp h')

theorem green_same {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {U : Window} {X : Ω → Fld U}
    {V V' : Ω → Window} (hV : V =ᵐ[P] V') (hN : GreenGiven P G X (fun _ => 0) (points ∘ V)) :
    GreenGiven P G X (fun _ => 0) (points ∘ V') :=
  ⟨hN.1, hN.2.1, fun φ => (hN.2.2 φ).trans (hV.mono fun x hx => by simp only [Function.comp_apply, hx])⟩

/-- **Two means of one field at a common wall.** -/
theorem carryStep : CarryStep := by
  intro Ω G₁ G₂ mΩ P b h M₁ M₂ A₁ A₂ hP hG₁ hG₂ hh hU₁ hU₂ hm₁ hm₂
  obtain ⟨U, μ, γ⟩ := b
  obtain ⟨hA₁, hM₁, -, hH₁, hX₁⟩ := hm₁
  obtain ⟨hA₂, hM₂, -, hH₂, hX₂⟩ := hm₂
  change Ω → Fld U at h M₁ M₂
  obtain ⟨C, θ, β, hC, hθ, hθ1, hsc⟩ := Cry.scale_bound
  have e₁ := hA₁.1.ae_eq_mk
  have e₂ := hA₂.1.ae_eq_mk
  set B₁ := hA₁.1.mk A₁
  set B₂ := hA₂.1.mk A₂
  set T : Ω → Fld U := fun x => hM₁.mk M₁ x - hM₂.mk M₂ x with hTdef
  have hT : Measurable T := sub_meas hM₁.measurable_mk hM₂.measurable_mk
  have hTe : ∀ᵐ x ∂P, T x = M₁ x - M₂ x := by
    filter_upwards [hM₁.ae_eq_mk, hM₂.ae_eq_mk] with x h1 h2
    show hM₁.mk M₁ x - hM₂.mk M₂ x = _
    rw [← h1, ← h2]
  have hres : ∀ {N : Ω → Fld U}, AEMeasurable N P → AEMeasurable (fun x => h x - N x) P := fun {N} hN =>
    ⟨fun x => hh.mk h x - hN.mk N x, sub_meas hh.measurable_mk hN.measurable_mk, by
      filter_upwards [hh.ae_eq_mk, hN.ae_eq_mk] with x h1 h2; rw [← h1, ← h2]⟩
  have g₁ : ∀ᵐ x ∂P, B₁ x ≤ U ∧ ZBAdmissible (B₁ x) := by filter_upwards [hU₁, e₁] with x h1 h2; rw [← h2]; exact h1
  have g₂ : ∀ᵐ x ∂P, B₂ x ≤ U ∧ ZBAdmissible (B₂ x) := by filter_upwards [hU₂, e₂] with x h1 h2; rw [← h2]; exact h1
  have cg₁ := cg_on hG₁ (hres hM₁) (g₁.mono fun x hx => hx.2) (green_same e₁ hX₁)
  have cg₂ := cg_on hG₂ (hres hM₂) (g₂.mono fun x hx => hx.2) (green_same e₂ hX₂)
  have hTX : ∀ᵐ x ∂P, ∀ ψ : Test U, T x ψ = (h x - M₂ x) ψ - (h x - M₁ x) ψ := by
    filter_upwards [hTe] with x hx ψ
    rw [hx]
    show M₁ x ψ - M₂ x ψ = (h x ψ - M₂ x ψ) - (h x ψ - M₁ x ψ)
    ring
  have hT0 : ∀ᵐ x ∂P, ∀ n, kSet (ix n).1 ⊆ points (B₁ x) → kSet (ix n).1 ⊆ points (B₂ x) → T x (tst U (lapT n)) = 0 := by
    filter_upwards [hTe, hH₁, hH₂, g₁, g₂, e₁, e₂] with x h1 h2 h3 h4 h5 h6 h7 n hn hn'
    rw [h6] at h2
    rw [h7] at h3
    rw [h1]
    show M₁ x (tst U (lapT n)) - M₂ x (tst U (lapT n)) = 0
    rw [kills h4.1 h2 hn, kills h5.1 h3 hn', sub_zero]
  have hall : ∀ᵐ x ∂P, ∀ (i j : ℕ) (R ρ : ℚ) (m : ℕ), 4 * (1 / 2 : ℝ) ^ m ≤ ρ → 7 * (1 / 2 : ℝ) ^ m ≤ 2 * R →
      x ∈ Evt B₁ B₂ (denseSeq ℂ i) R (denseSeq ℂ j) ρ → ∀ᶠ n : ℕ in atTop, ∫⁻ y in closedBall (denseSeq ℂ i) (2 * R),
        ENNReal.ofReal (Real.exp |Fs (fun x => cmp (denseSeq ℂ i) (4 * R) (denseSeq ℂ j) (B₁ x)) T (denseSeq ℂ i) R m
          (fun n => √(4 * (C * θ ^ n))) n (x, y)|) < ENNReal.ofReal (Real.exp ((0 + 1) * n + β)) := by
    simp only [ae_all_iff]
    intro i j R ρ m h1 h2
    exact hsc hG₁ hG₂ hA₁.1.measurable_mk hA₂.1.measurable_mk (known_mk hA₁) (known_mk hA₂) cg₁ cg₂ hT hTX hT0
      (by filter_upwards [g₁, g₂] with x h3 h4 using ⟨h3.1, h3.2, h4.2⟩) _ _ _ _ m h1 h2
  filter_upwards [hall, hTe, hH₁, hH₂, g₁, g₂, e₁, e₂] with x hx hTx h1 h2 h3 h4 h5 h6
  intro r F c₁ c₂
  rw [h5] at h1 c₁
  rw [h6] at h2 c₂
  obtain ⟨i, j, R, ρ, hR, hρ, hq, hcmp, hc₁, hc₂, hin⟩ := exists_data c₁ c₂
  have hV₁ : cmp (denseSeq ℂ i) (4 * R) (denseSeq ℂ j) (B₁ x) ≤ B₁ x := cmp_le
  have hV₂ : cmp (denseSeq ℂ i) (4 * R) (denseSeq ℂ j) (B₁ x) ≤ B₂ x := by rw [hcmp]; exact cmp_le
  obtain ⟨g, hg, hrep, hval⟩ := diff_rep h3.1 h4.1 hV₁ hV₂ h1 h2
  rw [← hTx] at hrep
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < min ((ρ : ℝ) / 4) (2 * (R : ℝ) / 7) from
    lt_min (by linarith) (by linarith)) (by norm_num : (1 / 2 : ℝ) < 1)
  have hm1 := hm.trans_le (min_le_left _ _)
  have hm2 := hm.trans_le (min_le_right _ _)
  have hI := hx i j R ρ m (by linarith) (by linarith) ⟨hcmp, hc₁, hc₂⟩
  have h0r : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith [c₁.1], c₁.1.le⟩
  have hlim := limit_of (V := fun x => cmp (denseSeq ℂ i) (4 * R) (denseSeq ℂ j) (B₁ x)) (T := T) (x := x) (hV₁.trans h3.1) hg hrep
    (q := denseSeq ℂ i) (R := R) (m := m) (by linarith) (fun n => by positivity) (sigma_limit hC hθ hθ1 _ _) hI
    (z := F ((0 : ℝ) : ℂ)) (fun h7 => c₁.2.2.2.2.2 0 h0r (hV₁ h7)) hq
  have hF : Tendsto F (𝓝[H] (0 : ℂ)) (𝓝 (F ((0 : ℝ) : ℂ))) := by
    have h0c : ((0 : ℝ) : ℂ) ∈ closure (halfDisk r) := N27_6Fin.mem_clHalf (by simp) (by simpa using c₁.1)
    have h7 := (c₁.2.1 _ h0c).tendsto
    rw [Complex.ofReal_zero] at h7 ⊢
    refine h7.mono_left (nhdsWithin_le_iff.2 ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) c₁.1)] with w hw1 hw2
    exact subset_closure ⟨hw1, hw2⟩
  refine (hlim.comp (tendsto_nhdsWithin_iff.2 ⟨hF, hin⟩)).congr' ?_
  filter_upwards [hin] with w hw
  exact hval _ hw

end IGBlueprint.Lib.N79_1Rul.Ray
