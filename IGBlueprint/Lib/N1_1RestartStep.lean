import IGBlueprint.Lib.N1_1FixedPrefix
import IGBlueprint.Lib.N1_1RestartMean
import IGBlueprint.Lib.N1_1Unscale

/-! The conditional increment for each on-path capacity prefix, including
the initial cut where the prefix only records the common start. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff

open IGBlueprint
open scoped ENNReal
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

theorem centered_initial {μ : Measure Curve} {Φ : Curve → ℝ≥0∞} {D : Set Curve}
    (hd : MeasurableSet[aeComap μ (passStop Φ 0).cut] D)
    (hμ : ∀ᵐ c ∂μ, c.start = pt 0) {f : Curve → ℝ} (hf : (∫ c, f c ∂μ) = 0) :
    (∫ c in D, f c ∂μ) = 0 := by
  obtain ⟨A,-,ha⟩ := hd
  let a := Curve.ofFun fun _ => pt 0
  have he : (passStop Φ 0).cut ⁻¹' A =ᵐ[μ] { _c : Curve | a ∈ A } := by
    filter_upwards [hμ] with c hc
    simp only [Set.mem_preimage,cut_zeroP,hc,mem_setOf_eq,a]
  rw [setIntegral_congr_set (ha.trans he)]
  by_cases h : a ∈ A
  · simpa [h] using hf
  · simp [h]

theorem restart_step {G : ℝ → Measure Curve}
    (hdil : ∀ x, 0 ≤ x → ∀ a : ℝ, 0 < a → inChart (dilation a) (G x) = G (a * x))
    (hR : ∀ x, 0 ≤ x → RestartU (G x) (MarkQ G x))
    {E : Set Curve} {Φ : Curve → ℝ≥0∞} {x m σ : ℝ} (hx : 0 ≤ x)
    (hE : MeasurableSet E) (hg : ∀ c ∈ E, GoodD c) (ha : ∀ᵐ c ∂G x, c ∈ E)
    (he : ∀ c ∈ E, ∀ w ∈ unitInterval, Φ (c.part 0 w) = capU c w)
    (hint : ∀ y, 0 < y → InteriorData (G y) y m σ)
    (hc : ∀ w, Continuous (control (observed E x) · w))
    (k n : ℕ) {u v : ℝ≥0} (huv : u ≤ v) {ε : ℝ} (hε : 0 < ε)
    (hS : (passStop Φ u).Valid) {D : Set Curve}
    (hd : MeasurableSet[aeComap (G x) (passStop Φ u).cut] D) :
    let X := observed E x
    let b := m + σ^2/2
    let M := fun t w => correctedTest b σ n (X w) (cap X k t w)
    let Q := fun t w => M t w ^ 2 - testClock σ n (X w) (cap X k t w)
    let H := hittingBtwn (fun (t : ℝ≥0) w => X w t) (Iic ε) u v
    ∀ f : Curve → ℝ, Measurable f → Integrable f (G x) →
      (f = (fun w => M (H w) w - M u w) ∨ f = (fun w => Q (H w) w - Q u w)) →
      (∫ w in D, f w ∂G x) = 0 := by
  intro X b M Q H f hf hi hchoice
  have hmean : ∀ y, 0 ≤ y → ∀ (Z : Curve → Curve) (a : Curve),
      (∀ᵐ c ∂G y, Z c ∈ E ∧ (passStop Φ u).cut (Z c) = a ∧ gapR E x (Z c) u = y ∧
        ∀ s : ℝ, 0 ≤ s → gapR E x (Z c) (u + s) = gapR univ y c s) →
      (∫ c, f (Z c) ∂G y) = 0 := by
    intro y hy Z a hz
    have : IsProbabilityMeasure (G y) := (hR y hy).1
    have hh := mean_fixed_prefix hg he m σ k n huv hε hx (hint y) Z a hz hc
    rcases hchoice with h|h
    · rw [h]; exact hh.1
    · rw [h]; exact hh.2
  rcases (show 0 ≤ u from bot_le).eq_or_lt with h0 | hu
  · subst u
    refine centered_initial hd (ha.mono fun c h => (hg c h).1.1.1)
      (hmean x hx id (Curve.ofFun fun _ => pt 0) ?_)
    filter_upwards [ha] with c h
    obtain ⟨hG,hD,hL⟩ := hg c h
    obtain ⟨-,hV,-⟩ := mark_fields_stageE h hG hD hL hx
    refine ⟨h,?_,?_,?_⟩
    · simp only [id_eq,ENNReal.coe_zero,cut_zeroP,hG.1.1]
    · simp only [id_eq,gapR,NNReal.coe_zero,Real.toNNReal_zero,hV,WE_zero h hD hL,sub_zero]
    · intro s _
      simp only [id_eq,NNReal.coe_zero,zero_add,gapR_congr h (mem_univ c) x]
  · refine centered_restart (hR x hx) hS hE ha (fun c h => (capacity_pass hg he h u).2.2)
      (capacity_cutAt hg he hu) hf hi ?_ hd
    intro a U g ν hU hchart hq hp
    obtain ⟨y,hy,Z,hZ,hz⟩ := physical_continuation hdil hR hg he hu hx hU hchart hq hp
    exact (hZ f hf).trans (hmean y hy Z a hz)

end IGBlueprint.Lib.N1_1.GapCutoff
