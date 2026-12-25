import MoT.S07HN
import MoT.S07HO
import MoT.S07HL

/-! # S07H, file P: the flow is known from the marked driver; the tested mean and kernel of the ray in terms of the driver -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S07H

open InteractingSLE.Ito (nullAugmented nullSets)

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {a : Ω → PlaneRay}

theorem prob_of_law (hγ : 0 < γ) (hw : 0 < w) (ha : Measurable a) (hP : P.map a = wpLaw (γ ^ 2) (w - 2) 0) : IsProbabilityMeasure P := by
  have h1 := (S07F.planeLaw (k := γ ^ 2) (w := w) (by positivity) hw).1
  refine ⟨?_⟩
  rw [← preimage_univ (f := a), ← Measure.map_apply ha MeasurableSet.univ, hP]
  exact measure_univ

theorem nullAugmented_le_star {𝓕 : Filtration ℝ≥0 mΩ} (t : ℝ≥0) : nullAugmented 𝓕 P t ≤ S05M6.star (𝓕 t) P :=
  sup_le S05M6.le_star (MeasurableSpace.generateFrom_le fun s hs => by
    have h : sᶜ ∈ ae P := compl_mem_ae_iff.2 hs.2
    simpa using (S05M6.star_of_ae (𝒟 := 𝓕 t) (P := P) (s := sᶜ) h).compl)

theorem ae_contU (hγ : 0 < γ) (hw : 0 < w) (ha : Measurable a) (hP : P.map a = wpLaw (γ ^ 2) (w - 2) 0) : ∀ᵐ ω ∂P, Continuous (a ω).U :=
  (ae_of_ae_map ha.aemeasurable (hP.symm ▸ S07G.ae_good (k := γ ^ 2) (by positivity) hw)).mono fun _ h => S07G.Good.contU h

theorem flow_eq {B : ℝ≥0 → Ω → ℝ} {u₀ : Ω → ℝ} {c : ℝ → Ω → ℝ} {t₀ : ℝ} {ω : Ω}
    (h : ∀ s : ℝ≥0, cis (dri γ (w + 2) B u₀ c s ω) = Anc7.rayTip (a ω) (t₀ + s)) (s : ℝ≥0) :
    revFlow (a ω) t₀ (t₀ + s) = fl (uu γ (w + 2) B u₀ c ω) s :=
  revFlow_eq (a ω) t₀ s.coe_nonneg fun r hr _ => by lift r to ℝ≥0 using hr; exact h r

/-- **The flow `g_{t₀,T}` is known from `𝒟_T`.** -/
theorem known_revFlow (hγ : 0 < γ) (hw : 0 < w) (ha : Measurable a) (hP : P.map a = wpLaw (γ ^ 2) (w - 2) 0) {t₀ T : ℝ} (hT : t₀ ≤ T)
    {z : ℂ} (hz : z ∈ D) : S05M6.KnownBy ((Anc7.drivenBy T).comap a) P fun ω => revFlow (a ω) t₀ T z := by
  obtain ⟨B, u₀, v₀, c, H, hl⟩ := exists_drive hγ hw ha hP t₀
  obtain ⟨L, rfl⟩ : ∃ L : ℝ≥0, T = t₀ + L := ⟨(T - t₀).toNNReal, by rw [Real.coe_toNNReal _ (sub_nonneg.2 hT)]; ring⟩
  have h1 : Measurable[nullAugmented (S07G.drivenFrom ha t₀) P L] fun ω => fl (uu γ (w + 2) B u₀ c ω) L z :=
    @measurable_fl Ω (nullAugmented (S07G.drivenFrom ha t₀) P L) _ H.contU L (fun r hr => H.mU r hr) z hz
  refine (S05M6.knownBy_of_star (h1.mono (nullAugmented_le_star L) le_rfl)).congr ?_
  filter_upwards [hl] with ω h
  rw [flow_eq (fun s => (h.2 s).1) L]

theorem meanAt_eq {B : ℝ≥0 → Ω → ℝ} {u₀ v₀ : Ω → ℝ} {c : ℝ → Ω → ℝ} {t₀ : ℝ} {ω : Ω} (hu : Continuous (uu γ (w + 2) B u₀ c ω))
    (h : ∀ s : ℝ≥0, cis (dri γ (w + 2) B u₀ c s ω) = Anc7.rayTip (a ω) (t₀ + s) ∧ cis (bet v₀ c s ω) = Anc7.rayForce (a ω) (t₀ + s))
    {φ : Test dWin} (hφ : ∫ z, φ z = 0) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hs : ∀ z, φ z ≠ 0 → ‖z‖ ≤ ρ) (s : ℝ≥0) :
    meanAt γ w (a ω) t₀ (t₀ + s) φ =
      tM γ (w + 2) ρ φ (uu γ (w + 2) B u₀ c ω) (bet v₀ c s ω) s + al γ (w + 2) * ∫ z, S03F1.kerC 0 z * φ z := by
  rw [← mean_eq γ (w + 2) hu h0 h1 hs hφ (bet v₀ c s ω) s.coe_nonneg, meanAt]
  simp only [pulledMean, flow_eq (fun s => (h s).1) s, (h s).1, (h s).2]

theorem varAt_eq {B : ℝ≥0 → Ω → ℝ} {u₀ : Ω → ℝ} {c : ℝ → Ω → ℝ} {t₀ : ℝ} {ω : Ω} (hu : Continuous (uu γ (w + 2) B u₀ c ω))
    (h : ∀ s : ℝ≥0, cis (dri γ (w + 2) B u₀ c s ω) = Anc7.rayTip (a ω) (t₀ + s))
    {φ : Test dWin} (hφ : ∫ z, φ z = 0) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hs : ∀ z, φ z ≠ 0 → ‖z‖ ≤ ρ) (s : ℝ≥0) :
    varAt (a ω) t₀ (t₀ + s) φ = tC ρ φ (uu γ (w + 2) B u₀ c ω) s + S03F1.pair S03F1.kerC φ φ := by
  rw [← var_eq hu h0 h1 hs hφ s.coe_nonneg, varAt]
  unfold pulledKer
  rw [flow_eq h s]

/-- At the time `t₀` the flow is the identity. -/
theorem meanAt_self {b : PlaneRay} (hb : Continuous b.U) (t₀ : ℝ) (φ : Test dWin) : meanAt γ w b t₀ t₀ φ =
    ∫ z, Anc6.Frame.disk.mean γ (w + 2) (Anc7.rayTip b t₀) (Anc7.rayForce b t₀) z * φ z := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ D
  · have e : revFlow b t₀ t₀ =ᶠ[𝓝 z] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy using revFlow_self hb t₀ hy
    simp only [pulledMean, corr, e.deriv_eq, e.eq_of_nhds, deriv_id, id, norm_one, Real.log_one, mul_zero, add_zero]
  · have : φ z = 0 := S03F1.test_off φ (by rwa [points_dWin])
    simp only [this, mul_zero]

theorem varAt_self {b : PlaneRay} (hb : Continuous b.U) (t₀ : ℝ) (φ : Test dWin) :
    varAt b t₀ t₀ φ = S03F1.pair S03F1.kerD φ φ := by
  have h0 {z : ℂ} (hz : z ∉ D) : φ z = 0 := S03F1.test_off φ (by rwa [points_dWin])
  unfold varAt S03F1.pair
  refine integral_congr_ae (Eventually.of_forall fun z => integral_congr_ae (Eventually.of_forall fun y => ?_))
  by_cases hz : z ∈ D
  · by_cases hy : y ∈ D
    · simp only [pulledKer, revFlow_self hb t₀ hz, revFlow_self hb t₀ hy]
    · simp only [h0 hy, mul_zero]
  · simp only [h0 hz, mul_zero, zero_mul]

end MoT.S07H
