import MoT.S03A1BZA
import MoT.S03A1BZB
import MoT.S03A1BV

/-!
# A1b, part ZC: `area_of_ker`, and the common part for the circles in the interior and at the edge
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open IGBlueprint.Lib.N76_1VagueLocal IGBlueprint.Lib.N76_1CirclePatch
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

open MoT.Anc MoT.S03F1

theorem Rep.int {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MetricSpace X] [BorelSpace X] {P : Measure Ω} {ν : Measure X} [SFinite ν]
    {O : Set X} {r : ℝ} {dens : Ω → ℝ → X → ℝ} (R : Rep P ν O r dens) {K : Set X} (hK : K ⊆ O) (hKc : IsCompact K) :
    ∃ s₀, ∀ s ≥ s₀, ∀ᵐ ω ∂P, IntegrableOn (fun t => dens ω s t) K ν := by
  obtain ⟨s₀, N, C, D, h1, h2⟩ := R K hK hKc
  have := h1.prob
  refine ⟨s₀, fun s hs => ?_⟩
  have m := (h1.ms s).ennreal_ofReal.lintegral_prod_right' (ν := ν.restrict K)
  have h3 : ∫⁻ ω, ∫⁻ t in K, ENNReal.ofReal (D ω s t) ∂ν ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1.fK.ne) (h1.mass hs)
  filter_upwards [ae_lt_top m h3] with ω hω
  have h4 : IntegrableOn (fun t => D ω s t) K ν := by
    have m0 : Measurable fun t => D ω s t := by
      have := (h1.ms s).comp (measurable_prodMk_left (x := ω))
      exact this
    refine ⟨m0.aestronglyMeasurable, lt_of_eq_of_lt (lintegral_congr fun t => ?_) hω⟩
    rw [← ofReal_norm, Real.norm_of_nonneg (h1.nonneg _ _ _)]
  exact h4.congr_fun (fun t ht => (h2 ω s t ht hs).symm) hKc.measurableSet

/-- **The circles compare to the averaged rule**, in the interior (`σ = 0`) and on the line (`σ = 1`). -/
theorem alt_cd {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [SFinite ν] [IsFiniteMeasureOnCompacts ν]
    {U : Window} {ι : X → ℂ} {K : Set X} {g : ℂ → ℂ → ℝ} {σ lam C r s₁ : ℝ} (hι : Isometry ι) (hr : σ = 0 ∨ ∀ t, star (ι t) = ι t)
    (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (hg : LipOn2 g (points U)) (hK : IsCompact K) (hKU : ∀ t ∈ K, ι t ∈ points U)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld U} (H : IsGauss U (lk σ g) P h) (hm : Measurable h) {dens : Ω → ℝ → X → ℝ}
    (hD : ∀ s ≥ s₁, ∀ᵐ ω ∂P, IntegrableOn (fun t => dens ω s t) K ν)
    (hA : ∀ s ≥ s₁, ∀ a, 0 < a → a ≤ 1 → Alt P ν K C r s (fun ω t => nd lam σ ι K (ck a) (h ω) s t) fun ω t => dens ω s t) :
    ∃ s₂, ∀ s ≥ s₂, Alt P ν K C r s (fun ω t => cd lam σ ι (h ω) s t) (fun ω t => dens ω s t) ∧
      ∀ t ∈ K, Metric.closedBall (ι t) (Real.exp (-s)) ⊆ points U := by
  obtain ⟨Λ, s₀, B, G, -, hb, adm⟩ := bulk_geo hι hr h0 h1 hg hK hKU
  refine ⟨max s₀ s₁, fun s hs => ?_⟩
  have hs0 := (le_max_left _ _).trans hs
  have hs1 := (le_max_right _ _).trans hs
  have hb' : ∀ t ∈ K, Metric.closedBall (ι t) (Real.exp (-s)) ⊆ points U := fun t ht => small_ball (hb t ht s hs0)
  exact ⟨alt_circle G hK.measure_lt_top hg H hm adm hs0 hb' (hD s hs1) (hA s hs1), hb'⟩

theorem ck_three {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) : ∀ z, ck a z ≠ 0 → ‖z‖ ≤ 3 := fun z hz => (ck_ne ha hz).trans (by linarith)

theorem localArea_cd (γ : ℝ) {U : Window} (h : Fld U) {K : Set ℂ} (hK : IsCompact K) {s : ℝ}
    (hb : ∀ t ∈ K, Metric.closedBall t (Real.exp (-s)) ⊆ points U) :
    (localArea γ h (Real.exp (-s))).restrict K = (volume.restrict K).withDensity fun z => ENNReal.ofReal (cd γ 0 id h s z) := by
  unfold localArea weight
  have e : K ∩ {z | Metric.closedBall z (Real.exp (-s)) ⊆ points U} = K := inter_eq_left.2 hb
  rw [restrict_withDensity hK.measurableSet, Measure.restrict_restrict hK.measurableSet, e]
  congr 1; funext z
  unfold cd
  rw [← Real.exp_mul]
  simp only [id]
  congr 3; ring

theorem area_circles {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {g : ℂ → ℂ → ℝ} {h : Ω → Fld U}
    (hg : LipOn2 g (points U)) (hG : IsGauss U (lk 0 g) P h) (hm : Measurable h) : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᵐ z : ℂ, Metric.closedBall z ((2 : ℝ) ^ k)⁻¹ ⊆ points U →
      Tendsto (fun n => h ω (circleTest (U := U) z ((2 : ℝ) ^ k)⁻¹ n)) atTop (𝓝 (quantumCircle (h ω) z ((2 : ℝ) ^ k)⁻¹)) := by
  have := hG.prob
  rw [ae_all_iff]; intro k
  set r : ℝ := ((2 : ℝ) ^ k)⁻¹
  have hr : 0 < r := by positivity
  have e : ∀ (f : Fld U) (z : ℂ), Metric.closedBall z r ⊆ points U → (Tendsto (fun n => circleTerm f z r n) atTop (𝓝 (quantumCircle f z r)) ↔
      Tendsto (fun n => f (circleTest (U := U) z r n)) atTop (𝓝 (quantumCircle f z r))) := fun f z hz => by
    refine tendsto_congr' ?_
    filter_upwards [Lib.N76_1Fin.eventually_ball hr hz] with n hn
    unfold circleTerm
    exact ite_eq_left ⟨hr, hn⟩
  have mt : Measurable fun p : Ω × ℂ => (h p.1, p.2, r) := (hm.comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const)
  have m1 : MeasurableSet {p : Ω × ℂ | Tendsto (fun n => circleTerm (h p.1) p.2 r n) atTop (𝓝 (quantumCircle (h p.1) p.2 r))} := by
    refine measurableSet_tendsto_fun (fun n => ?_) ?_
    · have := (Lib.N76_1Readings.measurable_circleTerm U n).comp mt
      exact this
    · have := (Lib.N76_1Readings.measurable_quantumCircle U).comp mt
      exact this
  have m2 : MeasurableSet {p : Ω × ℂ | Metric.closedBall p.2 r ⊆ points U} :=
    (measurable_snd.prodMk measurable_const) (Lib.N76_1ReadBasics.measurableSet_ball_inside U.isOpen)
  have m3 : MeasurableSet {p : Ω × ℂ | Metric.closedBall p.2 r ⊆ points U →
      Tendsto (fun n => circleTerm (h p.1) p.2 r n) atTop (𝓝 (quantumCircle (h p.1) p.2 r))} := by
    have := m2.compl.union m1
    refine this.congr ?_
    ext p; simp only [mem_union, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or]
  have h1 : ∀ᵐ z : ℂ, ∀ᵐ ω ∂P, Metric.closedBall z r ⊆ points U →
      Tendsto (fun n => circleTerm (h ω) z r n) atTop (𝓝 (quantumCircle (h ω) z r)) := ae_of_all _ fun z => by
    by_cases hz : Metric.closedBall z r ⊆ points U
    · filter_upwards [circ_ae le_rfl zero_le_one hg hG hm (Or.inl rfl) hr hz] with ω hω _ using (e _ z hz).2 hω
    · exact ae_of_all _ fun ω h => absurd h hz
  filter_upwards [(Measure.ae_ae_comm m3).2 h1] with ω hω
  filter_upwards [hω] with z hz hzU using (e _ z hzU).1 (hz hzU)

/-- **Area**: `area_of_ker`. -/
theorem area_ker {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∃ β > 0, ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Window) (g : ℂ → ℂ → ℝ) (h : Ω → Fld U),
      LipOn2 g (points U) → IsGauss U (bulkKer g) P h → (∀ᵐ ω ∂P, AreaEvent γ (h ω)) ∧ S03A1A.AreaConv γ β P h := by
  obtain ⟨r, hr, H⟩ := area_rep hγ
  refine ⟨r, hr, fun Ω _ P U g h hg hG => ?_⟩
  obtain ⟨h', hm, he, hG'⟩ := gauss_mk hG
  have := hG.prob
  obtain ⟨R1, R2⟩ := H Ω _ P U g h' hg hG' hm
  have hL := area_vague R1
  refine ⟨?_, areaConv_congr he (area_conv R1 R2)⟩
  rw [← lk_zero] at hG'
  have hdy := dyadic_of (isOpen_points U) hr R1 (area_avg γ h') hL (cdens := fun ω s z => cd γ 0 id (h' ω) s z)
    (fun ω s t => by unfold cd; positivity) (loc := fun ω => localArea γ (h' ω)) fun K hK hKc => by
      obtain ⟨C, s₁, hC, hb, h2⟩ := R2 K hK hKc 204
      obtain ⟨s₂, h3⟩ := R1.int hK hKc
      obtain ⟨s₃, h4⟩ := alt_cd (s₁ := max s₁ s₂) (ν := volume) isometry_id (Or.inl rfl) le_rfl zero_le_one hg hKc hK hG' hm (lam := γ)
        (dens := fun ω => areaDens γ (h' ω)) (fun s hs => h3 s ((le_max_right _ _).trans hs)) fun s hs a ha ha1 =>
          h2 (ck a) (ck_smooth ha) (ck_prof ha ha1) (ck_three ha ha1) s ((le_max_left _ _).trans hs)
      exact ⟨C, s₃, hC, fun s hs => ⟨(h4 s hs).1, fun ω => localArea_cd γ (h' ω) hKc (h4 s hs).2⟩⟩
  filter_upwards [hL, R1.bands (isOpen_points U), area_circles hg hG' hm, hdy, he] with ω h1 h2 h3 h4 h5
  rw [h5]
  exact ⟨localVague_C h1, h2, h3, h4⟩

end MoT.S03A1B
