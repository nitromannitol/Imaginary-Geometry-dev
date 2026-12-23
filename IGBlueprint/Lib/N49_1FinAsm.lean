import IGBlueprint.Lib.N49_1FinNul
import IGBlueprint.Lib.N15_8FinTarget

/-!
# Node 49.1: assembly

`rule_fix`: for a fixed target the order rule before the cut is the rule after the cut. `rule_ae`: for almost every pair of points of the
half-plane of the cut (theorem of Fubini). `repaired`: the statement from the steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_1Fin

open IGBlueprint (radialTarget)
open IGBlueprint (plainFill FillingGraph)
open IGBlueprint.Lib.N36_2Fin (J HA Sorted Shape Rule Prior)

/-- The steps. -/
structure Steps : Prop where
  sort : SortStep
  fine : FineStep
  markov : MarkovStep
  move : MoveStep
  scale : ScaleStep
  shift : ShiftStep
  chart : ChartStep
  dom : DomStep
  block : BlockStep
  rmeas : RuleMeas
  mmeas : MapMeas

variable {K : ℝ} {u : ℂ} {T : HField → ℝ≥0}

/-- The cut and its coordinates. -/
abbrev cu (K : ℝ) (u : ℂ) (T : HField → ℝ≥0) (g : HField) : OneCut := ct K u g (T g)
abbrev fu (K : ℝ) (u : ℂ) (T : HField → ℝ≥0) (g : HField) : ℂ → ℂ := localCoord (cu K u T g).f
abbrev gu (K : ℝ) (u : ℂ) (T : HField → ℝ≥0) (g : HField) : HField := (cu K u T g).field K g

theorem half_iff {v : ℂ} : pt v ∈ half ↔ v ∈ H :=
  ⟨fun ⟨_, hw, e⟩ => pt_inj e ▸ hw, fun h => ⟨v, h, rfl⟩⟩

theorem smul_H {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ H) : (s * z : ℂ) ∈ H := by
  have h : 0 < z.im := hz
  show 0 < (s * z : ℂ).im
  rw [Complex.im_ofReal_mul]
  exact mul_pos hs h

theorem toHalf_scale {s : ℝ} (hs : s ≠ 0) (v ζ : ℂ) (w : ℂ) :
    diskToHalf (s * v) (pt ζ) = pt (s * w) ↔ diskToHalf v (pt ζ) = pt w := by
  have h0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  have e : ∀ x : ℂ, diskToHalf x (pt ζ) = if ζ = 1 then pole else pt ((x - ζ * star x) / (1 - ζ)) := fun _ => rfl
  rw [e, e]
  split_ifs with h
  · exact ⟨fun h => absurd h (OnePoint.infty_ne_coe _), fun h => absurd h (OnePoint.infty_ne_coe _)⟩
  · have h1 : star ((s : ℂ) * v) = s * star v := by simp
    rw [h1, show ((s : ℂ) * v - ζ * (s * star v)) / (1 - ζ) = s * ((v - ζ * star v) / (1 - ζ)) by ring]
    exact ⟨fun h => congrArg pt (mul_left_cancel₀ h0 (pt_inj h)), fun h => congrArg (fun x : ℂ => pt (s * x)) (pt_inj h)⟩

/-- The rule in another scale. -/
theorem rule_scale (S : Steps) (hK : narrow K) {s : ℝ} (hs : 0 < s) {v : ℂ} (hv : v ∈ H) (w : ℂ) (g : HField) :
    Rule K v w (scaleField s g) ↔ Rule K (s * v) (s * w) g := by
  have e : radialTarget K .bare v (scaleField s g) = radialTarget K .bare (s * v) g := S.scale K hK v hv s hs g
  unfold N36_2Fin.Rule
  simp only [e, toHalf_scale hs.ne']

/-- **A fixed target.** -/
theorem rule_fix (S : Steps) (hK : narrow K) (hu : u ∈ H) (hT : radialStop (J K) (RT K u) 1 T) {v : ℂ} (hv : v ∈ H) :
    ∀ᵐ g ∂J K, (cu K u T g).separated → ∀ z ∈ H, (cu K u T g).f (pt z) = pt v →
      Cts (RT K v g) ∧ Cts (RT K z (gu K u T g)) ∧ ∀ w ∈ H, ∀ w₀, (cu K u T g).f (pt w) = pt w₀ →
        (Rule K v w₀ g ↔ Rule K z w (gu K u T g)) := by
  obtain ⟨R, hR, hm⟩ := S.move K hK u hu v hv T hT
  have h1 : ∀ᵐ g ∂J K, ∀ n, (ct K v g (R n g)).separated →
      let r' := RT K (ct K v g (R n g)).v ((ct K v g (R n g)).field K g)
      Cts r' ∧ Res (RT K v g) r' (R n g) := by
    refine ae_all_iff.2 fun n => ?_
    obtain ⟨h2, h3⟩ := S.markov K hK v hv (R n) (hR n)
    exact ae_imp_of_ae_restrict h3
  filter_upwards [hm, h1, S.fine K hK v hv, S.fine K hK u hu] with g h2 h3 h4 h5 hs z hz hzv
  have hU := S.chart u (RT K u g) (T g) hu h5 hs
  have hvU : pt v ∈ (cu K u T g).U := by
    rw [← hzv]; exact hU.2.2.2.2.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  obtain ⟨n, hbs, hbU, s, hs0, hbf, hbg⟩ := h2 hs hvU
  obtain ⟨h6, h7⟩ := h3 n hbs
  obtain ⟨bH, -, -, -, -, bc, -⟩ := S.chart v (RT K v g) (R n g) hv h4 hbs
  set b := ct K v g (R n g)
  -- the centre of the second cut
  have h8 : (s * b.v : ℂ) = z := by
    have e1 : (cu K u T g).f (pt (s * b.v)) = pt v := (hbf _ bH).symm.trans bc
    exact pt_inj (hU.2.2.2.2.1.1.2.2.1.injOn ⟨_, smul_H hs0 bH, rfl⟩ ⟨z, hz, rfl⟩ (e1.trans hzv.symm))
  refine ⟨⟨h4.cW, h4.cV⟩, ?_, fun w hw w₀ hw₀ => ?_⟩
  · have e : RT K b.v (b.field K g) = RT K z (gu K u T g) := by
      rw [hbg, S.scale K hK b.v bH s hs0, h8]
    rw [← e]; exact h6
  · have hs1 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
    have hw' : (((s⁻¹ : ℝ) : ℂ) * w) ∈ H := smul_H (inv_pos.2 hs0) hw
    have e1 : (s : ℂ) * (((s⁻¹ : ℝ) : ℂ) * w) = w := by push_cast; rw [mul_inv_cancel_left₀ hs1]
    have e2 : b.f (pt (((s⁻¹ : ℝ) : ℂ) * w)) = pt w₀ := by rw [hbf _ hw', e1]; exact hw₀
    have h9 := S.shift K v g (b.field K g) (R n g) hv h4 hbs h7 _ hw' w₀ e2
    have h10 := rule_scale S hK hs0 (v := b.v) bH (((s⁻¹ : ℝ) : ℂ) * w) (gu K u T g)
    rw [h8, e1] at h10
    rw [hbg] at h9
    exact h9.trans h10

instance prob_J : IsProbabilityMeasure (J K) := N15_8Fin.isProb_field K .bare

theorem ae_swap {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {ν : Measure HField} [SFinite ν] {E : Set (X × HField)}
    (hE : MeasurableSet E) (h : ∀ x, ∀ᵐ g ∂ν, (x, g) ∉ E) : ∀ᵐ g ∂ν, ∀ᵐ x ∂μ, (x, g) ∉ E :=
  (Measure.ae_ae_comm (p := fun x g => (x, g) ∉ E) hE.compl).1 (ae_of_all _ h)

/-- Almost all branches of one field are continuous. -/
theorem cts_ae (S : Steps) (hK : narrow K) : ∀ᵐ g ∂J K, ∀ᵐ v ∂HA, Cts (RT K v g) := by
  have hE : MeasurableSet {p : ℂ × HField | p.1 ∈ H ∧ ¬ Cts (RT K p.1 p.2)} := by
    have h1 : MeasurableSet {p : ℂ × HField | p.1 ∈ H} := measurable_fst openH.measurableSet
    convert h1.diff (S.rmeas K hK).1 using 1
    ext p; constructor
    · exact fun h => ⟨h.1, fun h' => h.2 h'.2⟩
    · exact fun h => ⟨h.1, fun h' => h.2 ⟨h.1, h'⟩⟩
  have h2 := ae_swap (μ := HA) (ν := J K) hE fun v => by
    by_cases hv : v ∈ H
    · filter_upwards [S.fine K hK v hv] with g h h' using h'.2 ⟨h.cW, h.cV⟩
    · exact ae_of_all _ fun g h' => hv h'.1
  filter_upwards [h2] with g h3
  filter_upwards [h3, ae_restrict_mem openH.measurableSet] with v h4 h5
  by_contra h6
  exact h4 ⟨h5, h6⟩

/-- **Almost every pair of points.** -/
theorem rule_ae (S : Steps) (hK : narrow K) (hu : u ∈ H) (hT : radialStop (J K) (RT K u) 1 T) :
    ∀ᵐ g ∂(J K).restrict {g | (cu K u T g).separated}, ∀ᵐ p ∂HA.prod HA,
      (Rule K (fu K u T g p.1) (fu K u T g p.2) g ↔ Rule K p.1 p.2 (gu K u T g)) := by
  set P := (J K).restrict {g | (cu K u T g).separated} with hP
  obtain ⟨-, m2⟩ := S.rmeas K hK
  obtain ⟨hsm, φ, hφ, hφe⟩ := S.mmeas K hK u hu T hT.1
  have hGv := (S.markov K hK u hu T hT).1
  have hγ : AEMeasurable (gu K u T) P := hGv.2.1
  set γ := hγ.mk (gu K u T)
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  -- the good fields
  set G : HField → Prop := fun g => (cu K u T g).separated ∧ gu K u T g = γ g ∧ (∀ z ∈ H, φ (z, g) = fu K u T g z) ∧
    Extended (cu K u T g).f half (cu K u T g).U ∧ (cu K u T g).U ⊆ half
  have hG : ∀ᵐ g ∂P, G g := by
    filter_upwards [ae_restrict_mem₀ hsm, hγ.ae_eq_mk, ae_restrict_of_ae hφe, ae_restrict_of_ae (S.fine K hK u hu)] with g h1 h2 h3 h4
    obtain ⟨-, -, -, -, h5, -, h6⟩ := S.chart u (RT K u g) (T g) hu h4 h1
    exact ⟨h1, h2, h3 h1, h5, h6⟩
  set S0 : Set HField := (toMeasurable P {g | ¬ G g})ᶜ
  have hS0 : MeasurableSet S0 := (measurableSet_toMeasurable _ _).compl
  have hS1 : ∀ g ∈ S0, G g := fun g hg => by
    by_contra h; exact hg (subset_toMeasurable _ _ h)
  have hS2 : ∀ᵐ g ∂P, g ∈ S0 := by
    have h0 : P (toMeasurable P {g | ¬ G g}) = 0 := by rw [measure_toMeasurable]; exact hG
    exact measure_eq_zero_iff_ae_notMem.1 h0
  -- the bad triples
  set Rl := {p : (ℂ × ℂ) × HField | p.1.1 ∈ H ∧ p.1.2 ∈ H ∧ Cts (RT K p.1.1 p.2) ∧ Rule K p.1.1 p.1.2 p.2}
  set E : Set ((ℂ × ℂ) × HField) := {p | (p.1.1 ∈ H ∧ p.1.2 ∈ H ∧ p.2 ∈ S0) ∧
    ¬ (((φ (p.1.1, p.2), φ (p.1.2, p.2)), p.2) ∈ Rl ↔ (p.1, γ p.2) ∈ Rl)}
  have hE : MeasurableSet E := by
    have a1 : MeasurableSet {p : (ℂ × ℂ) × HField | p.1.1 ∈ H ∧ p.1.2 ∈ H ∧ p.2 ∈ S0} :=
      (measurable_fst.fst openH.measurableSet).inter ((measurable_fst.snd openH.measurableSet).inter (measurable_snd hS0))
    have a2 : Measurable fun p : (ℂ × ℂ) × HField => ((φ (p.1.1, p.2), φ (p.1.2, p.2)), p.2) :=
      ((hφ.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk (hφ.comp (measurable_fst.snd.prodMk measurable_snd))).prodMk measurable_snd
    have a3 : Measurable fun p : (ℂ × ℂ) × HField => (p.1, γ p.2) :=
      measurable_fst.prodMk (hγ.measurable_mk.comp measurable_snd)
    exact a1.inter ((a2 m2).iff (a3 m2)).compl
  set Λ : (ℂ × ℂ) × HField → (ℂ × ℂ) × HField := fun p => ((φ (p.1.1, p.2), p.1.2), p.2)
  have hΛ : Measurable Λ := ((hφ.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd).prodMk measurable_snd
  have hinj : InjOn Λ E := by
    rintro ⟨⟨z, w⟩, g⟩ ⟨⟨hz, -, hg⟩, -⟩ ⟨⟨z', w'⟩, g'⟩ ⟨⟨hz', -, -⟩, -⟩ h
    simp only [Λ, Prod.mk.injEq] at h
    obtain ⟨⟨h1, rfl⟩, rfl⟩ := h
    obtain ⟨-, -, h2, h3, h4⟩ := hS1 g hg
    dsimp only at hz hz'
    rw [h2 z hz, h2 z' hz'] at h1
    rw [(crd_of h3 h4).inj hz hz' h1]
  have hE' : MeasurableSet (Λ '' E) := hE.image_of_measurable_injOn hΛ hinj
  have h1 : ∀ᵐ g ∂P, ∀ᵐ p ∂HA.prod HA, (p, g) ∉ Λ '' E := ae_swap hE' fun ⟨v, w₁⟩ => by
    by_cases hv : v ∈ H
    · filter_upwards [ae_restrict_of_ae (rule_fix S hK hu hT hv)] with g hg
      rintro ⟨⟨⟨z, w⟩, g'⟩, ⟨⟨hz, hw, hg'⟩, hb⟩, he⟩
      simp only [Λ, Prod.mk.injEq] at he
      obtain ⟨⟨he, rfl⟩, rfl⟩ := he
      obtain ⟨k1, k2, k3, k4, k5⟩ := hS1 g' hg'
      dsimp only at hz hw hb
      obtain ⟨l1, l2⟩ := crd_eq k4 k5 hz
      obtain ⟨l3, l4⟩ := crd_eq k4 k5 hw
      rw [k3 z hz] at he
      obtain ⟨c1, c2, c3⟩ := hg k1 z hz (l1.trans (congrArg pt he))
      refine hb ?_
      have hr := c3 w hw _ l3
      rw [k3 z hz, k3 w hw, ← k2, he]
      exact ⟨fun h => ⟨hz, hw, c2, hr.1 h.2.2.2⟩, fun h => ⟨hv, l4, c1, hr.2 h.2.2.2⟩⟩
    · refine ae_of_all _ fun g => ?_
      rintro ⟨⟨⟨z, w⟩, g'⟩, ⟨⟨hz, hw, hg'⟩, hb⟩, he⟩
      simp only [Λ, Prod.mk.injEq] at he
      obtain ⟨⟨he, rfl⟩, rfl⟩ := he
      obtain ⟨-, -, k3, k4, k5⟩ := hS1 g' hg'
      rw [k3 z hz] at he
      exact hv (he ▸ (crd_eq k4 k5 hz).2)
  filter_upwards [h1, hS2, ae_restrict_of_ae (cts_ae S hK), given_ac hGv (cts_ae S hK)] with g h2 h3 h4 h5
  obtain ⟨k1, k2, k3, k4, k5⟩ := hS1 g h3
  have hc := crd_of k4 k5
  have hH : ∀ᵐ p ∂HA.prod HA, p.1 ∈ H ∧ p.2 ∈ H := (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem openH.measurableSet)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem openH.measurableSet))
  filter_upwards [ae_chart1 hc h2, hH, Measure.quasiMeasurePreserving_fst.ae (ae_chart hc h4), Measure.quasiMeasurePreserving_fst.ae h5]
    with p h6 h7 h8 h9
  have h10 : (p, g) ∉ E := fun h => h6 ⟨_, h, by simp only [Λ]; rw [k3 _ h7.1]⟩
  have h11 : ((φ (p.1, g), φ (p.2, g)), g) ∈ Rl ↔ (p, γ g) ∈ Rl := by
    by_contra h; exact h10 ⟨⟨h7.1, h7.2, h3⟩, h⟩
  rw [k3 _ h7.1, k3 _ h7.2, ← k2] at h11
  exact ⟨fun h => (h11.1 ⟨hc.maps h7.1, hc.maps h7.2, h8, h⟩).2.2.2, fun h => (h11.2 ⟨h7.1, h7.2, h9, h⟩).2.2.2⟩

/-- **49.1**, from the steps. -/
theorem Steps.repaired (S : Steps) : Stm49_1 := by
  intro K u T hK hu hT
  obtain ⟨hF, hs⟩ := S.sort K hK
  obtain ⟨hGv, -⟩ := S.markov K hK u hu T hT
  have hsm := (S.mmeas K hK u hu T hT.1).1
  refine ⟨hGv, ?_⟩
  have h1 : ∀ᵐ g ∂J K, Shape (plainFill K g) ∧ Sorted K (plainFill K g) g ∧ N36_2Fin.Sparse (plainFill K g) := hF.2.2.1.and hs
  filter_upwards [ae_restrict_mem₀ hsm, ae_restrict_of_ae h1, given_ac hGv h1, rule_ae S hK hu hT,
    ae_restrict_of_ae (S.fine K hK u hu), ae_restrict_of_ae (S.dom K hK hF u hu)] with g k1 ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ k2 k3 k4
  obtain ⟨-, c1, c2, c3, c4, c5, c6⟩ := S.chart u (RT K u g) (T g) hu k3 k1
  refine ⟨k1, c1, c2, c3, c4, c5, k4 _, S.block _ _ _ _ a1 a3 b1 b3 c4 c6 (k4 _) ?_⟩
  filter_upwards [k2, ae_chart2 (crd_of c4 c6) a2, b2] with p d1 d2 d3
  exact d2.trans (d1.trans d3.symm)

end IGBlueprint.Lib.N49_1Fin
