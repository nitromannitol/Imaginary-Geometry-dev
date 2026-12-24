import IGBlueprint.Lib.N79_1RulEdgDsk
import IGBlueprint.Lib.N79_1RulGau
import IGBlueprint.Lib.N79_1PosFsm

/-!
# Node 79.1, `EdgeStep`: on the two edges the held line does not change the mean

`edgeStep`. The ring field has zero trace at the two edges almost surely (`trace_ae`), so also under almost every conditional law. By `disk_edge` the
mean in a disk, minus `corr`, tends to 0 at each edge point of the wall. The rest is `corr`, whose limits are the edge data of `regularMean`.
Nothing is asked of the held line: neither that it is a local set, nor its order with its copies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N79_1Rul.Edg

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1Rul.Gro
open IGBlueprint.Lib.N46_3Fin.RdX (Tr tr_free)

variable {p : PairParameters} {I : AnnularCut}

/-- The ring field has zero trace at both edges. -/
theorem trace_ae (p : PairParameters) (hI : I.marked) {b σ : ℝ} (he : IsEdge I.modulus b σ) : ∀ᵐ h ∂I.gaussian p, EdgeTrace p I b σ h := by
  refine ae_all_iff.2 fun c => ae_all_iff.2 fun r => ?_
  by_cases hr : (0 : ℝ) < r ∧ (r : ℝ) < Real.pi ∧ (r : ℝ) < I.modulus
  · have h1 := tr_free (W := ringW I) (m := fun _ => 0) (τ := fun _ => 0) (ring_green hI).2 (fun _ _ => InnerProductSpace.harmonicAt_const _)
      (edge_chart (c := c) he hr.1 hr.2.1 hr.2.2) continuousOn_const 0
    rw [← ring_law p hI] at h1
    filter_upwards [ae_of_ae_map (ring_meas p hI).aemeasurable h1] with h h2 _ _ _ using h2
  · exact Eventually.of_forall fun h h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hr

/-- An almost sure property holds almost surely under almost every conditional law. -/
theorem given_ae {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (hK : Given P F G K) {T : Y → Prop} (h : ∀ᵐ y ∂P.map G, T y) :
    ∀ᵐ x ∂P.map F, ∀ᵐ y ∂K x, T y := by
  set N := toMeasurable (P.map G) {y | ¬ T y} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : P.map G N = 0 := by rw [hN, measure_toMeasurable]; exact h
  have hW : Measurable (N.indicator fun _ => (⊤ : ℝ≥0∞)) := measurable_const.indicator hNm
  have h1 : ∫⁻ ω, N.indicator (fun _ => (⊤ : ℝ≥0∞)) (G ω) ∂P < ⊤ := by
    rw [← lintegral_map' hW.aemeasurable hK.2.1, lintegral_indicator hNm, setLIntegral_const, hN0, mul_zero]
    exact ENNReal.zero_lt_top
  filter_upwards [given_fin hK hW h1] with x hx
  have h2 := hx.2
  rw [lintegral_indicator hNm, setLIntegral_const] at h2
  have h3 : K x N = 0 := by
    by_contra h4
    rw [ENNReal.top_mul h4] at h2
    exact lt_irrefl _ h2
  exact measure_mono_null (subset_toMeasurable _ _) h3

theorem im_tendsto (V : Set ℂ) (c b y : ℝ) :
    Tendsto (fun w : ℂ => c * w.im) (𝓝[V] ((b : ℂ) + y * Complex.I)) (𝓝 (c * y)) := by
  have h := (Complex.continuous_im.const_mul c).tendsto ((b : ℂ) + y * Complex.I)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero,
    zero_add] at h
  exact h.mono_left nhdsWithin_le_nhds

end IGBlueprint.Lib.N79_1Rul.Edg

namespace IGBlueprint.Lib.N79_1Rul

open IGBlueprint IGBlueprint.AnnularCut

/-- **On the two edges the held line does not change the mean**: the limit is the old datum, corrected by the turn of the chart. -/
theorem edgeStep : EdgeStep := by
  intro p hp _ I hI _ _ second K hK
  have hP := gaussStep p I hp hI
  obtain ⟨G, hG, hG1, hG2⟩ := Gro.exists_weight (Gro.ring_green hI) ((Gro.ringW_sub I).trans ball_subset_closedBall)
  have hRm := Gro.ring_meas p hI
  have h1 : ∫⁻ h, G (Gro.ringField p I h) ∂onHeld p I second < ⊤ := by
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt ?_
    rw [← lintegral_map hG hRm, Gro.ring_law p hI]
    exact hG1
  have : IsFiniteMeasure (onHeld p I second) := by unfold onHeld; infer_instance
  have tr : ∀ {b σ : ℝ}, Edg.IsEdge I.modulus b σ →
      ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)), ∀ᵐ h ∂K A, Edg.EdgeTrace p I b σ h := fun he =>
    Edg.given_ae hK (by rw [Measure.map_id]; exact ae_restrict_of_ae (Edg.trace_ae p hI he))
  have e0 : Edg.IsEdge I.modulus 0 1 := Or.inl ⟨rfl, rfl⟩
  have e1 : Edg.IsEdge I.modulus I.modulus (-1) := Or.inr ⟨rfl, rfl⟩
  filter_upwards [Gro.given_fin hK (hG.comp hRm) h1, tr e0, tr e1] with A hA t0 t1 D hD a m hm x y _
  have hlog := hG2 _ ((Measure.isProbabilityMeasure_map_iff hRm.aemeasurable).2 hA.1) (by rw [lintegral_map hG hRm]; exact hA.2)
  -- the limit at an edge from the limit of the mean of the strip
  have key : ∀ {b σ v : ℝ}, Edg.IsEdge I.modulus b σ → (∀ᵐ h ∂K A, Edg.EdgeTrace p I b σ h) →
      D.chart (realPt x) = pt ((b : ℂ) + y * Complex.I) → (∀ᶠ t in 𝓝 x, ∃ s : ℝ, D.chart (realPt t) = pt ((b : ℂ) + s * Complex.I)) →
      Tendsto (I.regularMean p) (𝓝[I.openStrip] ((b : ℂ) + y * Complex.I)) (𝓝 (v + γ p * y)) →
        Tendsto (fun z => m z + chi p.q * a z) (𝓝[H] (x : ℂ)) (𝓝 (v + lift p second)) := fun {b σ v} he ht hx hn hv => by
    obtain ⟨k1, k2⟩ := Edg.disk_edge hI hD hA.1 hlog he ht hm hx hn
    have k3 := ((hv.sub (Edg.im_tendsto I.openStrip (γ p) b y)).comp k1).add_const (lift p second)
    refine ((k2.add k3).congr' (Eventually.of_forall fun z => ?_)).trans_eq ?_
    · show m z - Gro.corr p I second D a z + (I.regularMean p (localCoord D.chart z) - γ p * (localCoord D.chart z).im + lift p second) = _
      unfold Gro.corr; ring
    · congr 1; ring
  refine ⟨fun hb hy => ?_, fun hb hy => ?_⟩
  · refine key e0 t0 (by rw [hb.1]; congr 1; simp) ?_ ?_
    · filter_upwards [hb.2] with t ht
      obtain ⟨z, hz, h2⟩ := ht
      exact ⟨z.im, by rw [← h2]; exact congrArg pt (Complex.ext (by simpa using hz) (by simp))⟩
    · have h2 := N79_1PosSta.mean_left p hI (y := y) hy
      rwa [Complex.ofReal_zero, zero_add]
  · refine key e1 t1 hb.1 ?_ (N79_1Pos.Fsm.mean_right p hI hy)
    filter_upwards [hb.2] with t ht
    obtain ⟨z, hz, h2⟩ := ht
    exact ⟨z.im, by rw [← h2]; exact congrArg pt (Complex.ext (by simpa using hz) (by simp))⟩

end IGBlueprint.Lib.N79_1Rul
