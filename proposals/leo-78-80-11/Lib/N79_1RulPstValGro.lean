import IGBlueprint.Lib.N79_1RulPstValPts
import IGBlueprint.Lib.N79_1RulGro
import IGBlueprint.Lib.N79_1RulRdgFin

/-!
# `ValueStep`, part 3: growth of the mean off both lines

`growTwo : GrowTwo`, as `Egz.ring_data` for one line. `seen_slow`: read in a disk of the held line through an injective map `F` of the half-plane with
values off both lines, the mean plus `Rdg.add` grows at most like a logarithm.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPstVal

open IGBlueprint IGBlueprint.Lib.N79_1Rul N79_1RulMov N79_1RulPst
open IGBlueprint.Lib.N79_1Rul.Law (line)
open IGBlueprint.Lib.N79_1Rul.Gro (ringW ringField ring_meas ringW_sub)
open IGBlueprint.Lib.N79_1Rul.Egz (ringOf rest ringOf_le ringOf_adm rest_harm ring_part cond_law)

variable {p : PairParameters} {I : AnnularCut} {second : Bool}

theorem offTwo_le (I : AnnularCut) (A C : Curve) : offTwo I A C ≤ I.window := interior_mono fun _ hz => hz.1

theorem growTwo : GrowTwo := by
  intro p hp hL I hI hs hma second n i E M hM
  have hP : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  have hle : ∀ h, seenTwo I second E (line p I second h) (stopAt p I second n i h) ≤ I.window := fun h => by
    unfold seenTwo
    split_ifs
    · exact offTwo_le I _ _
    · exact bot_le
  obtain ⟨X, mX, R, K, hK, hlaw⟩ := cond_law (N79_1PosSta.greenian_window hI).2 aemeasurable_id hle hM
  obtain ⟨G, hG, hG1, hG2⟩ := Gro.exists_weight (Gro.ring_green hI) ((ringW_sub I).trans ball_subset_closedBall)
  have hRm := ring_meas p hI
  have hne : Nonempty (Fld I.window) := ⟨0⟩
  have h1 : ∫⁻ h, G (ringField p I h) ∂I.gaussian p < ⊤ := by
    rw [← lintegral_map hG hRm, Gro.ring_law p hI]
    exact hG1
  filter_upwards [hlaw, ae_of_ae_map hK.1 (Gro.given_fin hK (hG.comp hRm) h1)] with h a1 a2 hhE hhl
  obtain ⟨b1, b2, b3⟩ := a1
  have hoff : seenTwo I second E (line p I second h) (stopAt p I second n i h) = offTwo I (line p I second h) (stopAt p I second n i h) :=
    ite_eq_left ⟨hhE, hhl⟩
  rw [hoff] at b2 b3
  have hpart := ring_part (p := p) hI (offTwo_le I _ _) b2 b3
  exact ⟨b2, hG2 _ ((Measure.isProbabilityMeasure_map_iff hRm.aemeasurable).2 b1) (by rw [lintegral_map hG hRm]; exact a2.2) _ _ (ringOf_le I _)
    (ringOf_adm I _) (rest_harm hI (offTwo_le I _ _) b2) hpart⟩

/-! ### Growth in a disk -/

variable {A : Curve} {D : Chamber} {a : ℂ → ℝ} {F : ℂ → ℂ}

open IGBlueprint.Lib.N79_1Rul.Gro (zeta corr Slow slow_bdd slow_turn slow_congr zeta_diff zeta_maps disk_inj zeta_inj)
open IGBlueprint.Lib.N43_5Fin (ivt ivt_mem conf_ivt)
open SupercriticalConformalCovariance (IsConformalBijection)
open IGBlueprint.AnnularCut (γ)

/-- A turn of a chart, read through an injective map of the half-plane. -/
theorem turn_slow {G : ℂ → ℂ} {b : ℂ → ℝ} (hG : DifferentiableOn ℂ G H) (hGi : InjOn G H) (hb : Lift H G b)
    (hF : DifferentiableOn ℂ F H) (hFi : InjOn F H) (hFm : MapsTo F H H) : Slow fun y => b (F y) := by
  obtain ⟨β, hβ⟩ := IGBlueprint.Lib.N31_5Fin.Com.exists_lift_H hF hFi
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  have h1 : Lift H (G ∘ F) fun y => β y + b (F y) := by
    refine ⟨hβ.1.add (hb.1.comp hF.continuousOn hFm), fun y hy => ?_⟩
    have h2 := (hF.differentiableAt (hHo.mem_nhds hy)).hasDerivAt
    have h3 := (hG.differentiableAt (hHo.mem_nhds (hFm hy))).hasDerivAt
    rw [(h3.comp y h2).deriv, mul_comm]
    exact N4_1.argOf_mul' (hβ.2 y hy) (hb.2 _ (hFm hy))
  refine slow_congr ((slow_turn (hG.comp hF hFm) (hGi.comp hFi hFm) h1).add ((slow_turn hF hFi hβ).smul (-1))) fun y _ => ?_
  show b (F y) = β y + b (F y) + -1 * β y
  ring

theorem corr_slowF (hI : I.marked) (hD : D ∈ I.disks A second) (ha : Lift H (localCoord D.chart) a) (hi : InjOn (zeta I D) H)
    (hF : DifferentiableOn ℂ F H) (hFi : InjOn F H) (hFm : MapsTo F H H) : Slow fun y => corr p I second D a (F y) := by
  have hd := (disk_map hD).1
  have h1 : Lift H (zeta I D) fun z => (localCoord D.chart z).im + a z := by
    refine ⟨(Complex.continuous_im.comp_continuousOn hd.continuousOn).add ha.1, fun z hz => ?_⟩
    have h2 : HasDerivAt (localCoord D.chart) (deriv (localCoord D.chart) z) z :=
      (hd.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)).hasDerivAt
    rw [show deriv (zeta I D) z = Complex.exp (localCoord D.chart z - (I.modulus : ℂ)) * deriv (localCoord D.chart) z from
      ((h2.sub_const _).cexp).deriv]
    have h3 := N49_1Fin.argOf_exp (localCoord D.chart z - (I.modulus : ℂ))
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h3
    exact N4_1.argOf_mul' h3 (ha.2 z hz)
  have h2 := turn_slow hd (disk_inj hD) ha hF hFi hFm
  have h3 : Slow fun y => (localCoord D.chart (F y)).im :=
    slow_congr ((turn_slow (zeta_diff hD) hi h1 hF hFi hFm).add (h2.smul (-1))) fun z _ => by
      show _ = (localCoord D.chart (F z)).im + a (F z) + -1 * a (F z)
      ring
  obtain ⟨C, hC⟩ := (N79_1PosSta.mean_spec p hI).2.2.1
  have h4 : Slow fun y => I.regularMean p (localCoord D.chart (F y)) := slow_bdd fun z hz => hC _ ((disk_map hD).2 (hFm hz))
  exact ((h4.add (h3.smul (-γ p))).add (h2.smul (-chi p.q))).add (slow_bdd (C := |lift p second|) fun _ _ => le_rfl)

/-- The mean read in the disk is `rest` on the ring plus `corr`. -/
theorem rest_corr (hI : I.marked) (hD : D ∈ I.disks A second) (g : ℂ → ℝ) {z : ℂ} (hz : z ∈ H) :
    g (place I D z) + Rdg.add p I second D a z = rest p I g (zeta I D z) + corr p I second D a z := by
  have h1 := N79_1PosSta.read_mean p hI ((disk_map hD).2 hz)
  have h2 : localCoord I.map (zeta I D z) = place I D z := rfl
  have h3 : place I D z = localCoord (I.logPoint ∘ value) (localCoord D.chart z) := rfl
  unfold rest corr lift Rdg.add
  rw [h2, h3]
  simp only
  linarith

/-- **Growth in a disk**, through an injective map `F` with values off both lines. -/
theorem seen_slow (hI : I.marked) (hD : D ∈ I.disks A second) (ha : Lift H (localCoord D.chart) a) (hi : InjOn (zeta I D) H)
    (hF : DifferentiableOn ℂ F H) (hFi : InjOn F H) (hFm : MapsTo F H H) {V : Window} {g : ℂ → ℝ} (hV : ∀ y ∈ H, place I D (F y) ∈ points V)
    (hg : N26_2.logBound (rest p I g) (points (ringOf I V)) (points (ringOf I V))ᶜ) :
    Slow fun y => g (place I D (F y)) + Rdg.add p I second D a (F y) := by
  have hm : ∀ y ∈ H, (zeta I D ∘ F) y ∈ points (ringOf I V) \ (points (ringOf I V))ᶜ := fun y hy => by
    have h : (zeta I D ∘ F) y ∈ points (ringOf I V) := by
      rw [Egz.points_ringOf hI]; exact ⟨zeta_maps hD (hFm hy), hV y hy⟩
    exact ⟨h, fun h' => h' h⟩
  have hc : IsConformalBijection (zeta I D ∘ F) H ((zeta I D ∘ F) '' H) :=
    ⟨(zeta_diff hD).comp hF hFm, (hi.comp hFi hFm).bijOn_image⟩
  have hs : Slow (rest p I g ∘ (zeta I D ∘ F)) := fun r => by
    refine ⟨N26_2.chartBound_of_logBound' hg (hc.1.mono inter_subset_left) (hc.2.injOn.mono inter_subset_left) fun z hz => hm z hz.1, ?_⟩
    have h2 := conf_ivt hc
    exact N26_2.chartBound_of_logBound' (g := (zeta I D ∘ F) ∘ ivt) hg (h2.1.mono inter_subset_left) (h2.2.injOn.mono inter_subset_left)
      fun z hz => hm _ (ivt_mem hz.1)
  exact slow_congr (hs.add (corr_slowF (p := p) hI hD ha hi hF hFi hFm)) fun y hy => rest_corr hI hD g (hFm hy)

end IGBlueprint.Lib.N79_1RulPstVal
