import IGBlueprint.Lib.N79_1FsdCen
import IGBlueprint.Lib.N79_1FsdChr
import IGBlueprint.Lib.N79_1FsvIni
import IGBlueprint.Lib.N79_1FobNoi
import IGBlueprint.Lib.N37_2FinHar
import IGBlueprint.Lib.N21_2ClopenCov
import IGBlueprint.Lib.N25_1FinCut

/-!
# Node 79.1, second line: `DiskStep`

From the plane to the disc. In the chart of the stub the field of the disc is Gaussian on `dom t \ {0}` with the mean `pulled` (`plane_char`), since by `Hull` this set is an
open and closed part of the preimage of `rest`. `off_centre` collects this; `centre` fills in the point 0.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N79_1Fsd

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob IGBlueprint.Lib.N79_1Fsv IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N79_1F

variable {p : PairParameters} {v : ℝ} {k : Smp p} {Y : Smp p → Radial} {t : ℝ≥0}

theorem compact_gen {e : PlaneRay} (h : e.generated) (s : ℝ) : IsCompact (e.trace s) :=
  N25_1Fin.isCompact_trace' (continuous_iff_continuousAt.2 fun x => (h (x + 1)).2.2.1.continuousAt (Iic_mem_nhds (lt_add_one x))) (h 0).1 s

/-- The preimage of what the lines leave. -/
def pre (p : PairParameters) (v : ℝ) (Y : Smp p → Radial) (t : ℝ≥0) (k : Smp p) : Set ℂ := {w | w ∈ D \ {0} ∧ chart p v k w ∈ rest p v Y t k}

theorem hull_mem (hH : Hull p v Y k t) {w : ℂ} (hw : w ∈ (Y k).dom t \ {0}) :
    chart p v k w ∈ pt ⁻¹' unboundedComp ((one p k).trace 1 ∪ (two p k).trace (clk p v Y k t)) := hH ▸ mem_image_of_mem _ hw

theorem dom_pre (hD : (Y k).dom t ⊆ D) (hH : Hull p v Y k t) : (Y k).dom t \ {0} ⊆ pre p v Y t k := fun w hw =>
  ⟨⟨hD hw.1, hw.2⟩, fun h => N21_3.unboundedComp_subset _ (hull_mem hH hw) (mem_image_of_mem pt h)⟩

section
variable (hf : reciprocalDisk ((one p k).trace 1) 1 ((one p k).inv 1)) (h1 : (one p k).generated) (h2 : (two p k).generated)
include hf h1 h2

theorem pre_open : IsOpen (pre p v Y t k) :=
  (N79_1For.chart_diff (v := v) hf).continuousOn.isOpen_inter_preimage N79_1For.open_D (rest_open h1 h2)

/-- The domain of the disc is closed in the preimage. -/
theorem pre_diff (hH : Hull p v Y k t) : IsOpen (pre p v Y t k \ ((Y k).dom t \ {0})) := by
  set K := (one p k).trace 1 ∪ (two p k).trace (clk p v Y k t) with hKd
  have hK : IsClosed K := (N21_2Fin.trace_closed h1 1).union (N21_2Fin.trace_closed h2 _)
  have hKc : IsCompact K := (compact_gen h1 1).union (compact_gen h2 _)
  have hV : IsOpen (unboundedComp K) := ((hKc.image OnePoint.continuous_coe).isClosed.isOpen_compl).connectedComponentIn
  have e : pre p v Y t k \ ((Y k).dom t \ {0}) = (D \ {0}) ∩ chart p v k ⁻¹' (Kᶜ \ (N21_3.planePart (unboundedComp K) hV : Set ℂ)) := by
    ext w
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      refine ⟨a, b, fun hc => c ?_⟩
      have h3 : chart p v k w ∈ pt ⁻¹' unboundedComp K := N21_3.mem_planePart.1 hc
      rw [← hH] at h3
      obtain ⟨w', hw', he⟩ := h3
      have hD : w' ∈ D \ {0} := ⟨RadSew.radialDomain_subset_D hw'.1, hw'.2⟩
      rwa [← N79_1For.chart_inj hf hD a he]
    · rintro ⟨a, b, c⟩
      exact ⟨⟨a, b⟩, fun h => c (N21_3.mem_planePart.2 (hull_mem hH h))⟩
  rw [e]
  exact (N79_1For.chart_diff (v := v) hf).continuousOn.isOpen_inter_preimage N79_1For.open_D (N21_3.isOpen_compl_diff_planePart hK hV)

/-- On tests of the domain the two variances agree. -/
theorem pre_cov (hO : IsOpen ((Y k).dom t)) (hD : (Y k).dom t ⊆ D) (hH : Hull p v Y k t) {ψ : DiskTest} (hψ : tsupport ψ ⊆ (Y k).dom t \ {0}) :
    greenCov (pre p v Y t k) ψ ψ = greenCov ((Y k).dom t \ {0}) ψ ψ := by
  have e : (N2_3R.incl dWin ⊤ ψ : ℂ → ℝ) = ψ := N21_1Sealed.coe_incl le_top ψ
  have hU := hO.sdiff (isClosed_singleton (x := (0 : ℂ)))
  have h3 := N21_2.greenCov_clopen_inter (pre_open (v := v) (Y := Y) (t := t) hf h1 h2) hU (pre_diff hf h1 h2 hH) (N2_3R.incl dWin ⊤ ψ) (N2_3R.incl dWin ⊤ ψ) (by rw [e]; exact hψ) (by rw [e]; exact hψ)
  rwa [e, inter_eq_right.2 (dom_pre hD hH)] at h3

/-- The summand is harmonic. -/
theorem smd_harm : Harmonic (D \ {0}) (smd p v k) := fun w hw => by
  have a1 : AnalyticAt ℂ (chart p v k) w := (N79_1For.chart_diff hf).analyticAt (N79_1For.open_D.mem_nhds hw)
  have a2 := N4_1.harmonicAt_comp (N37_2Fin.term_harmonic (h1 1) (ps p) _ (N79_1For.chart_ext (v := v) hf hw)) a1
  exact ((InnerProductSpace.harmonicAt_const _).sub a2).add (InnerProductSpace.harmonicAt_const _)

/-- **The mean in the chart**: it is harmonic with the values `pulled`. -/
theorem pull_rep {T : PlaneField} (hT : HarmonicDist T (rest p v Y t k)) : Harmonic (pre p v Y t k) (pulled p v k T) ∧
    ∀ ψ : Test punctured, tsupport ψ ⊆ pre p v Y t k → pullAdd punctured (chart p v k) (smd p v k) T ψ = ∫ z, pulled p v k T z * ψ z := by
  obtain ⟨g, g1, g2⟩ := hT
  have hR := rest_open (v := v) (Y := Y) (t := t) h1 h2
  have hO := pre_open (v := v) (Y := Y) (t := t) hf h1 h2
  have hc := conf_chart (v := v) hf
  have hh := smd_harm (v := v) hf h1 h2
  have e : EqOn (pulled p v k T) (fun w => g (chart p v k w) + smd p v k w) (pre p v Y t k) := fun w hw => by
    show pulled p v k T w = g (chart p v k w) + smd p v k w
    unfold pulled smd
    rw [N26_2.hvalue_eq hR (subset_univ _) g1 g2 hw.2]; ring
  have h3 : Harmonic (pre p v Y t k) (fun w => g (chart p v k w) + smd p v k w) := fun w hw =>
    (N4_1.harmonicAt_comp (g1 _ hw.2) (hc.1.analyticAt (N79_1For.open_D.mem_nhds hw.1))).add (hh w hw.1)
  refine ⟨fun w hw => (InnerProductSpace.harmonicAt_congr_nhds (by filter_upwards [hO.mem_nhds hw] with x hx using e hx)).2 (h3 w hw), fun ψ hψ => ?_⟩
  have hpu : points punctured = D \ {0} := N79_1For.points_punct
  have hd : DifferentiableOn ℂ (chart p v k) (points punctured) := hpu ▸ hc.1
  have hi : InjOn (chart p v k) (points punctured) := hpu ▸ hc.2.injOn
  have hm : MapsTo (chart p v k) (points punctured) (points (⊤ : Window)) := mapsTo_univ _ _
  have hs : ContinuousOn (smd p v k) (points punctured) := hpu ▸ smd_cont hf
  obtain ⟨χ, p1, p2⟩ := N21_2Fin.exists_push (U := ⊤) hd hi hm ψ
  have key : ∀ u : ℂ → ℝ, ContinuousOn u (pre p v Y t k) → Integrable fun w => u w * ψ w := fun u hu => by
    refine Continuous.integrable_of_hasCompactSupport (continuous_of_tsupport fun x hx => ?_) ψ.hasCompactSupport.mul_left
    exact (hu.continuousAt (hO.mem_nhds (hψ (tsupport_mul_subset_right hx)))).mul ψ.continuous.continuousAt
  have k1 : ContinuousOn (fun w => g (chart p v k w)) (pre p v Y t k) :=
    ContinuousOn.comp (fun w hw => (g1 w hw).1.continuousAt.continuousWithinAt) (hc.1.continuousOn.mono fun w hw => hw.1) fun w hw => hw.2
  rw [p1.apply hd hi hm hs, g2 _ (p2.trans (by rintro _ ⟨z, hz, rfl⟩; exact (hψ hz).2)), p1.integral hd hi hm,
    ← integral_add (key _ k1) (key _ (hs.mono fun w hw => hpu ▸ hw.1))]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  show g (chart p v k w) * ψ w + smd p v k w * ψ w = pulled p v k T w * ψ w
  by_cases hw : w ∈ tsupport ψ
  · rw [e (hψ hw)]; ring
  · rw [image_eq_zero_of_notMem_tsupport hw]; ring

end

/-- A test of the disc which vanishes near 0, as a test of the punctured disc. -/
def toP (ψ : DiskTest) (h : (0 : ℂ) ∉ tsupport ψ) : Test punctured := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, fun z hz => by
  show z ∈ points punctured
  rw [N79_1For.points_punct]
  exact ⟨by rw [← N21_1Pair.points_diskWin]; exact ψ.tsupport_subset hz, fun h' => h (by rw [← show z = 0 from h']; exact hz)⟩⟩

theorem toP_restrict (T : DiskField) (ψ : DiskTest) (h : (0 : ℂ) ∉ tsupport ψ) : restrictField punctured T (toP ψ h) = T ψ :=
  N21_2Fin.restrict_eval N21_2Fin.punctured_le T (toP ψ h) ψ rfl

/-- **The data off the centre.** -/
theorem off_centre (hp : p.good) {φ : Smp p → DiskField} (hYm : Measurable Y) (hY : ∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) (hφ : Starts p v φ) (hB : Based p v φ)
    (hH : ∀ᵐ k ∂wpField (ps p).r, Hull p v Y k t) {N : Smp p → PlaneField} (hN : PlaneMean p v Y t N) :
    ∃ B, Off (Gw p v Y t) (wpField (ps p).r) φ (fun k => (fore p v (gap p k)).harmonic p.q (cst p)) (fun k => (Y k).dom t) (fun k => pulled p v k (N k)) B := by
  have hP := N79_1Fst.prob_wp hp
  obtain ⟨B, hBd⟩ := fore_bdd p v
  have hG : Gw p v Y t ≤ _ := N21_3.readSigma_le (wpField (ps p).r) fun k => ((one p k).record (ps p).ρ 1, (two p k).record (ps p).ρ (clk p v Y k t), cod t (Y k))
  have g1 : ∀ᵐ k ∂wpField (ps p).r, (one p k).generated := (ae_canon hp).mono fun k h T => (h.2 T).1
  have g2 : ∀ᵐ k ∂wpField (ps p).r, (two p k).generated := N79_1For.ae_two hp (Q := fun x => x.1.generated) (N40_2Rep.ae_generated (ps_good hp))
  have hf : ∀ᵐ k ∂wpField (ps p).r, reciprocalDisk ((one p k).trace 1) 1 ((one p k).inv 1) := g1.mono fun k h => (N24_5Ray.atTip_of_generated h 1).1
  have hdom : ∀ᵐ k ∂wpField (ps p).r, IsOpen ((Y k).dom t) ∧ (Y k).dom t ⊆ D ∧ (0 : ℂ) ∈ (Y k).dom t := hY.mono fun k hk =>
    ⟨RadGen.isOpen_radialDomain (hk.marked.1.1.comp continuous_real_toNNReal).continuousOn, fun _ h => RadSew.radialDomain_subset_D h,
      RadGen.zero_mem_radialDomain (hk.marked.1.1.comp continuous_real_toNNReal).continuousOn⟩
  -- the mean in the chart
  have hR : ∀ᵐ k ∂wpField (ps p).r, Harmonic ((Y k).dom t \ {0}) (pulled p v k (N k)) ∧ ∀ ψ : Test punctured, tsupport ψ ⊆ (Y k).dom t \ {0} →
      pullAdd punctured (chart p v k) (smd p v k) (N k) ψ = ∫ z, pulled p v k (N k) z * ψ z := by
    filter_upwards [g1, g2, hf, hdom, hH, hN.harm] with k a1 a2 a3 a4 a5 a6
    have h3 := pull_rep a3 a1 a2 a6
    have h4 := dom_pre a4.2.1 a5
    exact ⟨fun w hw => h3.1 w (h4 hw), fun ψ hψ => h3.2 ψ (hψ.trans h4)⟩
  have hch : ∀ (ψ : DiskTest) (h : (0 : ℂ) ∉ tsupport ψ), ∀ᵐ k ∂wpField (ps p).r, condExp (Gw p v Y t) (wpField (ps p).r) (fun x => cis (φ x ψ)) k =
      charGaussian (pullAdd punctured (chart p v k) (smd p v k) (N k) (toP ψ h)) (greenCov (pre p v Y t k) ψ ψ) := fun ψ h => by
    have h3 := plane_char hp hB hN (toP ψ h)
    simp only [toP_restrict] at h3
    exact h3
  have hoff : ∀ (ψ : DiskTest), (0 : ℂ) ∉ tsupport ψ → ∀ {A : Set ℂ}, tsupport ψ ⊆ A → tsupport ψ ⊆ A \ {0} := fun ψ h A hA z hz =>
    ⟨hA hz, fun h' => h (by rw [← show z = 0 from h']; exact hz)⟩
  refine ⟨B, hG, hφ.meas, noise hp hφ, hY.mono fun k hk => ⟨harm_fore _, fun z _ => hBd _ hk.mem z⟩, ?_, fun K hK => ?_, fun ψ h => ?_, fun χ ψ hχ hψ E hE hEA => ?_, ?_⟩
  · filter_upwards [hdom, hR] with k a b using ⟨a.1, a.2.1, a.2.2, b.1⟩
  · have hm : MeasurableSet {c : IGBlueprint.Lib.N21_1Pair.RadialCode | K ⊆ dm t c} := measurableSet_dm t hK
    refine ⟨(fun k => cod t (Y k)) ⁻¹' {c | K ⊆ dm t c}, N22_1Fin.mem_readSigma.2 ⟨((measurable_cod t).comp hYm) hm, univ ×ˢ (univ ×ˢ {c | K ⊆ dm t c}),
      MeasurableSet.univ.prod (MeasurableSet.univ.prod hm), ae_of_all _ fun k => by simp⟩, hY.mono fun k hk => ?_⟩
    show K ⊆ (Y k).dom t ↔ K ⊆ dm t (cod t (Y k))
    rw [dm_cod ⟨hk.marked.1.1, hk.marked.1.2.1⟩ hk.marked.2.1 t]
  · filter_upwards [hch ψ h, hR, hdom, g1, g2, hf, hH] with k a1 a2 a3 a4 a5 a6 a7 hs
    rw [a1, a2.2 _ (hoff ψ h hs), pre_cov a6 a4 a5 a3.1 a3.2.1 a7 (hoff ψ h hs)]; rfl
  · have hdψ : (0 : ℂ) ∉ tsupport (dirTest ψ) := fun h => hψ ((N21_1Pair.disk_dirTest_spec ψ).2 h)
    have hsum : (0 : ℂ) ∉ tsupport (χ + dirTest ψ : DiskTest) := fun h => (tsupport_add _ _ h).elim hχ hdψ
    rw [← setIntegral_condExp hG (int_cis hφ.meas (χ + dirTest ψ)) hE, ← setIntegral_condExp hG (int_cis hφ.meas χ) hE, ← integral_const_mul]
    refine setIntegral_congr_ae (hG _ hE) ?_
    filter_upwards [hch _ hsum, hch _ hχ, hR, hdom, g1, g2, hf, hH, hEA] with k a1 a2 a3 a4 a5 a6 a7 a8 a9 hk
    have hs := hoff ψ hψ (a9 hk)
    have hds := (N21_1Pair.disk_dirTest_spec ψ).2.trans hs
    rw [a1, a2]
    let Q : Window := ⟨pre p v Y t k, pre_open a7 a5 a6⟩
    have hQ : Q ≤ dWin := fun z hz => by
      show z ∈ points dWin
      rw [N21_1Pair.points_diskWin]; exact hz.1.1
    have b1 : greenCov (pre p v Y t k) (χ + dirTest ψ : DiskTest) (χ + dirTest ψ : DiskTest) = greenCov (pre p v Y t k) χ χ + 2 * (∫ z, ψ z * χ z) + ∫ z, ψ z * dirTest ψ z :=
      N24_2Fin.cov_quad (A := Q) hQ (hs.trans (dom_pre a4.2.1 a8)) χ
    have b2 : toP (χ + dirTest ψ) hsum = toP χ hχ + toP (dirTest ψ) hdψ := by ext z; rfl
    have b3 : pullAdd punctured (chart p v k) (smd p v k) (N k) (toP (dirTest ψ) hdψ) = 0 := by
      rw [a3.2 _ hds]
      have hz' : (ψ : ℂ → ℝ) ∈ QuantumZipper.zeroSpace ((Y k).dom t \ {0}) := ⟨ψ.contDiff, ψ.hasCompactSupport, hs⟩
      have h5 := LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic (a4.1.sdiff isClosed_singleton) a3.1 (LQGMetric.MarkovZB.zsTest hz') hs
      show ∫ z, pulled p v k (N k) z * dirTest ψ z = 0
      simp_rw [(N21_1Pair.disk_dirTest_spec ψ).1, N2_2Integrand.negLap_eq (ψ.contDiff.of_le (by simp))]
      exact h5
    rw [b1, b2, map_add, b3, add_zero]
    unfold charGaussian lc
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  · filter_upwards [hR] with k a
    refine ⟨pullAdd punctured (chart p v k) (smd p v k) (N k), fun ψ hs => a.2 ψ fun z hz => ⟨hs hz, ?_⟩⟩
    have h3 : z ∈ points punctured := ψ.tsupport_subset hz
    rw [N79_1For.points_punct] at h3
    exact h3.2

/-- **`DiskStep`: from the plane to the disc, with the centre.** -/
theorem diskStep : N79_1Fsv.DiskStep := by
  intro p hp v Y φ hYm hY hφ hB hH t ht N hN
  obtain ⟨B, h⟩ := off_centre hp hYm hY hφ hB (hH.mono fun k hk => hk t ht) hN
  exact centre h

end IGBlueprint.Lib.N79_1Fsd
