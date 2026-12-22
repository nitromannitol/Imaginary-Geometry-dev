import IGBlueprint.Lib.N8_2FinRst
import IGBlueprint.Lib.N6_3Past
import IGBlueprint.Lib.N6_3Fix

/-!
# Node 8.2: the restart at a fixed time, for integrals, and the past of a stage

`markov_lint`: the restart identity for an a.e. measurable function of a past statistic and of the
restarted path. `sP t a`: the driver of `a` up to `t`, at rational times. It determines the state of the
stage at `t` (`cutS_congr`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (pushed)
open IGBlueprint.Lib.StageMarkov (rpath)
open IGBlueprint.Lib.N3_2 (fillChart)
open IGBlueprint.Lib.N6_3 (rker measurable_rpath isFiniteKernel_rker markov_joint pastσ kpath
  measurable_kpath_past)
open InteractingSLE (IsGeneratingTrace)

theorem measurableSet_late (t : ℝ≥0) : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life} :=
  measurableSet_lt measurable_const PathMeasurable.measurable_life

/-- **The restart identity for integrals.** -/
theorem markov_lint {X : Type} [MeasurableSpace X] {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    {t : ℝ≥0} (ht : 0 < t) {Φ : Stage → X}
    (hΦ : ∀ S, MeasurableSet S → StageMarkov.PastMeasurable w t (Φ ⁻¹' S)) (hΦm : Measurable Φ)
    {ψ : X × Curve → ℝ≥0∞}
    (hψ : AEMeasurable ψ (((stageLaw K w).restrict {a | (t : ℝ≥0∞) < a.life}).map
      fun a => (Φ a, rpath w t a))) :
    ∫⁻ a in {a | (t : ℝ≥0∞) < a.life}, ψ (Φ a, rpath w t a) ∂stageLaw K w =
      ∫⁻ a in {a | (t : ℝ≥0∞) < a.life}, ∫⁻ c, ψ (Φ a, c) ∂rker hK w t a ∂stageLaw K w ∧
    AEMeasurable (fun a => ∫⁻ c, ψ (Φ a, c) ∂rker hK w t a)
      ((stageLaw K w).restrict {a | (t : ℝ≥0∞) < a.life}) := by
  have := isFiniteKernel_rker hK w t
  have := StageLaw.isProbabilityMeasure_stageLaw hK hw
  set μ := (stageLaw K w).restrict {a | (t : ℝ≥0∞) < a.life} with hμ
  have hm : Measurable fun a : Stage => (Φ a, rpath w t a) := hΦm.prodMk (measurable_rpath w t)
  have hm' : Measurable (Prod.map Φ (id : Curve → Curve)) := hΦm.prodMap measurable_id
  have e : μ.map (fun a => (Φ a, rpath w t a)) = (μ ⊗ₘ rker hK w t).map (Prod.map Φ id) := by
    ext E hE
    rw [Measure.map_apply hm hE, Measure.map_apply hm' hE, Measure.compProd_apply (hm' hE),
      Measure.restrict_apply (hm hE)]
    have h1 := markov_joint hK hw ht hΦ hΦm hE
    have e1 : (fun a => (Φ a, rpath w t a)) ⁻¹' E ∩ {a | (t : ℝ≥0∞) < a.life} =
        {a | (t : ℝ≥0∞) < a.life ∧ (Φ a, rpath w t a) ∈ E} := by
      ext a
      exact and_comm
    rw [e1, h1]
    rfl
  have h2 : ∫⁻ a, ψ (Φ a, rpath w t a) ∂μ = ∫⁻ p, ψ p ∂μ.map (fun a => (Φ a, rpath w t a)) :=
    (lintegral_map' hψ hm.aemeasurable).symm
  obtain ⟨g, hg, hae⟩ := hψ
  have hae0 := hae
  rw [e] at hae
  have h3 : ∀ᵐ a ∂μ, ∫⁻ c, g (Φ a, c) ∂rker hK w t a = ∫⁻ c, ψ (Φ a, c) ∂rker hK w t a := by
    filter_upwards [Measure.ae_ae_of_ae_compProd (ae_of_ae_map hm'.aemeasurable hae)] with a ha
    exact lintegral_congr_ae (ha.mono fun c hc => hc.symm)
  refine ⟨?_, ⟨_, (hg.comp hm').lintegral_kernel_prod_right', h3.mono fun a ha => ha.symm⟩⟩
  rw [h2, lintegral_congr_ae hae0, e, lintegral_map hg hm',
    Measure.lintegral_compProd (f := fun p => g (Prod.map Φ id p)) (hg.comp hm')]
  exact lintegral_congr_ae h3

/-! ### The past -/

/-- The driver up to `t`, at rational times. -/
def sP (t : ℝ≥0) (a : Stage) : ℚ → ℝ := fun q => kpath a (min (q : ℝ).toNNReal t)

theorem measurable_sP (w : Word) (t : ℝ≥0) : Measurable[pastσ w t] (sP t) := by
  refine @measurable_pi_iff _ _ _ (pastσ w t) _ _ |>.2 fun q => ?_
  have he : Measurable[InteractingSLE.LP.ZeroOne.pathPast t, inferInstance]
      fun x : ℝ≥0 → ℝ => x (min (q : ℝ).toNNReal t) := by
    refine measurable_iff_comap_le.2 ?_
    unfold InteractingSLE.LP.ZeroOne.pathPast
    exact le_iSup (fun s : {s : ℝ≥0 // s ≤ t} =>
      MeasurableSpace.comap (fun x : ℝ≥0 → ℝ => x s.1) inferInstance)
        ⟨min (q : ℝ).toNNReal t, min_le_right _ _⟩
  exact he.comp (measurable_kpath_past w t)

theorem past_sP (w : Word) (t : ℝ≥0) (S : Set (ℚ → ℝ)) (hS : MeasurableSet S) :
    StageMarkov.PastMeasurable w t (sP t ⁻¹' S) := measurable_sP w t hS

theorem measurable_sP' (t : ℝ≥0) : Measurable (sP t) :=
  (measurable_sP Word.bare t).mono (N6_3.past_le _ _) le_rfl

/-- Two regular stages with the same past have the same driver up to `t`. -/
theorem eq_of_sP {a b : Stage} {t : ℝ≥0} (ha : Continuous a.W) (hb : Continuous b.W)
    (hat : (t : ℝ≥0∞) < a.life) (hbt : (t : ℝ≥0∞) < b.life) (h : sP t a = sP t b) :
    ∀ s ≤ t, a.W s = b.W s := by
  have h1 : (fun x : ℝ => a.W (min x.toNNReal t)) = fun x : ℝ => b.W (min x.toNNReal t) := by
    refine Continuous.ext_on Rat.denseRange_cast (by fun_prop) (by fun_prop) ?_
    rintro _ ⟨q, rfl⟩
    have h2 := congrFun h q
    have h3 : ∀ {c : Stage}, (t : ℝ≥0∞) < c.life → sP t c q = c.W (min (q : ℝ).toNNReal t) := fun hc =>
      ite_eq_left ((ENNReal.coe_le_coe.2 (min_le_right _ _)).trans_lt hc)
    rwa [h3 hat, h3 hbt] at h2
  intro s hs
  have h2 := congrFun h1 (s : ℝ)
  simpa only [Real.toNNReal_coe, min_eq_left hs] using h2

/-- The state at the time `t`. -/
def cutS (x : St) (t : ℝ≥0) (a : Stage) : St :=
  (arcOf x (a.segment t), pushed x.2.1 a.toDrive.realDriver t, bk (fillChart x.2.2 ∘ a.zipChart t))

/-- The trace up to `t` depends on the driver up to `t`. -/
theorem eta_congr {a b : Stage} {t : ℝ≥0} (ha : Pre a) (hb : Pre b) (hat : (t : ℝ≥0∞) < a.life)
    (hbt : (t : ℝ≥0∞) < b.life) (h : ∀ s ≤ t, a.W s = b.W s) {s : ℝ≥0} (hs : s ≤ t) :
    a.η s = b.η s := by
  have h1 : IsGeneratingTrace a.W t a.η := ha.gen.1.mono hat.le
  have h2 : IsGeneratingTrace b.W t b.η := hb.gen.1.mono hbt.le
  exact h1.eq_of_le (InteractingSLE.Sec7.IsGeneratingTrace.congr_lt h2 fun r hr =>
    h r (ENNReal.coe_le_coe.1 hr.le)) ha.cont.continuousOn ha.zero (ENNReal.coe_le_coe.2 hs)

theorem real_congr {a b : Stage} {t : ℝ≥0} (h : ∀ s ≤ t, a.W s = b.W s) :
    ∀ r ∈ Icc (0 : ℝ) t, a.toDrive.realDriver r = b.toDrive.realDriver r := fun _ hr =>
  h _ (Real.toNNReal_le_iff_le_coe.2 hr.2)

theorem zip_congr' {a b : Stage} {t : ℝ≥0} (ha : Continuous a.W) (hb : Continuous b.W)
    (h : ∀ s ≤ t, a.W s = b.W s) : a.zipChart t = b.zipChart t := by
  unfold Stage.zipChart Stage.unzip
  rw [InteractingSLE.Theorem14.SB.Pq.fwdMapInv_eq_of_eqOn_Icc (V := a.toDrive.realDriver)
    (V' := b.toDrive.realDriver) (ha.comp continuous_real_toNNReal)
    (hb.comp continuous_real_toNNReal) t.coe_nonneg (real_congr h)]

theorem segment_congr {a b : Stage} {t : ℝ≥0} (h : ∀ s ≤ t, a.η s = b.η s) :
    a.segment t = b.segment t := by
  refine N17_2Chart.ofFun_congr fun u => congrArg pt (h _ ?_)
  refine Real.toNNReal_le_iff_le_coe.2 ?_
  exact mul_le_of_le_one_right t.2 u.2.2

theorem pushed_congr {W W' : ℝ → ℝ} {t : ℝ} (hW' : Continuous W') (ht : 0 ≤ t)
    (h : ∀ r ∈ Icc (0 : ℝ) t, W r = W' r) (w : Word) : pushed w W t = pushed w W' t := by
  have h1 : ∀ x, N6_4Fin.posR W t x = N6_4Fin.posR W' t x := fun x => by
    unfold N6_4Fin.posR
    rw [InteractingSLE.Supp8.GB6.rightImg_congr hW' ht h, h t ⟨ht, le_rfl⟩]
  have h2 : ∀ x, N6_4Fin.posL W t x = N6_4Fin.posL W' t x := fun x => by
    unfold N6_4Fin.posL
    rw [InteractingSLE.Supp8.GB6.rightImg_congr (w' := fun s => -W' s) hW'.neg ht
      fun r hr => by rw [h r hr], h t ⟨ht, le_rfl⟩]
  unfold pushed
  simp only [h1, h2]

/-- **The state at `t` depends on the past.** -/
theorem cutS_congr (x : St) {a b : Stage} {t : ℝ≥0} (ha : Pre a) (hb : Pre b) (hat : (t : ℝ≥0∞) < a.life)
    (hbt : (t : ℝ≥0∞) < b.life) (h : sP t a = sP t b) : cutS x t a = cutS x t b := by
  have h1 := eq_of_sP ha.cont hb.cont hat hbt h
  unfold cutS
  rw [segment_congr fun s hs => eta_congr ha hb hat hbt h1 hs, zip_congr' ha.cont hb.cont h1,
    pushed_congr (W' := b.toDrive.realDriver) (hb.cont.comp continuous_real_toNNReal) t.coe_nonneg
      (real_congr h1)]

end IGBlueprint.Lib.N8_2Fin
