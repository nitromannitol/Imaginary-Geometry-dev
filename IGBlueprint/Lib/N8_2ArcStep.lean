/-
Node 8.2, up side: one connector-free stage of the pass whose left word carries an extra mark far
away.  Up to total variation tending to zero it gives the same coded state as the original pass, and
the new chart still sends the far force point to the far starting point.
-/
import IGBlueprint.Lib.N8_2ArcDefs
import IGBlueprint.Lib.N8_2FarSetup
import IGBlueprint.Lib.N8_2Lift
import IGBlueprint.Lib.N8_2CutMeas
import IGBlueprint.Lib.N8_2Mirror
import IGBlueprint.Lib.N8_2TV
import IGBlueprint.Lib.N8_2NewRoot
import IGBlueprint.Lib.N6_3Zero
import IGBlueprint.Lib.N42_1Sampler
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N4_5FrozenObserve
import IGBlueprint.Lib.N7_3Pocket
import InteractingSLE.Foundations.Loewner.RealPoints
import InteractingSLE.Spec.RealContact.TermEntryChart
import InteractingSLE.Spec.ZhanGT4.TwoTime2Flow
import InteractingSLE.Spec.Ito.Loewner
import QuantumZipper.Proofs.Loewner.ForwardHolo
import QuantumZipper.Proofs.RS.GenerationBasic
import QuantumZipper.Proofs.Zipper.F1Side

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Geometry (CodedCursor stepCode connectX)
open IGBlueprint.Lib.N8_2TV (TVLe)
open IGBlueprint.Lib.N42_1ChartRead (K)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve compCode)
open IGBlueprint.Lib.N42_1StageChartCode (chartCode)
open IGBlueprint.Lib.N42_1WordReads (rewordC)
open IGBlueprint.Lib.N8_2Up (farLeft AgreeWithin)
open IGBlueprint.Lib.N8_2FarInv (dropFar dropFar_farLeft)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

/-! ## The chart sends the far force point back to its starting point -/

/-- A force point started to the left of everything the driver reaches is sent back to its starting
point by the unzipping chart. -/
theorem zip_far {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht : 0 < t) (htl : (t : ℝ≥0∞) ≤ a.life) {V : ℝ≥0 → ℝ} (hV : Continuous V)
    {ξ R : ℝ} (hξ : ξ < -R) (hR : ∀ s ≤ t, |a.W s| ≤ R) (hle : ∀ s : ℝ≥0, s < t → V s ≤ a.W s)
    (heq : ∀ s : ℝ≥0, s < t →
      V s = ξ + ∫ r in (0:ℝ)..s, 2 / (V r.toNNReal - a.W r.toNNReal)) :
    a.zipChart t (realPt (V t - a.W t)) = realPt ξ := by
  obtain ⟨g, hg_def⟩ : ∃ g : ℝ → ℝ, g = fun r => V r.toNNReal - a.W r.toNNReal := ⟨_, rfl⟩
  have hgc : Continuous g := by
    rw [hg_def]
    exact (hV.comp continuous_real_toNNReal).sub (hW.comp continuous_real_toNNReal)
  have hgv : ∀ r : ℝ, g r = V r.toNNReal - a.W r.toNNReal := fun r => by rw [hg_def]
  have hT : (0:ℝ) ≤ t := t.2
  have hVξ : ∀ s : ℝ≥0, s < t → V s ≤ ξ := by
    intro s hs
    rw [heq s hs]
    have hn : 0 ≤ ∫ r in (0:ℝ)..s, -(2 / (V r.toNNReal - a.W r.toNNReal)) := by
      refine intervalIntegral.integral_nonneg s.2 fun r hr => ?_
      have hrs : r.toNNReal < t := lt_of_le_of_lt (Real.toNNReal_le_iff_le_coe.2 hr.2) hs
      have h1 := hle _ hrs
      exact neg_nonneg.2 (div_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith))
    rw [intervalIntegral.integral_neg] at hn
    linarith
  have hVt : V t ≤ ξ := by
    haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    exact le_of_tendsto
      (hV.continuousAt.continuousWithinAt.tendsto : Tendsto V (𝓝[<] t) (𝓝 (V t)))
      (eventually_nhdsWithin_of_forall fun s hs => hVξ s hs)
  have hneg : ∀ r ∈ Icc (0:ℝ) t, g r < 0 := by
    intro r hr
    have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
    have h1 : V r.toNNReal ≤ ξ := by
      rcases hrt.lt_or_eq with h | h
      · exact hVξ _ h
      · rw [h]; exact hVt
    have h2 := (abs_le.1 (hR _ hrt)).1
    rw [hgv]; linarith
  have hint : ContinuousOn (fun r => 2 / g r) (Icc (0:ℝ) t) :=
    continuousOn_const.div hgc.continuousOn fun r hr => (hneg r hr).ne
  have hfun : (fun r : ℝ => 2 / (V r.toNNReal - a.W r.toNNReal)) = fun r => 2 / g r :=
    funext fun r => by rw [hgv]
  have hprim : ContinuousOn (fun r => ξ + ∫ s in (0:ℝ)..r, 2 / g s) (Icc (0:ℝ) t) := by
    refine continuousOn_const.add ?_
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0:ℝ))
      (b := (t:ℝ)) (f := fun s => 2 / g s) (by rw [uIcc_of_le hT]; exact hint.integrableOn_Icc)
    rwa [uIcc_of_le hT] at this
  have heqI : EqOn (fun r : ℝ => V r.toNNReal) (fun r => ξ + ∫ s in (0:ℝ)..r, 2 / g s)
      (Icc (0:ℝ) t) := by
    have hIco : EqOn (fun r : ℝ => V r.toNNReal) (fun r => ξ + ∫ s in (0:ℝ)..r, 2 / g s)
        (Ico (0:ℝ) t) := by
      intro r hr
      have hrt : r.toNNReal < t := (Real.toNNReal_lt_iff_lt_coe hr.1).2 hr.2
      have h := heq _ hrt
      rw [Real.coe_toNNReal r hr.1, hfun] at h
      exact h
    refine hIco.of_subset_closure (hV.comp continuous_real_toNNReal).continuousOn hprim
      Ico_subset_Icc_self ?_
    rw [closure_Ico (by exact_mod_cast ht.ne : (0:ℝ) ≠ t)]
  have hw : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hw0 : a.toDrive.realDriver 0 = 0 := by simp [Drive.realDriver, h0]
  have hu : QuantumZipper.IsForwardSol a.toDrive.realDriver (ξ : ℂ) t (fun r => (g r : ℂ)) := by
    refine ⟨(Complex.continuous_ofReal.comp hgc).continuousOn, fun r hr => ⟨?_, ?_⟩⟩
    · change (g r : ℂ) ≠ 0
      exact_mod_cast (hneg r hr).ne
    · have h1 : (fun s => 2 / (g s : ℂ)) = fun s => ((2 / g s : ℝ) : ℂ) := by
        funext s; push_cast; rfl
      rw [h1, intervalIntegral.integral_ofReal]
      have h2 : V r.toNNReal = ξ + ∫ s in (0:ℝ)..r, 2 / g s := heqI hr
      have h3 : g r = ξ - a.toDrive.realDriver r + ∫ s in (0:ℝ)..r, 2 / g s := by
        rw [hgv r, h2]
        simp only [Drive.realDriver]
        ring
      have h4 := congrArg Complex.ofReal h3
      simp only [Complex.ofReal_add, Complex.ofReal_sub] at h4
      exact h4
  have hfw : QuantumZipper.fwdMap a.toDrive.realDriver t (ξ : ℂ) = (g t : ℂ) :=
    QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨hT, le_rfl⟩
  have hcont := InteractingSLE.RealContact.Term.continuousAt_fwdMap_of_alive hw hT hu
  obtain ⟨δ, hδ, hlow⟩ := InteractingSLE.exists_two_mul_le_norm_of_isForwardSol hT hu
  obtain ⟨z, hz_def⟩ : ∃ z : ℕ → ℂ,
      z = fun n : ℕ => (ξ:ℂ) + ((1/((n:ℝ)+1) : ℝ) : ℂ) * Complex.I := ⟨_, rfl⟩
  have hzim : ∀ n, 0 < (z n).im := fun n => by
    have hx : ∀ x : ℝ, ((ξ:ℂ) + (x:ℂ) * Complex.I).im = x := fun x => by simp
    have h : (z n).im = 1/((n:ℝ)+1) := by rw [hz_def]; exact hx _
    rw [h]; positivity
  have hzlim : Tendsto z atTop (𝓝 (ξ:ℂ)) := by
    have h1 : Tendsto (fun n : ℕ => ((1/((n:ℝ)+1) : ℝ) : ℂ)) atTop (𝓝 ((0:ℝ):ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := (tendsto_const_nhds (x := (ξ:ℂ))).add (h1.mul_const Complex.I)
    rw [hz_def]
    simpa using h2
  have hsmall : ∀ᶠ n in atTop, ‖z n - ξ‖ * Real.exp (2/δ^2*t) < δ := by
    have h1 : Tendsto (fun n => ‖z n - ξ‖ * Real.exp (2/δ^2*t)) atTop (𝓝 0) := by
      have := ((hzlim.sub_const (ξ:ℂ)).norm).mul_const (Real.exp (2/δ^2*t))
      simpa using this
    exact h1.eventually_lt_const hδ
  have hnot : ∀ᶠ n in atTop,
      z n ∈ QuantumZipper.H \ QuantumZipper.fwdHull a.toDrive.realDriver t := by
    filter_upwards [hsmall] with n hn
    obtain ⟨v, hv⟩ := InteractingSLE.ZhanGT4.exists_isForwardSol_near_of_im_pos hw hT hu hδ hlow
      (hzim n) hn
    exact ⟨hzim n, InteractingSLE.Ito.notMem_fwdHull_of_isForwardSol hw (hzim n) hT hv⟩
  obtain ⟨hzc, -, hze, -⟩ := N42_1ClosedChart.zipChart_closed hg hW h0 ht htl
  obtain ⟨y, hy_def⟩ : ∃ y : ℕ → ℂ,
      y = fun n => QuantumZipper.fwdMap a.toDrive.realDriver t (z n) := ⟨_, rfl⟩
  have hylim : Tendsto y atTop (𝓝 (g t : ℂ)) := by
    rw [hy_def, ← hfw]; exact hcont.tendsto.comp hzlim
  have hzy : ∀ᶠ n in atTop, a.zipChart t (pt (y n)) = pt (z n) ∧ pt (y n) ∈ closure half := by
    filter_upwards [hnot] with n hn
    have hyn : y n = QuantumZipper.fwdMap a.toDrive.realDriver t (z n) := by rw [hy_def]
    have hyH : y n ∈ QuantumZipper.H := hyn ▸ QuantumZipper.FwdHolo.mapsTo_fwdMap hw hT hn
    refine ⟨?_, N1_1.pt_mem_cl (le_of_lt hyH)⟩
    rw [hze _ hyH, hyn]
    exact congrArg pt (QuantumZipper.RS.fwdMapInv_fwdMap hw hw0 hT hn)
  have hcl : pt (g t : ℂ) ∈ closure half := N1_1.pt_mem_cl (by simp)
  have hpt : Continuous pt := OnePoint.continuous_coe
  have h1 : Tendsto (fun n => a.zipChart t (pt (y n))) atTop
      (𝓝 (a.zipChart t (pt (g t : ℂ)))) :=
    (hzc _ hcl).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨(hpt.tendsto _).comp hylim, hzy.mono fun n h => h.2⟩)
  have h2 : Tendsto (fun n => a.zipChart t (pt (y n))) atTop (𝓝 (pt (ξ:ℂ))) :=
    ((hpt.tendsto _).comp hzlim).congr' (hzy.mono fun n h => h.1.symm)
  have h3 := tendsto_nhds_unique h1 h2
  have hgt : g t = V t - a.W t := by rw [hgv]; simp
  rw [← hgt]
  exact h3

/-! ## Dyadic reading of a path up to a time -/

def flo (n : ℕ) (x : ℝ≥0) : ℝ≥0 := (⌊x * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n

def clip (f : ℝ≥0 → ℝ) (x : ℝ≥0) : ℝ := limsup (fun n => f (flo n x)) atTop

def cap (a : Stage) (q : ℚ≥0) : ℝ≥0 := (min ((q : ℝ≥0) : ℝ≥0∞) a.life).toNNReal

theorem flo_le (n : ℕ) (x : ℝ≥0) : flo n x ≤ x := by
  unfold flo
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le zero_le

private theorem floor_coe_nn (y : ℝ≥0) : ⌊(y:ℝ)⌋₊ = ⌊y⌋₊ := by
  refine (Nat.floor_eq_iff y.2).2 ?_
  exact_mod_cast (Nat.floor_eq_iff (zero_le (a := y))).1 rfl

theorem tendsto_flo (x : ℝ≥0) : Tendsto (fun n => flo n x) atTop (𝓝 x) := by
  refine NNReal.tendsto_coe.1 ?_
  have h := (tendsto_nat_floor_mul_div_atTop (a := (x:ℝ)) x.2).comp
    (tendsto_pow_atTop_atTop_of_one_lt (r := (2:ℝ)) one_lt_two)
  refine h.congr fun n => ?_
  have e : (x:ℝ) * 2 ^ n = ((x * 2 ^ n : ℝ≥0) : ℝ) := by push_cast; rfl
  simp only [Function.comp, flo, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
    NNReal.coe_ofNat]
  rw [e, floor_coe_nn]

theorem flo_rat (n : ℕ) (x : ℝ≥0) : ∃ q : ℚ≥0, (q : ℝ≥0) = flo n x :=
  ⟨(⌊x * 2 ^ n⌋₊ : ℚ≥0) / 2 ^ n, by simp [flo]⟩

theorem clip_eq_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) (x : ℝ≥0) : clip f x = f x :=
  ((hf.tendsto x).comp (tendsto_flo x)).limsup_eq

theorem clip_congr {f g : ℝ≥0 → ℝ} {x : ℝ≥0} (h : ∀ s ≤ x, f s = g s) : clip f x = clip g x := by
  unfold clip
  congr 1
  funext n
  exact h _ (flo_le n x)

theorem le_of_rat {f : ℝ≥0 → ℝ} (hf : Continuous f) {x : ℝ≥0} {R : ℝ}
    (h : ∀ q : ℚ≥0, (q : ℝ≥0) ≤ x → f q ≤ R) : f x ≤ R := by
  refine le_of_tendsto' ((hf.tendsto x).comp (tendsto_flo x)) fun n => ?_
  obtain ⟨q, hq⟩ := flo_rat n x
  show f (flo n x) ≤ R
  rw [← hq]
  exact h q (hq ▸ flo_le n x)

theorem measurable_clip {f : Stage → ℝ≥0 → ℝ} (hf : ∀ u, Measurable fun a => f a u)
    {x : Stage → ℝ≥0} (hx : Measurable x) : Measurable fun a => clip (f a) (x a) := by
  unfold clip
  refine Measurable.limsup fun n => ?_
  have h1 : Measurable fun p : Stage × ℕ => f p.1 ((p.2 : ℝ≥0) / 2 ^ n) :=
    measurable_from_prod_countable_left fun y => by
      exact hf ((y : ℝ≥0) / 2 ^ n)
  exact h1.comp (measurable_id.prodMk (hx.mul_const _).nat_floor)

theorem measurable_cap (q : ℚ≥0) : Measurable fun a : Stage => cap a q :=
  ENNReal.measurable_toNNReal.comp (measurable_const.min PathMeasurable.measurable_life)

theorem measurable_stage_W (u : ℝ≥0) : Measurable fun a : Stage => a.W u :=
  (N2_3.measurable_drive_W_at u).comp N2_3.measurable_toDrive

theorem measurable_stage_V (s : Side) (i : ℕ) (u : ℝ≥0) : Measurable fun a : Stage => a.V s i u :=
  (N2_3.measurable_drive_V_at s i u).comp N2_3.measurable_toDrive

theorem measurable_reg_at {X : Stage → ℝ≥0 → ℝ} (hX : ∀ u, Measurable fun a => X a u)
    {x : Stage → ℝ≥0} (hx : Measurable x) : Measurable fun a => StageLaw.reg (X a) (x a) := by
  have hm : Measurable (Function.uncurry fun (u : ℝ≥0) (a : Stage) => StageLaw.reg (X a) u) :=
    measurable_uncurry_of_continuous_of_measurable (fun a => StageLaw.continuous_reg _)
      fun u => (measurable_pi_apply u).comp (StageLaw.measurable_reg (X := fun s a => X a s) hX)
  exact hm.comp (hx.prodMk measurable_id)

/-! ## The far force point at the end of a stage -/

/-- Position of the left force point of index `n`, relative to the driver, at the end. -/
def lastPt (n : ℕ) (a : Stage) : ℝ :=
  StageLaw.reg (a.V .left n) a.life.toNNReal - StageLaw.reg a.W a.life.toNNReal

theorem measurable_lastPt (n : ℕ) : Measurable (lastPt n) := by
  have ht : Measurable fun a : Stage => a.life.toNNReal :=
    ENNReal.measurable_toNNReal.comp PathMeasurable.measurable_life
  exact (measurable_reg_at (fun u => measurable_stage_V .left n u) ht).sub
    (measurable_reg_at (fun u => measurable_stage_W u) ht)

/-- Under the stage law of the lifted word, the final chart sends the far force point back to the
far starting point, as soon as the driver stays in a ball not reaching it. -/
theorem far_chart_ae {k : ℝ} (hk : ordinary k) {v : Word} {ξ b : ℝ}
    (hw : (farLeft v ξ b).ready) (F : C(K, Sph)) (R : ℝ) :
    ∀ᵐ a ∂stageLaw k (farLeft v ξ b), a.life < ⊤ →
      (∀ q : ℚ≥0, ((q : ℝ≥0) : ℝ≥0∞) ≤ a.life → |a.W q| ≤ R) → ξ < -R →
      N42_1ChartRead.eval (compCode (F, chartCode a a.life.toNNReal))
          (realPt (lastPt v.left.length a)) = N42_1ChartRead.eval F (realPt ξ) := by
  have ht : Measurable fun a : Stage => a.life.toNNReal :=
    ENNReal.measurable_toNNReal.comp PathMeasurable.measurable_life
  have hA : MeasurableSet {a : Stage | a.life < ⊤} :=
    measurableSet_lt PathMeasurable.measurable_life measurable_const
  have hB : Measurable fun a : Stage =>
      ∀ q : ℚ≥0, ((q : ℝ≥0) : ℝ≥0∞) ≤ a.life → |a.W q| ≤ R :=
    Measurable.forall fun q =>
      (measurableSet_setOf.1 (measurableSet_le measurable_const
        PathMeasurable.measurable_life)).imp
      (measurableSet_setOf.1 (measurableSet_le (measurable_stage_W q).abs measurable_const))
  have hpt : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hC : Measurable fun a : Stage =>
      N42_1ChartRead.eval (compCode (F, chartCode a a.life.toNNReal))
        (realPt (lastPt v.left.length a)) := by
    have hc := N42_1RecordOperations.measurable_compCode.comp ((measurable_const (a := F)).prodMk
      (N42_1StageChartCode.measurable_chartCode.comp (measurable_id.prodMk ht)))
    exact N42_1ChartRead.measurable_eval.comp
      (hc.prodMk (hpt.measurable.comp (measurable_lastPt _)))
  have hmeas : MeasurableSet {a : Stage | a.life < ⊤ →
      (∀ q : ℚ≥0, ((q : ℝ≥0) : ℝ≥0∞) ≤ a.life → |a.W q| ≤ R) → ξ < -R →
      N42_1ChartRead.eval (compCode (F, chartCode a a.life.toNNReal))
          (realPt (lastPt v.left.length a)) = N42_1ChartRead.eval F (realPt ξ)} :=
    measurableSet_setOf.2 ((measurableSet_setOf.1 hA).imp (hB.imp (measurable_const.imp
      (measurableSet_setOf.1 (measurableSet_eq_fun hC measurable_const)))))
  obtain ⟨e, X, ⟨hXm, ⟨Fl, B, hSC⟩, hfg⟩, hlaw⟩ :
      IsStageLaw k (farLeft v ξ b) (stageLaw k (farLeft v ξ b)) :=
    Classical.epsilon_spec (n2_3.1 k hk.1 _ hw.1).2.exists
  rw [← hlaw.2, ae_map_iff hXm.aemeasurable hmeas]
  filter_upwards [hfg, hSC.2.2.2.2.2] with ω h1 h2
  intro hl hR hξ
  have hp := h2.isForcePath
  have hlen : v.left.length < (farLeft v ξ b).left.length := by simp [N8_2Up.farLeft]
  let i : Fin (farLeft v ξ b).left.length := ⟨v.left.length, hlen⟩
  have hxi : (farLeft v ξ b).xL i = ξ := by simp [Word.xL, N8_2Up.farLeft, i]
  have hl0 : (X ω).life ≠ 0 := fun h0 => hw.2 (hp.threshold_of_eq_zero h0)
  have ht0 : 0 < (X ω).life.toNNReal := ENNReal.toNNReal_pos hl0 hl.ne
  have htl : (((X ω).life.toNNReal : ℝ≥0) : ℝ≥0∞) = (X ω).life := ENNReal.coe_toNNReal hl.ne
  have hlt : ∀ s : ℝ≥0, s < (X ω).life.toNNReal → (s : ℝ≥0∞) < (X ω).life := fun s hs => by
    rw [← htl]; exact ENNReal.coe_lt_coe.2 hs
  have hR' : ∀ s ≤ (X ω).life.toNNReal, |(X ω).W s| ≤ R := fun s hs =>
    le_of_rat (f := fun u => |(X ω).W u|) h1.1.1.abs fun q hq =>
      hR q (by rw [← htl]; exact ENNReal.coe_le_coe.2 (hq.trans hs))
  have hle : ∀ s : ℝ≥0, s < (X ω).life.toNNReal →
      (X ω).V .left v.left.length s ≤ (X ω).W s := fun s hs => hp.vL_le_w (hlt s hs) i
  have heq : ∀ s : ℝ≥0, s < (X ω).life.toNNReal → (X ω).V .left v.left.length s =
      ξ + ∫ r in (0:ℝ)..s, 2 / ((X ω).V .left v.left.length r.toNNReal - (X ω).W r.toNNReal) := by
    intro s hs
    rw [← hxi]
    exact hp.vL_eq (hlt s hs) i
  have hz := zip_far (a := X ω) (t := (X ω).life.toNNReal) h1.2 h1.1.1 hp.w_zero ht0 htl.le
    (V := (X ω).V .left v.left.length) (h1.1.2.1 _ _) hξ hR' hle heq
  obtain ⟨hzc, hzm, hze, -⟩ :=
    N42_1ClosedChart.zipChart_closed h1.2 h1.1.1 hp.w_zero ht0 htl.le
  have hy : lastPt v.left.length (X ω) = (X ω).V .left v.left.length (X ω).life.toNNReal
      - (X ω).W (X ω).life.toNNReal := by
    unfold lastPt
    rw [StageLaw.reg_eq (h1.1.2.1 _ _), StageLaw.reg_eq h1.1.1]
  have hG : ∀ z : K, chartCode (X ω) (X ω).life.toNNReal z =
      (X ω).zipChart (X ω).life.toNNReal z :=
    N42_1StageChartCode.chartCode_eq h1.1.1 hp.w_zero _ hzc hze
  have hGm : ∀ z, chartCode (X ω) (X ω).life.toNNReal z ∈ closure half := fun z => by
    rw [hG]; exact hzm z.2
  have hyc : realPt (lastPt v.left.length (X ω)) ∈ closure half := N1_1.pt_mem_cl (by simp)
  have hξc : realPt ξ ∈ closure half := N1_1.pt_mem_cl (by simp)
  unfold N42_1ChartRead.eval
  rw [dif_pos hyc, dif_pos hξc, N42_1RecordOperations.compCode_eq hGm]
  congr 1
  refine Subtype.ext ?_
  show chartCode (X ω) (X ω).life.toNNReal ⟨realPt (lastPt v.left.length (X ω)), hyc⟩ = realPt ξ
  rw [hG]
  show (X ω).zipChart (X ω).life.toNNReal (realPt (lastPt v.left.length (X ω))) = realPt ξ
  rw [hy]
  exact hz

/-! ## The state after a stage of a ready word -/

def next (v : Word) (F : C(K, Sph)) (past : Curve) (a : Stage) : CodedCursor :=
  if a.life = ⊤ then
    (F, v, true, past.join (mapCurve F (Curve.ofRaw (PathMeasurable.raw a))))
  else (compCode (F, chartCode a a.life.toNNReal), rewordC a v a.life.toNNReal, false,
    past.join (mapCurve F (Curve.ofRaw (PathMeasurable.raw a))))

theorem measurable_next (v : Word) (F : C(K, Sph)) (past : Curve) :
    Measurable (next v F past) := by
  have hj : Measurable fun a : Stage =>
      past.join (mapCurve F (Curve.ofRaw (PathMeasurable.raw a))) :=
    CurveMeas.measurable_join.comp (measurable_const.prodMk
      (N42_1RecordOperations.measurable_mapCurve.comp
        (measurable_const.prodMk PathMeasurable.measurable_path')))
  have ht : Measurable fun a : Stage => a.life.toNNReal :=
    ENNReal.measurable_toNNReal.comp PathMeasurable.measurable_life
  unfold next
  refine Measurable.ite (measurableSet_eq_fun PathMeasurable.measurable_life measurable_const)
    (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk hj))) ?_
  have hc := N42_1RecordOperations.measurable_compCode.comp
    ((measurable_const (a := F)).prodMk
      (N42_1StageChartCode.measurable_chartCode.comp (measurable_id.prodMk ht)))
  have hw := N7_3Base.measurable_reword_stage.comp
    ((measurable_id.prodMk (measurable_const (a := v))).prodMk ht)
  exact hc.prodMk (hw.prodMk (measurable_const.prodMk hj))

theorem stepCode_ready {k : ℝ} {w : Word} (hw : w.ready) (F : C(K, Sph)) (past : Curve)
    (h : HField) :
    (stepCode k .left ((F, w, false, past), h)).1 = next w F past (sampleStage (k, w, h)) := by
  unfold stepCode next
  dsimp only
  rw [if_neg (by simp : ¬ (false = true)), if_pos hw]
  split_ifs <;> rfl

theorem holdStep_ready {k : ℝ} {v : Word} (hv : v.ready) (F : C(K, Sph)) (past : Curve)
    (h : HField) :
    (holdStep k ((F, v, false, past), h)).1 = next v F past (sampleStage (k, v, h)) := by
  have hl : ¬ lastConn (F, v, false, past) := fun h => h.2.1 hv
  rw [holdStep, if_neg hl]
  exact stepCode_ready hv F past h

theorem holdFar_ready {k : ℝ} {v : Word} (hv : v.ready) {ξ b : ℝ} (hw : (farLeft v ξ b).ready)
    (F : C(K, Sph)) (past : Curve) (h : HField) :
    (holdFar k ((F, farLeft v ξ b, false, past), h)).1 =
      next (farLeft v ξ b) F past (sampleStage (k, farLeft v ξ b, h)) := by
  have hl : ¬ lastConn (dropCur (F, farLeft v ξ b, false, past)) := fun h => h.2.1 (by
    show (dropFar (farLeft v ξ b)).ready
    rw [dropFar_farLeft]; exact hv)
  rw [holdFar, if_neg hl]
  exact stepCode_ready hw F past h

theorem dropFar_rewordC (a : Stage) (v : Word) (ξ b : ℝ) (t : ℝ≥0) :
    dropFar (rewordC a (farLeft v ξ b) t) = rewordC a v t := by
  have hlen : (farLeft v ξ b).left.length = v.left.length + 1 := by simp [N8_2Up.farLeft]
  have hρ : ∀ (i : ℕ) (hi : i < v.left.length) (hi' : i < (farLeft v ξ b).left.length),
      (farLeft v ξ b).ρL ⟨i, hi'⟩ = v.ρL ⟨i, hi⟩ := by
    intro i hi hi'
    show ((v.left ++ [(ξ,b)])[i]'hi').2 = (v.left[i]'hi).2
    exact congrArg Prod.snd (List.getElem_append_left hi)
  refine congrArg₂ Word.mk ?_ rfl
  show (List.ofFn _).dropLast = List.ofFn _
  refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
  simp only [List.getElem_dropLast, List.getElem_ofFn]
  rw [hρ i (by simpa using h2)]

theorem dropCur_next (v : Word) (ξ b : ℝ) (F : C(K, Sph)) (past : Curve) (a : Stage) :
    dropCur (next (farLeft v ξ b) F past a) = next v F past a := by
  unfold next
  split_ifs
  · show (F, dropFar (farLeft v ξ b), true, _) = _
    rw [dropFar_farLeft]
  · show (_, dropFar (rewordC a (farLeft v ξ b) a.life.toNNReal), false, _) = _
    rw [dropFar_rewordC]

theorem last_rewordC (a : Stage) (v : Word) (ξ b : ℝ) (t : ℝ≥0) :
    ((rewordC a (farLeft v ξ b) t).left.getLast?.getD (0,0)).1 =
      StageLaw.reg (a.V .left v.left.length) t - StageLaw.reg a.W t := by
  have hlen : (farLeft v ξ b).left.length = v.left.length + 1 := by simp [N8_2Up.farLeft]
  unfold N42_1WordReads.rewordC
  dsimp only
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp [hlen]), Option.getD_some,
    List.getElem_ofFn]
  simp [hlen]

/-! ## Countable reading of a stage -/

abbrev Data (v : Word) :=
  ℝ≥0∞ × (ℚ≥0 → ℝ) × (Fin v.left.length → ℚ≥0 → ℝ) × (Fin v.right.length → ℚ≥0 → ℝ) ×
    (ℚ≥0 → ℝ × ℝ)

def stepObs (v : Word) (a : Stage) : Data v :=
  (a.life, fun q => clip a.W (cap a q),
   fun i q => clip (a.V .left i) (cap a q),
   fun i q => clip (a.V .right i) (cap a q),
   fun q => (clip (fun u => (a.η u).re) (cap a q), clip (fun u => (a.η u).im) (cap a q)))

theorem measurable_stepObs (v : Word) : Measurable (stepObs v) := by
  have hre : ∀ u, Measurable fun a : Stage => (a.η u).re := fun u =>
    Complex.measurable_re.comp (PathMeasurable.measurable_eta_at u)
  have him : ∀ u, Measurable fun a : Stage => (a.η u).im := fun u =>
    Complex.measurable_im.comp (PathMeasurable.measurable_eta_at u)
  refine PathMeasurable.measurable_life.prodMk (Measurable.prodMk ?_ (Measurable.prodMk ?_
    (Measurable.prodMk ?_ ?_)))
  · exact measurable_pi_iff.2 fun q => measurable_clip measurable_stage_W (measurable_cap q)
  · exact measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun q =>
      measurable_clip (measurable_stage_V .left i) (measurable_cap q)
  · exact measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun q =>
      measurable_clip (measurable_stage_V .right i) (measurable_cap q)
  · exact measurable_pi_iff.2 fun q =>
      (measurable_clip hre (measurable_cap q)).prodMk (measurable_clip him (measurable_cap q))

theorem obs_agree {v : Word} {R : ℝ} {a b : Stage} (hl : a.life < ⊤)
    (hη : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ a.life → ‖a.η u‖ ≤ R) (h : AgreeWithin v R a b) :
    stepObs v a = stepObs v b := by
  have hT : ((a.life.toNNReal : ℝ≥0) : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hl.ne
  have hs : ∀ s ≤ a.life.toNNReal, (s : ℝ≥0∞) ≤ a.life := fun s hs =>
    (ENNReal.coe_le_coe.2 hs).trans_eq hT
  have hag := fun (s : ℝ≥0) (hss : s ≤ a.life.toNNReal) =>
    h s (hs s hss) fun u hu => hη u (hs u (hu.trans hss))
  have hlife : b.life = a.life := (hag _ le_rfl).2.2.2.2 hT
  have hcap : ∀ q, cap b q = cap a q := fun q => by unfold cap; rw [hlife]
  have hle : ∀ q, cap a q ≤ a.life.toNNReal := fun q =>
    ENNReal.toNNReal_mono hl.ne (min_le_right _ _)
  unfold stepObs
  refine Prod.ext hlife.symm (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> dsimp only
  · funext q; rw [hcap]; exact clip_congr fun s hs => ((hag s (hs.trans (hle q))).2.2.1).symm
  · funext i q; rw [hcap]
    exact clip_congr fun s hs => ((hag s (hs.trans (hle q))).2.2.2.1 .left i.val i.2).symm
  · funext i q; rw [hcap]
    exact clip_congr fun s hs => ((hag s (hs.trans (hle q))).2.2.2.1 .right i.val i.2).symm
  · funext q; rw [hcap]
    have hh : ∀ s ≤ cap a q, a.η s = b.η s := fun s hs => ((hag s (hs.trans (hle q))).2.1).symm
    have h1 : clip (fun u => (a.η u).re) (cap a q) = clip (fun u => (b.η u).re) (cap a q) :=
      clip_congr fun s hs => congrArg Complex.re (hh s hs)
    have h2 : clip (fun u => (a.η u).im) (cap a q) = clip (fun u => (b.η u).im) (cap a q) :=
      clip_congr fun s hs => congrArg Complex.im (hh s hs)
    exact Prod.ext h1 h2

/-! ## Rebuilding a stage from its countable reading -/

open Classical in
def ext (d : ℚ≥0 → ℝ) (u : ℝ≥0) : ℝ := if h : ∃ q : ℚ≥0, (q : ℝ≥0) = u then d h.choose else 0

def fill (d : ℚ≥0 → ℝ) : ℝ≥0 → ℝ := StageLaw.reg (ext d)

theorem measurable_fill {α : Type*} [MeasurableSpace α] {d : α → ℚ≥0 → ℝ} (hd : Measurable d)
    (u : ℝ≥0) : Measurable fun x => fill (d x) u := by
  have he : ∀ s : ℝ≥0, Measurable fun x => ext (d x) s := fun s => by
    unfold ext
    split_ifs with h
    exacts [(measurable_pi_apply _).comp hd, measurable_const]
  exact (measurable_pi_apply u).comp (StageLaw.measurable_reg (X := fun s x => ext (d x) s) he)

theorem fill_eq {d : ℚ≥0 → ℝ} {f : ℝ≥0 → ℝ} (hf : Continuous f) (hd : ∀ q : ℚ≥0, d q = f q) :
    fill d = f := by
  have he : InteractingSLE.Sec2.Assembly.enc (ext d) = InteractingSLE.Sec2.Assembly.enc f := by
    funext n m
    have h : ∃ q : ℚ≥0, (q : ℝ≥0) = InteractingSLE.Sec2.Assembly.dyad n m :=
      ⟨(m : ℚ≥0) / 2 ^ n, by simp [InteractingSLE.Sec2.Assembly.dyad]⟩
    show ext d _ = f _
    rw [ext, dif_pos h, hd, h.choose_spec]
  have h1 : StageLaw.reg (ext d) = StageLaw.reg f := by
    funext t
    unfold StageLaw.reg
    rw [he]
  rw [fill, h1, StageLaw.reg_eq hf]

def reb (v : Word) (d : Data v) : Stage :=
  { W := fill d.2.1
    V := fun s i => match s with
      | .left => if h : i < v.left.length then fill (d.2.2.1 ⟨i, h⟩) else fun _ => 0
      | .right => if h : i < v.right.length then fill (d.2.2.2.1 ⟨i, h⟩) else fun _ => 0
    life := d.1
    η := fun u => ⟨fill (fun q => (d.2.2.2.2 q).1) u, fill (fun q => (d.2.2.2.2 q).2) u⟩ }

theorem measurable_reb (v : Word) : Measurable (reb v) := by
  have hW : Measurable fun d : Data v => (reb v d).W :=
    measurable_pi_iff.2 fun u => measurable_fill (measurable_fst.comp measurable_snd) u
  have hV : Measurable fun d : Data v => (reb v d).V :=
    measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun u => by
      cases s
      · by_cases h : i < v.left.length
        · simp only [reb, dif_pos h]
          exact measurable_fill ((measurable_pi_apply _).comp
            (measurable_fst.comp (measurable_snd.comp measurable_snd))) u
        · simp only [reb, dif_neg h]; exact measurable_const
      · by_cases h : i < v.right.length
        · simp only [reb, dif_pos h]
          exact measurable_fill ((measurable_pi_apply _).comp
            (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))) u
        · simp only [reb, dif_neg h]; exact measurable_const
  have he : Measurable fun d : Data v => d.2.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hη : Measurable fun d : Data v => (reb v d).η := measurable_pi_iff.2 fun u => by
    have h1 := measurable_fill (d := fun d : Data v => fun q => (d.2.2.2.2 q).1)
      (measurable_pi_iff.2 fun q => measurable_fst.comp ((measurable_pi_apply q).comp he)) u
    have h2 := measurable_fill (d := fun d : Data v => fun q => (d.2.2.2.2 q).2)
      (measurable_pi_iff.2 fun q => measurable_snd.comp ((measurable_pi_apply q).comp he)) u
    exact Complex.measurableEquivRealProd.symm.measurable.comp (h1.prodMk h2)
  have hcW : ∀ d, Continuous (reb v d).W := fun d => StageLaw.continuous_reg _
  have hcV : ∀ d s i, Continuous ((reb v d).V s i) := fun d s i => by
    cases s
    · by_cases h : i < v.left.length
      · simp only [reb, dif_pos h]; exact StageLaw.continuous_reg _
      · simp only [reb, dif_neg h]; exact continuous_const
    · by_cases h : i < v.right.length
      · simp only [reb, dif_pos h]; exact StageLaw.continuous_reg _
      · simp only [reb, dif_neg h]; exact continuous_const
  classical
  have hcη : ∀ d, Continuous (reb v d).η := fun d =>
    Complex.equivRealProdCLM.symm.continuous.comp
      ((StageLaw.continuous_reg _).prodMk (StageLaw.continuous_reg _))
  refine measurable_comap_iff.2 ?_
  show Measurable fun d => ((reb v d).toDrive, (reb v d).η, decide (Continuous (reb v d).η))
  refine Measurable.prodMk (measurable_comap_iff.2 ?_) (Measurable.prodMk hη ?_)
  · show Measurable fun d => ((reb v d).W, (reb v d).V, (reb v d).life,
      decide (Continuous (reb v d).W ∧ ∀ s i, Continuous ((reb v d).V s i)))
    refine hW.prodMk (hV.prodMk (measurable_fst.prodMk ?_))
    convert measurable_const (a := true) with d
    exact decide_eq_true ⟨hcW d, hcV d⟩
  · convert measurable_const (a := true) with d
    exact decide_eq_true (hcη d)

theorem raw_congr {a b : Stage} (h1 : a.η = b.η) (h2 : a.life = b.life) :
    PathMeasurable.raw a = PathMeasurable.raw b := by
  obtain ⟨⟨W, V, l⟩, η⟩ := a
  obtain ⟨⟨W', V', l'⟩, η'⟩ := b
  cases h1
  cases h2
  rfl

theorem next_congr {a b : Stage} {v : Word} (hη : a.η = b.η) (hl : a.life = b.life)
    (hW : a.W = b.W) (hL : ∀ i < v.left.length, a.V .left i = b.V .left i)
    (hR : ∀ i < v.right.length, a.V .right i = b.V .right i) (F : C(K, Sph)) (past : Curve) :
    next v F past a = next v F past b := by
  have hr := raw_congr hη hl
  have hc : ∀ t, chartCode a t = chartCode b t := fun t => by
    unfold N42_1StageChartCode.chartCode N42_1StageChartCode.driver
    rw [hW]
  have hw : ∀ t, rewordC a v t = rewordC b v t := fun t => by
    unfold N42_1WordReads.rewordC
    refine congrArg₂ Word.mk (congrArg _ (funext fun i => ?_)) (congrArg _ (funext fun i => ?_))
    · rw [hW, hL i i.2]
    · rw [hW, hR i i.2]
  unfold next
  rw [hr, hl, hc, hw]

/-! ## The almost sure regularity of a stage -/

def Regular (w : Word) : Set Stage :=
  {a | a ∈ N4_6Gen.Gen ∧ a.toDrive.frozen w ∧ ∀ p q : ℚ≥0,
    a.life ≤ ((p : ℝ≥0) : ℝ≥0∞) → a.life ≤ ((q : ℝ≥0) : ℝ≥0∞) → a.η p = a.η q}

theorem measurableSet_Regular (w : Word) : MeasurableSet (Regular w) := by
  refine N4_6Gen.measurableSet_gen.inter
    (((N4_5FrozenObserve.measurableSet_frozen w).preimage N2_3.measurable_toDrive).inter ?_)
  refine measurableSet_setOf.2 (Measurable.forall fun p => Measurable.forall fun q => ?_)
  refine (measurableSet_setOf.1 (measurableSet_le PathMeasurable.measurable_life
    measurable_const)).imp ?_
  exact (measurableSet_setOf.1 (measurableSet_le PathMeasurable.measurable_life
    measurable_const)).imp (measurableSet_setOf.1 (measurableSet_eq_fun
      (PathMeasurable.measurable_eta_at _) (PathMeasurable.measurable_eta_at _)))

theorem ae_Regular {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∀ᵐ a ∂stageLaw k w, a ∈ Regular w := by
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, hlaw⟩ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (n2_3.1 k hk w hw).2.exists
  have hm : MeasurableSet {a : Stage | a ∈ Regular w} := measurableSet_Regular w
  rw [← hlaw.2, ae_map_iff hXm.aemeasurable hm]
  filter_upwards [hfg, hSC.2.2.2.2.2] with ω h1 h2
  have hp := h2.isForcePath
  refine ⟨N4_6Gen.mem_gen_of_regular (w := w) ⟨h1.1, h1.2, hp.w_zero, hp.vL_zero, hp.vR_zero⟩,
    h1.1, fun p q hp' hq' => ?_⟩
  rw [h1.2.2.2.1 _ hp', h1.2.2.2.1 _ hq']

theorem Regular.continuous_eta {w : Word} {a : Stage} (h : a ∈ Regular w) : Continuous a.η :=
  h.1.1.2.2.1

theorem Regular.const {w : Word} {a : Stage} (h : a ∈ Regular w) :
    ∀ t : ℝ≥0, a.life ≤ (t : ℝ≥0∞) → a.η t = a.η a.life.toNNReal := by
  intro t ht
  have hl : a.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
  have happ : ∀ x : ℝ≥0, ∃ r : ℕ → ℚ≥0, Tendsto (fun n => (r n : ℝ≥0)) atTop (𝓝 x) ∧
      ∀ n, x ≤ (r n : ℝ≥0) := by
    intro x
    refine ⟨fun n => (⌈x * 2 ^ n⌉₊ : ℚ≥0) / 2 ^ n, ?_, fun n => ?_⟩
    · have h : Tendsto (fun n : ℕ => (⌈x * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n) atTop (𝓝 x) :=
        by
        refine NNReal.tendsto_coe.1 ?_
        have h := (tendsto_nat_ceil_mul_div_atTop (a := (x:ℝ)) x.2).comp
          (tendsto_pow_atTop_atTop_of_one_lt (r := (2:ℝ)) one_lt_two)
        refine h.congr fun n => ?_
        have hc : ∀ y : ℝ≥0, ⌈(y:ℝ)⌉₊ = ⌈y⌉₊ := fun y =>
          le_antisymm (Nat.ceil_le.2 (by exact_mod_cast Nat.le_ceil y))
            (Nat.ceil_le.2 (by exact_mod_cast Nat.le_ceil (y:ℝ)))
        have e : (x:ℝ) * 2 ^ n = ((x * 2 ^ n : ℝ≥0) : ℝ) := by push_cast; rfl
        simp only [Function.comp, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
          NNReal.coe_ofNat]
        rw [e, hc]
      simpa using h
    · have : x ≤ (⌈x * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n := by
        rw [le_div_iff₀ (by positivity)]
        exact Nat.le_ceil _
      simpa using this
  have hle : a.life.toNNReal ≤ t := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hl]; exact ht
  obtain ⟨p, hp, hp'⟩ := happ t
  obtain ⟨q, hq, hq'⟩ := happ a.life.toNNReal
  have hlife : ∀ r : ℝ≥0, a.life.toNNReal ≤ r → a.life ≤ (r : ℝ≥0∞) := fun r hr => by
    rw [← ENNReal.coe_toNNReal hl]; exact ENNReal.coe_le_coe.2 hr
  have hc := Regular.continuous_eta h
  have h1 := (hc.tendsto t).comp hp
  have h2 := (hc.tendsto a.life.toNNReal).comp hq
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  exact (h.2.2 (p n) (q n) (hlife _ (hle.trans (hp' n))) (hlife _ (hq' n))).symm

theorem cap_apply {α : Type*} {a : Stage} {f : ℝ≥0 → α}
    (hc : ∀ t : ℝ≥0, a.life ≤ (t : ℝ≥0∞) → f t = f a.life.toNNReal) (q : ℚ≥0) :
    f (cap a q) = f q := by
  unfold cap
  rcases le_total ((q : ℝ≥0) : ℝ≥0∞) a.life with h | h
  · rw [min_eq_left h, ENNReal.toNNReal_coe]
  · rw [min_eq_right h, hc _ h]

/-- The values of the reading of a regular stage. -/
theorem obs_W {v w : Word} {a : Stage} (h : a ∈ Regular w) (q : ℚ≥0) :
    (stepObs v a).2.1 q = a.W q := by
  show clip a.W (cap a q) = a.W q
  rw [clip_eq_of_continuous h.2.1.1, cap_apply (fun t ht => (h.2.1.2.2.2 t ht).1)]

theorem obs_eta {v w : Word} {a : Stage} (h : a ∈ Regular w) (q : ℚ≥0) :
    (stepObs v a).2.2.2.2 q = ((a.η q).re, (a.η q).im) := by
  show (clip (fun u => (a.η u).re) (cap a q), clip (fun u => (a.η u).im) (cap a q)) = _
  have hc := Regular.continuous_eta h
  rw [clip_eq_of_continuous (f := fun u => (a.η u).re) (Complex.continuous_re.comp hc),
    clip_eq_of_continuous (f := fun u => (a.η u).im) (Complex.continuous_im.comp hc)]
  have he := cap_apply (f := a.η) (Regular.const h) q
  rw [he]

theorem next_reb {v w : Word} {a : Stage} (h : a ∈ Regular w) (F : C(K, Sph)) (past : Curve) :
    next v F past (reb v (stepObs v a)) = next v F past a := by
  have hf := h.2.1
  have hc := Regular.continuous_eta h
  have hVq : ∀ s i (q : ℚ≥0), clip (a.V s i) (cap a q) = a.V s i q := fun s i q => by
    rw [clip_eq_of_continuous (hf.2.1 s i), cap_apply (fun t ht => (hf.2.2.2 t ht).2 s i)]
  have hη : (reb v (stepObs v a)).η = a.η := by
    funext u
    have h1 : fill (fun q => ((stepObs v a).2.2.2.2 q).1) = fun u => (a.η u).re :=
      fill_eq (Complex.continuous_re.comp hc) fun q => by rw [obs_eta h]
    have h2 : fill (fun q => ((stepObs v a).2.2.2.2 q).2) = fun u => (a.η u).im :=
      fill_eq (Complex.continuous_im.comp hc) fun q => by rw [obs_eta h]
    exact Complex.ext (congrFun h1 u) (congrFun h2 u)
  have hW : (reb v (stepObs v a)).W = a.W := fill_eq hf.1 (obs_W h)
  refine next_congr hη rfl hW (fun i hi => ?_) (fun i hi => ?_) F past
  · show (if h : i < v.left.length then fill ((stepObs v a).2.2.1 ⟨i, h⟩) else fun _ => 0) = _
    rw [dif_pos hi]
    exact fill_eq (hf.2.1 _ _) fun q => hVq .left i q
  · show (if h : i < v.right.length then fill ((stepObs v a).2.2.2.1 ⟨i, h⟩) else fun _ => 0) = _
    rw [dif_pos hi]
    exact fill_eq (hf.2.1 _ _) fun q => hVq .right i q

/-! ## Total variation -/

theorem tvLe_symm {S : Type} [MeasurableSpace S] {μ ν : Measure S} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {δ : ℝ≥0∞} (h : TVLe μ ν δ) : TVLe ν μ δ := by
  intro f hf hf1
  have hle : ∀ ρ : Measure S, IsProbabilityMeasure ρ → ∫⁻ x, f x ∂ρ ≤ 1 := fun ρ _ =>
    (lintegral_mono hf1).trans_eq (by simp)
  have hsub : ∀ ρ : Measure S, IsProbabilityMeasure ρ →
      ∫⁻ x, (1 - f x) ∂ρ + ∫⁻ x, f x ∂ρ = 1 := fun ρ _ => by
    rw [← lintegral_add_right _ hf]
    simp only [tsub_add_cancel_of_le (hf1 _), lintegral_const, measure_univ, mul_one]
  have h1 := h (fun x => 1 - f x) (measurable_const.sub hf) fun x => tsub_le_self
  have hne : ∫⁻ x, (1 - f x) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun x => tsub_le_self).trans_eq (by simp))
  refine (ENNReal.add_le_add_iff_left hne).1 ?_
  calc ∫⁻ x, (1 - f x) ∂μ + ∫⁻ x, f x ∂ν
      ≤ (∫⁻ x, (1 - f x) ∂ν + δ) + ∫⁻ x, f x ∂ν := by gcongr
    _ = 1 + δ := by rw [add_right_comm, hsub ν inferInstance]
    _ = ∫⁻ x, (1 - f x) ∂μ + (∫⁻ x, f x ∂μ + δ) := by rw [← add_assoc, hsub μ inferInstance]

theorem tvLe_one {S : Type} [MeasurableSpace S] {μ ν : Measure S} (h : μ univ ≤ 1) :
    TVLe μ ν 1 := fun f _ hf1 => by
  refine le_trans ?_ le_add_self
  exact (lintegral_mono hf1).trans (by simpa using h)

/-! ## One stage of the lifted pass -/

/-- The three comparisons of one stage, with error `δ`. -/
def StepClose (k : ℝ) (v : Word) (ξ b : ℝ) (F : C(K, Sph)) (past : Curve) (δ : ℝ≥0∞) : Prop :=
  TVLe (((farLeft v ξ b).field k).map fun h =>
        dropCur (holdFar k ((F, farLeft v ξ b, false, past), h)).1)
      ((v.field k).map fun h => (holdStep k ((F, v, false, past), h)).1) δ ∧
    TVLe ((v.field k).map fun h => (holdStep k ((F, v, false, past), h)).1)
      (((farLeft v ξ b).field k).map fun h =>
        dropCur (holdFar k ((F, farLeft v ξ b, false, past), h)).1) δ ∧
    ((farLeft v ξ b).field k) {h |
      ¬ N42_1ChartRead.eval (holdFar k ((F, farLeft v ξ b, false, past), h)).1.1
          (realPt (farOf (holdFar k ((F, farLeft v ξ b, false, past), h)).1)) =
        N42_1ChartRead.eval F (realPt ξ)} ≤ δ

theorem stepClose_one {k : ℝ} (hk : 0 < k) (v : Word) (ξ b : ℝ) (F : C(K, Sph)) (past : Curve) :
    StepClose k v ξ b F past 1 := by
  haveI := N7_3Base.isProbabilityMeasure_word_field hk v
  haveI := N7_3Base.isProbabilityMeasure_word_field hk (farLeft v ξ b)
  have h1 : ∀ {S : Type} [MeasurableSpace S] (μ : Measure HField) [IsProbabilityMeasure μ]
      (g : HField → S), (μ.map g) univ ≤ 1 := by
    intro S _ μ _ g
    by_cases hg : AEMeasurable g μ
    · rw [Measure.map_apply_of_aemeasurable hg MeasurableSet.univ]; simp
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hg (IsProbabilityMeasure.ne_zero μ)]
      exact measure_univ.le
  exact ⟨tvLe_one (h1 _ _), tvLe_one (h1 _ _), prob_le_one⟩

theorem stepClose_iInf {k : ℝ} {v : Word} {ξ b : ℝ} {F : C(K, Sph)} {past : Curve}
    {β : ℕ → ℝ≥0∞} (h : ∀ R, StepClose k v ξ b F past (β R)) :
    StepClose k v ξ b F past (⨅ R, β R) := by
  refine ⟨fun f hf hf1 => ?_, fun f hf hf1 => ?_, le_iInf fun R => (h R).2.2⟩
  · rw [ENNReal.add_iInf]; exact le_iInf fun R => (h R).1 f hf hf1
  · rw [ENNReal.add_iInf]; exact le_iInf fun R => (h R).2.1 f hf hf1

/-- A word that is not ready takes a connector: the two passes then agree exactly. -/
theorem stepClose_nonready {k : ℝ} (hk : 0 < k) {v : Word} (hv : v.ordered) (hrdy : ¬ v.ready)
    {ξ b : ℝ} (hb : b ≠ 0) (hw : (farLeft v ξ b).ordered) (hξ0 : ξ < 0)
    (hL : ∀ p ∈ v.left, ξ < p.1) (hR : ∀ p ∈ v.right, ξ < p.1) (F : C(K, Sph)) (past : Curve) :
    StepClose k v ξ b F past 0 := by
  haveI := N7_3Base.isProbabilityMeasure_word_field hk v
  haveI := N7_3Base.isProbabilityMeasure_word_field hk (farLeft v ξ b)
  have key : ∃ c : CodedCursor, (∀ h, (holdStep k ((F, v, false, past), h)).1 = c) ∧
      (∀ h, dropCur (holdFar k ((F, farLeft v ξ b, false, past), h)).1 = c) ∧
      ∀ h, N42_1ChartRead.eval (holdFar k ((F, farLeft v ξ b, false, past), h)).1.1
          (realPt (farOf (holdFar k ((F, farLeft v ξ b, false, past), h)).1)) =
        N42_1ChartRead.eval F (realPt ξ) := by
    have hnr : ¬ (farLeft v ξ b).ready := fun h =>
      hrdy ((N8_2Lift.ready_farLeft_iff (fun p hp => (hL p hp).le) hξ0).1 h)
    have hE' := N8_2Up.connectSites_farLeft v hξ0 b
    have hfar : lastConn (dropCur (F, farLeft v ξ b, false, past)) ↔
        lastConn (F, v, false, past) := by
      have : dropCur (F, farLeft v ξ b, false, past) = (F, v, false, past) := by
        show (F, dropFar (farLeft v ξ b), false, past) = _
        rw [dropFar_farLeft]
      rw [this]
    by_cases hE : v.sites .left ∩ Side.left.ray = ∅
    · have h1 : lastConn (F, v, false, past) := ⟨rfl, hrdy, hE⟩
      have h2 := hfar.2 h1
      have hfarOf : farOf (F, farLeft v ξ b, false, past) = ξ := by
        simp [farOf, N8_2Up.farLeft]
      refine ⟨(F, v, false, past), fun h => by rw [holdStep, if_pos h1], fun h => ?_, fun h => ?_⟩
      · rw [holdFar, if_pos h2]
        show (F, dropFar (farLeft v ξ b), false, past) = _
        rw [dropFar_farLeft]
      · rw [holdFar, if_pos h2]
        show N42_1ChartRead.eval F (realPt (farOf (F, farLeft v ξ b, false, past))) = _
        rw [hfarOf]
    · have h1 : ¬ lastConn (F, v, false, past) := fun h => hE h.2.2
      have h2 : ¬ lastConn (dropCur (F, farLeft v ξ b, false, past)) := fun h => h1 (hfar.1 h)
      have hne : (v.sites .left ∩ Side.left.ray).Nonempty := Set.nonempty_iff_ne_empty.2 hE
      have hE'ne : (farLeft v ξ b).sites .left ∩ Side.left.ray ≠ ∅ := by
        rw [hE']; exact (Set.insert_nonempty _ _).ne_empty
      obtain ⟨x, hx⟩ : ∃ x, x = connectX .left v := ⟨_, rfl⟩
      have hx' : connectX .left (farLeft v ξ b) = x := by
        rw [hx]
        unfold N7_3Geometry.connectX
        rw [hE', N8_2Up.sInf_abs_insert hne (N8_2Up.abs_le_of_far hL)]
      have hfin : (v.sites .left ∩ Side.left.ray).Finite := by
        refine (v.left.finite_toSet.image Prod.fst).subset ?_
        rintro e ⟨⟨c, hc⟩, -⟩
        exact ⟨(e, c), hc, rfl⟩
      obtain ⟨e, heE, he⟩ := (hne.image abs).csInf_mem (hfin.image abs)
      have he0 : e < 0 := by
        have h3 : 0 < Side.left.sign * e := heE.2
        simp only [Side.sign] at h3
        linarith
      have hxe : x = e := by
        rw [hx]
        unfold N7_3Geometry.connectX
        rw [← he, abs_of_neg he0]
        simp [Side.sign]
      have hxlt : ξ < x := by
        obtain ⟨⟨c, hc⟩, -⟩ := heE
        rw [hxe]
        exact hL _ hc
      have hroot : N42_1RootCode.root k (farLeft v ξ b) x =
          farLeft (N42_1RootCode.root k v x) (ξ - x) b := by
        rw [N7_3Pocket.root_eq hw, N7_3Pocket.root_eq hv]
        exact N8_2NewRoot.newRootFar k hk v ξ b x hb hξ0 hxlt hL hR
      have hstep : ∀ h, (holdStep k ((F, v, false, past), h)).1 =
          (compCode (F, N42_1RecordOperations.translateCode x), N42_1RootCode.root k v x, false,
            past.join (mapCurve F (Curve.ofRaw (N42_1RecordOperations.rawLine x)))) := by
        intro h
        rw [holdStep, if_neg h1]
        unfold stepCode
        dsimp only
        rw [if_neg (by simp : ¬ (false = true)), if_neg hrdy, if_neg hE, ← hx]
      have hfars : ∀ h, (holdFar k ((F, farLeft v ξ b, false, past), h)).1 =
          (compCode (F, N42_1RecordOperations.translateCode x),
            farLeft (N42_1RootCode.root k v x) (ξ - x) b, false,
            past.join (mapCurve F (Curve.ofRaw (N42_1RecordOperations.rawLine x)))) := by
        intro h
        rw [holdFar, if_neg h2]
        unfold stepCode
        dsimp only
        rw [if_neg (by simp : ¬ (false = true)), if_neg hnr, if_neg hE'ne, hx', hroot]
      refine ⟨_, hstep, fun h => ?_, fun h => ?_⟩
      · rw [hfars]
        show (_, dropFar (farLeft (N42_1RootCode.root k v x) (ξ - x) b), false, _) = _
        rw [dropFar_farLeft]
      · rw [hfars]
        have hfarOf : farOf (compCode (F, N42_1RecordOperations.translateCode x),
            farLeft (N42_1RootCode.root k v x) (ξ - x) b, false,
            past.join (mapCurve F (Curve.ofRaw (N42_1RecordOperations.rawLine x)))) = ξ - x := by
          simp [farOf, N8_2Up.farLeft]
        rw [hfarOf]
        have hyc : realPt (ξ - x) ∈ closure half := N1_1.pt_mem_cl (by simp)
        have hξc : realPt ξ ∈ closure half := N1_1.pt_mem_cl (by simp)
        show N42_1ChartRead.eval (compCode (F, N42_1RecordOperations.translateCode x))
          (realPt (ξ - x)) = _
        unfold N42_1ChartRead.eval
        rw [dif_pos hyc, dif_pos hξc,
          N42_1RecordOperations.compCode_eq (N42_1RecordOperations.translateCode_maps x)]
        congr 1
        refine Subtype.ext ?_
        change pt (((ξ - x : ℝ) : ℂ) + (x:ℂ)) = pt (ξ : ℂ)
        congr 1
        push_cast
        ring
  obtain ⟨c, h1, h2, h3⟩ := key
  have e1 : ((v.field k).map fun h => (holdStep k ((F, v, false, past), h)).1) =
      Measure.dirac c := by
    rw [funext h1, Measure.map_const, measure_univ, one_smul]
  have e2 : (((farLeft v ξ b).field k).map fun h =>
      dropCur (holdFar k ((F, farLeft v ξ b, false, past), h)).1) = Measure.dirac c := by
    rw [funext h2, Measure.map_const, measure_univ, one_smul]
  refine ⟨by rw [e1, e2]; exact N8_2TV.tvLe_refl _, by rw [e1, e2]; exact N8_2TV.tvLe_refl _, ?_⟩
  simp [h3]

private theorem ready_left_mark {w : Word} (hrdy : w.ready) (htot : w.total .left ≤ -2) :
    ∃ i : Fin w.left.length, w.xL i < 0 ∧ ∀ j : Fin w.left.length, j ≤ i := by
  have hlen : 0 < w.left.length := by
    by_contra h0
    have he : w.left = [] := List.eq_nil_of_length_eq_zero (by omega)
    have : w.total .left = 0 := by
      have : w.atSide .left = [] := he
      unfold Word.total
      rw [Finset.sum_eq_zero]
      intro i _
      exact absurd i.2 (by simp [this])
    linarith
  let i : Fin w.left.length := ⟨w.left.length - 1, by omega⟩
  have hmax : ∀ j : Fin w.left.length, j ≤ i := fun j => by
    have := j.2
    exact Fin.le_def.2 (by simp only [i]; omega)
  refine ⟨i, ?_, hmax⟩
  have hanti : Antitone w.xL := hrdy.1.1
  have hle : ∀ j, w.xL j ≤ 0 := hrdy.1.2.1
  refine lt_of_le_of_ne (hle i) fun h0 => hrdy.2 (Or.inl ?_)
  have hall : ∀ j : Fin w.left.length, w.xL j = 0 := fun j =>
    le_antisymm (hle j) (h0 ▸ hanti (hmax j))
  have hfil : Finset.univ.filter (fun j : Fin w.left.length => w.xL j = 0) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ => hall j
  rw [hfil]
  exact htot

theorem measurable_sample (k : ℝ) (w : Word) :
    Measurable fun h : HField => sampleStage (k, w, h) :=
  N42_1Sampler.sampler_sampleStage.1.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

theorem map_sample {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) :
    (w.field k).map (fun h : HField => sampleStage (k, w, h)) = stageLaw k w := by
  have hm : Measurable (fun h : HField => (sampleStage (k, w, h), h)) :=
    (measurable_sample k w).prodMk measurable_id
  rw [← N15_6.coupled_fst hk.1 hw.1, ← N42_1Sampler.sampler_pair_law hk hw,
    Measure.map_map measurable_fst hm]
  rfl

/-- The data of a stage that stays in the ball of radius `R`. -/
def Small (v : Word) (R : ℝ) : Set (Data v) :=
  {d | d.1 < ⊤ ∧ ∀ q : ℚ≥0, ((q : ℝ≥0) : ℝ≥0∞) ≤ d.1 → |d.2.1 q| ≤ R ∧
    ‖(⟨(d.2.2.2.2 q).1, (d.2.2.2.2 q).2⟩ : ℂ)‖ ≤ R}

private theorem measurableEq_Data (v : Word) : MeasurableEq (Data v) := by
  refine ⟨?_⟩
  have h : Set.diagonal (Data v) = {p | p.1.1 = p.2.1} ∩ ({p | ∀ q, p.1.2.1 q = p.2.2.1 q} ∩
      ({p | ∀ i q, p.1.2.2.1 i q = p.2.2.2.1 i q} ∩
      ({p | ∀ i q, p.1.2.2.2.1 i q = p.2.2.2.2.1 i q} ∩
      {p | ∀ q, p.1.2.2.2.2 q = p.2.2.2.2.2 q}))) := by
    ext p
    simp only [Set.mem_diagonal_iff, Set.mem_inter_iff, Set.mem_setOf_eq, Prod.ext_iff, funext_iff]
  rw [h]
  refine (measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
    (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)))
  · refine measurableSet_setOf.2 (Measurable.forall fun q =>
      measurableSet_setOf.1 (measurableSet_eq_fun (by fun_prop) (by fun_prop)))
  · refine measurableSet_setOf.2 (Measurable.forall fun i => Measurable.forall fun q =>
      measurableSet_setOf.1 (measurableSet_eq_fun (by fun_prop) (by fun_prop)))
  · refine measurableSet_setOf.2 (Measurable.forall fun i => Measurable.forall fun q =>
      measurableSet_setOf.1 (measurableSet_eq_fun (by fun_prop) (by fun_prop)))
  · refine measurableSet_setOf.2 (Measurable.forall fun q =>
      measurableSet_setOf.1 (measurableSet_eq_fun (by fun_prop) (by fun_prop)))

theorem measurableSet_Small (v : Word) (R : ℝ) : MeasurableSet (Small v R) := by
  have hl : Measurable fun d : Data v => d.1 := measurable_fst
  have hW : Measurable fun d : Data v => d.2.1 := measurable_fst.comp measurable_snd
  have he : Measurable fun d : Data v => d.2.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hWq : ∀ q : ℚ≥0, Measurable fun d : Data v => |d.2.1 q| := fun q =>
    ((measurable_pi_apply q).comp hW).abs
  have hn : ∀ q : ℚ≥0, Measurable fun d : Data v =>
      ‖(⟨(d.2.2.2.2 q).1, (d.2.2.2.2 q).2⟩ : ℂ)‖ := fun q =>
    (Complex.measurableEquivRealProd.symm.measurable.comp ((measurable_pi_apply q).comp he)).norm
  refine (measurableSet_lt hl measurable_const).inter (measurableSet_setOf.2
    (Measurable.forall fun q => ?_))
  refine (measurableSet_setOf.1 (measurableSet_le measurable_const hl)).imp ?_
  exact (measurableSet_setOf.1 (measurableSet_le (hWq q) measurable_const)).and
    (measurableSet_setOf.1 (measurableSet_le (hn q) measurable_const))

def stepGood (v : Word) (R : ℝ) : Set Stage := N4_6Gen.Gen ∩ stepObs v ⁻¹' Small v R

theorem measurableSet_stepGood (v : Word) (R : ℝ) : MeasurableSet (stepGood v R) :=
  N4_6Gen.measurableSet_gen.inter ((measurableSet_Small v R).preimage (measurable_stepObs v))

theorem mem_Good {v w : Word} {R : ℝ} {a : Stage} (ha : a ∈ Regular w) :
    a ∈ stepGood v R ↔ a.life < ⊤ ∧ ∀ q : ℚ≥0, ((q : ℝ≥0) : ℝ≥0∞) ≤ a.life →
      |a.W q| ≤ R ∧ ‖a.η q‖ ≤ R := by
  have he : ∀ q : ℚ≥0, (⟨((stepObs v a).2.2.2.2 q).1, ((stepObs v a).2.2.2.2 q).2⟩ : ℂ) = a.η q :=
    fun q => by rw [obs_eta ha]
  constructor
  · rintro ⟨-, hl, h⟩
    refine ⟨hl, fun q hq => ?_⟩
    have := h q hq
    rw [obs_W ha, he] at this
    exact this
  · rintro ⟨hl, h⟩
    refine ⟨ha.1, hl, fun q hq => ?_⟩
    rw [obs_W ha, he]
    exact h q hq

theorem stepGood_agree {v : Word} {R : ℝ} {a b : Stage} (ha : a ∈ stepGood v R)
    (h : AgreeWithin v R a b) : stepObs v a = stepObs v b := by
  have hgen := ha.1
  have hc : Continuous a.η := hgen.1.2.2.1
  obtain ⟨hl, hq⟩ := ha.2
  refine obs_agree hl (fun u hu => ?_) h
  refine le_of_rat (f := fun s => ‖a.η s‖) hc.norm fun q hqu => ?_
  have hqc : ((q : ℝ≥0) : ℝ≥0∞) ≤ a.life := (ENNReal.coe_le_coe.2 hqu).trans hu
  have h2 := (hq q hqc).2
  have hcap : cap a q = q := by
    unfold cap
    rw [min_eq_left hqc, ENNReal.toNNReal_coe]
  have h3 : (⟨((stepObs v a).2.2.2.2 q).1, ((stepObs v a).2.2.2.2 q).2⟩ : ℂ) = a.η q := by
    show (⟨clip (fun u => (a.η u).re) (cap a q), clip (fun u => (a.η u).im) (cap a q)⟩ : ℂ) = _
    rw [clip_eq_of_continuous (f := fun u => (a.η u).re) (Complex.continuous_re.comp hc),
      clip_eq_of_continuous (f := fun u => (a.η u).im) (Complex.continuous_im.comp hc), hcap]
  have h4 : ‖(⟨((stepObs v a).2.2.2.2 q).1, ((stepObs v a).2.2.2.2 q).2⟩ : ℂ)‖ ≤ R := h2
  rwa [h3] at h4

theorem tendsto_Good_compl {k : ℝ} (hk : 0 < k) {v : Word} (hv : v.ordered)
    [IsProbabilityMeasure (stageLaw k v)] (hfin : ∀ᵐ a ∂stageLaw k v, a.life < ⊤) :
    Tendsto (fun R : ℕ => stageLaw k v (stepGood v R)ᶜ) atTop (𝓝 0) := by
  have hanti : Antitone fun R : ℕ => (stepGood v R)ᶜ := by
    intro m n hmn
    refine compl_subset_compl.2 fun a ha => ⟨ha.1, ha.2.1, fun q hq => ?_⟩
    have h := ha.2.2 q hq
    exact ⟨h.1.trans (by exact_mod_cast hmn), h.2.trans (by exact_mod_cast hmn)⟩
  have h0 : stageLaw k v (⋂ R : ℕ, (stepGood v R)ᶜ) = 0 := by
    refine measure_mono_null (t := {a | ¬ ∃ R : ℕ, a ∈ stepGood v R}) (fun a ha => ?_) ?_
    · simpa using ha
    · refine ae_iff.1 ?_
      filter_upwards [ae_Regular hk hv, hfin] with a ha hl
      obtain ⟨C1, h1⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := a.life.toNNReal))
        |>.exists_bound_of_continuousOn ha.2.1.1.continuousOn
      obtain ⟨C2, h2⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := a.life.toNNReal))
        |>.exists_bound_of_continuousOn (Regular.continuous_eta ha).continuousOn
      refine ⟨⌈max C1 C2⌉₊, (mem_Good ha).2 ⟨hl, fun q hq => ?_⟩⟩
      have hq' : (q : ℝ≥0) ∈ Icc (0:ℝ≥0) a.life.toNNReal := by
        refine ⟨zero_le, ?_⟩
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hl.ne]; exact hq
      have hm : max C1 C2 ≤ (⌈max C1 C2⌉₊ : ℝ) := Nat.le_ceil _
      exact ⟨(h1 _ hq').trans ((le_max_left _ _).trans hm),
        (h2 _ hq').trans ((le_max_right _ _).trans hm)⟩
  have h := tendsto_measure_iInter_atTop (μ := stageLaw k v)
    (fun R : ℕ => (measurableSet_stepGood v R).compl.nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rwa [h0] at h

/-- **Card 30.** One stage of the pass whose left word carries an extra mark going to `-∞`. -/
theorem step_far {k : ℝ} (hk : ordinary k) {v : Word} (hv : N7_3Base.PassWordOK k .left v)
    (htot : v.total .left < -2) {b : ℝ} (hb : b ≠ 0) {ξ : ℕ → ℝ} (hξ : Tendsto ξ atTop atBot)
    (hvξ : ∀ n, N7_3Base.PassWordOK k .left (farLeft v (ξ n) b)) (F : C(K, Sph))
    (past : Curve) :
    ∃ δ : ℕ → ℝ≥0∞, Tendsto δ atTop (𝓝 0) ∧ ∀ n, StepClose k v (ξ n) b F past (δ n) := by
  classical
  haveI := N7_3Base.isProbabilityMeasure_word_field hk.1 v
  have hlist : ∀ l : List (ℝ × ℝ), ∀ᶠ n in atTop, ∀ p ∈ l, ξ n < p.1 := fun l =>
    (l.finite_toSet.eventually_all).2 fun p _ => hξ.eventually (eventually_lt_atBot p.1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((hξ.eventually (eventually_lt_atBot (-1))).and
    (hlist v.left)).and (hlist v.right))
  suffices h : ∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧
      ∀ n, N ≤ n → StepClose k v (ξ n) b F past (e n) by
    obtain ⟨e, he, hc⟩ := h
    refine ⟨fun n => if N ≤ n then e n else 1, he.congr' ?_, fun n => ?_⟩
    · filter_upwards [eventually_ge_atTop N] with n hn
      rw [if_pos hn]
    · show StepClose k v (ξ n) b F past (if N ≤ n then e n else 1)
      split_ifs with h
      exacts [hc n h, stepClose_one hk.1 _ _ _ _ _]
  by_cases hrdy : v.ready
  swap
  · refine ⟨fun _ => 0, tendsto_const_nhds, fun n hn => ?_⟩
    exact stepClose_nonready hk.1 hv.1 hrdy hb (hvξ n).1 ((hN n hn).1.1.trans (by norm_num))
      (hN n hn).1.2 (hN n hn).2 F past
  have hμv : (v.field k).map (fun h : HField => sampleStage (k, v, h)) = stageLaw k v :=
    map_sample hk hrdy
  have hprob : IsProbabilityMeasure (stageLaw k v) := by
    rw [← hμv]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_sample k v).aemeasurable).2
      inferInstance
  have htotR : -2 < v.total .right := by
    obtain ⟨r, hr, he⟩ := N6_3.exists_cum_eq_total v .right
    have h : avoid k ≤ v.cum .right r := hv.2 r hr
    rw [he] at h
    unfold avoid at h
    linarith [hk.1]
  have hfin : ∀ᵐ a ∂stageLaw k v, a.life < ⊤ := by
    obtain ⟨i, hi, hmax⟩ := ready_left_mark hrdy htot.le
    exact N8_2Mirror.leftFiniteLife hk.1 v hrdy i hi hmax htot.le htotR
  have hbad := tendsto_Good_compl hk.1 hv.1 hfin
  have hξ0 : ∀ n, N ≤ n → ξ n < 0 := fun n hn => (hN n hn).1.1.trans (by norm_num)
  have hrdyN : ∀ n, (farLeft v (ξ (n + N)) b).ready := fun n =>
    (N8_2Lift.ready_farLeft_iff (fun p hp => ((hN _ (Nat.le_add_left N n)).1.2 p hp).le)
      (hξ0 _ (Nat.le_add_left N n))).2 hrdy
  have htv := fun R : ℕ => N8_2TV.farStage_tv_on (N8_2FarSetup.farStage hk.1) (c := b)
    (x := fun n => ξ (n + N)) hrdy hrdyN (hξ.comp (tendsto_add_atTop_nat N)) (R : ℝ)
  choose δ hδ hTV using htv
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ → ℝ≥0∞, β = fun (R n : ℕ) =>
      if ξ n < -(R:ℝ) then 2 * stageLaw k v (stepGood v R)ᶜ + δ R (n - N) else 1 := ⟨_, rfl⟩
  refine ⟨fun n => ⨅ R, β R n, ?_, fun n hn => stepClose_iInf fun R => ?_⟩
  · refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    have hε4 : 0 < ε / 4 := ENNReal.div_pos hε.ne' (by norm_num)
    obtain ⟨R, hR⟩ := ((ENNReal.tendsto_nhds_zero.1 hbad) _ hε4).exists
    have hδ' := ENNReal.tendsto_nhds_zero.1 ((hδ R).comp (tendsto_sub_atTop_nat N))
      (ε/2) (ENNReal.div_pos hε.ne' (by norm_num))
    filter_upwards [hδ', hξ.eventually (eventually_lt_atBot (-(R:ℝ)))] with n h1 h2
    refine (iInf_le _ R).trans ?_
    rw [hβ]
    dsimp only
    rw [if_pos h2]
    have h3 : 2 * stageLaw k v (stepGood v R)ᶜ ≤ ε / 2 := by
      refine (mul_le_mul_right hR 2).trans_eq ?_
      have h4 : ε / 4 = ε / 2 / 2 := by
        rw [show (4:ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
          mul_assoc]
      rw [two_mul, h4]
      exact ENNReal.add_halves _
    exact (add_le_add h3 h1).trans_eq (ENNReal.add_halves _)
  · rw [hβ]
    dsimp only
    split_ifs with hR
    swap
    · exact stepClose_one hk.1 _ _ _ _ _
    obtain ⟨m, hm⟩ : ∃ m, n = m + N := ⟨n - N, (Nat.sub_add_cancel hn).symm⟩
    have hmN : n - N = m := by omega
    rw [hmN]
    have hw : (farLeft v (ξ n) b).ready := by rw [hm]; exact hrdyN m
    haveI := N7_3Base.isProbabilityMeasure_word_field hk.1 (farLeft v (ξ n) b)
    have hμf : ((farLeft v (ξ n) b).field k).map
        (fun h : HField => sampleStage (k, farLeft v (ξ n) b, h)) =
          stageLaw k (farLeft v (ξ n) b) := map_sample hk hw
    have hprobf : IsProbabilityMeasure (stageLaw k (farLeft v (ξ n) b)) := by
      rw [← hμf]
      exact (Measure.isProbabilityMeasure_map_iff (measurable_sample k _).aemeasurable).2 inferInstance
    have hT : TVLe ((stageLaw k (farLeft v (ξ n) b)).map (stepObs v)) ((stageLaw k v).map (stepObs v))
        (δ R m + stageLaw k v (stepGood v R)ᶜ) := by
      haveI := measurableEq_Data v
      have h := hTV R (stepGood v R) (measurableSet_stepGood v R) (Data v) (stepObs v) (measurable_stepObs v)
        (fun a a' ha hag => stepGood_agree ha hag) m
      rw [← hm] at h
      exact h
    have hΨ : Measurable fun d : Data v => next v F past (reb v d) :=
      (measurable_next v F past).comp (measurable_reb v)
    have hmap : ∀ {w : Word}, w.ordered →
        ((stageLaw k w).map (stepObs v)).map (fun d => next v F past (reb v d)) =
          (stageLaw k w).map (next v F past) := by
      intro w hwo
      rw [Measure.map_map hΨ (measurable_stepObs v)]
      refine Measure.map_congr ?_
      filter_upwards [ae_Regular hk.1 hwo] with a ha
      exact next_reb ha F past
    have h1 : TVLe ((stageLaw k (farLeft v (ξ n) b)).map (next v F past))
        ((stageLaw k v).map (next v F past)) (δ R m + stageLaw k v (stepGood v R)ᶜ) := by
      have h := N8_2TV.tvLe_map hΨ hT
      rwa [hmap hw.1, hmap hv.1] at h
    have e1 : ((v.field k).map fun h => (holdStep k ((F, v, false, past), h)).1) =
        (stageLaw k v).map (next v F past) := by
      rw [← hμv, Measure.map_map (measurable_next v F past) (measurable_sample k v),
        funext (holdStep_ready (k := k) hrdy F past)]
      rfl
    have e2 : (((farLeft v (ξ n) b).field k).map fun h =>
        dropCur (holdFar k ((F, farLeft v (ξ n) b, false, past), h)).1) =
        (stageLaw k (farLeft v (ξ n) b)).map (next v F past) := by
      rw [← hμf, Measure.map_map (measurable_next v F past) (measurable_sample k _)]
      refine congrArg (fun g => Measure.map g ((farLeft v (ξ n) b).field k)) (funext fun h => ?_)
      rw [holdFar_ready hrdy hw, dropCur_next]
      rfl
    haveI : IsProbabilityMeasure ((stageLaw k v).map (next v F past)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_next v F past).aemeasurable).2 inferInstance
    haveI : IsProbabilityMeasure
        ((stageLaw k (farLeft v (ξ n) b)).map (next v F past)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_next v F past).aemeasurable).2 inferInstance
    have hβle : δ R m + stageLaw k v (stepGood v R)ᶜ ≤
        2 * stageLaw k v (stepGood v R)ᶜ + δ R m := by
      rw [add_comm, two_mul]
      exact add_le_add le_add_self le_rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [e1, e2]; exact N8_2TV.tvLe_mono hβle h1
    · rw [e1, e2]; exact N8_2TV.tvLe_mono hβle (tvLe_symm h1)
    · have hsub : ∀ᵐ h ∂(farLeft v (ξ n) b).field k,
          ¬ N42_1ChartRead.eval (holdFar k ((F, farLeft v (ξ n) b, false, past), h)).1.1
              (realPt (farOf (holdFar k ((F, farLeft v (ξ n) b, false, past), h)).1)) =
            N42_1ChartRead.eval F (realPt (ξ n)) →
          sampleStage (k, farLeft v (ξ n) b, h) ∈ (stepGood v R)ᶜ := by
        have hae : ∀ᵐ a ∂stageLaw k (farLeft v (ξ n) b),
            a ∈ Regular (farLeft v (ξ n) b) ∧ (a.life < ⊤ →
              (∀ q : ℚ≥0, ((q : ℝ≥0) : ℝ≥0∞) ≤ a.life → |a.W q| ≤ R) → ξ n < -(R:ℝ) →
              N42_1ChartRead.eval (compCode (F, chartCode a a.life.toNNReal))
                (realPt (lastPt v.left.length a)) = N42_1ChartRead.eval F (realPt (ξ n))) :=
          (ae_Regular hk.1 hw.1).and (far_chart_ae hk hw F R)
        rw [← hμf] at hae
        filter_upwards [ae_of_ae_map (measurable_sample k _).aemeasurable hae] with h ha
        intro hne hG
        obtain ⟨haR, hchart⟩ := ha
        obtain ⟨hl, hq⟩ := (mem_Good haR).1 hG
        apply hne
        rw [holdFar_ready hrdy hw]
        have hlt := hl.ne
        unfold next
        rw [if_neg hlt]
        have hfarOf : farOf (compCode (F, chartCode (sampleStage (k, farLeft v (ξ n) b, h))
              (sampleStage (k, farLeft v (ξ n) b, h)).life.toNNReal),
            rewordC (sampleStage (k, farLeft v (ξ n) b, h)) (farLeft v (ξ n) b)
              (sampleStage (k, farLeft v (ξ n) b, h)).life.toNNReal, false,
            past.join (mapCurve F (Curve.ofRaw (PathMeasurable.raw
              (sampleStage (k, farLeft v (ξ n) b, h)))))) =
            lastPt v.left.length (sampleStage (k, farLeft v (ξ n) b, h)) :=
          last_rewordC _ _ _ _ _
        rw [hfarOf]
        exact hchart hl (fun q hq' => (hq q hq').1) hR
      have hB : stageLaw k (farLeft v (ξ n) b) (stepGood v R)ᶜ ≤
          2 * stageLaw k v (stepGood v R)ᶜ + δ R m := by
        have h3 : stageLaw k (farLeft v (ξ n) b) (stepGood v R)ᶜ ≤
            (stageLaw k (farLeft v (ξ n) b)).map (stepObs v) (Small v R)ᶜ := by
          rw [Measure.map_apply (measurable_stepObs v) (measurableSet_Small v R).compl]
          refine measure_mono_ae ?_
          filter_upwards [ae_Regular hk.1 hw.1] with a ha
          intro hG hS
          exact hG ⟨ha.1, hS⟩
        have h4 : (stageLaw k v).map (stepObs v) (Small v R)ᶜ ≤ stageLaw k v (stepGood v R)ᶜ := by
          rw [Measure.map_apply (measurable_stepObs v) (measurableSet_Small v R).compl]
          exact measure_mono fun a ha hG => ha hG.2
        have h5 := hT ((Small v R)ᶜ.indicator 1)
          (measurable_one.indicator (measurableSet_Small v R).compl)
          (fun x => indicator_le_self' (fun _ _ => zero_le) x)
        rw [lintegral_indicator_one (measurableSet_Small v R).compl,
          lintegral_indicator_one (measurableSet_Small v R).compl] at h5
        refine h3.trans (h5.trans ((add_le_add h4 le_rfl).trans_eq ?_))
        rw [two_mul, add_comm (δ R m), add_assoc]
      refine le_trans (measure_mono_ae (t := (fun h => sampleStage (k, farLeft v (ξ n) b, h)) ⁻¹'
        (stepGood v R)ᶜ) ?_) ?_
      · filter_upwards [hsub] with h hh
        exact hh
      · rw [← Measure.map_apply (measurable_sample k _) (measurableSet_stepGood v R).compl, hμf]
        exact hB

end IGBlueprint.Lib.N8_2Arc
