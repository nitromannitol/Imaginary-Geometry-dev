import IGBlueprint.Lib.N63_1FinOut
import IGBlueprint.Lib.N43_4FinJcu

/-!
# Node 63.1: the arcs at the swallowing time follow the curves of the outward field

`sw_cvd`: for almost every stage and field of the critical pair, the stretches of the arc `Xsw` in the chart `Psw` are pieces of the curves of the
outward field (`arc_fix` for the conditional law, given the past of the swallowing time).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3KK
open IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6RestartActual IGBlueprint.Lib.N4_6Gen
open IGBlueprint.Lib.N4_6LandingStop
open Sec2.Assembly Exist.Param12 Sec7
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open IGBlueprint.Lib.N47_2Fin.Pie (cds)
open IGBlueprint.Lib.N43_1Fin (Basis ae_ae_eq active_of_chart)
open IGBlueprint.Lib.N50_2Fin (swE swE_mem)

theorem cvd_const {ι : Type} {Ψ : SphereMap} {R : ι → Curve} : Cvd (Curve.const pole) Ψ R := fun r u v h1 h2 h3 h4 h5 => by
  have h6 : (Curve.const pole).run (r : ℝ) = pole := N5_2Fin.run_const (q := pole) (F := fun _ => pole) (fun _ => rfl) _
    ⟨h1.le, (h2.trans h3).le.trans h4.le⟩
  have h7 := h5 ⟨_, ⟨le_rfl, (h2.trans h3).le⟩, rfl⟩
  rw [h6] at h7
  exact absurd h7 (pole_not hWin)

theorem crit_good {K : ℝ} (hK : 4 < K) : ∀ᵐ p ∂coupled K (criticalPair K), p.1 ∈ GoodSt := by
  have hK0 : 0 < K := by linarith
  have hw := (N42_4Fin.crit_legal hK).1
  have hs : -2 < ∑ i, min ((criticalPair K).ρL i) 0 := by
    show -2 < ∑ i : Fin 1, min ((criticalPair K).ρL i) 0
    rw [Fin.sum_univ_one]
    exact lt_min (N42_4Fin.crit_gt hK) (by norm_num)
  have hs' : -2 < ∑ i, min ((criticalPair K).ρR i) 0 := by
    show -2 < ∑ i : Fin 1, min ((criticalPair K).ρR i) 0
    rw [Fin.sum_univ_one]
    exact lt_min (N42_4Fin.crit_gt hK) (by norm_num)
  have h := StrongMarkov.ae_goodSt hK0 hw hs hs'
  rw [← N15_6.coupled_fst hK0 hw] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

/-- **The arcs at the swallowing time.** -/
theorem sw_cvd {K : ℝ} (hK : narrow K) {y : ℂ} (hy : y ∈ H) (s : Side) {ι : Type} [Countable ι] {q : ℕ → ℂ} (hq : denseList hWin q)
    {w : ι → Window × Window} (hw : Basis (points hWin) w) :
    ∀ᵐ p ∂coupled K (criticalPair K), Cvd (Xsw K y s p) (Psw y p.1) (cds (dual K) s.θ q w (centeredOut (dual K) p.2)) := by
  have hk : 0 < K := by linarith [hK.1]
  have hkd := dual_flow hK
  have hu := (N42_4Fin.crit_legal hK.1).1
  set u := criticalPair K with hudef
  have hGd : ∀ᵐ p ∂coupled K u, p.1 ∈ GoodSt := crit_good hK.1
  have hN0 : NullMeasurableSet {p : Stage × HField | Cvd (Xsw K y s p) (Psw y p.1) (cds (dual K) s.θ q w (centeredOut (dual K) p.2))} (coupled K u) := by
    have : IsFiniteMeasure (coupled K u) := by
      have := N4_1.isProbabilityMeasure_coupled hk hu
      infer_instance
    refine null_cvd (meas_Xsw hGd hK) (fun u v h1 h2 h3 => meas_str hGd hK h1.le h2.le h3.le) fun i => ?_
    exact ((N47_2Fin.Pie.measurable_cds hkd (N47_2Fin.Pie.planeVersion hkd) hw i).comp ((N56_9Fin.meas_out (dual K)).comp measurable_snd)).aemeasurable
  obtain ⟨ν,hpc⟩ := exists_canonCond (ρL := u.ρL) (ρR := u.ρR) hk hu
  let ϖ : Measure (XCode u.left.length u.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := ν
  have : IsProbabilityMeasure ϖ := by unfold ϖ; infer_instance
  let P := liftμ.{0} ϖ
  let Ω := ULift.{0} (XCode u.left.length u.right.length) × LQGMetric.DistOn upperHalfPlaneOpens
  have : StandardBorelSpace Ω := standardBorel_lift _ _
  have : IsProbabilityMeasure P := by unfold P liftμ; infer_instance
  let W (t : ℝ≥0) (p : Ω) := Wl t p.1
  let VL (i : Fin u.left.length) (t : ℝ≥0) (p : Ω) := cvL p.1.down i t
  let VR (j : Fin u.right.length) (t : ℝ≥0) (p : Ω) := cvR p.1.down j t
  let B (t : ℝ≥0) (p : Ω) := cb p.1.down t
  let ζ (p : Ω) := cζ p.1.down
  let A := stageOfC u W VL VR ζ
  let h : Ω → HField := fun p => p.2
  have hC := isOptionalHullCoupling_canon hk hpc
  have hX : IsMeasurableKilledDriving W VL VR ζ :=
    InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
  let c : Ω → Stage × HField := fun ω => (A ω, h ω)
  have hcm : Measurable c := (measurable_stageOfC hC).prodMk hC.2.1
  have hcl : P.map c = coupled K u := by
    have h1 := isCoupledLaw_of_coupling hk hu hC
    exact N2_3.isCoupledLaw_unique hk hu h1 (Classical.epsilon_spec ⟨_, h1⟩)
  have hGen := ae_stageOfC_gen hk hu hC
  have hGood := ae_good_stageOfC hk hC
  have hgs : ∀ᵐ ω ∂P, A ω ∈ GoodSt := by rw [← hcl] at hGd; exact ae_of_ae_map hcm.aemeasurable hGd
  have hNl : NullMeasurableSet {ω | Cvd (Xsw K y s (c ω)) (Psw y (A ω)) (cds (dual K) s.θ q w (centeredOut (dual K) (h ω)))} P := by
    rw [← hcl] at hN0
    exact hN0.preimage ⟨hcm, Measure.AbsolutelyContinuous.rfl⟩
  suffices hs : ∀ n : ℕ, ∀ᵐ ω ∂P, swE y (A ω) ≤ (n : ℝ≥0) → Cvd (Xsw K y s (c ω)) (Psw y (A ω)) (cds (dual K) s.θ q w (centeredOut (dual K) (h ω))) by
    have h1 : ∀ᵐ ω ∂P, Cvd (Xsw K y s (c ω)) (Psw y (A ω)) (cds (dual K) s.θ q w (centeredOut (dual K) (h ω))) := by
      filter_upwards [ae_all_iff.2 hs, hgs] with ω h1 h2
      by_cases h3 : swE y (A ω) = ⊤
      · have h4 : Xsw K y s (c ω) = Curve.const pole := ite_eq_right fun h5 => h5.1.1 h3
        rw [h4]; exact cvd_const
      · obtain ⟨n, hn⟩ := exists_nat_ge (swE y (A ω)).toNNReal
        refine h1 n ?_
        rw [← ENNReal.coe_toNNReal h3]
        exact ENNReal.coe_le_coe.2 hn
    rw [ae_iff]
    have h2 : (coupled K u) {p | Cvd (Xsw K y s p) (Psw y p.1) (cds (dual K) s.θ q w (centeredOut (dual K) p.2))}ᶜ = 0 := by
      rw [← hcl] at hN0 ⊢
      rw [Measure.map_apply₀ hcm.aemeasurable hN0.compl]
      exact ae_iff.1 h1
    exact h2
  intro n
  let T : Ω → ℝ≥0 := fun ω => (min (swE y (A ω)) ((n : ℝ≥0) : ℝ≥0∞)).toNNReal
  have hst : IsStoppingTime (drivingFiltration P hX) fun ω => (T ω : WithTop ℝ≥0) := N50_2Fin.isStoppingTime_swE hk hC hX hy n
  obtain ⟨L, hLm, R, hR⟩ := restart_identified_with_history hk hu hC hX T hst
  have hfac : ∀ᵐ ω ∂P, Cnd K y (A ω) → swE y (A ω) ≤ (n : ℝ≥0) → 0 < T ω ∧ (T ω : ℝ≥0∞) < ζ ω ∧ tsw y (A ω) = T ω ∧ ω ∈ R.F ∧ R.u ω = (A ω).reword u (T ω) ∧
      (R.Y ω).2 = (A ω).active K (h ω) (T ω) ∧
      LocalExt.histChart (L ω) = N37_3.lchart (A ω).toDrive.realDriver (T ω) := by
    filter_upwards [hR, hGen, hGood, hC.1.2.2.2.2, hgs] with ω h1 h2 h3 h5 h6 h7 h8
    obtain ⟨t, ht, e⟩ := swE_mem hy h6.2.2.1.1 h7.1
    have hT : T ω = t := by
      show (min (swE y (A ω)) _).toNNReal = t
      rw [min_eq_left h8, e, ENNReal.toNNReal_coe]
    have ht0 : 0 < t := pos_iff_ne_zero.2 fun h0 => by
      have h9 := ht.2
      unfold Drive.hull at h9
      rw [h0, NNReal.coe_zero, QuantumZipper.RS.fwdHull_zero_eq_empty (N50_2Fin.contRd h6.2.2.1.1)] at h9
      exact h9
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1 (hT ▸ ht0) (hT ▸ ht.1)
    refine ⟨hT ▸ ht0, hT ▸ ht.1, ?_, a7, a8, by rw [a9], ?_⟩
    · rw [hT]; unfold tsw; rw [e, ENNReal.toNNReal_coe]
    · rw [a1]
      exact N4_6Active.histChart_eq_stage (k := K) (B := B) (T := T) h5 h3 (hT ▸ ht.1)
  have : StandardBorelSpace (WithTop ℝ≥0) := (inferInstance : StandardBorelSpace ℝ≥0∞)
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := hst.measurableSpace) ?_ ?_
  · have hle := hst.measurableSpace_le
    have h1 : NullMeasurableSet {ω | swE y (A ω) ≤ (n : ℝ≥0)} P := by
      have h2 : Measurable fun ω => swE y (fx (A ω)) := (meas_swE y).comp (measurable_stageOfC hC)
      refine (measurableSet_le h2 (measurable_const (a := (((n : ℝ≥0)) : ℝ≥0∞)))).nullMeasurableSet.congr (hgs.mono fun ω hω => ?_)
      show (swE y (fx (A ω)) ≤ _) = (swE y (A ω) ≤ _)
      rw [fx_good hω]
    have h2 := h1.inter hNl.compl
    have e : {ω | ¬ (swE y (A ω) ≤ (n : ℝ≥0) → Cvd (Xsw K y s (c ω)) (Psw y (A ω)) (cds (dual K) s.θ q w (centeredOut (dual K) (h ω))))} =
        {ω | swE y (A ω) ≤ (n : ℝ≥0)} ∩ {ω | Cvd (Xsw K y s (c ω)) (Psw y (A ω)) (cds (dual K) s.θ q w (centeredOut (dual K) (h ω)))}ᶜ := by
      ext ω; exact Classical.not_imp
    rw [e]; exact h2
  have hTm : Measurable[hst.measurableSpace] fun ω => (T ω : WithTop ℝ≥0) := hst.measurable
  filter_upwards [CondKernelAe.ae_ae_condExpKernel (m := hst.measurableSpace) hfac, CondKernelAe.ae_ae_condExpKernel (m := hst.measurableSpace) hgs,
    ae_ae_eq (P := P) hLm R.le, ae_ae_eq (P := P) R.mu R.le, ae_ae_eq (P := P) hTm R.le, CondKernelAe.ae_ae_mem_iff R.mF (R.le _ R.mF), R.law]
    with ω₀ g1 g2 g3 g4 g5' g6 g7
  have g5 : ∀ᵐ ω ∂condExpKernel P hst.measurableSpace ω₀, T ω = T ω₀ := g5'.mono fun ω h => WithTop.coe_injective h
  by_cases hc : ∃ ω, (ω ∈ R.F ↔ ω₀ ∈ R.F) ∧ L ω = L ω₀ ∧ R.u ω = R.u ω₀ ∧ T ω = T ω₀ ∧ A ω ∈ GoodSt ∧ Cnd K y (A ω) ∧ swE y (A ω) ≤ (n : ℝ≥0) ∧
      0 < T ω ∧ (T ω : ℝ≥0∞) < ζ ω ∧ tsw y (A ω) = T ω ∧ ω ∈ R.F ∧ R.u ω = (A ω).reword u (T ω) ∧
      (R.Y ω).2 = (A ω).active K (h ω) (T ω) ∧ LocalExt.histChart (L ω) = N37_3.lchart (A ω).toDrive.realDriver (T ω)
  swap
  · filter_upwards [g1, g2, g3, g4, g5, g6] with ω e1 e2 e3 e4 e5 e6 e7
    by_cases e8 : Cnd K y (A ω)
    · exact absurd ⟨ω, e6, e3, e4, e5, e2, e8, e7, e1 e8 e7⟩ hc
    · have h4 : Xsw K y s (c ω) = Curve.const pole := ite_eq_right fun h5 => e8 h5.1
      rw [h4]; exact cvd_const
  obtain ⟨ω₁, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := hc
  set e₀ := dps (R.u ω₀) with he₀
  have hS : R.u ω₀ ∈ Shp K := by
    rw [← c3, c12, ← c10]; exact c6.2
  have hw₀ : R.u ω₀ = wd K e₀ := shp_eq hS (R.lenL ω₀) (R.lenR ω₀)
  have hD : Dep e₀ := hS.2.2
  have hor : (R.u ω₀).ordered := by rw [hw₀]; exact wd_ordered hD
  have hlaw := g7 (c1.1 c11) hor
  -- the chart of the past
  obtain ⟨V, G, α, hV, hCf, hact⟩ := out_active (K := K) (by have := N72_10Fin.chi_neg_dual hk; linarith) c5.2.2.1.1 c5.2.2.2 (T ω₁)
  have ht0 : tsw y (A ω₁) ≠ 0 := by rw [c10]; exact c8.ne'
  by_cases hft : ft e₀ s = pole
  · filter_upwards [g1, g4] with ω e1 e4 e7
    by_cases e8 : Cnd K y (A ω) ∧ (Xs0 K y s (c ω)).trace ⊆ closure half
    swap
    · have h4 : Xsw K y s (c ω) = Curve.const pole := ite_eq_right e8
      rw [h4]; exact cvd_const
    · obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := e1 e8.1 e7
      have h4 : Xsw K y s (c ω) = Curve.const pole := by
        unfold Xsw; rw [ite_eq_left e8]
        show arc K (dps ((A ω).reword u (tsw y (A ω)))) _ s = _
        rw [d3, ← d5, e4]
        exact ite_eq_right fun h => h hft
      rw [h4]; exact cvd_const
  have hfix := arc_fix hK hD hft hV hCf (Ψ := Psw y (A ω₁)) (Psw_cont c5) (fun z hz => by rw [Psw_pt c5 ht0 hz, c10]) hq hw
  have h2 : ((R.u ω₀).field K) = (paired K (R.u ω₀)).map Prod.snd := (N37_3.paired_snd hk hor).symm
  rw [← hw₀, h2, ← hlaw] at hfix
  filter_upwards [g1, g2, g3, g4, g5, ae_of_ae_map R.mY.aemeasurable (ae_of_ae_map measurable_snd.aemeasurable hfix)] with ω e1 e2 e3 e4 e5 e6 e7
  by_cases e8 : Cnd K y (A ω) ∧ (Xs0 K y s (c ω)).trace ⊆ closure half
  swap
  · have h4 : Xsw K y s (c ω) = Curve.const pole := ite_eq_right e8
    rw [h4]; exact cvd_const
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := e1 e8.1 e7
  have hTT : T ω = T ω₁ := e5.trans c4.symm
  have hch : N37_3.lchart (A ω).toDrive.realDriver (T ω₁) = N37_3.lchart (A ω₁).toDrive.realDriver (T ω₁) := by
    rw [← c14, ← hTT, ← d7, e3, c2]
  obtain ⟨k1, k2⟩ := active_of_chart hch K (h ω)
  have k3 : (A ω).active K (h ω) (T ω) = (A ω₁).active K (h ω) (T ω₁) := by rw [hTT, k2]; exact ((active_of_chart rfl K (h ω)).2).symm
  have h5 : Xsw K y s (c ω) = arc K e₀ (R.Y ω).2 s := by
    unfold Xsw; rw [ite_eq_left e8]
    show arc K (dps ((A ω).reword u (tsw y (A ω)))) ((A ω).active K (h ω) (tsw y (A ω))) s = _
    rw [d3, ← d5, e4, d6]
  have h6 : Psw y (A ω) = Psw y (A ω₁) := by
    have : (A ω).zipChart (T ω) = (A ω₁).zipChart (T ω₁) := by unfold Stage.zipChart; rw [hTT, k1]
    unfold Psw
    rw [d3, c10, hTT, ← this, hTT]
  rw [h5, h6]
  refine e6 _ fun O hO1 hO2 => ?_
  rw [d6, k3, hact (h ω)]
  exact N27_5FinHR.restrict_pull (subset_closure.trans hO2) hCf.fd hCf.bij.injOn (fun z hz => hV (hCf.bij.mapsTo hz)) (continuousOn_const.mul hCf.acont) _

end IGBlueprint.Lib.N63_1Fin
