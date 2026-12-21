import IGBlueprint.Lib.N21_1DiskRestartTailMean
import IGBlueprint.Lib.N21_1DiskRestartReadEq
import IGBlueprint.Lib.N21_1RestartShiftSum
import IGBlueprint.Lib.N21_1RestartIndicator

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg
open InteractingSLE.Sec2.Restart

/-- The shifted sum for a bounded random test supported on the live
record event converges to the masked conditional continuation limit. -/
theorem diskRestart_tail_limit {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {X : Ω → Radial} {B : ℝ≥0 → Ω → ℝ} {q b : ℝ} (hq : 0<q) (a : CircleWord)
    (had : Adapted F (fun t ω => (X ω).past t))
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hCert : MeasurableSet[F 0] {ω | radialValidityEvent a.data.length (X ω)})
    (hY : IsSqMart F P (stoppedProcess B (Radial.life ∘ X)) (clockA (Radial.life ∘ X)))
    (hτ : Measurable (Radial.life ∘ X)) (hYc : ∀ ω,Continuous (fun t => stoppedProcess B (Radial.life ∘ X) t ω))
    {T : Ω → ℝ≥0} (hT : IsStoppingTime F (fun ω => (T ω:WithTop ℝ≥0)))
    (hInt : ∀ ω φ,MemLp (diskIntegrand a.data.length X φ ω) 2 (volume.restrict (Ioi 0)))
    (hE : ∀ ω φ,∫ u in Ioi 0,diskIntegrand a.data.length X φ ω u^2 ≤ greenCov D φ φ)
    {ψ : Ω → DiskTest} (hψ : ∀ z,Measurable[hT.measurableSpace] (fun ω => ψ ω z)) {K : ℝ}
    (hK : ∀ ω,greenCov D (ψ ω) (ψ ω) ≤ K) {G : Set Ω} (hG : MeasurableSet G)
    (hOff : ∀ ω∉G,ψ ω=0) (hLive : G⊆{ω | (T ω:ℝ≥0∞)<(X ω).life})
    {φ : DiskTest} (hGood : ∀ ω∈G,radialValidityEvent a.data.length (X ω) ∧ radialValidityEvent a.data.length ((X ω).rest (T ω)) ∧
      (X ω).solves q (b/Real.sqrt q) a (B · ω) ∧
      ∀ t : ℝ≥0,against ((X ω).poisson (T ω+t)) (ψ ω)=against (((X ω).rest (T ω)).poisson t) φ)
    {f : ℕ → Ω → ℝ} {L : Ω → ℝ} (hfm : ∀ n,Measurable (f n))
    (hf : ∀ n ω,ω∈G → f n ω=diskPredRead ((X ω).atCut a (T ω)) q b Radial.life φ n (encodeRadial ((X ω).rest (T ω))))
    (hLim : TendstoInMeasure (P.restrict {ω | (T ω:ℝ≥0∞)<(X ω).life}) f atTop L) :
    TendstoInMeasure P (diskRestartTail a.data.length X (stoppedProcess B (Radial.life ∘ X)) T ψ) atTop (G.indicator L) := by
  let Y := stoppedProcess B (Radial.life ∘ X)
  let g (ω : Ω) := diskIntegrand a.data.length X (ψ ω) ω
  let k (ω : Ω) (u : ℝ) := g ω ((T ω:ℝ)+u)
  have hgm (ω : Ω) : MemLp (g ω) 2 (volume.restrict (Ioi 0)) := hInt ω (ψ ω)
  have hgb (ω : Ω) : ∫ u in Ioi 0,g ω u^2≤K := (hE ω _).trans (hK ω)
  have hga := measurable_restartIntegrand_coef had hc a hCert hT hψ
  have hk : IsIntegrand (restartFiltration F T hT) k K :=
    ⟨fun ω => (restart_memLp_translate (hgm ω) (T ω)).1,
      fun ω => (restart_memLp_translate (hgm ω) (T ω)).2.trans (hgb ω),
      fun n j => (measurable_shiftedRestartIntegrand_coef had hc a hCert hT hψ n j).stronglyMeasurable⟩
  have hDiff := tendsto_restart_predSum_diff hY hτ hYc hT hgm hgb hga hk (ae_of_all _ fun ω u _ => rfl)
  let f' (n : ℕ) := predSum (fun t ω => Y (T ω+t) ω-Y (T ω) ω) k n
  have he (n : ℕ) : f' n=G.indicator (f n) := by
    funext ω
    by_cases hw : ω∈G
    · rw [indicator_of_mem hw,hf n ω hw]
      exact diskRestart_predSum_eq hq (hc ω) (hGood ω hw).1 (hGood ω hw).2.2.1 (hLive hw) (hGood ω hw).2.1 (hGood ω hw).2.2.2 n
    · rw [indicator_of_notMem hw]
      have hzero : ∀ u,k ω u=0 := by
        intro u
        change diskIntegrand a.data.length X (ψ ω) ω ((T ω:ℝ)+u)=0
        rw [hOff ω hw]
        simp [diskIntegrand,diskTestPoissonRead]
      simp only [f',predSum,elemSum,coef,show k ω=0 from funext hzero,avgB,Pi.zero_apply,intervalIntegral.integral_zero,zero_div,zero_mul,Finset.sum_const_zero]
  have hConv : TendstoInMeasure P f' atTop (G.indicator L) :=
    (restart_tendstoInMeasure_indicator hG hLive hLim).congr_left (fun n => ae_of_all _ fun ω => (congrFun (he n) ω).symm)
  have hfm' (n : ℕ) : AEStronglyMeasurable (f' n) P := by rw [he];exact ((hfm n).indicator hG).aestronglyMeasurable
  have hTm (n : ℕ) : AEStronglyMeasurable (diskRestartTail a.data.length X Y T ψ n) P :=
    (diskRestartTail_energy_le had hc a hCert hY hτ hYc hT hInt hE hψ hK (integrable_const K) (ae_of_all _ hK) n).1.aestronglyMeasurable
  have hDiff' : TendstoInMeasure P (fun n => diskRestartTail a.data.length X Y T ψ n-f' n) atTop 0 := hDiff
  have hNeg : TendstoInMeasure P (fun n => f' n-diskRestartTail a.data.length X Y T ψ n) atTop 0 := by
    intro ε hε
    convert hDiff' ε hε using 1
    ext ω
    simp only [mem_setOf_eq,Pi.sub_apply,Pi.zero_apply,edist_dist,Real.dist_eq,sub_zero,abs_sub_comm]
  have h := restart_tendstoInMeasure_sub (P := P) (f := f') (g := fun n => f' n-diskRestartTail a.data.length X Y T ψ n)
    (F := G.indicator L) (G := 0) hfm' (fun n => (hfm' n).sub (hTm n)) hConv hNeg
  simpa only [sub_sub_cancel,sub_zero] using h

end IGBlueprint.Lib.N21_1Pair
