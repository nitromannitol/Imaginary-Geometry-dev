import IGBlueprint.Lib.N43_1FinRun
import IGBlueprint.Lib.N42_1FinVisit

/-!
# Node 43.1: one stretch of a chord

`tip_word`: the word of a chord cut at an interior tip. `coupled_claim`: for a chord of a ready word, almost surely, a stretch with fixed ends is represented by
a code of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3KK
open IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6RestartActual IGBlueprint.Lib.N4_6Gen
open IGBlueprint.Lib.N4_6LandingStop IGBlueprint.Lib.N4_6TipClass
open Sec2.Assembly Exist.Param12 Sec7

/-- **The word of a chord cut at an interior tip** is ready and has no mark at the opening. -/
theorem tip_word {k : ℝ} {a : Stage} {w : Word} {B : ℝ≥0 → ℝ} (hg : a.generated)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (fun i => a.toDrive.left w i)
      (fun j => a.toDrive.right w j) B a.life) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (hH : a.η t ∈ H) :
    (a.reword w t).ready ∧ ∀ s, (a.reword w t).cum s 0 = 0 := by
  obtain ⟨hL, hR⟩ := collision_bounds hg hp ht
  refine ⟨N15_1M.ready_reword_of_path hp ht, fun s => ?_⟩
  have hh : 0 < (a.η t).im := hH
  cases s
  · rw [cum_left_open]
    refine Finset.sum_eq_zero fun i _ => ite_eq_right fun h => ?_
    rw [(hL i h).1] at hh
    exact (lt_irrefl 0) hh
  · rw [cum_right_open]
    refine Finset.sum_eq_zero fun j _ => ite_eq_right fun h => ?_
    rw [(hR j h).1] at hh
    exact (lt_irrefl 0) hh

/-- **A stretch of a chord with fixed ends is almost surely represented by a code.** -/
theorem coupled_claim {k : ℝ} (hk : flowing k) (hS : ShortHelpers k) (hF : ∃ F, PlaneVersion (.flow k 0 0) F)
    {u : Word} (hu : u.ready) {q : ℕ → ℂ} (hq : denseList hWin q) {ι : Type} [Countable ι]
    {w : ι → Window × Window} (hw : Basis (points hWin) w) {T r v : ℝ≥0} (hT : 0 < T) (hTr : T < r)
    (hrv : r < v) (n : ℕ) {O : Set ℂ} (hO : IsOpen O) :
    ∀ᵐ p ∂coupled k u, Claim k q w T r v n O p := by
  obtain ⟨ν,hpc⟩ := exists_canonCond (ρL := u.ρL) (ρR := u.ρR) hk.1 hu.1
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
  have hC := isOptionalHullCoupling_canon hk.1 hpc
  have hX : IsMeasurableKilledDriving W VL VR ζ :=
    InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
  have hA (ω : Ω) : A ω = (canonPair u (ω.1.down,ω.2)).1 := by
    unfold A canonPair stageOfC stageN
    congr 1
  let c : Ω → Stage × HField := fun ω => (A ω, h ω)
  have hcm : Measurable c := (measurable_stageOfC hC).prodMk hC.2.1
  have hcl : P.map c = coupled k u := by
    have h1 := isCoupledLaw_of_coupling hk.1 hu.1 hC
    exact N2_3.isCoupledLaw_unique hk.1 hu.1 h1 (Classical.epsilon_spec ⟨_, h1⟩)
  suffices hs : ∀ᵐ ω ∂P, Claim k q w T r v n O (c ω) by
    rw [← hcl]
    exact (ae_map_iff hcm.aemeasurable (measurableSet_claim hk hF q hw T r v n hO)).2 hs
  have hinj : ∀ᵐ ω ∂P, InjOn (A ω).η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (A ω).life} := by
    have h1 := N42_1Fin.ae_inj hk hu
    rw [← N15_6.coupled_fst hk.1 hu.1, ← hcl] at h1
    exact ae_of_ae_map hcm.aemeasurable (ae_of_ae_map measurable_fst.aemeasurable h1)
  have hst : IsStoppingTime (drivingFiltration P hX) fun _ : Ω => (T : WithTop ℝ≥0) := isStoppingTime_const _ _
  obtain ⟨K, hKm, R, hR⟩ := restart_identified_with_history hk.1 hu.1 hC hX (fun _ => T) hst
  have hGen := ae_stageOfC_gen hk.1 hu.1 hC
  have hGood := ae_good_stageOfC hk.1 hC
  -- everything that holds on a good sample
  let D := pvStage u W VL VR ζ (fun _ => T)
  have hfac : ∀ᵐ ω ∂P, (T : ℝ≥0∞) < ζ ω → Rst (A ω) (D ω) T ∧ ω ∈ R.F ∧ R.u ω = (A ω).reword u T ∧
      R.Y ω = ((D ω).path, (A ω).active k (h ω) T) ∧
      InteractingSLE.IsIntegratedSLEPath k u.xL u.xR u.ρL u.ρR (A ω).W (fun i => (A ω).toDrive.left u i)
        (fun j => (A ω).toDrive.right u j) (fun t => B t ω) (A ω).life ∧
      LocalExt.histChart (K ω) = N37_3.lchart (A ω).toDrive.realDriver T := by
    filter_upwards [hR, hGen, hGood, hinj, hC.1.2.2.2.2] with ω h1 h2 h3 h4 h5 ht
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1 hT ht
    have hR' : Rst (A ω) (D ω) T := ⟨generated_of_mem h2, a2, h2.1.1.1, a3, h2.1.2.1, a4, hT, ht, a5, a6,
      h4.mono fun t (ht : (t : ℝ≥0∞) < _) => ht.le⟩
    refine ⟨hR', a7, a8, ?_, h3.2.1, ?_⟩
    · rw [a9]
      exact congrArg (·, _) (N4_6Lifted.liftedFuture_eq hR'.ga hR'.gb hR'.Wa hR'.Wb hR'.a0 hR'.b0 hT ht a5 a6)
    · rw [a1]
      exact N4_6Active.histChart_eq_stage (k := k) (B := B) (T := fun _ => T) h5 h3 ht
  have : StandardBorelSpace (WithTop ℝ≥0) := (inferInstance : StandardBorelSpace ℝ≥0∞)
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := hst.measurableSpace)
    (measurableSet_claim hk hF q hw T r v n hO |>.compl.preimage hcm).nullMeasurableSet ?_
  have hlt := measurableSet_lt_life (P := P) hX (T := fun _ => T) hst
  filter_upwards [hfac, CondKernelAe.ae_ae_condExpKernel (m := hst.measurableSpace) hfac,
    ae_ae_eq (P := P) hKm R.le, CondKernelAe.ae_ae_mem_iff hlt (R.le _ hlt), R.law] with ω₀ g1 g2 g3 g4 g5
  by_cases hl₀ : (T : ℝ≥0∞) < ζ ω₀
  swap
  · filter_upwards [g4] with ω h1 h2
    exact absurd (h1.1 ((ENNReal.coe_lt_coe.2 (hTr.trans hrv)).trans h2)) hl₀
  obtain ⟨b1, b2, b3, -, b5, b6⟩ := g1 hl₀
  -- the chart of the cut is the same on the fibre
  have hfib : ∀ᵐ ω ∂condExpKernel P hst.measurableSpace ω₀, (T : ℝ≥0∞) < ζ ω → Rst (A ω) (D ω) T ∧
      R.Y ω = ((D ω).path, (A ω).active k (h ω) T) ∧
      N37_3.lchart (A ω).toDrive.realDriver T = N37_3.lchart (A ω₀).toDrive.realDriver T := by
    filter_upwards [g2, g3] with ω h1 h2 ht
    obtain ⟨a1, -, -, a4, -, a6⟩ := h1 ht
    exact ⟨a1, a4, by rw [← a6, ← b6, h2]⟩
  by_cases hH : (A ω₀).η T ∈ H
  swap
  · filter_upwards [hfib] with ω h1 hv him hr
    obtain ⟨a1, -, a3⟩ := h1 ((ENNReal.coe_lt_coe.2 (hTr.trans hrv)).trans hv)
    have h2 := (active_of_chart a3 k (h ω)).1
    have h3 : (A ω).zipChart T = (A ω₀).zipChart T := by unfold Stage.zipChart; rw [h2]
    have h4 : ∀ {a b : Stage} (_ : Rst a b T), a.zipChart T (pt 0) = pt (a.η T) := fun {a b} R' => by
      have h5 := N4_6PathTip.tip_eq_all R'.ga R'.gb R'.Wa R'.Wb R'.a0 R'.b0 R'.pos R'.lt R'.life R'.shift 0
      rwa [R'.gb.1.1, add_zero] at h5
    have h6 : (A ω).η T = (A ω₀).η T := OnePoint.coe_injective ((h4 a1).symm.trans ((congrFun h3 _).trans (h4 b1)))
    have h7 := im_all (N4_3Start.eta_continuous a1.ga) (NNReal.coe_lt_coe.2 (hTr.trans hrv)) him T
      ⟨le_rfl, NNReal.coe_le_coe.2 (hTr.trans hrv).le⟩
    refine absurd (?_ : 0 < ((A ω₀).η T).im) hH
    rw [← h6]
    refine lt_of_lt_of_le (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity) ?_
    rwa [tr, Real.toNNReal_coe] at h7
  obtain ⟨c1, c2⟩ := tip_word b1.ga b5 b1.lt hH
  obtain ⟨d, hd, hd'⟩ := exists_gap ((A ω₀).reword u T)
  obtain ⟨V, hV, C⟩ := b1.conf
  have h1 := chart_hits hk hS hF c1 c2 hd hd' C hV hq hw
  have h2 := g5 b2 (b3 ▸ c1.1)
  rw [b3] at h2
  rw [← h2] at h1
  filter_upwards [hfib, ae_of_ae_map R.mY.aemeasurable h1] with ω h3 h4
  by_cases hv : (v : ℝ≥0∞) < (A ω).life
  swap
  · exact fun h => absurd h hv
  obtain ⟨a1, a2, a3⟩ := h3 ((ENNReal.coe_lt_coe.2 (hTr.trans hrv)).trans hv)
  obtain ⟨e1, e2⟩ := active_of_chart a3 k (h ω)
  rw [a2] at h4
  refine a1.claim hTr hrv ?_
  rw [e1]
  exact fun t t' a b c d e => h4 (h ω) e2 t t' a b c d O hO e

end IGBlueprint.Lib.N43_1Fin
