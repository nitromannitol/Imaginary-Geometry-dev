import IGBlueprint.Lib.N11_1RepOne
import IGBlueprint.Lib.N11_1FinMeanB
import IGBlueprint.Lib.N19_1RepEnum
import InteractingSLE.GFF.LocalSets.GermCutoff

/-! # Node 11.1 with bank means: the conditional mean of a test in a ball off the record -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1Rep

open IGBlueprint IGBlueprint.Lib.N11_1FinHit IGBlueprint.Lib.N11_1FinRec IGBlueprint.Lib.N11_1FinKer
open IGBlueprint.Lib.N4_1Parts (Good)
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE cutE_coe)
open IGBlueprint.Lib.N2_2Integrand (filt meanD integrand)
open IGBlueprint.Lib.N4_1Diff (Ev ilimF ilimF_spec activeMean integrable_activeMean)
open IGBlueprint.Lib.N2_2Ito (predSum elemSum coef)
open IGBlueprint.Lib.N2_2Integrand (noiseC)
open IGBlueprint.Lib.N4_1Kernel (ev_of_good)

theorem segment_cut {a : Stage} (ha : Reg a) {t : ℝ≥0} {T : ℝ≥0∞} (h : (t : ℝ≥0∞) ≤ T) :
    (a.segment t).Prefix (cutE a T) := by
  induction T using ENNReal.recTopCoe with
  | top =>
    rw [cutE, ite_eq_left rfl]
    exact N4_6PrefixGeom.segment_prefix_path_alive ha.gen ha.clock t
  | coe T =>
    rw [cutE_coe, path_cut ha.gen]
    exact N4_6PrefixGeom.segment_prefix_mono ha.gen ha.clock (ENNReal.coe_le_coe.1 h)

/-- The curves which meet `C`. -/
def Mt (C : Set ℂ) : Set Curve := {c | Disjoint c.trace (pt '' C)}ᶜ

theorem mt_up {G : Set Curve} (hG : Upward G) {C : Set ℂ} (hC : IsCompact C) : Upward (G ∪ Mt C) where
  meas := hG.meas.union (N19_1Rep.meas_miss (hC.image N4_1.continuous_pt).isClosed).compl
  up c hc d hcd := by
    rcases hc with hc | hc
    · exact Or.inl (hG.up c hc d hcd)
    · exact Or.inr fun h => hc (h.mono_left (N2_3.trace_prefix hcd))

theorem mt_off {G : Set Curve} {C O : Set ℂ} (hO : O ⊆ C) : Off (G ∪ Mt C) O := fun c hc => by
  have h : c ∉ Mt C := fun h => hc (Or.inr h)
  exact ((not_not.1 h).mono_right (image_mono hO)).symm

/-- A set which the record misses does not change the stop. -/
theorem stop_mt {G : Set Curve} (hG : Upward G) {C : Set ℂ} {a : Stage} (ha : Reg a)
    (h : Disjoint (cutE a (stop G a)).trace (pt '' C)) : stop (G ∪ Mt C) a = stop G a := by
  refine le_antisymm (min_le_min_right _ ?_) (not_lt.1 fun hlt => ?_)
  · refine le_of_forall_gt fun x hx => ?_
    obtain ⟨q, h1, h2, h3, h4⟩ := hit_lt.1 hx
    exact hit_lt.2 ⟨q, h1, h2, h3, Or.inl h4⟩
  · have h1 : hit (G ∪ Mt C) a < stop G a := by
      rcases min_lt_iff.1 hlt with h1 | h1
      · exact h1
      · exact absurd h1 (not_lt.2 (stop_le_life G a))
    obtain ⟨q, h2, -, -, h4⟩ := hit_lt.1 h1
    rcases h4 with h4 | h4
    · exact notMem_of_lt_hit hG ha (h2.trans_le (min_le_left _ _)) (h2.trans_le (min_le_right _ _)) h4
    · exact h4 (h.mono_left (N2_3.trace_prefix (segment_cut ha h2.le)))

section Field

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {β : ℝ≥0 → Ω → ℝ}

theorem ilim_eq (hE : Ev k w P F X β) {τ τ' : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) (hτ' : IsStoppingTime (filt F P) τ') (φ : HTest) :
    ∀ᵐ ω ∂P, τ ω = τ' ω → ilimF hE hτ φ ω = ilimF hE hτ' φ ω := by
  have h1 := (ilimF_spec hE hτ φ).2.2
  have h2 := (ilimF_spec hE hτ' φ).2.2
  obtain ⟨ns, hns, hae1⟩ := h1.exists_seq_tendsto_ae'
  obtain ⟨ns', hns', hae2⟩ := (h2.comp hns).exists_seq_tendsto_ae'
  filter_upwards [hae1, hae2] with ω a1 a2 heq
  have e : ∀ k, predSum (stoppedProcess (noiseC P β) τ) (integrand P X φ) (ns (ns' k)) ω =
      predSum (stoppedProcess (noiseC P β) τ') (integrand P X φ) (ns (ns' k)) ω := fun k => by
    simp only [predSum, elemSum, coef, stoppedProcess, heq]
  exact tendsto_nhds_unique (a1.comp hns') (a2.congr fun k => (e k).symm)

theorem tested_tendsto {a : Stage} (hW : Continuous a.W) {K U : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ U) {m : ℂ → ℝ} (hm : Harmonic U m) {φ : HTest} (hφ : tsupport φ ⊆ K) {s : ℕ → ℝ≥0}
    (hs : ∀ j, Disjoint K (a.toDrive.hull (s j)))
    (h : TendstoUniformlyOn (fun j => activeMean k w a (s j)) m atTop K) :
    Tendsto (fun j => tested k w a φ (s j)) atTop (𝓝 (∫ z, m z * φ z)) := by
  have hmc : ContinuousOn m K := hm.continuousOn.mono hKU
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hmc
  have hφi : Integrable (fun z => φ z) :=
    φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  refine tendsto_integral_filter_of_dominated_convergence (fun z => (B + 1) * |φ z|)
    (Eventually.of_forall fun j => (integrable_activeMean hW k w ((hs j).mono_left hφ)).aestronglyMeasurable)
    ?_ (hφi.abs.const_mul _) (Eventually.of_forall fun z => ?_)
  · filter_upwards [(Metric.tendstoUniformlyOn_iff.1 h) 1 one_pos] with j hj
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ tsupport φ
    · have h1 := hj z (hφ hz)
      have h2 := hB z (hφ hz)
      rw [Real.dist_eq, abs_sub_comm] at h1
      rw [Real.norm_eq_abs] at h2
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have := abs_sub_abs_le_abs_sub (activeMean k w a (s j) z) (m z)
      linarith
    · simp [image_eq_zero_of_notMem_tsupport hz]
  · by_cases hz : z ∈ tsupport φ
    · exact (h.tendsto_at (hφ hz)).mul_const _
    · simp [image_eq_zero_of_notMem_tsupport hz]

variable (hk : 0 < k) (hw : w.ready) (hG : Good k w P F X β) {G : Set Curve} (hup : Upward G)

/-- `A` is the limit of the conditional means of `φ` along the stops. -/
def Lim (φ : HTest) (A : Ω → ℝ) : Prop := ∃ M : ℕ → Ω → ℝ,
  (∀ n, MeanAt (ev_of_good hG) (fun ω => stopN G n (X ω)) (stops hk hw hG hup n) φ (M n)) ∧
  ∀ᵐ ω ∂P, Tendsto (fun n => M n ω) atTop (𝓝 (A ω))

theorem isOpen_offc (c : Curve) : IsOpen (off c) :=
  N1_1.isOpen_H.sdiff ((N9_8.isClosed_trace c).preimage N4_1.continuous_pt)

/-- **The conditional mean of a test in a ball.** -/
theorem ball_val [StandardBorelSpace Ω] {ρ : Measure (Ω × HField)} (hρ : Cpl hG ρ)
    (hf : ∀ᵐ ω ∂P, Fine w (X ω)) {c : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hH : Metric.closedBall c R ⊆ IGBlueprint.H) {φ : HTest} (hφ : tsupport φ ⊆ Metric.closedBall c r)
    {A : Ω → ℝ} (hA : Lim hk hw hG hup φ A) :
    ∀ᵐ ω ∂P, Disjoint (cutE (X ω) (stop G (X ω))).trace (pt '' Metric.closedBall c R) →
      ∀ m, Mean k w (X ω) (stop G (X ω)) m → A ω = ∫ z, m z * φ z := by
  obtain ⟨M, hM, hMA⟩ := hA
  have hup' := mt_up hup (isCompact_closedBall c R)
  have hE := ev_of_good hG
  choose M' hM' using fun n => exists_meanAt hE (stops hk hw hG hup' n) φ
  have hc := hρ.exists_conv hk hw hup' hM'
  have hA' : ∀ᵐ ω ∂P, Tendsto (fun n => M' n ω) atTop (𝓝 (limUnder atTop fun n => M' n ω)) := by
    filter_upwards [hc] with ω h
    exact h.choose_spec.limUnder_eq ▸ h.choose_spec
  have h1 := ae_endMean hk hw hG hup' (mt_off (G := G) Metric.ball_subset_closedBall) Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans hH) (isCompact_closedBall c r)
    (convex_closedBall c r).isPreconnected (Metric.closedBall_subset_ball hrR) ⟨c, Metric.mem_closedBall_self hr⟩
    hφ hM' hA'
  have h2 := ae_all_iff.2 fun n => ilim_eq hE (stops hk hw hG hup n) (stops hk hw hG hup' n) φ
  filter_upwards [h1, h2, hMA, hA', hf, ae_all_iff.2 fun n => (hM n).eq, ae_all_iff.2 fun n => (hM' n).eq]
    with ω a1 a2 a3 a4 a5 a6 a7 hd m hm
  have hs := stop_mt hup a5.reg hd
  have hn : ∀ n, stopN (G ∪ Mt (Metric.closedBall c R)) n (X ω) = stopN G n (X ω) := fun n => by
    rw [stopN, stopN, hs]
  have e : A ω = limUnder atTop fun n => M' n ω := by
    refine tendsto_nhds_unique a3 (a4.congr fun n => ?_)
    rw [a6 n, a7 n, a2 n (by rw [hn n])]
  obtain ⟨s, h3, h4⟩ := a1
  rw [hs] at h3
  rw [e]
  have hKU : Metric.closedBall c r ⊆ off (cutE (X ω) (stop G (X ω))) := fun z hz =>
    ⟨hH (Metric.closedBall_subset_closedBall hrR.le hz), fun h => disjoint_left.1 hd h
      ⟨z, Metric.closedBall_subset_closedBall hrR.le hz, rfl⟩⟩
  exact tendsto_nhds_unique h4 (tested_tendsto a5.reg.cont (isCompact_closedBall c r) hKU
    hm.harm hφ h3.off (hm.conv _ (isCompact_closedBall c r) (convex_closedBall c r).isPreconnected
      ⟨c, Metric.mem_closedBall_self hr⟩ hKU s h3))

end Field

end IGBlueprint.Lib.N11_1Rep
