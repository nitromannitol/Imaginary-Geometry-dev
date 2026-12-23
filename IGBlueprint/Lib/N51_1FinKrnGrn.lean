import IGBlueprint.Lib.N51_1FinKrnFld
import IGBlueprint.Lib.N30_4FinFldB
import IGBlueprint.Lib.N25_1FinMove

/-!
# Node 51.1: the variance of a small test near the trace, and the estimate in the disc

`cov_ball`: the variance of a test in a ball whose circles all leave the domain. `res_green`: at a radial path which comes near `0` the
variance of a small test at `0` is bounded by its squared mass. `disc_shrink`: tests which shrink to `0` have a small residual on the event
that the path comes near `0` before the stop, because the probability of this event tends to zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_1Fin.Krn

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N22_1Fin (Anch gc_le En)
open IGBlueprint.Lib.N30_2AnnulusPairing
open IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N24_2Fin

/-- **The variance of a test in a ball** all of whose circles leave the domain. -/
theorem cov_ball {A : TopologicalSpace.Opens ℂ} (hA : Anch A) (hne : (A : Set ℂ).Nonempty) (φ : TestC) {z : ℂ} {b : ℝ}
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ Metric.ball z b) (hcross : ∀ r ∈ Ioo 0 b, ∃ w ∈ Metric.sphere z r, w ∉ (A : Set ℂ)) :
    greenCov A φ φ ≤ (2 * π) ^ 3 * ∫ w, (φ w * ‖w - z‖) ^ 2 := by
  refine gc_le hA hne (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)) fun f => ?_
  have hf := f.2
  have hfc : ContDiff ℝ 1 f.1 := hf.1.of_le (by simp)
  have hnorm : Continuous fun w : ℂ => ‖w - z‖ := (continuous_id.sub continuous_const).norm
  set E : ℕ → Set ℂ := fun n => {w | ‖w - z‖ ∈ Ioo (1 / ((n : ℝ) + 1)) b} with hE
  have hEm : ∀ n, MeasurableSet (E n) := fun n => hnorm.measurable measurableSet_Ioo
  have hmono : Monotone E := fun m n hmn w hw =>
    ⟨lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)) hw.1, hw.2⟩
  have hU : ⋃ n, E n = Metric.ball z b \ {z} := by
    ext w
    simp only [hE, mem_iUnion, mem_ofPred_eq, Set.mem_sdiff, Metric.mem_ball, mem_singleton_iff, dist_eq_norm]
    constructor
    · rintro ⟨n, h1, h2⟩
      exact ⟨h2, fun e => by rw [e, sub_self, norm_zero] at h1; exact absurd h1 (not_lt.2 (by positivity))⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 (sub_ne_zero.2 h2))
      exact ⟨n, hn, h1⟩
  set F : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal |f.1 w * φ w| with hF
  set X := ENNReal.ofReal ((2 * π) ^ 2) * (∫⁻ w, ENNReal.ofReal (‖fderiv ℝ f.1 w‖ ^ 2)) * ∫⁻ w, ENNReal.ofReal ((φ w * ‖w - z‖) ^ 2) with hX
  have h1 : ∀ n, (∫⁻ w in E n, F w) ^ 2 ≤ X := fun n =>
    annulus_lintegral_pair_bound (z := z) (b := b) φ φ.continuous hfc (by positivity) fun r hr => by
      obtain ⟨w, hw, hwA⟩ := hcross r ⟨lt_trans (by positivity) hr.1, hr.2⟩
      exact ⟨w, hw, image_eq_zero_of_notMem_tsupport fun hs => hwA (hf.2.2 hs)⟩
  have h2 : (∫⁻ w in Metric.ball z b, F w) ^ 2 ≤ X := by
    have e1 : ∫⁻ w in Metric.ball z b, F w = ⨆ n, ∫⁻ w in E n, F w := by
      rw [← setLIntegral_iUnion_of_directed F hmono.directed_le, hU]
      refine setLIntegral_congr (Filter.EventuallyEq.symm ?_)
      exact sdiff_null_ae_eq_self (measure_singleton z)
    have h3 := tendsto_atTop_iSup (f := fun n => ∫⁻ w in E n, F w) fun m n hmn => lintegral_mono_set (hmono hmn)
    rw [e1]
    exact le_of_tendsto' ((ENNReal.continuous_pow 2).tendsto _ |>.comp h3) h1
  have h4 : Integrable fun w => f.1 w * φ w := (hfc.continuous.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have h5 := (ofReal_pair_sq_le h4 (Metric.isOpen_ball (x := z) (ε := b)).measurableSet hφ).trans h2
  have h6 := real_bound_of_lintegral_product (sq_nonneg (2 * π)) (integrable_deriv_sq hfc hf.2.1)
    (integrable_radial_sq φ.continuous φ.hasCompactSupport z) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) h5
  have h7 : ∫ w, ‖fderiv ℝ f.1 w‖ ^ 2 = 2 * π * QuantumZipper.dirichletEnergyOn A f.1 := by
    rw [QuantumZipper.K3.energy_eq_of_tsupport_subset hf.2.2, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [h7] at h6
  refine h6.trans_eq ?_
  show _ = _ * QuantumZipper.dirichletEnergyOn A f.1
  ring

theorem res_adm {S : TopologicalSpace.Opens ℂ} (h : (S : Set ℂ) ⊆ D) : ZBAdmissible S :=
  zbAdmissible_of_isBounded (Metric.isBounded_ball.subset h)

/-- **A small test near the trace.** -/
theorem res_green {r : Radial} (ht : Tame r) (hA : N23_1Fin.AllGen r.W) (T : ℝ≥0) {b : ℝ} (hb : 0 < b) (hb' : 4 * b < 1) (ψ : DiskTest) {s : ℝ}
    (hψ : tsupport (ψ : ℂ → ℝ) ⊆ Metric.closedBall 0 b) (hs : ∀ w, |ψ w| ≤ s) {p : ℂ} (hp : p ∈ r.trace T) (hpb : ‖p‖ ≤ b) :
    greenCov (r.residual T) ψ ψ ≤ (2 * π) ^ 3 * ((s * (2 * b)) ^ 2 * (π * b ^ 2)) := by
  let A : TopologicalSpace.Opens ℂ := ⟨D \ r.trace T, Metric.isOpen_ball.sdiff (ht.closed T)⟩
  have hne : (A : Set ℂ).Nonempty := by
    have := zero_dom ht T
    rw [ht.dom_eq] at this
    exact ⟨0, connectedComponentIn_subset _ _ this⟩
  have hAn : Anch A := N22_1Fin.anch_of_adm (res_adm sdiff_subset) hne
  let φ : TestC := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, subset_univ _⟩
  have hn : ∀ w ∈ Metric.closedBall (0 : ℂ) b, ‖w - p‖ ≤ 2 * b := fun w hw =>
    (norm_sub_le _ _).trans (by linarith [mem_closedBall_zero_iff.1 hw])
  have h1 : IsPreconnected (r.trace T) := isPreconnected_Icc.image _ ht.tip.continuousOn
  have h2 : r.tip 0 ∈ r.trace T := ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩
  have h3 : ‖r.tip 0‖ = 1 := by rw [show r.tip 0 = cis (r.W 0) from N49_3Fin.tip_zero hA, norm_cis]
  have h4 : 3 * b ≤ dist (r.tip 0) p := by
    rw [dist_eq_norm]; linarith [norm_sub_norm_le (r.tip 0) p]
  have key : greenCov A φ φ ≤ _ := cov_ball hAn hne φ (z := p) (b := 3 * b) (fun w hw => by
    rw [Metric.mem_ball, dist_eq_norm]; linarith [hn w (hψ hw)]) fun ρ hρ => by
      obtain ⟨w, hw, hwK⟩ := N30_2AnnulusSequence.exists_sphere_mem_of_connected h1 hp ⟨_, h2, h4⟩ hρ.1.le hρ.2.le
      exact ⟨w, hw, fun h => h.2 hwK⟩
  refine (show greenCov (r.residual T) ψ ψ ≤ _ from key).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hs0 : 0 ≤ s := (abs_nonneg _).trans (hs 0)
  have hvol : volume.real (Metric.closedBall (0 : ℂ) b) = π * b ^ 2 := by
    show (volume (Metric.closedBall (0 : ℂ) b)).toReal = _
    rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hb.le, mul_comm]; rfl
  have h5 : ∫ w, (Metric.closedBall (0 : ℂ) b).indicator (fun _ => (s * (2 * b)) ^ 2) w = (s * (2 * b)) ^ 2 * (π * b ^ 2) := by
    rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const, hvol, smul_eq_mul, mul_comm]
  rw [← h5]
  refine integral_mono (integrable_radial_sq φ.continuous φ.hasCompactSupport p)
    ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)) fun w => ?_
  show (ψ w * ‖w - p‖) ^ 2 ≤ _
  by_cases hw : w ∈ Metric.closedBall (0 : ℂ) b
  · rw [indicator_of_mem hw, ← sq_abs, abs_mul, abs_norm]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (hs w) (hn w hw) (norm_nonneg _) hs0) 2
  · rw [indicator_of_notMem hw, show ψ w = 0 from image_eq_zero_of_notMem_tsupport fun h => hw (hψ h)]
    simp

/-- A ball which the trace does not meet is in the domain. -/
theorem ball_dom {r : Radial} (ht : Tame r) (T : ℝ≥0) {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1) (h : ∀ p ∈ r.trace T, b < ‖p‖) :
    Metric.closedBall (0 : ℂ) b ⊆ r.dom T := by
  rw [ht.dom_eq]
  refine (convex_closedBall (0 : ℂ) b).isPreconnected.subset_connectedComponentIn (Metric.mem_closedBall_self hb) fun w hw => ?_
  rw [mem_closedBall_zero_iff] at hw
  exact ⟨mem_ball_zero_iff.2 (hw.trans_lt hb'), fun h' => absurd hw (not_le.2 (h w h'))⟩

section Disc

variable {K C ε : ℝ} {a : CircleWord} {M : Radial → ℝ≥0 → DiskField}

/-- **The residual of one test** on an event of the record at the first full fusion. -/
theorem disc_est (hC : Ctx K C a ε M) : ∃ (Z : DiskPair → Rcd) (f : Rcd → DiskField), Measurable Z ∧ Measurable f ∧
    (∀ᵐ x ∂diskK K 0 C a, Z x = (x.1.firstFull a, cod (x.1.firstFull a) x.1)) ∧
    ∀ (ψ : DiskTest) (S : Set Rcd), MeasurableSet S → ∀ c : ℝ, 0 < c →
      (∀ᵐ x ∂diskK K 0 C a, Z x ∈ S → greenCov (x.1.residual (x.1.firstFull a)) ψ ψ ≤ c) →
      ∫⁻ x in Z ⁻¹' S, ENNReal.ofReal ((x.2 ψ - f (Z x) ψ) ^ 2) ∂diskK K 0 C a ≤ ENNReal.ofReal (8 * c) * diskK K 0 C a (Z ⁻¹' S) := by
  have hP := hC.data.prob
  have : Nonempty DiskField := ⟨0⟩
  have : StandardBorelSpace DiskField := standardBorelSpace_distOn dWin
  set τ : Radial → ℝ≥0 := fun r => r.firstFull a with hτd
  set L := diskK K 0 C a with hL
  have hτ := hC.stop
  have hg := ae_gp hC.pos hC.legal hC.life
  obtain ⟨R, hRm, hR⟩ := exists_rm hg hτ.1
  have hZm : Measurable fun x : DiskPair => recordCode (R x.1) := measurable_recordCode.comp (hRm.comp measurable_fst)
  have hgP := ae_pair hC.data.fst hg
  have hRP := ae_pair hC.data.fst hR
  have hZ : ∀ᵐ x ∂L, recordCode (R x.1) = (τ x.1, cod (τ x.1) x.1) := by
    filter_upwards [hgP, hRP] with x h1 h2
    rw [h2]; exact Prod.ext rfl (code_record h1.cset a _)
  have hdec : ∀ᵐ x ∂L, decodeRecordCode a (recordCode (R x.1)) = x.1.record a (τ x.1) := by
    filter_upwards [hgP, hRP] with x h1 h2
    rw [h2]; exact decodeRecordCode_record h1.cset _
  have hen : ∀ᵐ x ∂L, recordCode (R x.1) = recordCode (x.1.record a (τ x.1)) := hRP.mono fun x hx => by rw [hx]
  set Z : DiskPair → Rcd := fun x => recordCode (R x.1) with hZd
  have e : readSigma L (fun x : DiskPair => x.1.record a (τ x.1)) = readSigma L Z :=
    le_antisymm (N42_1Fin.readSigma_mono_of (measurable_decodeRecordCode a) (hdec.mono fun _ h => h.symm))
      (N42_1Fin.readSigma_mono_of measurable_recordCode hen)
  have hG := hC.data.green τ hτ
  rw [e] at hG
  obtain ⟨f, hf, hfe⟩ := N22_1Fin.known_factor (P := L) (F := Z) (M := fun x => M x.1 (τ x.1)) fun B hB => N22_1Fin.known_read (hG.2.1 B hB)
  have hres : ∀ᵐ x ∂L, points (rW (Z x)) = x.1.residual (τ x.1) := by
    filter_upwards [hgP, hZ, hC.pair] with x h3 h4 h5
    show points (rW (recordCode (R x.1))) = _
    rw [h4]
    refine (points_win ?_).trans (res_cod h3.cset h3.life _)
    show IsOpen ((decodeRadial (cod (τ x.1) x.1)).residual (τ x.1))
    rw [res_cod h3.cset h3.life]
    exact Metric.isOpen_ball.sdiff (h5.1.closed _)
  have hG' : GreenGiven L (readSigma L Z) Prod.snd (fun x => M x.1 (τ x.1)) fun x => points (rW (Z x)) :=
    ⟨hG.1, hG.2.1, fun φ => (hG.2.2 φ).trans (hres.mono fun x hx => by show _ = charGaussian _ (greenCov (points (rW (Z x))) φ φ); rw [hx])⟩
  refine ⟨Z, f, hZm, hf, hZ, fun ψ S hS c hc hV => ?_⟩
  have key := N30_4FinFld.sq_on (N42_1Fin.readSigma_le Z) measurable_snd.aemeasurable hG' (hres.mono fun x hx => ?_) ψ
    (S := Z ⁻¹' S) (N22_1Fin.mem_readSigma.2 ⟨hZm hS, S, hS, ae_of_all _ fun _ => Iff.rfl⟩) hc (by
      filter_upwards [hres, hV] with x h1 h2 h3
      rw [h1]; exact h2 h3)
  · refine (le_of_eq (lintegral_congr_ae (ae_restrict_of_ae ?_))).trans key
    filter_upwards [hfe] with x hx
    show _ = ENNReal.ofReal ((x.2 ψ - (M x.1 (τ x.1)) ψ) ^ 2)
    rw [show M x.1 (τ x.1) = f (Z x) from hx]
  · have h1 : points (rW (Z x)) ⊆ D := by rw [hx]; exact sdiff_subset
    exact ⟨fun z hz => by rw [show z ∈ (dWin : Window) ↔ z ∈ D from by rw [← N33_1Fin.points_dWin]; rfl]; exact h1 hz, res_adm h1⟩

/-- The record comes nearer to the centre than `b`. -/
def Near (b : ℝ) : Set Rcd := {z | Metric.closedBall (0 : ℂ) b ⊆ dm z.1 z.2}ᶜ

theorem meas_near (b : ℝ) : MeasurableSet (Near b) := (meas_dm (isCompact_closedBall _ _)).compl

/-- **Tests which shrink to the centre** have a small residual where the path comes near the centre. -/
theorem disc_shrink (hC : Ctx K C a ε M) : ∃ (Z : DiskPair → Rcd) (f : Rcd → DiskField), Measurable Z ∧ Measurable f ∧
    (∀ᵐ x ∂diskK K 0 C a, Z x = (x.1.firstFull a, cod (x.1.firstFull a) x.1)) ∧
    ∀ (ψ : ℕ → DiskTest) (c : ℝ) (b : ℕ → ℝ), Tendsto b atTop (𝓝 0) →
      (∀ᶠ n in atTop, 0 < b n ∧ tsupport (ψ n : ℂ → ℝ) ⊆ Metric.closedBall 0 (b n) ∧ ∀ w, |ψ n w| ≤ c / b n ^ 2) →
      Tendsto (fun n => ∫⁻ x in Z ⁻¹' Near (b n), ENNReal.ofReal ((x.2 (ψ n) - f (Z x) (ψ n)) ^ 2) ∂diskK K 0 C a) atTop (𝓝 0) := by
  obtain ⟨Z, f, hZm, hf, hZ, hest⟩ := disc_est hC
  have hP := hC.data.prob
  refine ⟨Z, f, hZm, hf, hZ, fun ψ c b hb hψ => ?_⟩
  set L := diskK K 0 C a
  have hdm : ∀ᵐ x ∂L, Tame x.1 ∧ N23_1Fin.AllGen x.1.W ∧ dm (Z x).1 (Z x).2 = x.1.dom (x.1.firstFull a) := by
    filter_upwards [hZ, hC.pair] with x h1 h2
    refine ⟨h2.1, h2.2.1.gen, ?_⟩
    rw [h1]; exact dm_cod h2.1.cset h2.1.life _
  set c' : ℝ := (2 * π) ^ 3 * (4 * π * c ^ 2) + 1 with hc'
  have hc0 : 0 < c' := by positivity
  -- the probability of the event
  have h1 : Tendsto (fun n => L (Z ⁻¹' Near (b n))) atTop (𝓝 0) := by
    have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := L) atTop (A := ∅) MeasurableSet.empty
      (As := fun n => Z ⁻¹' Near (b n)) (fun n => hZm (meas_near _)) (by
        filter_upwards [hdm] with x ⟨a1, a2, a3⟩
        have h0 := zero_dom a1 (x.1.firstFull a)
        rw [← a3] at h0
        obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 (dm_open _ _) _ h0
        filter_upwards [hb.eventually (gt_mem_nhds hε)] with n hn
        exact ⟨fun h => h ((Metric.closedBall_subset_ball hn).trans hs), fun h => h.elim⟩)
    rwa [measure_empty] at this
  have h2 : Tendsto (fun n => ENNReal.ofReal (8 * c') * L (Z ⁻¹' Near (b n))) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (8 * c')) h1 (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hψ, hb.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with n ⟨p1, p2, p3⟩ p4
  refine hest (ψ n) _ (meas_near _) c' hc0 ?_
  filter_upwards [hdm] with x ⟨a1, a2, a3⟩ hx
  have h3 : ∃ p ∈ x.1.trace (x.1.firstFull a), ‖p‖ ≤ b n := by
    by_contra hn
    push Not at hn
    exact hx (show _ ⊆ dm _ _ by rw [a3]; exact ball_dom a1 _ p1.le (by linarith) hn)
  obtain ⟨p, hp, hpb⟩ := h3
  refine (res_green a1 a2 _ p1 (by linarith) (ψ n) p2 p3 hp hpb).trans ?_
  have e1 : (c / b n ^ 2 * (2 * b n)) ^ 2 * (π * b n ^ 2) = 4 * π * c ^ 2 := by
    have := p1.ne'
    field_simp
    ring
  rw [e1, hc']; linarith

end Disc

end IGBlueprint.Lib.N51_1Fin.Krn
