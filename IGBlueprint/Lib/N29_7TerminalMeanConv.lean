import IGBlueprint.Lib.N29_7TerminalSetup
import IGBlueprint.Lib.N21_1DiskJointStop
import IGBlueprint.Lib.N29_7TerminalField
import IGBlueprint.Lib.N22_1Factor
import IGBlueprint.Lib.N22_1TraceAdmissible
import IGBlueprint.Lib.N27_5BankStage
import IGBlueprint.Lib.N28_3BoundaryFourier
import IGBlueprint.Lib.N34_3_SepRays
import IGBlueprint.Lib.N22_1GroundClip
import IGBlueprint.Lib.N29_7TerminalLimit
import IGBlueprint.Lib.N29_1

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical NNReal

/-! Node 29.7, terminal field: the harmonic means of the finite cuts converge on the slit
plane to a harmonic function. -/
namespace IGBlueprint.Lib.N29_7.Setup
open IGBlueprint IGBlueprint.Lib N21_2 N22_1 LQGMetric InteractingSLE.GFF Metric

/-- The plane with the ray removed. -/
def slitSet (e : PlaneRay) : Set ℂ := (insert 0 (range e.η))ᶜ

theorem slitSet_subset_outside (e : PlaneRay) (t : ℝ) : slitSet e ⊆ e.outside t := by
  refine compl_subset_compl.2 (insert_subset_insert ?_)
  exact image_subset_range _ _

theorem isOpen_slitSet {e : PlaneRay} (he : N29_1.TipProps e) : IsOpen (slitSet e) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hinf : Tendsto (fun t => ‖e.η t‖) atTop atTop :=
    tendsto_norm_cobounded_atTop.comp he.infty
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hinf.eventually_gt_atTop (‖z‖ + 1))
  have ho : IsOpen (e.outside T) := (N21_3.isClosed_trace e T he.zero he.cont.continuousOn).isOpen_compl
  have hz' : z ∈ e.outside T := slitSet_subset_outside e T hz
  filter_upwards [ho.mem_nhds hz', ball_mem_nhds z one_pos] with y hy hy1
  intro hmem
  rcases hmem with h0 | ⟨s, hs⟩
  · exact hy (Or.inl h0)
  · rcases le_or_gt s T with hsT | hsT
    · exact hy (Or.inr ⟨s, hsT, hs⟩)
    · have h1 := hT s hsT.le
      rw [hs] at h1
      have h2 : ‖y‖ ≤ ‖z‖ + 1 := by
        have h3 : dist y z < 1 := hy1
        rw [dist_eq_norm] at h3
        have h4 := norm_sub_norm_le y z
        linarith
      linarith

theorem exists_rat_disc {S : Set ℂ} (hS : IsOpen S) {z : ℂ} (hz : z ∈ S) :
    ∃ a b r : ℚ, (0 : ℝ) < r ∧ z ∈ ball (⟨a, b⟩ : ℂ) r ∧
      closedBall (⟨a, b⟩ : ℂ) (5 * r) ⊆ S := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hS z hz
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 16 < ε / 8 by linarith)
  have hr : (0 : ℝ) < r := lt_trans (by positivity) hr1
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re - r / 2 < z.re + r / 2 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im - r / 2 < z.im + r / 2 by linarith)
  have hd : dist z (⟨a, b⟩ : ℂ) < r := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h1 : |(z - (⟨a, b⟩ : ℂ)).re| < r / 2 := by
      change |z.re - (a : ℝ)| < r / 2
      rw [abs_lt]; constructor <;> linarith
    have h2 : |(z - (⟨a, b⟩ : ℂ)).im| < r / 2 := by
      change |z.im - (b : ℝ)| < r / 2
      rw [abs_lt]; constructor <;> linarith
    linarith
  refine ⟨a, b, r, hr, hd, fun y hy => hsub ?_⟩
  rw [mem_closedBall] at hy
  rw [mem_ball]
  have h3 := dist_triangle y (⟨a, b⟩ : ℂ) z
  rw [dist_comm (⟨a, b⟩ : ℂ) z] at h3
  linarith

theorem bump_dom {r : ℝ} (hr : 0 < r) {w z y : ℂ} (hz : z ∈ closedBall w (3 * r)) :
    |bumpFun z r y|
      ≤ expNegInvGlue 1 / expNegInvGlue (17 / 81) * bumpFun w (9 * r / 2) y := by
  have h9 : (0 : ℝ) < 9 * r / 2 := by linarith
  have hpos : 0 < expNegInvGlue (17 / 81) := expNegInvGlue.pos_of_pos (by norm_num)
  have hC : 0 ≤ expNegInvGlue 1 / expNegInvGlue (17 / 81) :=
    div_nonneg (expNegInvGlue.nonneg _) hpos.le
  have h0 (x : ℂ) (δ : ℝ) (t : ℂ) : 0 ≤ bumpFun x δ t := expNegInvGlue.nonneg _
  rw [abs_of_nonneg (h0 _ _ _)]
  rcases le_or_gt r (dist y z) with hfar | hnear
  · rw [bumpFun_eq_zero hr hfar]
    exact mul_nonneg hC (h0 _ _ _)
  have h1 : bumpFun z r y ≤ expNegInvGlue 1 := by
    refine expNegInvGlue.monotone ?_
    nlinarith [sq_nonneg ‖(y - z) / (r : ℂ)‖]
  have h2 : expNegInvGlue (17 / 81) ≤ bumpFun w (9 * r / 2) y := by
    refine expNegInvGlue.monotone ?_
    have h3 : dist y w ≤ 4 * r := by
      have h4 := dist_triangle y z w
      rw [mem_closedBall] at hz
      linarith
    have h5 : ‖(y - w) / ((9 * r / 2 : ℝ) : ℂ)‖ ≤ 8 / 9 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h9, div_le_iff₀ h9,
        ← dist_eq_norm]
      linarith
    have h6 : ‖(y - w) / ((9 * r / 2 : ℝ) : ℂ)‖ ^ 2 ≤ (8 / 9) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h5 2
    nlinarith
  refine h1.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  exact mul_le_mul_of_nonneg_left h2 (expNegInvGlue.nonneg _)

theorem continuous_mul_test {S : Set ℂ} (hS : IsOpen S) {g : ℂ → ℝ} (hg : ContinuousOn g S)
    (φ : PlaneTest) (hφ : tsupport φ ⊆ S) : Continuous fun z => g z * φ z := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ tsupport φ
  · exact (hg.continuousAt (hS.mem_nhds (hφ hz))).mul φ.contDiff.continuous.continuousAt
  · have h0 : (fun y => g y * φ y) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
      rw [hy]
      exact mul_zero _
    exact (continuousAt_congr h0).2 continuousAt_const

/-- The mean of the ground field converges on the slit plane. -/
def MeanLimit (p : Seed) (u : ℝ) (e : PlaneRay) (B : ℕ → PlaneField) : Prop :=
  ∃ m : ℂ → ℝ, Harmonic (slitSet e) m ∧
    TendstoLocallyUniformlyOn (fun (n : ℕ) z => e.mean p n z) (fun z => m z + u) atTop
      (slitSet e) ∧
    ∀ φ : PlaneTest, tsupport φ ⊆ slitSet e →
      Tendsto (fun n => B n φ) atTop (𝓝 (∫ z, (m z + u) * φ z))

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}

/-- The measurable ground ray, field, and finite-cut means. -/
theorem mean_limit (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hf : Anchored p P (θ 0) (fun x => γ x 0) h) :
    ∃ G : Ω → Cont, Measurable G ∧ ∃ H : Ω → PlaneField, Measurable H ∧
    ∃ b : ℕ → PlaneRay → PlaneField, (∀ n, Measurable (b n)) ∧
    (∀ n (φ : PlaneTest) (c : ℝ),
      condExp (MeasurableSpace.comap (cut n ∘ G) inferInstance) P
          (fun x => cis (c * H x φ))
        =ᵐ[P] fun x => charGaussian (c * b n (cut n (G x)).1 φ)
          (c ^ 2 * max (greenCov ((G x).1.outside n) φ φ) 0)) ∧
    ∀ᵐ x ∂P,
      N29_1.TipProps (G x).1 ∧ (G x).1.generated ∧
      Slit p (θ 0) (G x).1.sequence = slitSet (G x).1 ∧
      (γ x 0).ground = (G x).1.sequence ∧
      recover (γ x 0).ground = (G x).1 ∧
      H x = shift (h x) (θ 0 * p.σ + ((γ x 0).groundIndex : ℝ) * p.r) ∧
      MeanLimit p (θ 0 * p.σ) (G x).1 (fun n => b n (cut n (G x)).1) := by
  have : IsProbabilityMeasure P := hg.2.1
  obtain ⟨G, hG, hdata⟩ := cut_data hp hk hg
  -- the measurable field
  have hhm : AEMeasurable h P := hg.2.2.1.1
  have hγm : AEMeasurable (fun x => γ x 0) P := (hg.2.2.2.1 0).2.1
  set J : Ω → ℤ := fun x => -((recover (hγm.mk _ x)).index 0) with hJdef
  have hJ : Measurable J :=
    ((N27_5.measurable_planeIndex 0).comp (measurable_recover.comp hγm.measurable_mk)).neg
  set H : Ω → PlaneField :=
    fun x => shift (hhm.mk h x) (θ 0 * p.σ + (J x : ℝ) * p.r) with hHdef
  have hH : Measurable H := by
    have hc : Measurable fun x => θ 0 * p.σ + (J x : ℝ) * p.r :=
      measurable_const.add (((measurable_of_countable fun j : ℤ => (j : ℝ)).comp hJ).mul_const _)
    exact (N21_2.measurable_shift_eval (U := ⊤)).comp (hc.prodMk hhm.measurable_mk)
  have hHae : ∀ᵐ x ∂P,
      H x = shift (h x) (θ 0 * p.σ + ((γ x 0).groundIndex : ℝ) * p.r) := by
    filter_upwards [hdata, hhm.ae_eq_mk, hγm.ae_eq_mk] with x hx h1 h2
    have hJx : J x = (γ x 0).groundIndex := by
      change -((recover (hγm.mk _ x)).index 0) = _
      rw [← h2, hx.2.2.2.2.1, neg_neg]
    change shift (hhm.mk h x) (θ 0 * p.σ + (J x : ℝ) * p.r) = _
    rw [← h1, hJx]
  -- the finite-cut means
  have hM' (n : ℕ) : ∃ b : PlaneRay → PlaneField, Measurable b ∧
      (∀ (φ : PlaneTest) (c : ℝ),
        condExp (MeasurableSpace.comap (cut n ∘ G) inferInstance) P (fun x => cis (c * H x φ))
          =ᵐ[P] fun x => charGaussian (c * b (cut n (G x)).1 φ)
            (c ^ 2 * max (greenCov ((G x).1.outside n) φ φ) 0)) ∧
      ∀ᵐ x ∂P, Represents (b (cut n (G x)).1) ((G x).1.outside n) ((G x).1.mean p n) := by
    obtain ⟨M, hGreen, hRep⟩ := hf 0 n (Nat.cast_nonneg n)
    simp only [Rat.cast_natCast, Rat.cast_zero] at hGreen hRep
    set e := fun x => Ray.atClock ⊤ (γ x 0) (n : ℝ) with he
    set i := fun x => -((e x).index 0) with hi
    set Y := fun x => (e x).addIndex (i x) with hY
    set F := fun x => shift (h x) (θ 0 * p.σ + (i x : ℝ) * p.r) with hF
    set F' : Ω → PlaneRay := fun x => (cut n (G x)).1 with hF'
    have hF'm : Measurable F' :=
      measurable_subtype_coe.comp ((measurable_cut n).comp hG)
    have hae : ∀ᵐ x ∂P, Y x = F' x ∧ F x = H x ∧ (e x).outside n = (G x).1.outside n := by
      filter_upwards [hdata, hHae] with x hx hHx
      have ht := hx.2.2.2.2.2 n (Nat.cast_nonneg n)
      have h1 : i x = (γ x 0).groundIndex := ht.1
      have h2 : Y x = (G x).1.absolute n := by
        change (e x).addIndex (i x) = _
        rw [h1]
        exact ht.2
      refine ⟨h2, ?_, ?_⟩
      · change shift (h x) (θ 0 * p.σ + (i x : ℝ) * p.r) = H x
        rw [h1, hHx]
      · have h3 : (Y x).outside n = (e x).outside n := rfl
        rw [← h3, h2]
        change ((insert 0 ((fun s => (G x).1.η (min (n : ℝ) s)) '' Iic (n : ℝ)))ᶜ : Set ℂ)
          = (insert 0 ((G x).1.η '' Iic (n : ℝ)))ᶜ
        congr 2
        exact image_congr fun s hs => by rw [min_eq_right (show s ≤ (n : ℝ) from hs)]
    have hsig : readSigma P Y = readSigma P F' :=
      N21_1Pair.disk_readSigma_congr (hae.mono fun x hx => hx.1)
    have hMm : AEMeasurable M P := hGreen.1
    have hFae : AEMeasurable F' P := hF'm.aemeasurable
    obtain ⟨b, hb, hMb⟩ := N22_1.factor_known (P := P) hFae hMm
      (fun B hB => hsig ▸ hGreen.2.1 B hB)
    refine ⟨b, hb, fun φ c => ?_, ?_⟩
    · have h1 := hGreen.2.2 (c • φ)
      rw [hsig] at h1
      have hsm : (fun x => cis (F x (c • φ))) =ᵐ[P] fun x => cis (c * H x φ) :=
        hae.mono fun x hx => by
          change cis (F x (c • φ)) = _
          rw [hx.2.1, map_smul, smul_eq_mul]
      have h2 := Limit.condExp_readSigma_comap (P := P) hF'm (fun x => cis (c * H x φ))
        (by
          refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun x => ?_)
          · have hev : Measurable fun x => H x φ :=
              (LQGMetric.measurable_distOn_iff.1 hH) φ
            exact (Complex.continuous_exp.measurable.comp
              ((Complex.measurable_ofReal.comp (hev.const_mul c)).mul_const
                Complex.I)).aestronglyMeasurable
          · exact (Complex.norm_exp_ofReal_mul_I _).le)
      have hcom : MeasurableSpace.comap F' inferInstance
          = MeasurableSpace.comap (cut n ∘ G) inferInstance := by
        change MeasurableSpace.comap (Subtype.val ∘ (cut n ∘ G)) inferInstance = _
        rw [← MeasurableSpace.comap_comp]
        rfl
      rw [hcom] at h2
      refine h2.symm.trans ((condExp_congr_ae hsm.symm).trans (h1.trans ?_))
      filter_upwards [hae, hMb, hdata] with x hx hMx hxd
      have hgeo : (G x).1.generated := by
        obtain ⟨e', hgen, -, j, hGj⟩ := hxd.1
        rw [hGj]
        exact fun T => N26_1.geometricTo_addIndex (hgen T) j
      have hcov : greenCov ((e x).outside n) (c • φ : PlaneTest) (c • φ : PlaneTest)
          = c ^ 2 * max (greenCov ((G x).1.outside n) φ φ) 0 := by
        rw [hx.2.2]
        have h3 : greenCov ((G x).1.outside n) (c • φ : PlaneTest) (c • φ : PlaneTest)
            = c ^ 2 * greenCov ((G x).1.outside n) φ φ :=
          Limit.zeroGFFTestCov_smul_any _ _ c
        rw [h3, max_eq_left (N27_1.Q025.Items.covSelf_nonneg_to (hgeo n) φ)]
      change charGaussian (M x (c • φ)) (greenCov ((e x).outside n) (c • φ : PlaneTest)
        (c • φ : PlaneTest)) = _
      rw [hcov, hMx, map_smul, smul_eq_mul]
      rfl
    · filter_upwards [hae, hMb, hRep, hdata] with x hx hMx hR hxd
      have hcont : Continuous (G x).1.η := (G x).2.1.2
      have h0 : Tendsto (G x).1.η atBot (𝓝 0) := by
        obtain ⟨e', hgen, -, j, hGj⟩ := hxd.1
        rw [hGj]
        exact (hgen 0).1
      have heq := (N22_1.banks_absolute (le_refl (n : ℝ)) p h0 hcont.continuousOn
        (hxd.2.1 n)).1
      intro φ hφ
      have h1 : M x φ = ∫ z, (Y x).mean p n z * φ z := hR φ (by rw [hx.2.2]; exact hφ)
      rw [hMx] at h1
      change b (F' x) φ = _
      change b (F' x) φ = _ at h1
      rw [h1, hx.1]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ tsupport φ
      · have h2 : (F' x).mean p n z = (G x).1.mean p n z := heq (hφ hz)
        simp only [h2]
      · have h2 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp only [h2, mul_zero]
  choose b hb hcond hrep using hM'
  refine ⟨G, hG, H, hH, b, hb, hcond, ?_⟩
  have htip : ∀ᵐ x ∂P, N29_1.TipProps (G x).1 ∧ (G x).1.generated ∧
      Slit p (θ 0) (G x).1.sequence = slitSet (G x).1 := by
    filter_upwards [hdata] with x hx
    obtain ⟨e, hgen, hl, j, hGj⟩ := hx.1
    refine ⟨?_, ?_, ?_⟩
    · rw [hGj]; exact N29_1.tipProps_addIndex hl.toTipProps j
    · rw [hGj]; exact fun T => N26_1.geometricTo_addIndex (hgen T) j
    · rw [hGj]
      have hpos (t : ℝ) :
          Complex.exp ((sheets p (θ 0) (e.addIndex j).sequence 0).pos t) = e.η t := by
        rw [N34_3.sheets_pos, N29_1.logPath_sequence hl.toTipProps j t, N34_3.exp_deck,
          N34_3.exp_deck, N29_1.exp_tipLog (hl.tip t) (hl.ne t)]
      have hrange : Complex.exp '' range (sheets p (θ 0) (e.addIndex j).sequence 0).pos
          = range e.η := by
        rw [← range_comp]
        exact congrArg range (funext hpos)
      change (insert 0 (Complex.exp '' range (sheets p (θ 0) (e.addIndex j).sequence 0).pos))ᶜ
        = (insert 0 (range e.η))ᶜ
      rw [hrange]
  -- the filtration of finite cuts
  have hmono : Monotone fun n => MeasurableSpace.comap (cut n ∘ G) inferInstance := by
    intro m n hmn
    have e : cut m ∘ G = cut m ∘ (cut n ∘ G) := funext fun x => (cut_cut hmn (G x)).symm
    change MeasurableSpace.comap (cut m ∘ G) inferInstance ≤ _
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_cut m).comap_le
  let ℱ : Filtration ℕ ‹MeasurableSpace Ω› :=
    ⟨fun n => MeasurableSpace.comap (cut n ∘ G) inferInstance, hmono,
      fun n => ((measurable_cut n).comp hG).comap_le⟩
  have hMm (n : ℕ) : Measurable[ℱ n] fun x => b n (cut n (G x)).1 :=
    ((hb n).comp measurable_subtype_coe).comp (comap_measurable (cut n ∘ G))
  have heta (u : ℝ) : Measurable fun a : Cont => a.1.η u := by
    have hobs : Measurable fun a : PlaneRay => (a.U, a.X, a.η,
        decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) :=
      comap_measurable _
    exact ((measurable_pi_apply u).comp (measurable_fst.comp
      (measurable_snd.comp (measurable_snd.comp hobs)))).comp measurable_subtype_coe
  set C0 : ℝ := (expNegInvGlue 1 / expNegInvGlue (17 / 81)) ^ 2 with hC0def
  have hdisc (a c r : ℚ) : ∀ᵐ x ∂P, (0 : ℝ) < r →
      closedBall (⟨a, c⟩ : ℂ) (5 * r) ⊆ slitSet (G x).1 →
      ∃ f, TendstoUniformlyOn (fun (n : ℕ) z => (G x).1.mean p n z) f atTop
        (closedBall (⟨a, c⟩ : ℂ) r) ∧ InnerProductSpace.HarmonicOnNhd f (ball (⟨a, c⟩ : ℂ) r) := by
    by_cases hr : (0 : ℝ) < r
    swap
    · exact Eventually.of_forall fun x h => absurd h hr
    set w : ℂ := ⟨a, c⟩ with hw
    have h9 : (0 : ℝ) < 9 * r / 2 := by linarith
    set S0 : Set Ω := {x | ∀ q : ℚ, (q : ℝ) ≤ 0 → (G x).1.η q ∉ ball w (5 * r)} with hS0def
    have hS0 : MeasurableSet[ℱ 0] S0 := by
      refine ⟨{d : Cont | ∀ q : ℚ, (q : ℝ) ≤ 0 → d.1.η q ∉ ball w (5 * r)}, ?_, ?_⟩
      · rw [show {d : Cont | ∀ q : ℚ, (q : ℝ) ≤ 0 → d.1.η q ∉ ball w (5 * r)}
            = ⋂ q : ℚ, ⋂ (_ : (q : ℝ) ≤ 0), {d : Cont | d.1.η q ∉ ball w (5 * r)} by
          ext d; simp only [mem_setOf_eq, mem_iInter]]
        exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
          (heta q measurableSet_ball).compl
      · ext x
        refine forall_congr' fun q => imp_congr_right fun hq => ?_
        change (G x).1.η (min ((0 : ℕ) : ℝ) q) ∉ _ ↔ _
        rw [Nat.cast_zero, min_eq_right hq]
    have hdom : ∀ᵐ x ∂P, x ∈ S0 → ∀ z ∈ closedBall w (3 * r),
        max (greenCov ((G x).1.outside (0 : ℕ)) (Mean.planeBump hr z)
            (Mean.planeBump hr z)) 0
          ≤ C0 * max (greenCov ((G x).1.outside (0 : ℕ)) (Mean.planeBump h9 w)
            (Mean.planeBump h9 w)) 0 := by
      filter_upwards [htip] with x hx hxS z hz
      have hcont : Continuous (G x).1.η := hx.1.cont
      have hout : ball w (5 * r) ⊆ (G x).1.outside (0 : ℕ) := by
        intro y hy hmem
        rcases hmem with h0 | ⟨t, ht, rfl⟩
        · subst h0
          have h1 : ∀ᶠ t in atBot, (G x).1.η t ∈ ball w (5 * r) :=
            hx.1.zero.eventually (isOpen_ball.mem_nhds hy)
          obtain ⟨t, ht, ht0⟩ := (h1.and (eventually_le_atBot (-1 : ℝ))).exists
          obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 (isOpen_ball.preimage hcont) t ht
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - δ < t by linarith)
          refine hxS q (by linarith) (hsub ?_)
          rw [mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith
        · have ht' : t ≤ 0 := by simpa using ht
          obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 (isOpen_ball.preimage hcont) t hy
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - δ < t by linarith)
          refine hxS q (by linarith) (hsub ?_)
          rw [mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith
      set V : Window := ⟨(G x).1.outside (0 : ℕ),
        (N21_3.isClosed_trace (G x).1 (0 : ℕ) hx.1.zero hcont.continuousOn).isOpen_compl⟩
        with hVdef
      have hV : ZBAdmissible V := N22_1.trace_zbAdmissible_to (hx.2.1 ((0 : ℕ) : ℝ))
      have hB1 : closedBall z r ⊆ (V : Set ℂ) := by
        refine (closedBall_subset_ball' ?_).trans hout
        rw [mem_closedBall] at hz
        linarith
      have hB2 : closedBall w (9 * r / 2) ⊆ (V : Set ℂ) :=
        (closedBall_subset_ball (by linarith)).trans hout
      set φ0 : TestOn V := bumpTest z hr hB1 with hφ0
      set ψ0 : TestOn V := bumpTest w h9 hB2 with hψ0
      set C : ℝ := expNegInvGlue 1 / expNegInvGlue (17 / 81) with hC
      have hC' : 0 ≤ C := div_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
      have h1 := N28_3.greenCov_le_of_abs_test_le hV (φ := φ0) (ψ := C • ψ0)
        (fun y => mul_nonneg hC' (expNegInvGlue.nonneg _)) (fun y => bump_dom hr hz)
      have h2 : greenCov (points V) (C • ψ0 : TestOn V) (C • ψ0 : TestOn V)
          = C ^ 2 * greenCov (points V) ψ0 ψ0 :=
        Limit.zeroGFFTestCov_smul_any _ _ C
      rw [h2] at h1
      have e1 : greenCov ((G x).1.outside (0 : ℕ)) (Mean.planeBump hr z) (Mean.planeBump hr z)
          = greenCov (points V) φ0 φ0 := rfl
      have e2 : greenCov ((G x).1.outside (0 : ℕ)) (Mean.planeBump h9 w) (Mean.planeBump h9 w)
          = greenCov (points V) ψ0 ψ0 := rfl
      rw [e1, e2]
      have hC2 : C0 = C ^ 2 := rfl
      rw [hC2]
      refine max_le (h1.trans ?_) (mul_nonneg (sq_nonneg _) (le_max_right _ _))
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)
    have key := Mean.field_limit (P := P) ℱ H hH (fun n x => b n (cut n (G x)).1) hMm
      (fun n φ x => max (greenCov ((G x).1.outside n) φ φ) 0) (fun _ _ _ => le_max_right _ _)
      hcond w hr S0 hS0 (Mean.planeBump h9 w) C0 (sq_nonneg _) hdom
      (fun n x z => (G x).1.mean p n z)
    have hrepall : ∀ᵐ x ∂P, ∀ n : ℕ,
        Represents (b n (cut n (G x)).1) ((G x).1.outside n) ((G x).1.mean p n) :=
      ae_all_iff.2 hrep
    filter_upwards [key, hrepall, hdata, htip] with x hk1 hR hxd hx _ hsub
    have hxS : x ∈ S0 := fun q _ hmem =>
      hsub (ball_subset_closedBall hmem) (Or.inr (mem_range_self _))
    have hharm (n : ℕ) :
        InnerProductSpace.HarmonicOnNhd ((G x).1.mean p n) ((G x).1.outside n) :=
      (hxd.2.1 n).1
    refine hk1 hxS (fun n => (hharm n).mono ?_) (fun n z hz => ?_)
    · exact ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans
        hsub).trans (slitSet_subset_outside _ _)
    · have hB : closedBall z r ⊆ (G x).1.outside n := by
        refine ((closedBall_subset_closedBall' ?_).trans hsub).trans
          (slitSet_subset_outside _ _)
        rw [mem_closedBall] at hz
        linarith
      have h1 := hR n (Mean.planeBump hr z) (by
        rw [Mean.planeBump_coe]
        exact (tsupport_bumpFun_subset hr).trans hB)
      rw [h1, Mean.planeBump_coe]
      exact integral_mul_bumpFun_of_harmonic
        (N21_3.isClosed_trace (G x).1 n hx.1.zero hx.1.cont.continuousOn).isOpen_compl
        (hharm n) hr hB
  have hdiscs : ∀ᵐ x ∂P, ∀ a c r : ℚ, (0 : ℝ) < r →
      closedBall (⟨a, c⟩ : ℂ) (5 * r) ⊆ slitSet (G x).1 →
      ∃ f, TendstoUniformlyOn (fun (n : ℕ) z => (G x).1.mean p n z) f atTop
        (closedBall (⟨a, c⟩ : ℂ) r) ∧ InnerProductSpace.HarmonicOnNhd f (ball (⟨a, c⟩ : ℂ) r) :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun c => ae_all_iff.2 fun r => hdisc a c r
  have hrepall : ∀ᵐ x ∂P, ∀ n : ℕ,
      Represents (b n (cut n (G x)).1) ((G x).1.outside n) ((G x).1.mean p n) :=
    ae_all_iff.2 hrep
  filter_upwards [hdiscs, hrepall, hdata, htip, hHae] with x hd hR hxd hx hHx
  refine ⟨hx.1, hx.2.1, hx.2.2, hxd.2.2.1, hxd.2.2.2.1, hHx, ?_⟩
  set u := θ 0 * p.σ with hu
  set S := slitSet (G x).1 with hS
  have hSo : IsOpen S := isOpen_slitSet hx.1
  set m : ℂ → ℝ := fun z => limUnder atTop (fun n : ℕ => (G x).1.mean p n z) - u with hm
  have hloc (z : ℂ) (hz : z ∈ S) : ∃ a c r : ℚ, z ∈ ball (⟨a, c⟩ : ℂ) r ∧
      TendstoUniformlyOn (fun (n : ℕ) z => (G x).1.mean p n z) (fun z => m z + u) atTop
        (closedBall (⟨a, c⟩ : ℂ) r) ∧ InnerProductSpace.HarmonicAt m z := by
    obtain ⟨a, c, r, hr, hzr, hsub⟩ := exists_rat_disc hSo hz
    obtain ⟨f, hf1, hf2⟩ := hd a c r hr hsub
    have hfm : ∀ y ∈ closedBall (⟨a, c⟩ : ℂ) r, f y = m y + u := fun y hy => by
      change f y = limUnder atTop (fun n : ℕ => (G x).1.mean p n y) - u + u
      rw [sub_add_cancel]
      exact (hf1.tendsto_at hy).limUnder_eq.symm
    refine ⟨a, c, r, hzr, hf1.congr_right hfm, ?_⟩
    have h1 : InnerProductSpace.HarmonicAt (f - fun _ => u) z :=
      (hf2 z hzr).sub (InnerProductSpace.harmonicAt_const u)
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h1
    filter_upwards [isOpen_ball.mem_nhds hzr] with y hy
    change f y - u = m y
    rw [hfm y (ball_subset_closedBall hy), add_sub_cancel_right]
  have hmh : Harmonic S m := fun z hz => by
    obtain ⟨-, -, -, -, -, h1⟩ := hloc z hz
    exact h1
  have hunif : TendstoLocallyUniformlyOn (fun (n : ℕ) z => (G x).1.mean p n z)
      (fun z => m z + u) atTop S := by
    intro U hU z hz
    obtain ⟨a, c, r, hzr, h1, -⟩ := hloc z hz
    exact ⟨closedBall (⟨a, c⟩ : ℂ) r, mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (isOpen_ball.mem_nhds hzr) ball_subset_closedBall), h1 U hU⟩
  refine ⟨m, hmh, hunif, fun φ hφ => ?_⟩
  have hφc : Continuous φ := φ.contDiff.continuous
  set K := tsupport φ with hK
  have hKc : IsCompact K := φ.hasCompactSupport
  have hmc : ContinuousOn (fun z => m z + u) S :=
    (show ContinuousOn m S from fun z hz => (hmh z hz).1.continuousAt.continuousWithinAt).add
      continuousOn_const
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (hmc.mono hφ)
  have huK : TendstoUniformlyOn (fun (n : ℕ) z => (G x).1.mean p n z) (fun z => m z + u)
      atTop K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hKc).1 (hunif.mono hφ)
  have hrepn (n : ℕ) : b n (cut n (G x)).1 φ = ∫ z, (G x).1.mean p n z * φ z :=
    hR n φ (hφ.trans (slitSet_subset_outside _ _))
  simp only [hrepn]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => (B + 1) * ‖φ z‖)
    (Eventually.of_forall fun n => ?_) ?_ ?_ (Eventually.of_forall fun z => ?_)
  · have hc : ContinuousOn ((G x).1.mean p n) S := fun z hz =>
      ((hxd.2.1 n).1 z (slitSet_subset_outside _ _ hz)).1.continuousAt.continuousWithinAt
    exact (continuous_mul_test hSo hc φ hφ).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.1 huK 1 one_pos] with n hn
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ K
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 := hn z hz
      rw [dist_comm, dist_eq_norm] at h1
      have h2 := norm_le_norm_add_norm_sub' ((G x).1.mean p n z) (m z + u)
      linarith [hB z hz]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, norm_zero, mul_zero]
  · exact (hφc.norm.integrable_of_hasCompactSupport φ.hasCompactSupport.norm).const_mul _
  · by_cases hz : z ∈ K
    · exact (huK.tendsto_at hz).mul_const _
    · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]
      exact tendsto_const_nhds

end IGBlueprint.Lib.N29_7.Setup
