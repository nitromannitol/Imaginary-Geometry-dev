import IGBlueprint.Lib.N46_1SheetDefs
import IGBlueprint.Lib.N46_1NoiFin
import IGBlueprint.Lib.N46_1ArcChart
import IGBlueprint.Lib.N40_2RepOrg
import IGBlueprint.Lib.N40_2RepStaC
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N27_1TotalField
import IGBlueprint.Lib.N29_1PullScale
import IGBlueprint.Lib.N29_1Dyadic
import IGBlueprint.Lib.N28_2P1Bank
import IGBlueprint.Lib.N4_7Inv
import IGBlueprint.Lib.N21_2BanksAll
import IGBlueprint.Lib.N21_2FinChart
import IGBlueprint.Lib.N21_3CenterChart
import IGBlueprint.Lib.N46_2FinLocD
import IGBlueprint.Lib.BankTest

/-! The reading of the lower wall of node 46.1 on the banks of a bare slit, from the value on
the side of an arc chart. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

/-- The value on the side of an arc chart, at one seed. -/
def SideValue (p : Seed) : Prop :=
  ∃ κ : Bool → ℝ, ∀ᵐ x ∂wpField p.r, ∀ (n : ℤ) (σ₁ σ₂ : ℝ) (y r : ℚ) (s : ℕ) (φ : ℂ → ℂ),
    let S := wallSheet p x.rep n
    let c := subArc S σ₁ σ₂
    let f := markChart c y
    σ₁ < σ₂ → Icc σ₁ σ₂ ⊆ S.I → σ₂ < (s : ℝ) → Admissible c y r → Clear S c y r σ₁ σ₂ →
    ArcChart r φ →
    (∀ w ∈ halfDisk r, φ w ≠ 0 ∧ localCoord ((wallRay p x.rep).inv s) (φ w) = Complex.exp (f w)) →
    ∀ α : ℂ → ℝ, Lift (halfDisk r) f α → α (r/2*Complex.I) = (deriv f (r/2*Complex.I)).arg →
    ∀ L : ℂ → ℂ → ℝ, SidedLift f r L →
    ∀ x₁ x₂ : ℝ, x₁ ∈ Ioo (-(r:ℝ)) r → x₂ ∈ Ioo (-(r:ℝ)) r → x₁ < x₂ →
    ∀ t₁ t₂ : ℝ, t₁ ∈ S.I → t₂ ∈ S.I → f x₁ = S.pos t₁ → f x₂ = S.pos t₂ →
    ∀ x' ∈ Ioo (-(r:ℝ)) r,
      Tendsto (fun w => wallMean p x.rep s (φ w)
            + (wallRay p x.rep).chartTerm p s (Complex.exp (f w)) - π/2*p.σ
            - (p.A+p.σ)*(f w).im - p.b*(f w).re - p.σ*α w)
        (𝓝[halfDisk r] (x' : ℂ))
        (𝓝 (κ (decide (0 < y)) + p.σ*(S.arg (min t₁ t₂) (max t₁ t₂) - L x₁ x₂) + S.offset))

private theorem noise (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) :
    ∀ᵐ x ∂wpField p.r, ∀ s : ℕ, ∀ (r : ℚ) (φ : ℂ → ℂ), 0 < r → ArcChart r φ →
      (∀ w ∈ halfDisk r, φ w ≠ 0) →
      Tendsto (fun n => (pullAdd (hCap r) φ (fun w => -(wallMean p x.rep s (φ w)))
          (wallField p x.rep s)) (bankTest (hCap r) (bumpIn (Ioo (-(r:ℝ)/2) (r/2))) n))
        atTop (𝓝 0) :=
  N46_1Noise.arc_noise K p hK hp

/-- The wall ray of almost every field is generated. -/
theorem ae_wall_generated {p : Seed} (hp : p.good) (hq : p.q < 4) :
    ∀ᵐ h ∂wpField p.r, (wallRay p h.rep).generated := by
  have hr := N21_2.seed_r_pos hp
  have hRm := N29_1.measurable_modField_raise hr (π/2*p.σ)
  have h0 := N40_2Rep.ae_version_aligned hp hq
  rw [← N29_1.wpField_map_raise hp (π/2*p.σ)] at h0
  filter_upwards [ae_of_ae_map hRm.aemeasurable h0] with h hh
  show ((planeVersion p (h.raise (π/2*p.σ))).addIndex _).generated
  exact N40_2Rep.gen_addIndex hh.1 _

/-- A lift of the argument of `f'` on a convex open set, with a given value at one point. -/
theorem exists_arg_lift {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f U) (h0 : ∀ z ∈ U, deriv f z ≠ 0) {a : ℂ} (ha : a ∈ U) :
    ∃ g : ℂ → ℝ, Lift U f g ∧ g a = (deriv f a).arg := by
  have : ContractibleSpace U := hc.contractibleSpace ⟨a, ha⟩
  have hB : ContinuousOn (deriv f) U := (hd.deriv hU).continuousOn
  obtain ⟨L, hL, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp (U := U)
    (show SimplyConnectedSpace U from inferInstance) hU hB (by
      rintro ⟨p, hp, h⟩; exact h0 p hp h)
  have hpol : ∀ z ∈ U, deriv f z = (‖deriv f z‖ : ℂ) * cis (L z).im := by
    intro z hz
    have h1 : Complex.exp (L z) = deriv f z := he hz
    have h2 : ‖deriv f z‖ = Real.exp (L z).re := by rw [← h1, Complex.norm_exp]
    rw [h2]
    conv_lhs => rw [← h1, ← Complex.re_add_im (L z), Complex.exp_add, ← Complex.ofReal_exp]
    rfl
  have hk : cis ((L a).im - (deriv f a).arg) = 1 := by
    have h1 : cis (L a).im = cis (deriv f a).arg := by
      have h2 := Complex.norm_mul_exp_arg_mul_I (deriv f a)
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 a ha)))
        ((hpol a ha).symm.trans h2.symm)
    have h3 : cis ((L a).im - (deriv f a).arg) * cis (deriv f a).arg = cis (L a).im := by
      unfold cis
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1] at h3
    exact mul_right_cancel₀ (Complex.exp_ne_zero _ : cis (deriv f a).arg ≠ 0)
      (h3.trans (one_mul _).symm)
  refine ⟨fun z => (L z).im - ((L a).im - (deriv f a).arg),
    ⟨(Complex.continuous_im.comp_continuousOn hL).sub continuousOn_const, fun z hz => ⟨h0 z hz, ?_⟩⟩,
    by ring⟩
  have h1 : cis ((L z).im - ((L a).im - (deriv f a).arg)) * cis ((L a).im - (deriv f a).arg)
      = cis (L z).im := by
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hk, mul_one] at h1
  rw [h1]
  exact hpol z hz

/-- Two additive corrections of one conformal pullback differ by their integrals. -/
theorem pullAdd_diff {U V : Window} {f : ℂ → ℂ} {b c : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) (hb : ContinuousOn b (points V))
    (hc : ContinuousOn c (points V)) (h : Fld U) (φ : Test V) :
    pullAdd V f b h φ - ∫ z, b z * φ z = pullAdd V f c h φ - ∫ z, c z * φ z := by
  obtain ⟨P, hPs, hPe, -, hPj⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hb
  obtain ⟨Q, hQs, hQe, -, hQj⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hc
  have hPQ : P φ = Q φ := by
    ext y
    by_cases hy : y ∈ f '' points V
    · obtain ⟨z, hz, rfl⟩ := hy
      have hn : ‖deriv f z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2
        (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz))
      exact mul_right_cancel₀ hn ((hPj φ z hz).trans (hQj φ z hz).symm)
    · exact (image_eq_zero_of_notMem_tsupport (fun hh => hy (hPs φ hh))).trans
        (image_eq_zero_of_notMem_tsupport (fun hh => hy (hQs φ hh))).symm
  rw [hPe, hQe, hPQ]
  ring

/-- The bank tests tend to a point mass of the side: against a function on the half disk with
the constant boundary value `V` they tend to `V`. -/
theorem tendsto_side_integral {r : ℝ} (hr : 0 < r) {F : ℂ → ℝ} (hF : ContinuousOn F (halfDisk r))
    {V : ℝ} (hlim : ∀ x' ∈ Ioo (-r) r, Tendsto F (𝓝[halfDisk r] (x' : ℂ)) (𝓝 V)) :
    Tendsto (fun n => ∫ z, F z * (bankTest (hCap r) (bumpIn (Ioo (-r/2) (r/2))) n) z)
      atTop (𝓝 V) := by
  have hII : (-r/2 : ℝ) < r/2 := by linarith
  obtain ⟨hψ, hψs⟩ := N28_2P1.bump_Ioo hII
  set ψ := bumpIn (Ioo (-r/2) (r/2))
  have hb := N26_6.bumpIn_spec
  have hUo : IsOpen (halfDisk r) := BankTest.isOpen_H.inter Metric.isOpen_ball
  have hK : IsCompact (Icc (-(r/2)) (r/2)) := isCompact_Icc
  have hone : (∫ x, ψ x) = 1 := by exact hψ.one
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hnear : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), ∀ u ∈ Icc (-(r/2)) (r/2),
      (u : ℂ) + (t : ℂ) * Complex.I ∈ halfDisk r → dist (F ((u : ℂ) + (t : ℂ) * Complex.I)) V < ε/2 := by
    refine hK.eventually_forall_of_forall_eventually fun u hu => ?_
    have h1 := (hlim u ⟨by linarith [hu.1], by linarith [hu.2]⟩).eventually
      (Metric.ball_mem_nhds V (half_pos hε))
    rw [eventually_nhdsWithin_iff] at h1
    have h2 : Tendsto (fun q : ℝ × ℝ => (q.2 : ℂ) + q.1 * Complex.I) (𝓝 (0, u)) (𝓝 (u : ℂ)) := by
      have h3 : Continuous (fun q : ℝ × ℝ => (q.2 : ℂ) + q.1 * Complex.I) :=
        (Complex.continuous_ofReal.comp continuous_snd).add
          ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
      simpa using h3.tendsto (0, u)
    exact h2.eventually h1
  obtain ⟨δ, hδ, hδF⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 / min δ (r/2) < (2 : ℝ) ^ N :=
    pow_unbounded_of_one_lt _ (by norm_num)
  refine ⟨N, fun n hn => ?_⟩
  have hd : (0 : ℝ) < 2 ^ n := by positivity
  have hsmall : (1 : ℝ) / 2 ^ n < min δ (r/2) := by
    have hm : 0 < min δ (r/2) := lt_min hδ (by linarith)
    have hdn : (2 : ℝ) ^ N ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    rw [div_lt_iff₀ hd]
    rw [div_lt_iff₀ hm] at hN
    nlinarith
  -- the support of the bank function
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (BankTest.bankFun ψ n) := by
    unfold BankTest.bankFun
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z : ℂ => ψ z.re :=
      ContDiff.comp hψ.sm Complex.reCLM.contDiff
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z : ℂ =>
        bumpIn (Ioo (1 / 2) 1) ((2 : ℝ) ^ n * z.im) :=
      ContDiff.comp hb.1 (contDiff_const.mul Complex.imCLM.contDiff)
    exact (h1.mul contDiff_const).mul h2
  have hpos : ∀ z ∈ tsupport (BankTest.bankFun ψ n),
      |z.re| < r/2 ∧ 0 < z.im ∧ z.im < min δ (r/2) := by
    intro z hz
    obtain ⟨hre, him⟩ := BankTest.tsupport_bankFun ψ n hz
    have h1 := hψs hre
    have h2 := hb.2.2.1 him
    have hz0 : 0 < z.im := by
      have := h2.1
      by_contra h
      push Not at h
      nlinarith
    have hle : z.im ≤ 1 / 2 ^ n := by
      rw [le_div_iff₀ hd]; nlinarith [h2.2]
    exact ⟨abs_lt.2 ⟨by linarith [h1.1], h1.2⟩, hz0, lt_of_le_of_lt hle hsmall⟩
  have hsub : tsupport (BankTest.bankFun ψ n) ⊆ halfDisk r := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hpos z hz
    refine ⟨h2, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have h4 := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos h2] at h4
    linarith [lt_of_lt_of_le h3 (min_le_right _ _)]
  have hcpt : HasCompactSupport (BankTest.bankFun ψ n) := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) ?_
    exact Metric.isBounded_ball.subset (hsub.trans inter_subset_right)
  have hsupp : tsupport (BankTest.bankFun ψ n) ⊆ points (hCap r) := by
    rw [BankTest.points_hCap]; exact hsub
  have hval : (bankTest (hCap r) ψ n : ℂ → ℝ) = BankTest.bankFun ψ n :=
    funext fun z => N4_7Inv.asTest_apply_of _ hsm hcpt hsupp z
  simp only [hval]
  have hint : ∀ G : ℂ → ℝ, ContinuousOn G (halfDisk r) →
      Integrable (fun z => G z * BankTest.bankFun ψ n z) := by
    intro G hG
    have h1 : Continuous (fun z => G z * BankTest.bankFun ψ n z) :=
      continuous_of_tsupport fun z hz =>
        (hG.continuousAt (hUo.mem_nhds (hsub (tsupport_mul_subset_right hz)))).mul
          hsm.continuous.continuousAt
    exact h1.integrable_of_hasCompactSupport hcpt.mul_left
  have h0 : ∀ z, 0 ≤ BankTest.bankFun ψ n z := fun z =>
    mul_nonneg (mul_nonneg (hψ.nn _) hd.le) (hb.2.2.2.1 _)
  have hI := BankTest.integral_bankFun hone n
  have hIT : Integrable (BankTest.bankFun ψ n) := hsm.continuous.integrable_of_hasCompactSupport hcpt
  have heq : (∫ z, F z * BankTest.bankFun ψ n z) - V
      = ∫ z, (F z - V) * BankTest.bankFun ψ n z := by
    have h1 : (fun z => (F z - V) * BankTest.bankFun ψ n z)
        = fun z => F z * BankTest.bankFun ψ n z - V * BankTest.bankFun ψ n z := by
      funext z; ring
    rw [h1, integral_sub (hint F hF) (hIT.const_mul V), integral_const_mul, hI, mul_one]
  have hbound : ‖∫ z, (F z - V) * BankTest.bankFun ψ n z‖ ≤ ε/2 := by
    have h1 : (∫ z, ε/2 * BankTest.bankFun ψ n z) = ε/2 := by rw [integral_const_mul, hI, mul_one]
    refine le_trans (norm_integral_le_of_norm_le (hIT.const_mul _)
      (Eventually.of_forall fun z => ?_)) h1.le
    rw [norm_mul, Real.norm_of_nonneg (h0 z)]
    by_cases hz : BankTest.bankFun ψ n z = 0
    · rw [hz, mul_zero, mul_zero]
    refine mul_le_mul_of_nonneg_right ?_ (h0 z)
    have hzs : z ∈ tsupport (BankTest.bankFun ψ n) := subset_tsupport _ hz
    obtain ⟨h2, h3, h4⟩ := hpos z hzs
    have h5 := abs_lt.1 h2
    have h6 := hδF (show dist z.im 0 < δ by
        rw [Real.dist_eq, sub_zero, abs_of_pos h3]; exact lt_of_lt_of_le h4 (min_le_left _ _))
      z.re ⟨by linarith [h5.1], h5.2.le⟩
    rw [Complex.re_add_im] at h6
    have h7 := h6 (hsub hzs)
    rw [Real.dist_eq] at h7
    rw [Real.norm_eq_abs]
    exact h7.le
  rw [Real.dist_eq, heq, ← Real.norm_eq_abs]
  linarith

/-- The sectorbanks statement for the bare slit: from the noise on arc charts, the arc chart of a sub-arc
and the value on the side. -/
theorem bare_slit_of (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K)
    (hside : SideValue p) :
    ∃ κ : Bool → ℝ, ∀ᵐ x ∂wpField p.r, ∀ (n : ℤ) (σ₁ σ₂ : ℝ) (y r : ℚ),
      let S := wallSheet p x.rep n
      let c := subArc S σ₁ σ₂
      let f := markChart c y
      σ₁ < σ₂ → Icc σ₁ σ₂ ⊆ S.I → Admissible c y r → Clear S c y r σ₁ σ₂ →
      ∀ L : ℂ → ℂ → ℝ, SidedLift f r L →
      ∀ x₁ x₂ : ℝ, x₁ ∈ Ioo (-(r:ℝ)) r → x₂ ∈ Ioo (-(r:ℝ)) r → x₁ < x₂ →
      ∀ t₁ t₂ : ℝ, t₁ ∈ S.I → t₂ ∈ S.I → f x₁ = S.pos t₁ → f x₂ = S.pos t₂ →
        c.bankMark p x.rep y r
          = some (κ (decide (0 < y)) + p.σ*(S.arg (min t₁ t₂) (max t₁ t₂) - L x₁ x₂) + S.offset) := by
  obtain ⟨κ, hD⟩ := hside
  refine ⟨κ, ?_⟩
  filter_upwards [noise K p hK hp, arc_chart K p hK hp, hD,
    ae_wall_generated hp.2.2.1 (N40_2Rep.sector_q_lt hp)] with x hB hC hD hgen
  intro n σ₁ σ₂ y r S c f hσ hsub hadm hclear L hL x₁ x₂ hx₁ hx₂ hx t₁ t₂ ht₁ ht₂ h1 h2
  obtain ⟨s, hs⟩ := exists_nat_gt σ₂
  obtain ⟨φ, hφ, hφf⟩ := hC n σ₁ σ₂ y r s hσ hsub hs hadm hclear
  have hside := hD n σ₁ σ₂ y r s φ hσ hsub hs hadm hclear hφ hφf
  obtain ⟨hsimple, hpole, hr0, hry, hchart, hinj⟩ := hadm
  have hr : (0:ℝ) < r := by exact_mod_cast hr0
  have hUo : IsOpen (halfDisk r) := BankTest.isOpen_H.inter Metric.isOpen_ball
  have hUc : Convex ℝ (halfDisk r) := (convex_halfSpace_im_gt 0).inter (convex_ball 0 _)
  have hpU : points (hCap r) = halfDisk r := BankTest.points_hCap _
  -- the chart at the mark
  have hslit := N46_2Fin.slit_spec hsimple hpole
  obtain ⟨⟨⟨_, _, _, _, hsd⟩, _⟩, -⟩ := hslit
  have hfd : DifferentiableOn ℂ f (halfDisk r) := by
    intro z hz
    have hh : pt (z + ((y:ℝ):ℂ)) ∈ half := ⟨_, by
      show 0 < (z + ((y:ℝ):ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz.1, rfl⟩
    have h3 := hsd _ hh (hchart z (subset_closure hz))
    exact (h3.comp z (differentiableAt_id.add_const _)).differentiableWithinAt
  have hfi : InjOn (Complex.exp ∘ f) (halfDisk r) := hinj.mono subset_closure
  have hfinj : InjOn f (halfDisk r) := fun a ha b hb h =>
    hfi ha hb (congrArg Complex.exp h)
  have hfd0 : ∀ z ∈ halfDisk r, deriv f z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn hUo hfd hfinj hz
  have ha : ((r:ℂ)/2*Complex.I) ∈ halfDisk r := by
    have h3 : ((r:ℂ)/2*Complex.I) = (((r:ℝ)/2 : ℝ) : ℂ) * Complex.I := by push_cast; rfl
    refine ⟨?_, ?_⟩
    · show 0 < ((r:ℂ)/2*Complex.I).im
      rw [h3, Complex.im_ofReal_mul, Complex.I_im, mul_one]; linarith
    · rw [Metric.mem_ball, dist_zero_right, h3, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
  set α := Classical.epsilon fun g => Lift (halfDisk r) f g ∧
    g ((r:ℂ)/2*Complex.I) = (deriv f ((r:ℂ)/2*Complex.I)).arg with hαdef
  have hα : Lift (halfDisk r) f α ∧
      α ((r:ℂ)/2*Complex.I) = (deriv f ((r:ℂ)/2*Complex.I)).arg :=
    Classical.epsilon_spec (exists_arg_lift hUo hUc hfd hfd0 ha)
  have hlimF := hside α hα.1 hα.2 L hL x₁ x₂ hx₁ hx₂ hx t₁ t₂ ht₁ ht₂ h1 h2
  -- the exterior chart of the wall
  set e := wallRay p x.rep with he
  set g := localCoord (e.inv s) with hg
  have hrd := N21_2Fin.rd hgen (s:ℝ)
  obtain ⟨⟨⟨_, _, hbij, _, hgd⟩, _⟩, h0, -⟩ := hrd
  have hV : points punctured = IGBlueprint.D \ {0} :=
    (Metric.isOpen_ball.sdiff isClosed_singleton).interior_eq
  have hne : ∀ z ∈ points punctured, e.inv s (pt z) ≠ pole := by
    intro z hz h
    rw [hV] at hz
    have h3 := hbij.injOn ⟨z, hz.1, rfl⟩ ⟨0, Metric.mem_ball_self one_pos, rfl⟩ (h.trans h0.symm)
    exact hz.2 (OnePoint.coe_injective h3)
  have hmemD : ∀ z ∈ points punctured, pt z ∈ disc := fun z hz => ⟨z, (hV ▸ hz).1, rfl⟩
  have hgd' : DifferentiableOn ℂ g (points punctured) := fun z hz =>
    (hgd z (hmemD z hz) (hne z hz)).differentiableWithinAt
  have hpt : ∀ z ∈ points punctured, pt (g z) = e.inv s (pt z) := fun z hz =>
    N46_2Fin.pt_val (hne z hz)
  have hgi : InjOn g (points punctured) := by
    intro a ha' b hb h
    have h3 : e.inv s (pt a) = e.inv s (pt b) := by rw [← hpt a ha', ← hpt b hb, h]
    exact OnePoint.coe_injective (hbij.injOn (hmemD a ha') (hmemD b hb) h3)
  have hgm : MapsTo g (points punctured) (points (⊤ : Window)) := fun _ _ => trivial
  have hgext : MapsTo g (points punctured) (e.exterior s) := fun z hz => by
    show pt (g z) ∈ e.domain s
    rw [hpt z hz]; exact hbij.mapsTo (hmemD z hz)
  have hC1 : ContinuousOn (fun z => -e.chartTerm p s (g z)) (points punctured) :=
    ((N21_2.chartTerm_harmonic p hgen s).continuousOn.comp hgd'.continuousOn hgext).neg
  -- the arc chart
  obtain ⟨ρ, hρ, hφd, hφi, hφon, hφin⟩ := hφ
  have hsubU : halfDisk r ⊆ Metric.ball (0:ℂ) ρ := inter_subset_right.trans
    (Metric.ball_subset_ball hρ.le)
  have hφd' : DifferentiableOn ℂ φ (points (hCap r)) := hpU ▸ hφd.mono hsubU
  have hφi' : InjOn φ (points (hCap r)) := hpU ▸ hφi.mono hsubU
  have hφm : MapsTo φ (points (hCap r)) (points punctured) := by
    rw [hpU, hV]
    intro z hz
    refine ⟨?_, (hφf z hz).1⟩
    show φ z ∈ Metric.ball (0:ℂ) 1
    rw [mem_ball_zero_iff]; exact hφin z (hsubU hz) hz.1
  set m := wallMean p x.rep s with hm
  have hmc : ContinuousOn m (Metric.ball (0:ℂ) 1) :=
    (N21_3.harmonicOnNhd_harmonic _ _ _).continuousOn
  have hmφ : ContinuousOn (fun w => -(m (φ w))) (points (hCap r)) := by
    refine (hmc.comp hφd'.continuousOn fun z hz => ?_).neg
    exact (hV ▸ hφm hz).1
  have hcomp := N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := punctured) (W := hCap r)
    (f := g) (g := φ) (a := fun z => -e.chartTerm p s (g z)) (b := fun w => -(m (φ w)))
    hgd' hgi hgm hC1 hφd' hφi' hφm hmφ (shift x.rep (π/2*p.σ))
  have hEq : EqOn (g ∘ φ) (Complex.exp ∘ f) (points (hCap r)) := fun z hz =>
    (hφf z (hpU ▸ hz)).2
  set c1 : ℂ → ℝ := fun z => -e.chartTerm p s (Complex.exp (f z)) + -(m (φ z)) with hc1
  have hEqb : EqOn (fun z => -e.chartTerm p s (g (φ z)) + -(m (φ z))) c1 (points (hCap r)) :=
    fun z hz => by
      have h3 : g (φ z) = Complex.exp (f z) := hEq hz
      show -e.chartTerm p s (g (φ z)) + -(m (φ z)) = -e.chartTerm p s (Complex.exp (f z)) + -(m (φ z))
      rw [h3]
  have hc1c : ContinuousOn c1 (points (hCap r)) :=
    ((hC1.comp hφd'.continuousOn hφm).add hmφ).congr hEqb.symm
  have hed : DifferentiableOn ℂ (Complex.exp ∘ f) (points (hCap r)) :=
    hpU ▸ Complex.differentiable_exp.comp_differentiableOn hfd
  have hei : InjOn (Complex.exp ∘ f) (points (hCap r)) := hpU ▸ hfi
  have hem : MapsTo (Complex.exp ∘ f) (points (hCap r)) (points (⊤ : Window)) := fun _ _ => trivial
  have hshift := N27_1.TotalField.pullAdd_add_regular (U := ⊤) (V := hCap r)
    (f := Complex.exp ∘ f) (b := c1) (g := fun _ => π/2*p.σ) hed hei hem hc1c continuousOn_const
    (locallyIntegrableOn_const _) x.rep
  set c2 : ℂ → ℝ := fun z => c1 z + π/2*p.σ with hc2
  have hc2c : ContinuousOn c2 (points (hCap r)) := hc1c.add continuousOn_const
  have hnoise : Tendsto (fun n => pullAdd (hCap r) (Complex.exp ∘ f) c2 x.rep
      (bankTest (hCap r) (bumpIn (Ioo (-(r:ℝ)/2) (r/2))) n)) atTop (𝓝 0) := by
    have h3 := hB s r φ hr0 ⟨ρ, hρ, hφd, hφi, hφon, hφin⟩ fun w hw => (hφf w hw).1
    have h4 : pullAdd (hCap r) φ (fun w => -(m (φ w))) (wallField p x.rep s)
        = pullAdd (hCap r) (Complex.exp ∘ f) c2 x.rep := by
      refine hcomp.trans ?_
      rw [N29_1.pullAdd_eqOn hEq hEqb]
      exact hshift
    exact h3.congr fun n => by rw [h4]
  set c3 : ℂ → ℝ := fun z => -(p.A+p.σ)*(f z).im - p.b*(f z).re - p.σ*α z with hc3
  have hfc : ContinuousOn f (points (hCap r)) := hpU ▸ hfd.continuousOn
  have hαc : ContinuousOn α (points (hCap r)) := hpU ▸ hα.1.1
  have hc3c : ContinuousOn c3 (points (hCap r)) :=
    ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hfc)).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hfc))).sub
      (continuousOn_const.mul hαc)
  have hFc : ContinuousOn (fun w => c3 w - c2 w) (halfDisk r) := hpU ▸ hc3c.sub hc2c
  have hF := tendsto_side_integral hr hFc
    (V := κ (decide (0 < y)) + p.σ*(S.arg (min t₁ t₂) (max t₁ t₂) - L x₁ x₂) + S.offset)
    (fun x' hx' => (hlimF x' hx').congr' (eventually_nhdsWithin_of_forall fun w _ => by
      simp only [hc3, hc2, hc1]
      ring))
  have key : Tendsto (fun n => pullAdd (hCap r) (Complex.exp ∘ f) c3 x.rep
      (bankTest (hCap r) (bumpIn (Ioo (-(r:ℝ)/2) (r/2))) n)) atTop
      (𝓝 (κ (decide (0 < y)) + p.σ*(S.arg (min t₁ t₂) (max t₁ t₂) - L x₁ x₂) + S.offset)) := by
    have h3 := hnoise.add hF
    rw [zero_add] at h3
    refine h3.congr fun n => ?_
    set T := bankTest (hCap r) (bumpIn (Ioo (-(r:ℝ)/2) (r/2))) n
    have h4 := pullAdd_diff hed hei hem hc3c hc2c x.rep T
    have hint : ∀ G : ℂ → ℝ, ContinuousOn G (points (hCap r)) → Integrable (fun z => G z * T z) := by
      intro G hG
      have h5 : Continuous (fun z => G z * T z) :=
        continuous_of_tsupport fun z hz =>
          (hG.continuousAt ((hCap r).isOpen.mem_nhds
            (T.tsupport_subset (tsupport_mul_subset_right hz)))).mul T.continuous.continuousAt
      exact h5.integrable_of_hasCompactSupport T.hasCompactSupport.mul_left
    have h6 : (∫ z, (c3 z - c2 z) * T z) = (∫ z, c3 z * T z) - ∫ z, c2 z * T z := by
      rw [← integral_sub (hint c3 hc3c) (hint c2 hc2c)]
      congr 1; funext z; ring
    rw [h6]
    linarith
  dsimp only [Curve.bankMark]
  rw [if_pos, if_pos]
  · exact congrArg some key.limUnder_eq
  · exact ⟨_, key⟩
  · exact ⟨hsimple, hpole, hr0, hry, hchart, hinj⟩

end IGBlueprint.Lib.N46_1
