import IGBlueprint.Lib.N79_1DkfDiskD

/-! Taken over from the other group: `IGBlueprint/Lib/N79_1DiskFollowed.lean`, branch `group-a/open-pieces`, commit a7d34a9e, text and names unchanged (lines 2332 to 3020). -/

set_option autoImplicit false


section File_RayTurn

/-! ## `RayTurn`: the rays turn with the pair (a part of the root of `followed_gap`, node 79.1)

The definitions, `RayTurn` and `kernel_turn` are copied word for word from the root `FollowedGapRoot.lean`. The one
further hypothesis of `ray_turn` is the plane graph property of the flow seed (node 28.3). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.AnnularCut


end IGBlueprint.AnnularCut

namespace IGBlueprint.QLines











section Turn
variable {p : PairParameters} {x : ℝ}











end Turn

/-! ### The driver of a legal word -/

theorem ae_good_driver {q : ℝ} (hq : 0 < q) (μ : ℝ) {b : CircleWord} (hb : b.legal) :
    ∀ᵐ r ∂radial q μ b, r ∈ IGBlueprint.Lib.RadTransfer.Cont ∧ IGBlueprint.Lib.N23_1Fin.AllGen r.W := by
  obtain ⟨ε, hε, hcl⟩ := IGBlueprint.Lib.N35_2Fin.exists_cls hb
  filter_upwards [IGBlueprint.Lib.N24_2Fin.ae_rg (μ := μ) hq hε hcl,
    IGBlueprint.Lib.N21_1Pair.ae_radialValidityEvent (μ := μ) hq hb.1] with r h1 h2
  exact ⟨⟨h1.good.contW, h1.good.contV⟩,
    IGBlueprint.Lib.N40_2Cor.allGen_of_event h1.good.life ⟨h1.good.contW, h1.good.contV⟩ h2⟩

/-! ### The tip in the logarithmic cover turns with the driver -/

theorem norm_cis_mul' (c : ℝ) (z : ℂ) : ‖cis c * z‖ = ‖z‖ := by
  rw [norm_mul, IGBlueprint.Lib.norm_cis, one_mul]

theorem cis_neg_mul (c : ℝ) (z : ℂ) : cis (-c) * (cis c * z) = z := by
  rw [← mul_assoc, ← IGBlueprint.Lib.N21_1.cis_add, neg_add_cancel]
  simp [cis]

theorem cis_mul_neg (c : ℝ) (z : ℂ) : cis c * (cis (-c) * z) = z := by
  have h := cis_neg_mul (-c) z
  rwa [neg_neg] at h

theorem coverTip_shift {W : Angle} (hW : Continuous W) {t : ℝ≥0} (hg : diskGenerated W t) (c : ℝ)
    (hg' : diskGenerated (fun s => c + W s) t) :
    IGBlueprint.Lib.N23_1.radialCoverTip (fun s => c + W s) t =
      (c : ℂ) + IGBlueprint.Lib.N23_1.radialCoverTip W t := by
  have hW' : Continuous (fun s => c + W s) := continuous_const.add hW
  obtain ⟨hc1, h01, he1⟩ := IGBlueprint.Lib.N23_1.radialCoverLog_spec hW hg
  obtain ⟨hc2, h02, he2⟩ := IGBlueprint.Lib.N23_1.radialCoverLog_spec hW' hg'
  set L1 := IGBlueprint.Lib.N23_1.radialCoverLog W t with hL1
  set L2 := IGBlueprint.Lib.N23_1.radialCoverLog (fun s => c + W s) t with hL2
  have hcl : closure D = Metric.closedBall (0 : ℂ) 1 := by rw [D, closure_ball _ one_ne_zero]
  have hmem : ∀ z ∈ closure D, cis (-c) * z ∈ closure D := by
    intro z hz
    rw [hcl, mem_closedBall_zero_iff] at hz ⊢
    rwa [norm_cis_mul']
  have h0 : (0 : ℂ) ∈ closure D := by rw [hcl]; simp
  have hexp : ∀ z ∈ closure D, Complex.exp (L2 z - L1 (cis (-c) * z)) = 1 := by
    intro z hz
    have heq : Complex.exp (L2 z) = Complex.exp (L1 (cis (-c) * z)) := by
      by_cases h : z = 0
      · subst h
        rw [mul_zero, h02, h01]
      · have hw : cis (-c) * z ≠ 0 := by
          intro h'
          apply h
          have := congrArg (fun u => cis c * u) h'
          simpa [cis_mul_neg] using this
        rw [he2 z hz, he1 _ (hmem z hz), ite_eq_right h, ite_eq_right hw]
        have hr := IGBlueprint.Lib.N23_1.radialInv_rotate_closed hW hg c hg' (hmem z hz)
        rw [cis_mul_neg] at hr
        rw [hr]
        have hc : cis c ≠ 0 := by
          intro h'
          have := IGBlueprint.Lib.norm_cis c
          rw [h'] at this
          simp at this
        have hz' : z = cis c * (cis (-c) * z) := (cis_mul_neg c z).symm
        conv_lhs => arg 2; rw [hz']
        exact mul_div_mul_left _ _ hc
    rw [Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
  have key : ∀ z ∈ closure D, L2 z = L1 (cis (-c) * z) := by
    intro z hz
    have hseg : ∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) * z ∈ closure D := by
      intro x hx
      rw [hcl, mem_closedBall_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact mul_le_one₀ hx.2 (norm_nonneg _) hz
    set f : ℝ → ℝ := fun x => (L2 ((x : ℂ) * z) - L1 (cis (-c) * ((x : ℂ) * z))).im with hf
    have hfc : ContinuousOn f (Icc (0 : ℝ) 1) := by
      have hm : Continuous fun x : ℝ => (x : ℂ) * z := Complex.continuous_ofReal.mul continuous_const
      refine Complex.continuous_im.comp_continuousOn (ContinuousOn.sub ?_ ?_)
      · exact hc2.comp hm.continuousOn hseg
      · exact hc1.comp (continuous_const.mul hm).continuousOn fun x hx => hmem _ (hseg x hx)
    have hf0 : f 0 = 0 := by
      simp only [hf, Complex.ofReal_zero, zero_mul, mul_zero, h01, h02, sub_self, Complex.zero_im]
    have hint : ∀ x ∈ Icc (0 : ℝ) 1, ∃ n : ℤ,
        L2 ((x : ℂ) * z) - L1 (cis (-c) * ((x : ℂ) * z)) = n * (2 * π * Complex.I) := fun x hx =>
      Complex.exp_eq_one_iff.1 (hexp _ (hseg x hx))
    have him : ∀ n : ℤ, ((n : ℂ) * (2 * π * Complex.I)).im = n * (2 * π) := by
      intro n; simp [Complex.mul_im]
    obtain ⟨n, hn⟩ := hint 1 (by norm_num)
    have hn0 : n = 0 := by
      by_contra hne
      have hf1 : f 1 = n * (2 * π) := by simp only [hf]; rw [hn, him]
      have hπ := Real.pi_pos
      have hmid : ∃ x ∈ Icc (0 : ℝ) 1, f x = π ∨ f x = -π := by
        rcases lt_or_gt_of_ne hne with h | h
        · have h' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
          obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' zero_le_one hfc
            (show -π ∈ Icc (f 1) (f 0) by rw [hf0, hf1]; constructor <;> nlinarith)
          exact ⟨x, hx, Or.inr hfx⟩
        · have h' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
          obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc zero_le_one hfc
            (show π ∈ Icc (f 0) (f 1) by rw [hf0, hf1]; constructor <;> nlinarith)
          exact ⟨x, hx, Or.inl hfx⟩
      obtain ⟨x, hx, hfx⟩ := hmid
      obtain ⟨m, hm⟩ := hint x hx
      have hfm : f x = m * (2 * π) := by simp only [hf]; rw [hm, him]
      have h2 : (2 * m : ℝ) = 1 ∨ (2 * m : ℝ) = -1 := by
        rcases hfx with h | h
        · left
          have : (2 * (m : ℝ)) * π = 1 * π := by linarith [hfm.symm.trans h]
          exact mul_right_cancel₀ hπ.ne' this
        · right
          have : (2 * (m : ℝ)) * π = (-1) * π := by linarith [hfm.symm.trans h]
          exact mul_right_cancel₀ hπ.ne' this
      rcases h2 with h | h
      · have : 2 * m = 1 := by exact_mod_cast h
        omega
      · have : 2 * m = -1 := by exact_mod_cast h
        omega
    rw [hn0] at hn
    simp only [Complex.ofReal_one, one_mul, Int.cast_zero, zero_mul] at hn
    exact sub_eq_zero.1 hn
  have hcis : Complex.exp (Complex.I * ((c + W t : ℝ) : ℂ)) = cis c * Complex.exp (Complex.I * (W t : ℂ)) := by
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  have hmemW : cis c * Complex.exp (Complex.I * (W t : ℂ)) ∈ closure D := by
    rw [hcl, mem_closedBall_zero_iff, norm_cis_mul', mul_comm, Complex.norm_exp_ofReal_mul_I]
  unfold IGBlueprint.Lib.N23_1.radialCoverTip IGBlueprint.Lib.N23_1.radialCoverInv
  rw [← hL1, ← hL2, hcis, key _ hmemW, cis_neg_mul]
  push_cast; ring

/-! ### Two elementary estimates -/

/-- a point near a positive multiple of `cis θ` lies in the half plane of an angle near `θ` -/
theorem half_plane {v : ℂ} {ρ θ β R : ℝ} (hR : 0 < R) (hρ : 3 * R ≤ ρ) (hv : ‖v - ρ * cis θ‖ ≤ 2 * R)
    (hθ : |θ - β| ≤ 1 / 2) : 0 < (v * Complex.exp (-(β : ℂ) * Complex.I)).re := by
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ
  have hn : ‖Complex.exp (-(β : ℂ) * Complex.I)‖ = 1 := by
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have h1 : (((ρ : ℂ) * cis θ) * Complex.exp (-(β : ℂ) * Complex.I)).re = ρ * Real.cos (θ - β) := by
    have e : ((ρ : ℂ) * cis θ) * Complex.exp (-(β : ℂ) * Complex.I) =
        (ρ : ℂ) * Complex.exp (((θ - β : ℝ) : ℂ) * Complex.I) := by
      unfold cis
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have h2 : -(2 * R) ≤ ((v - ρ * cis θ) * Complex.exp (-(β : ℂ) * Complex.I)).re := by
    have h := (abs_le.1 (Complex.abs_re_le_norm ((v - ρ * cis θ) * Complex.exp (-(β : ℂ) * Complex.I)))).1
    rw [norm_mul, hn, mul_one] at h
    linarith
  have h3 : 7 / 8 ≤ Real.cos (θ - β) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := θ - β)
    have hs : (θ - β) ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
    linarith
  have e : v * Complex.exp (-(β : ℂ) * Complex.I) = ((ρ : ℂ) * cis θ) * Complex.exp (-(β : ℂ) * Complex.I) +
      (v - ρ * cis θ) * Complex.exp (-(β : ℂ) * Complex.I) := by ring
  rw [e, Complex.add_re, h1]
  nlinarith [mul_le_mul_of_nonneg_left h3 hρ0]

/-- the argument in the branch turns with the point -/
theorem argAt_turn {u : ℂ} {c β β' : ℝ} (hu : 0 < (u * Complex.exp (-(β : ℂ) * Complex.I)).re)
    (h : |c + β - β'| < 1 / 2) :
    IGBlueprint.Lib.N79_1RadialRay.argAt β' (cis c * u) = IGBlueprint.Lib.N79_1RadialRay.argAt β u + c := by
  unfold IGBlueprint.Lib.N79_1RadialRay.argAt
  set v := u * Complex.exp (-(β : ℂ) * Complex.I) with hv
  set d := c + β - β' with hd
  have hv0 : v ≠ 0 := by
    intro h0
    rw [h0] at hu
    simp at hu
  have e : cis c * u * Complex.exp (-(β' : ℂ) * Complex.I) = v * Complex.exp ((d : ℂ) * Complex.I) := by
    have key : cis c * Complex.exp (-(β' : ℂ) * Complex.I) =
        Complex.exp (-(β : ℂ) * Complex.I) * Complex.exp ((d : ℂ) * Complex.I) := by
      unfold cis
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [hd]; push_cast; ring
    rw [hv]
    linear_combination u * key
  have hav : |v.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hu)
  have hπ := Real.pi_gt_three
  have had : (Complex.exp ((d : ℂ) * Complex.I)).arg = d := by
    rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
    have := abs_lt.1 h
    constructor <;> linarith
  rw [e, Complex.arg_mul hv0 (Complex.exp_ne_zero _), had]
  · rw [hd]; ring
  · rw [had]
    have h1 := abs_lt.1 hav
    have h2 := abs_lt.1 h
    constructor <;> linarith

/-- a rational point near a given point -/
theorem exists_ratPoint_near (z : ℂ) {e : ℝ} (he : 0 < e) : ∃ x y : ℚ, ‖(x : ℂ) + (y : ℂ) * Complex.I - z‖ < e := by
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (show z.re - e / 2 < z.re + e / 2 by linarith)
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show z.im - e / 2 < z.im + e / 2 by linarith)
  refine ⟨x, y, lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_⟩
  have h1 : |(x : ℝ) - z.re| < e / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have h2 : |(y : ℝ) - z.im| < e / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  simp
  linarith

/-! ### The turn of the field and the chart -/

theorem strength_gapWord (p : PairParameters) (w x : ℝ) :
    (gapWord p w x).strength p.q = chi p.q + (2 + p.ρ) / (2 * Real.sqrt p.q) := by
  let : Unique (gapWord p w x).Idx := inferInstanceAs (Unique (Fin 1))
  unfold CircleWord.strength CircleWord.total
  rw [Fintype.sum_unique]
  rfl

/-- the old field is recovered from the turned one through the chart of the rotation -/
theorem pull_turn (c κ : ℝ) (V : Window) (hV : points V ⊆ D) (f : ℂ → ℝ) (hf : ∀ u ∈ points V, f u = -κ)
    (φ : DiskField) :
    pullAdd V (fun u => cis c * u) f (IGBlueprint.Lib.N35_3.rotField c κ φ) = restrictField V φ := by
  have hD : points dWin = D := IGBlueprint.Lib.N21_1Pair.points_diskWin
  have hVW : V ≤ dWin := by
    show points V ⊆ points dWin
    rw [hD]; exact hV
  have hmul : ∀ a : ℝ, Differentiable ℂ (fun u : ℂ => cis a * u) := fun a => differentiable_id.const_mul _
  have hinj : ∀ a : ℝ, Function.Injective (fun u : ℂ => cis a * u) := by
    intro a u v h
    have := congrArg (fun z => cis (-a) * z) h
    simpa [cis_neg_mul] using this
  have hmaps : ∀ (a : ℝ) (z : ℂ), z ∈ D → cis a * z ∈ D := by
    intro a z hz
    exact IGBlueprint.Lib.N35_3.rot_mem hz
  have hcg : pullAdd V (fun u => cis c * u) f (IGBlueprint.Lib.N35_3.rotField c κ φ) =
      pullAdd V (fun u => cis c * u) (fun _ => -κ) (IGBlueprint.Lib.N35_3.rotField c κ φ) := by
    apply IGBlueprint.Lib.N4_6FieldRead.pullAdd_congr_on
    · intro z _; rfl
    · intro z hz; exact hf z hz
  rw [hcg]
  unfold IGBlueprint.Lib.N35_3.rotField
  rw [IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (hmul (-c)).differentiableOn (hinj (-c)).injOn
    (fun z hz => by rw [hD] at hz ⊢; exact hmaps (-c) z hz) continuousOn_const (hmul c).differentiableOn
    (hinj c).injOn (fun z hz => by rw [hD]; exact hmaps c z (hV hz)) continuousOn_const,
    ← IGBlueprint.Lib.N21_2.pullAdd_id_restrict hVW]
  apply IGBlueprint.Lib.N4_6FieldRead.pullAdd_congr_on
  · intro z _
    exact cis_neg_mul c z
  · intro z _
    show κ + -κ = 0
    ring

/-- the deterministic hypotheses of `chart_ray` for the rotation by `c0` -/
def ChartData (c0 : ℝ) (c z c' : ℂ) (δ η ε δ' η' ε' β β' : ℝ) : Prop :=
  δ < η ∧ η < ε ∧ z ∈ Metric.ball c δ ∧ δ' < η' ∧ η' < ε' ∧ cis c0 * z ∈ Metric.ball c' δ' ∧
    (∀ u ∈ Metric.ball c ε, ‖u‖ < 1) ∧ Metric.ball c' ε' ⊆ (fun u => cis c0 * u) '' Metric.ball c δ ∧
    (∀ u ∈ Metric.ball c ε, 0 < (u * Complex.exp (-(β : ℂ) * Complex.I)).re) ∧
    (∀ u ∈ Metric.ball c ε, 0 < (cis c0 * u * Complex.exp (-(β' : ℂ) * Complex.I)).re)

theorem lift_rot (c0 : ℝ) (s : Set ℂ) : IGBlueprint.Lift s (fun u => cis c0 * u) (fun _ => c0) := by
  refine ⟨continuousOn_const, fun z _ => ?_⟩
  have h : deriv (fun u : ℂ => cis c0 * u) z = cis c0 := by
    simp
  rw [h]
  refine ⟨fun h0 => ?_, ?_⟩
  · have h1 := IGBlueprint.Lib.norm_cis c0
    rw [h0] at h1
    simp at h1
  · rw [IGBlueprint.Lib.norm_cis]
    simp

/-- the chart change of the rays by the rotation, for all rational data and the new field `φ'` -/
def ChartAll (k c0 s : ℝ) (Z : ℕ → ℂ) (φ' : Fld dWin) : Prop :=
    ∀ (n : ℕ) (xc yc xc' yc' δ η ε δ' η' ε' β β' : ℚ) (φ : DiskField),
      ChartData c0 ((xc : ℂ) + (yc : ℂ) * Complex.I) (Z n) ((xc' : ℂ) + (yc' : ℂ) * Complex.I)
        δ η ε δ' η' ε' β β' →
      restrictField (win (Metric.ball ((xc : ℂ) + (yc : ℂ) * Complex.I) (η : ℝ))) φ =
        pullAdd (win (Metric.ball ((xc : ℂ) + (yc : ℂ) * Complex.I) (η : ℝ))) (fun u => cis c0 * u)
          (IGBlueprint.Lib.N79_1RadialRay.correction k s β β' (fun u => cis c0 * u) (fun _ => c0)) φ' →
      ∃ R : ℝ → ℂ, ContinuousOn R unitInterval ∧
        IGBlueprint.Lib.N79_1RadialRay.ray k s β (win (Metric.ball ((xc : ℂ) + (yc : ℂ) * Complex.I) (δ : ℝ)))
          (win (Metric.ball ((xc : ℂ) + (yc : ℂ) * Complex.I) (η : ℝ)))
          (win (Metric.ball ((xc : ℂ) + (yc : ℂ) * Complex.I) (ε : ℝ))) (Z n) φ =
            (Curve.ofFun fun u => pt (R u)) ∧
        ∃ σ ∈ Ioc (0 : ℝ) 1, IGBlueprint.Lib.N79_1RadialRay.ray k s β'
          (win (Metric.ball ((xc' : ℂ) + (yc' : ℂ) * Complex.I) (δ' : ℝ)))
          (win (Metric.ball ((xc' : ℂ) + (yc' : ℂ) * Complex.I) (η' : ℝ)))
          (win (Metric.ball ((xc' : ℂ) + (yc' : ℂ) * Complex.I) (ε' : ℝ))) (cis c0 * Z n) φ' =
            Curve.ofFun fun u => pt (cis c0 * R (σ * u))

/-- the conclusion of `chart_ray` for the rotation, for all rational data at once -/
theorem chart_all {k : ℝ} (hk : flowing k) (hpg : PlaneGraph (.flow k 0 0)) (c0 s : ℝ) (Z : ℕ → ℂ)
    (M : ℂ → ℝ) (hM : Harmonic (points dWin) M) :
    ∀ᵐ φ' ∂gffLaw dWin M, ChartAll k c0 s Z φ' := by
  refine ae_all_iff.2 fun n => ae_all_iff.2 fun xc => ae_all_iff.2 fun yc => ae_all_iff.2 fun xc' =>
    ae_all_iff.2 fun yc' => ae_all_iff.2 fun δ => ae_all_iff.2 fun η => ae_all_iff.2 fun ε =>
    ae_all_iff.2 fun δ' => ae_all_iff.2 fun η' => ae_all_iff.2 fun ε' => ae_all_iff.2 fun β =>
    ae_all_iff.2 fun β' => ?_
  by_cases h : ChartData c0 ((xc : ℂ) + (yc : ℂ) * Complex.I) (Z n) ((xc' : ℂ) + (yc' : ℂ) * Complex.I)
      δ η ε δ' η' ε' β β'
  swap
  · exact ae_of_all _ fun _ φ h' => absurd h' h
  obtain ⟨h1, h2, hz, h1', h2', hz', hc1, hU', hβ, hβ'⟩ := h
  have hinj : Function.Injective (fun u : ℂ => cis c0 * u) := by
    intro u v h
    have := congrArg (fun z => cis (-c0) * z) h
    simpa [cis_neg_mul] using this
  have h := IGBlueprint.Lib.N79_1RadialRay.chart_ray hk hpg (fun u => cis c0 * u) (fun _ => c0)
    ((xc : ℂ) + (yc : ℂ) * Complex.I) (Z n) ((xc' : ℂ) + (yc' : ℂ) * Complex.I) δ η ε δ' η' ε' s β β'
    h1 h2 hz h1' h2' hz' hc1 (differentiable_id.const_mul _).differentiableOn hinj.injOn
    (fun u hu => by rw [norm_cis_mul']; exact hc1 u hu) hU' (lift_rot c0 _) hβ hβ' M hM
  filter_upwards [h] with φ' hf φ _ hr
  obtain ⟨R, hR, -, he, σ, hσ, he'⟩ := hf φ hr
  exact ⟨R, hR, he, σ, hσ, he'⟩

/-- a prefix of the turned curve, turned back, is a subarc of the old curve -/
theorem subarc_back {T R : ℝ → ℂ} {c0 σ : ℝ} (hT : Continuous T) (hR : ContinuousOn R unitInterval)
    (hσ : σ ∈ Ioc (0 : ℝ) 1)
    (h : (Curve.ofFun fun u => pt (cis c0 * T u)).subarc (Curve.ofFun fun u => pt (cis c0 * R (σ * u)))) :
    (Curve.ofFun fun u => pt (T u)).subarc (Curve.ofFun fun u => pt (R u)) := by
  have hc : cis (-c0) ≠ 0 := by
    intro h'
    have := IGBlueprint.Lib.norm_cis (-c0)
    rw [h'] at this
    simp at this
  set f : SphereMap := atInfinity (fun z => cis (-c0) * z) with hf
  have hfc : Continuous f := by
    have e : f = (Homeomorph.mulLeft₀ (cis (-c0)) hc).onePointCongr := by
      funext z
      rfl
    rw [e]
    exact Homeomorph.continuous _
  have hfpt : ∀ z, f (pt z) = pt (cis (-c0) * z) := fun _ => rfl
  have hmem : MapsTo (fun u : ℝ => σ * u) unitInterval unitInterval := fun u hu =>
    ⟨mul_nonneg hσ.1.le hu.1, mul_le_one₀ hσ.2 hu.1 hu.2⟩
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hF1 : ContinuousOn (fun u => pt (cis c0 * T u)) unitInterval :=
    (hpt.comp (continuous_const.mul hT)).continuousOn
  have hF2 : ContinuousOn (fun u => pt (cis c0 * R (σ * u))) unitInterval :=
    hpt.comp_continuousOn (continuousOn_const.mul (hR.comp (continuous_const_mul σ).continuousOn hmem))
  have h' := IGBlueprint.Lib.N60_1Fin.subarc_map h (f := f) hfc.continuousOn
  rw [IGBlueprint.Lib.N62_7Fin.map_ofFun hF1 (hfc.comp_continuousOn hF1),
    IGBlueprint.Lib.N62_7Fin.map_ofFun hF2 (hfc.comp_continuousOn hF2)] at h'
  simp only [hfpt, cis_neg_mul] at h'
  refine IGBlueprint.Lib.N63_1Fin.subarc_trans h' ?_
  have hF : ContinuousOn (fun u => pt (R u)) unitInterval := hpt.comp_continuousOn hR
  have hw := IGBlueprint.Lib.N79_1SubarcKit.ofFun_window_subarc hF (α := 0) (β := σ) le_rfl hσ.1.le hσ.2
  simpa only [sub_zero, zero_add] using hw

/-! ### The rays turn with the pair -/

theorem ray_turn (p : PairParameters) (hp : p.good) (hpg : PlaneGraph (.flow p.q 0 0))
    (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) : RayTurn p L := by
  intro w w' x hx H Ω hΩ hsub Z hZ
  have hq : 0 < p.q := hp.1.1
  have hx' : x ∈ Icc 0 (2 * π) := Ioo_subset_Icc_self hx
  set c0 := w - w' with hc0
  set s := chi p.q + (2 + p.ρ) / (2 * Real.sqrt p.q) with hs
  have hsw : ∀ v, (gapWord p v x).strength p.q = s := fun v => strength_gapWord p v x
  -- the turned family
  set Ω' : Set ℂ := (fun u => cis (-c0) * u) ⁻¹' Ω with hΩ'
  set Z' : ℕ → ℂ := fun n => cis c0 * Z n with hZ'
  have hΩ'o : IsOpen Ω' := hΩ.preimage (continuous_const.mul continuous_id)
  have hsub' : Ω' ⊆ D \ {0} := by
    intro u hu
    have h := hsub hu
    refine ⟨mem_ball_zero_iff.2 ?_, fun h0 => h.2 ?_⟩
    · have h1 := mem_ball_zero_iff.1 h.1
      rwa [norm_cis_mul'] at h1
    · rw [mem_singleton_iff] at h0 ⊢
      rw [h0]
      exact mul_zero _
  have hZ'd : Ω' ⊆ closure (range Z' ∩ Ω') := by
    intro u hu
    have h := hZ hu
    have h' := map_mem_closure (f := fun v => cis c0 * v) (continuous_const.mul continuous_id) h
      (t := range Z' ∩ Ω') (by
        rintro v ⟨⟨n, rfl⟩, hv⟩
        refine ⟨⟨n, rfl⟩, ?_⟩
        show cis (-c0) * (cis c0 * Z n) ∈ Ω
        rwa [cis_neg_mul])
    rwa [cis_mul_neg] at h'
  have H' := H Ω' hΩ'o hsub' Z' hZ'd
  rw [hsw w] at H'
  -- the facts which hold almost surely
  have ha := gapWord_legal (p := p) (neg_two_lt_rho hp) hx' w
  have ha' := gapWord_legal (p := p) (neg_two_lt_rho hp) hx' w'
  have hP := (hL.2 (gapWord p w x) ha.1).1
  have hP' := (hL.2 (gapWord p w' x) ha'.1).1
  have hkt := kernel_turn (x := x) hp hL w w' hx'
  set M := (gapWord p w x).harmonic p.q (refC p) with hM
  have hMh : Harmonic (points dWin) M := by
    rw [IGBlueprint.Lib.N21_1Pair.points_diskWin]
    exact IGBlueprint.Lib.N21_1.harmonic_harmonic _ _ _
  have hch : ∀ᵐ y ∂L (gapWord p w' x), ChartAll p.q c0 s Z (turnTo p w w' x y).2 := by
    have h := chart_all (k := p.q) ⟨hq, hp.1.2⟩ hpg c0 s Z M hMh
    rw [← hP.2] at h
    have h1 := ae_of_ae_map measurable_snd.aemeasurable h
    rw [hkt] at h1
    exact ae_of_ae_map (measurable_turnTo p w w' x).aemeasurable h1
  have hg : ∀ᵐ y ∂L (gapWord p w' x), y.1 ∈ IGBlueprint.Lib.RadTransfer.Cont ∧
      IGBlueprint.Lib.N23_1Fin.AllGen y.1.W := by
    have h := ae_good_driver hq (0 / Real.sqrt p.q) ha'
    rw [← hP'.1] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hg' : ∀ᵐ y ∂L (gapWord p w' x), IGBlueprint.Lib.N23_1Fin.AllGen (turnTo p w w' x y).1.W := by
    have h := ae_good_driver hq (0 / Real.sqrt p.q) ha
    rw [← hP.1] at h
    have h1 := ae_of_ae_map measurable_fst.aemeasurable h
    rw [hkt] at h1
    exact (ae_of_ae_map (measurable_turnTo p w w' x).aemeasurable h1).mono fun y hy => hy.2
  rw [hsw w']
  filter_upwards [H', hch, hg, hg'] with y hf hchy ⟨hcont, hA⟩ hA'
  set r := y.1 with hr
  have hW' : (turnTo p w w' x y).1.W = fun v => c0 + r.W v := by
    show (IGBlueprint.Lib.N35_3.turnRadial (gapWord p w x) (gapWord p w' x) (w - w') (fun i => i) r).W = _
    refine (congrArg (fun q : Radial => q.W) (IGBlueprint.Lib.N35_3.turnRadial_eq (gapWord p w x) (gapWord p w' x)
      (w - w') (fun i => i) (r := r) hcont)).trans ?_
    funext v
    exact add_comm _ _
  have hs0 : ∀ W : Angle, IGBlueprint.Lib.RadSew.shiftW W 0 = W := by
    intro W
    funext v
    simp [IGBlueprint.Lib.RadSew.shiftW]
  have hWc : Continuous r.W := hA.cont
  have hgen : ∀ t, diskGenerated r.W t := fun t => by
    have h := hA.gen 0 t
    rwa [hs0] at h
  have htc : Continuous (radialTip r.W) := by
    have h := hA.tip 0
    rwa [hs0] at h
  have hgen' : ∀ t, diskGenerated (fun v => c0 + r.W v) t := fun t => by
    have h := hA'.gen 0 t
    rwa [hs0, hW'] at h
  have htip' : ∀ v, radialTip (fun u => c0 + r.W u) v = cis c0 * radialTip r.W v := fun v =>
    IGBlueprint.Lib.N20_1.radialTip_rotate hWc (hgen v) c0 (hgen' v)
  intro t ht htip N hN e he
  set τ := radialTip r.W t with hτ
  have hτ0 : τ ≠ 0 := fun h => (hsub htip).2 h
  obtain ⟨R1, hR1, hball1⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (hΩ.mem_nhds htip))
  set R0 := min R1 (‖τ‖ / 4) with hR0
  have hR00 : 0 < R0 := lt_min hR1 (div_pos (norm_pos_iff.2 hτ0) (by norm_num))
  have hR01 : R0 ≤ R1 := min_le_left _ _
  have hR0τ : 4 * R0 ≤ ‖τ‖ := by
    have := min_le_right R1 (‖τ‖ / 4)
    rw [← hR0] at this
    linarith
  obtain ⟨d1, hd1, hcd⟩ := Metric.continuous_iff.1 htc t (R0 / 4) (by positivity)
  set e' := min (e / 2) (min d1 (1 / 4)) with he'
  have he'0 : 0 < e' := lt_min (by linarith) (lt_min hd1 (by norm_num))
  have he'e : e' ≤ e / 2 := min_le_left _ _
  have he'd : e' ≤ d1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have he'4 : e' ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have htΩ' : radialTip (turnTo p w w' x y).1.W t ∈ Ω' := by
    rw [hW', htip']
    show cis (-c0) * (cis c0 * τ) ∈ Ω
    rwa [cis_neg_mul]
  have hN' : Metric.ball (cis c0 * τ) (R0 / 4) ∈ 𝓝 (radialTip (turnTo p w w' x y).1.W t) := by
    rw [hW', htip']
    exact Metric.ball_mem_nhds _ (by positivity)
  obtain ⟨n, c', δ', η', ε', β', a, b, hc', hδη', hηε', hball', hZn', ha0, hat, htb, hta, hbt, hβ't, -,
    hsubarc⟩ := hf t ht htΩ' _ hN' e' he'0
  obtain ⟨xc', yc', hc'e⟩ := hc'
  have hδ'0 : (0 : ℝ) < δ' := Metric.pos_of_mem_ball hZn'
  have hδη'r : (δ' : ℝ) < η' := by exact_mod_cast hδη'
  have hηε'r : (η' : ℝ) < ε' := by exact_mod_cast hηε'
  have hε'0 : (0 : ℝ) < ε' := by linarith
  have hc'near : ‖c' - cis c0 * τ‖ < R0 / 4 := by
    have h := (hball' (Metric.mem_ball_self hε'0)).1
    rwa [Metric.mem_ball, dist_eq_norm] at h
  have hε'R : (ε' : ℝ) ≤ R0 / 4 := by
    refine le_of_forall_lt fun v hv => ?_
    rcases le_or_gt v 0 with h0 | h0
    · exact lt_of_le_of_lt h0 (by positivity)
    have hn : ‖(v : ℂ)‖ = v := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    have h1 : c' + (v : ℂ) ∈ Metric.ball c' (ε' : ℝ) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hn]; exact hv
    have h2 : c' - (v : ℂ) ∈ Metric.ball c' (ε' : ℝ) := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hn]; exact hv
    have h3 := (hball' h1).1
    have h4 := (hball' h2).1
    rw [Metric.mem_ball] at h3 h4
    have h5 := dist_triangle_right (c' + (v : ℂ)) (c' - (v : ℂ)) (cis c0 * τ)
    have h6 : dist (c' + (v : ℂ)) (c' - (v : ℂ)) = 2 * v := by
      rw [dist_eq_norm, show c' + (v : ℂ) - (c' - v) = 2 * (v : ℂ) by ring, norm_mul, hn]
      norm_num
    linarith
  obtain ⟨k, hk1, hk2⟩ := exists_rat_btwn (show R0 / 32 < R0 / 16 by linarith)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk1
  obtain ⟨xc, yc, hcn⟩ := exists_ratPoint_near (cis (-c0) * c') hk0
  set c : ℂ := (xc : ℂ) + (yc : ℂ) * Complex.I with hc
  have hiso : ∀ (a : ℝ) (u v : ℂ), ‖cis a * u - cis a * v‖ = ‖u - v‖ := fun a u v => by
    rw [← mul_sub, norm_cis_mul']
  have hcc' : ‖cis c0 * c - c'‖ < k := by
    have h := hiso c0 c (cis (-c0) * c')
    rw [cis_mul_neg] at h
    rw [h]; exact hcn
  have hZn : Z n ∈ Metric.ball c ((ε' + 2 * k : ℚ) : ℝ) := by
    rw [Metric.mem_ball, dist_eq_norm, ← hiso c0]
    have h1 := norm_sub_le_norm_sub_add_norm_sub (cis c0 * Z n) c' (cis c0 * c)
    have h2 : ‖cis c0 * Z n - c'‖ < δ' := by rwa [Metric.mem_ball, dist_eq_norm] at hZn'
    have h3 : ‖c' - cis c0 * c‖ < k := by rwa [norm_sub_rev]
    push_cast
    linarith
  have hcover : Metric.ball c' (ε' : ℝ) ⊆ (fun u => cis c0 * u) '' Metric.ball c ((ε' + 2 * k : ℚ) : ℝ) := by
    intro v hv
    refine ⟨cis (-c0) * v, ?_, cis_mul_neg c0 v⟩
    rw [Metric.mem_ball, dist_eq_norm, ← hiso c0, cis_mul_neg]
    have h1 := norm_sub_le_norm_sub_add_norm_sub v c' (cis c0 * c)
    have h2 : ‖v - c'‖ < ε' := by rwa [Metric.mem_ball, dist_eq_norm] at hv
    have h3 : ‖c' - cis c0 * c‖ < k := by rwa [norm_sub_rev]
    push_cast
    linarith
  have hnear : ∀ u ∈ Metric.ball c ((ε' + 4 * k : ℚ) : ℝ), ‖u - τ‖ < 13 * R0 / 16 := by
    intro u hu
    rw [Metric.mem_ball, dist_eq_norm] at hu
    push_cast at hu
    have h1 := norm_sub_le_norm_sub_add_norm_sub u c τ
    have h2 : ‖c - τ‖ < k + R0 / 4 := by
      rw [← hiso c0]
      have h3 := norm_sub_le_norm_sub_add_norm_sub (cis c0 * c) c' (cis c0 * τ)
      linarith
    linarith
  have hsubset : Metric.ball c ((ε' + 4 * k : ℚ) : ℝ) ⊆ N ∩ Ω := fun u hu => hball1 (by
    rw [Metric.mem_ball, dist_eq_norm]
    have := hnear u hu
    linarith)
  -- the time `a`
  have ha1 : 0 ≤ a := ha0.le
  have hda : dist a.toNNReal t < d1 := by
    rw [NNReal.dist_eq, Real.coe_toNNReal a ha1, abs_lt]
    constructor <;> linarith
  set τa := radialTip r.W a.toNNReal with hτa
  have hτad : ‖τa - τ‖ < R0 / 4 := by
    have := hcd a.toNNReal hda
    rwa [dist_eq_norm] at this
  have hτan : 3 * R0 ≤ ‖τa‖ := by
    have := norm_sub_norm_le τ τa
    rw [norm_sub_rev] at this
    linarith
  set θ := (IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal).re with hθ
  have hθ' : (IGBlueprint.Lib.N23_1.radialCoverTip (turnTo p w w' x y).1.W a.toNNReal).re = c0 + θ := by
    rw [hW', coverTip_shift hWc (hgen _) c0 (hgen' _), Complex.add_re, Complex.ofReal_re]
  have hpolar : τa = (‖τa‖ : ℂ) * cis θ := by
    have h := IGBlueprint.Lib.N23_1.radialCoverTip_exp hWc (hgen a.toNNReal)
    have e1 : Complex.exp (Complex.I * IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal) =
        (Real.exp (-(IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal).im) : ℂ) * cis θ := by
      unfold cis
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      conv_lhs => rw [← Complex.re_add_im (IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal)]
      rw [← hθ]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [e1, ← hτa] at h
    have e2 : ‖τa‖ = Real.exp (-(IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal).im) := by
      rw [← h, norm_mul, IGBlueprint.Lib.norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
    rw [e2]
    exact h.symm
  rw [hθ'] at hβ't
  have hβ'θ : |β' - c0 - θ| < e' := by
    have e1 : (β' : ℝ) - c0 - θ = β' - (c0 + θ) := by ring
    rw [e1]; exact hβ't
  obtain ⟨β, hβ1, hβ2⟩ := exists_rat_btwn
    (show (β' : ℝ) - c0 - min (e / 2) (1 / 4) < β' - c0 + min (e / 2) (1 / 4) by
      have : 0 < min (e / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
      linarith)
  have hββ' : |(β : ℝ) - (β' - c0)| < min (e / 2) (1 / 4) := abs_lt.2 ⟨by linarith, by linarith⟩
  have hβθ : |(β : ℝ) - θ| < min (e / 2) (1 / 4) + e' := by
    have h := abs_sub_le (β : ℝ) (β' - c0) θ
    linarith
  have hβe : |(β : ℝ) - θ| < e := by
    have := min_le_left (e / 2) (1 / 4 : ℝ)
    linarith
  have hturn : |c0 + β - β'| < 1 / 2 := by
    have e1 : c0 + (β : ℝ) - β' = β - (β' - c0) := by ring
    rw [e1]
    have := min_le_right (e / 2) (1 / 4 : ℝ)
    linarith
  have hfar : ∀ u ∈ Metric.ball c ((ε' + 4 * k : ℚ) : ℝ), ‖u - (‖τa‖ : ℂ) * cis θ‖ ≤ 2 * R0 := by
    intro u hu
    rw [← hpolar]
    have h1 := norm_sub_le_norm_sub_add_norm_sub u τ τa
    rw [norm_sub_rev τ] at h1
    have := hnear u hu
    linarith
  have hhalf : ∀ u ∈ Metric.ball c ((ε' + 4 * k : ℚ) : ℝ), 0 < (u * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re := by
    intro u hu
    refine half_plane hR00 hτan (hfar u hu) ?_
    rw [abs_sub_comm]
    have := min_le_right (e / 2) (1 / 4 : ℝ)
    linarith
  have hhalf' : ∀ u ∈ Metric.ball c ((ε' + 4 * k : ℚ) : ℝ),
      0 < (cis c0 * u * Complex.exp (-((β' : ℝ) : ℂ) * Complex.I)).re := by
    intro u hu
    refine half_plane (ρ := ‖τa‖) (θ := c0 + θ) hR00 hτan ?_ ?_
    · have e1 : (‖τa‖ : ℂ) * cis (c0 + θ) = cis c0 * ((‖τa‖ : ℂ) * cis θ) := by
        rw [IGBlueprint.Lib.N21_1.cis_add]; ring
      rw [e1, hiso]
      exact hfar u hu
    · rw [abs_sub_comm]
      linarith
  have h12 : ((ε' + 2 * k : ℚ) : ℝ) < ((ε' + 3 * k : ℚ) : ℝ) := by push_cast; linarith
  have h23 : ((ε' + 3 * k : ℚ) : ℝ) < ((ε' + 4 * k : ℚ) : ℝ) := by push_cast; linarith
  have hD : ∀ u ∈ Metric.ball c ((ε' + 4 * k : ℚ) : ℝ), ‖u‖ < 1 := fun u hu =>
    mem_ball_zero_iff.1 (hsub (hsubset hu).2).1
  have hdata : ChartData c0 c (Z n) c' (ε' + 2 * k : ℚ) (ε' + 3 * k : ℚ) (ε' + 4 * k : ℚ) δ' η' ε' β β' :=
    ⟨h12, h23, hZn, hδη'r, hηε'r, hZn', hD, hcover, hhalf, hhalf'⟩
  have hsub3 : Metric.ball c ((ε' + 3 * k : ℚ) : ℝ) ⊆ Metric.ball c ((ε' + 4 * k : ℚ) : ℝ) :=
    Metric.ball_subset_ball h23.le
  set V := win (Metric.ball c ((ε' + 3 * k : ℚ) : ℝ)) with hV
  have hpV : points V = Metric.ball c ((ε' + 3 * k : ℚ) : ℝ) := Metric.isOpen_ball.interior_eq
  have hrel : restrictField V y.2 = pullAdd V (fun u => cis c0 * u)
      (IGBlueprint.Lib.N79_1RadialRay.correction p.q s β β' (fun u => cis c0 * u) (fun _ => c0))
      (turnTo p w w' x y).2 := by
    refine (pull_turn c0 (-(w - w') * (2 + p.ρ) / (2 * Real.sqrt p.q)) V ?_ _ ?_ y.2).symm
    · rw [hpV]
      exact fun u hu => mem_ball_zero_iff.2 (hD u (hsub3 hu))
    · intro u hu
      rw [hpV] at hu
      unfold IGBlueprint.Lib.N79_1RadialRay.correction
      rw [argAt_turn (hhalf u (hsub3 hu)) hturn, hs, ← hc0]
      ring
  have hch1 := hchy n xc yc xc' yc' (ε' + 2 * k) (ε' + 3 * k) (ε' + 4 * k) δ' η' ε' β β' y.2
  rw [← hc, ← hc'e] at hch1
  obtain ⟨R, hR, he1, σ, hσ, he2⟩ := hch1 hdata hrel
  refine ⟨n, c, ε' + 2 * k, ε' + 3 * k, ε' + 4 * k, β, a, b, ⟨xc, yc, hc⟩, ?_, ?_, hsubset, hZn, ha0, hat, htb,
    by linarith, by linarith, hβe, hhalf, ?_⟩
  · exact_mod_cast h12
  · exact_mod_cast h23
  · have e1 : diskRay p s β (win (Metric.ball c ((ε' + 2 * k : ℚ) : ℝ))) V
        (win (Metric.ball c ((ε' + 4 * k : ℚ) : ℝ))) (Z n) y.2 = Curve.ofFun fun u => pt (R u) := he1
    have e2 : diskRay p s β' (win (Metric.ball c' δ')) (win (Metric.ball c' η')) (win (Metric.ball c' ε')) (Z' n)
        (turnTo p w w' x y).2 = Curve.ofFun fun u => pt (cis c0 * R (σ * u)) := he2
    have e3 : (fun u => pt (radialTip (turnTo p w w' x y).1.W (a + (b - a) * u).toNNReal)) =
        fun u => pt (cis c0 * radialTip r.W (a + (b - a) * u).toNNReal) := by
      funext u
      rw [hW', htip']
    rw [e2, e3] at hsubarc
    rw [e1]
    refine subarc_back (T := fun u => radialTip r.W (a + (b - a) * u).toNNReal) ?_ hR hσ hsubarc
    exact htc.comp (continuous_real_toNNReal.comp (by fun_prop))

end IGBlueprint.QLines


end
end File_RayTurn
