import IGBlueprint.Lib.N76_5Clock
import IGBlueprint.Lib.N76_5Glue
import IGBlueprint.Lib.N17_2Window

/-! The future of an overlap loop as a system of closed discs hung on one curve: the loop, then the
seam from the meeting time on. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N76_5Tail

open IGBlueprint IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N76_4Rigid (disc edge sgn bdry_cases pt_closure_half pole_closure_half)
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

variable {γ : ℝ} {D : BeadSequence} {A : Curve} {n₀ : ℕ} {x₀ : ℝ} {xs : Side → ℝ}

/-! ### The order of the shore times -/

theorem sgn_sgn (s : Side) (x : ℝ) : sgn s (sgn s x) = x := by
  unfold N76_4Rigid.sgn
  split <;> simp

/-- The time at which the meeting point is visited. -/
abbrev tmeet (M : Maps D A) (n₀ : ℕ) (xs : Side → ℝ) : ℝ := M.u n₀ .left (xs .left)

theorem tmeet_eq (C : Chain γ D A) (M : Maps D A) (h : Meet γ D n₀ x₀ xs) (s : Side) :
    M.u n₀ s (xs s) = tmeet M n₀ xs := by
  have h01 : ∀ s, M.u n₀ s (xs s) ∈ Ico (0:ℝ) 1 :=
    fun s => ⟨(u_mem01 M _ _ _).1.le, (u_mem01 M _ _ _).2⟩
  refine (clk_mono C).injOn (h01 _) (h01 _) ?_
  rw [clk_at C M, clk_at C M, ← h.eq, ← h.eq]

theorem clk_tmeet (C : Chain γ D A) (M : Maps D A) (h : Meet γ D n₀ x₀ xs) :
    clk γ D (tmeet M n₀ xs) = x₀ := by
  rw [clk_at C M, ← h.eq]

theorem u_later (C : Chain γ D A) (M : Maps D A) {n k : ℕ} (hnk : (D n).1 < (D k).1)
    (s : Side) (x y : ℝ) : M.u n s x < M.u k s y := by
  have h := C.seam.2.2.1.2 n k (C.pos n) (C.pos k) hnk s (sgn s x) (sgn s y)
  rwa [M.bank, M.bank, sgn_sgn, sgn_sgn] at h

theorem b_le_a (C : Chain γ D A) (M : Maps D A) {n k : ℕ} (hnk : (D n).1 < (D k).1)
    (s : Side) : M.b n s ≤ M.a k s := by
  by_contra h
  rw [not_le] at h
  obtain ⟨q, hq1, hq2⟩ := exists_between (lt_min h (M.lt k s).2.1)
  obtain ⟨p, hp1, hp2⟩ := exists_between (max_lt (hq2.trans_le (min_le_left _ _)) (M.lt n s).2.1)
  have hp : p ∈ range (M.u n s) := by
    rw [M.urange]; exact ⟨(le_max_right _ _).trans_lt hp1, hp2⟩
  have hq : q ∈ range (M.u k s) := by
    rw [M.urange]; exact ⟨hq1, hq2.trans_le (min_le_right _ _)⟩
  obtain ⟨x, hx⟩ := hp
  obtain ⟨y, hy⟩ := hq
  have := u_later C M hnk s x y
  rw [hx, hy] at this
  exact lt_irrefl _ (this.trans ((le_max_left _ _).trans_lt hp1))

theorem tmeet_lt_a (C : Chain γ D A) (M : Maps D A) (h : Meet γ D n₀ x₀ xs) {k : ℕ}
    (hk : (D n₀).1 < (D k).1) (s : Side) : tmeet M n₀ xs < M.a k s := by
  have h1 : M.u n₀ s (xs s) < M.b n₀ s := (u_mem M _ _ _).2
  rw [tmeet_eq C M h s] at h1
  exact h1.trans_le (b_le_a C M hk s)

theorem tmeet_mem (M : Maps D A) : tmeet M n₀ xs ∈ Ioo (0:ℝ) 1 := u_mem01 M _ _ _

theorem finite_long (C : Chain γ D A) (M : Maps D A) (s : Side) {δ : ℝ} (hδ : 0 < δ) :
    {n | δ ≤ M.b n s - M.a n s}.Finite := by
  have hd : Pairwise (Function.onFun Disjoint fun n => Ioo (M.a n s) (M.b n s)) := by
    intro n k hnk
    rcases lt_or_gt_of_ne fun e => hnk (C.inj e) with h | h
    · exact disjoint_left.2 fun t ht ht' =>
        lt_irrefl t ((ht.2.trans_le (b_le_a C M h s)).trans ht'.1)
    · exact disjoint_left.2 fun t ht ht' =>
        lt_irrefl t ((ht'.2.trans_le (b_le_a C M h s)).trans ht.1)
  have h1 : ∑' n, volume (Ioo (M.a n s) (M.b n s)) ≤ volume (Ioo (0:ℝ) 1) := by
    rw [← measure_iUnion hd fun _ => measurableSet_Ioo]
    exact measure_mono (iUnion_subset fun n => Ioo_subset_Ioo (M.lt n s).1.le (M.lt n s).2.2.le)
  have h2 : ∑' n, volume (Ioo (M.a n s) (M.b n s)) ≠ ⊤ :=
    (h1.trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne
  refine (ENNReal.finite_const_le_of_tsum_ne_top h2
    (ε := ENNReal.ofReal δ) (by simpa using hδ)).subset fun n hn => ?_
  change ENNReal.ofReal δ ≤ volume (Ioo (M.a n s) (M.b n s))
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_le_ofReal hn

/-! ### The boundary values of a bead -/

theorem bdry_time (M : Maps D A) (n : ℕ) {q : Sph} (hq : q ∈ closure half) (hqh : q ∉ half) :
    ∃ s, ∃ τ ∈ Icc (M.a n s) (M.b n s), disc (M.F n) q = A.run τ := by
  have hmem : ∀ s x, M.u n s x ∈ Icc (M.a n s) (M.b n s) :=
    fun s x => Ioo_subset_Icc_self (u_mem M n s x)
  rcases bdry_cases hq hqh with rfl | ⟨x, rfl⟩
  · exact ⟨.right, _, right_mem_Icc.2 (M.lt n .right).2.1.le, M.atPole n⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have e : edge .left (Real.log (-x)) = x := by
      simp [N76_4Rigid.edge, N76_4Rigid.sgn, Real.exp_log (neg_pos.2 hx)]
    refine ⟨.left, _, hmem .left (Real.log (-x)), ?_⟩
    rw [← M.edge, e]
  · exact ⟨.left, _, left_mem_Icc.2 (M.lt n .left).2.1.le, by exact_mod_cast M.atZero n .left⟩
  · have e : edge .right (Real.log x) = x := by
      simp [N76_4Rigid.edge, N76_4Rigid.sgn, Real.exp_log hx]
    refine ⟨.right, _, hmem .right (Real.log x), ?_⟩
    rw [← M.edge, e]

theorem small_beads (C : Chain γ D A) (M : Maps D A) {ε : ℝ} (hε : 0 < ε) :
    {n | ∃ q ∈ closure half \ half, ∃ q' ∈ closure half \ half,
      ε ≤ dist (disc (M.F n) q) (disc (M.F n) q')}.Finite := by
  have hu : UniformContinuousOn A.run (Icc (0:ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (N17_2Window.continuous_run A).continuousOn
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 hu (ε / 4) (by positivity)
  refine ((finite_long C M .left hδ).union (finite_long C M .right hδ)).subset ?_
  rintro n ⟨q, hq, q', hq', hd⟩
  by_contra hn
  simp only [mem_union, mem_setOf_eq, not_or, not_le] at hn
  have near : ∀ r ∈ closure half \ half,
      dist (disc (M.F n) r) (disc (M.F n) (pt 0)) < ε / 4 := by
    intro r hr
    obtain ⟨s, τ, hτ, e⟩ := bdry_time M n hr.1 hr.2
    have hlen : M.b n s - M.a n s < δ := by
      cases s
      · exact hn.1
      · exact hn.2
    have h01 : ∀ t ∈ Icc (M.a n s) (M.b n s), t ∈ Icc (0:ℝ) 1 := fun t ht =>
      ⟨(M.lt n s).1.le.trans ht.1, ht.2.trans (M.lt n s).2.2.le⟩
    rw [e, M.atZero n s]
    refine hu τ (h01 _ hτ) _ (h01 _ (left_mem_Icc.2 (M.lt n s).2.1.le)) ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hτ.1)]
    linarith [hτ.2]
  have h1 := near q hq
  have h2 := near q' hq'
  have := dist_triangle_right (disc (M.F n) q) (disc (M.F n) q') (disc (M.F n) (pt 0))
  linarith

/-! ### The cut bead -/

/-- The logarithm of the radius of the crosscut at the angle `θ`. -/
def line (xs : Side → ℝ) (θ : ℝ) : ℝ := xs .right - θ / π * (xs .right - xs .left)

def angle (w : ℂ) : ℝ := Real.arccos (w.re / ‖w‖)

/-- The radial stretch which carries the unit half circle to the crosscut. -/
def stretch (xs : Side → ℝ) (w : ℂ) : ℂ := (Real.exp (line xs (angle w)) : ℂ) * w

def stretchS (xs : Side → ℝ) : Sph → Sph := OnePoint.map (stretch xs)

theorem stretchS_pt (w : ℂ) : stretchS xs (pt w) = pt (stretch xs w) := rfl

theorem stretchS_pole : stretchS xs pole = pole := rfl

def cutH : Set Sph := closure half ∩ (pt '' {w : ℂ | ‖w‖ < 1})ᶜ

def cutI : Set Sph := pt '' {w : ℂ | 0 < w.im ∧ 1 < ‖w‖}

theorem pt_injective : Function.Injective pt := fun _ _ h => OnePoint.coe_injective h

theorem isOpen_ptImage {V : Set ℂ} (hV : IsOpen V) : IsOpen (pt '' V) :=
  OnePoint.isOpen_image_coe.2 hV

theorem pt_mem_half {w : ℂ} : pt w ∈ half ↔ 0 < w.im := by
  change pt w ∈ pt '' QuantumZipper.H ↔ _
  rw [pt_injective.mem_set_image]
  rfl

theorem im_nonneg_of_closure {w : ℂ} (h : pt w ∈ closure half) : 0 ≤ w.im := by
  by_contra hw
  rw [not_le] at hw
  have ho : IsOpen (pt '' {z : ℂ | z.im < 0}) :=
    isOpen_ptImage (isOpen_lt Complex.continuous_im continuous_const)
  obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.1 h _ ho ⟨w, hw, rfl⟩
  obtain ⟨z, hz, rfl⟩ := hq1
  have h1 := pt_mem_half.1 hq2
  have h2 : z.im < 0 := hz
  linarith

theorem cutI_sub : cutI ⊆ cutH := by
  rintro _ ⟨w, ⟨h1, h2⟩, rfl⟩
  refine ⟨subset_closure (pt_mem_half.2 h1), ?_⟩
  rintro ⟨z, hz, e⟩
  rw [pt_injective e] at hz
  exact lt_irrefl _ (h2.trans hz)

theorem cutH_compact : IsCompact cutH :=
  (isClosed_closure.inter (isOpen_ptImage (isOpen_lt continuous_norm
    continuous_const)).isClosed_compl).isCompact

theorem cutH_cases {q : Sph} (h : q ∈ cutH) :
    q = pole ∨ ∃ w : ℂ, q = pt w ∧ 0 ≤ w.im ∧ 1 ≤ ‖w‖ := by
  by_cases hp : q = pole
  · exact Or.inl hp
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
  refine Or.inr ⟨w, rfl, im_nonneg_of_closure h.1, ?_⟩
  by_contra hw
  exact h.2 ⟨w, not_le.1 hw, rfl⟩

theorem angle_smul {c : ℝ} (hc : 0 < c) (w : ℂ) : angle ((c:ℂ) * w) = angle w := by
  unfold angle
  rw [norm_mul, Complex.norm_of_nonneg hc.le, Complex.re_ofReal_mul,
    mul_div_mul_left _ _ hc.ne']

theorem stretch_injective : Function.Injective (stretch xs) := by
  intro w w' h
  have ha : angle w = angle w' := by
    have := congrArg angle h
    unfold stretch at this
    rwa [angle_smul (Real.exp_pos _), angle_smul (Real.exp_pos _)] at this
  unfold stretch at h
  rw [ha] at h
  exact mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos _).ne') h

theorem stretch_im_pos {w : ℂ} (hw : 0 < w.im) : 0 < (stretch xs w).im := by
  rw [stretch, Complex.im_ofReal_mul]
  exact mul_pos (Real.exp_pos _) hw

theorem stretchS_closure {q : Sph} (hq : q ∈ cutH) : stretchS xs q ∈ closure half := by
  rcases cutH_cases hq with rfl | ⟨w, rfl, hw, -⟩
  · exact pole_closure_half
  refine pt_closure_half ?_
  rw [stretch, Complex.im_ofReal_mul]
  exact mul_nonneg (Real.exp_pos _).le hw

theorem continuousAt_stretch {w : ℂ} (hw : w ≠ 0) : ContinuousAt (stretch xs) w := by
  have ha : ContinuousAt angle w :=
    Real.continuous_arccos.continuousAt.comp
      (Complex.continuous_re.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.2 hw))
  have hl : Continuous (line xs) := by unfold line; fun_prop
  exact (Complex.continuous_ofReal.continuousAt.comp
    ((Real.continuous_exp.comp hl).continuousAt.comp ha)).mul continuousAt_id

theorem continuousAt_stretchS_pole : ContinuousAt (stretchS xs) pole := by
  refine OnePoint.continuousAt_infty'.2 ?_
  change Tendsto (fun w => pt (stretch xs w)) (coclosedCompact ℂ) (𝓝 pole)
  refine OnePoint.tendsto_coe_infty.comp ?_
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop,
    tendsto_comap_iff]
  have hm : ∀ θ ∈ Icc 0 π, min (xs .left) (xs .right) ≤ line xs θ := by
    intro θ hθ
    have h0 : 0 ≤ θ / π := div_nonneg hθ.1 Real.pi_pos.le
    have h1 : θ / π ≤ 1 := (div_le_one Real.pi_pos).2 hθ.2
    have e : line xs θ = (1 - θ / π) * xs .right + θ / π * xs .left := by unfold line; ring
    rw [e]
    have h2 := mul_le_mul_of_nonneg_left (min_le_right (xs .left) (xs .right)) (sub_nonneg.2 h1)
    have h3 := mul_le_mul_of_nonneg_left (min_le_left (xs .left) (xs .right)) h0
    linear_combination h2 + h3
  refine tendsto_atTop_mono (f := fun w : ℂ => Real.exp (min (xs .left) (xs .right)) * ‖w‖)
    (fun w => ?_) (tendsto_comap.const_mul_atTop (Real.exp_pos _))
  change _ ≤ ‖stretch xs w‖
  rw [stretch, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
    (hm _ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩)) (norm_nonneg _)

theorem continuousOn_stretchS : ContinuousOn (stretchS xs) cutH := by
  intro q hq
  refine ContinuousAt.continuousWithinAt ?_
  rcases cutH_cases hq with rfl | ⟨w, rfl, -, hw⟩
  · exact continuousAt_stretchS_pole
  refine OnePoint.continuousAt_coe.2 ?_
  exact OnePoint.continuous_coe.continuousAt.comp
    (continuousAt_stretch (norm_pos_iff.1 (one_pos.trans_le hw)))

theorem stretchS_half {q : Sph} (hq : q ∈ cutI) : stretchS xs q ∈ half := by
  obtain ⟨w, hw, rfl⟩ := hq
  exact pt_mem_half.2 (stretch_im_pos hw.1)

theorem stretchS_image :
    stretchS xs '' cutI = pt '' {v : ℂ | 0 < v.im ∧ Real.exp (line xs (angle v)) < ‖v‖} := by
  have key : ∀ w : ℂ, angle (stretch xs w) = angle w ∧
      ‖stretch xs w‖ = Real.exp (line xs (angle w)) * ‖w‖ := fun w =>
    ⟨angle_smul (Real.exp_pos _) w, by
      rw [stretch, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]⟩
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨stretch xs w, ⟨stretch_im_pos hw.1, ?_⟩, rfl⟩
    rw [(key w).1, (key w).2]
    exact lt_mul_of_one_lt_right (Real.exp_pos _) hw.2
  · rintro _ ⟨v, hv, rfl⟩
    set c := (Real.exp (line xs (angle v)))⁻¹ with hc
    have hc0 : 0 < c := inv_pos.2 (Real.exp_pos _)
    have e : stretch xs ((c:ℂ) * v) = v := by
      rw [stretch, angle_smul hc0, hc, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (Real.exp_pos _).ne', Complex.ofReal_one, one_mul]
    refine ⟨pt ((c:ℂ) * v), ⟨_, ⟨?_, ?_⟩, rfl⟩, by rw [stretchS_pt, e]⟩
    · rw [Complex.im_ofReal_mul]; exact mul_pos hc0 hv.1
    · rw [norm_mul, Complex.norm_of_nonneg hc0.le, hc, inv_mul_eq_div,
        one_lt_div (Real.exp_pos _)]
      exact hv.2

/-! ### The curve -/

/-- The point of the crosscut at the angle `θ`. -/
def loopPt (M : Maps D A) (n₀ : ℕ) (xs : Side → ℝ) (θ : ℝ) : Sph :=
  disc (M.F n₀) (stretchS xs (pt (Complex.exp ((max 0 (min θ π) : ℝ) * Complex.I))))

def futureCurve (M : Maps D A) (n₀ : ℕ) (xs : Side → ℝ) (s : unitInterval) : Sph :=
  if (s:ℝ) ≤ 1 / 2 then loopPt M n₀ xs (2 * π * s)
  else A.run (tmeet M n₀ xs + (2 * (s:ℝ) - 1) * (1 - tmeet M n₀ xs))

theorem angle_exp {θ : ℝ} (h : θ ∈ Icc 0 π) : angle (Complex.exp (θ * Complex.I)) = θ := by
  rw [angle, Complex.norm_exp_ofReal_mul_I, Complex.exp_ofReal_mul_I_re, div_one,
    Real.arccos_cos h.1 h.2]

theorem exp_mem_cutH {θ : ℝ} (h : θ ∈ Icc 0 π) : pt (Complex.exp (θ * Complex.I)) ∈ cutH := by
  refine ⟨pt_closure_half ?_, ?_⟩
  · rw [Complex.exp_ofReal_mul_I_im]; exact Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2
  · rintro ⟨z, hz, e⟩
    have hz' : ‖z‖ < 1 := hz
    rw [pt_injective e, Complex.norm_exp_ofReal_mul_I] at hz'
    exact lt_irrefl _ hz'

theorem clamp_mem (θ : ℝ) : max 0 (min θ π) ∈ Icc 0 π :=
  ⟨le_max_left _ _, max_le Real.pi_pos.le (min_le_right _ _)⟩

theorem clamp_eq {θ : ℝ} (h : θ ∈ Icc 0 π) : max 0 (min θ π) = θ := by
  rw [min_eq_left h.2, max_eq_right h.1]

theorem stretch_exp {θ : ℝ} (h : θ ∈ Icc 0 π) :
    stretch xs (Complex.exp (θ * Complex.I)) = Complex.exp (line xs θ + θ * Complex.I) := by
  rw [stretch, angle_exp h, Complex.ofReal_exp, ← Complex.exp_add]

theorem loopPt_zero (C : Chain γ D A) (M : Maps D A) (h : Meet γ D n₀ x₀ xs) :
    loopPt M n₀ xs 0 = A.run (tmeet M n₀ xs) := by
  have h0 : (0:ℝ) ∈ Icc 0 π := ⟨le_rfl, Real.pi_pos.le⟩
  have e : stretch xs (Complex.exp ((0:ℝ) * Complex.I)) = (edge .right (xs .right) : ℝ) := by
    rw [stretch_exp h0]
    simp [line, N76_4Rigid.edge, N76_4Rigid.sgn]
  rw [loopPt, clamp_eq h0, stretchS_pt, e, M.edge, tmeet_eq C M h]

theorem loopPt_pi (M : Maps D A) : loopPt M n₀ xs π = A.run (tmeet M n₀ xs) := by
  have h0 : π ∈ Icc 0 π := ⟨Real.pi_pos.le, le_rfl⟩
  have e : stretch xs (Complex.exp ((π:ℝ) * Complex.I)) = (edge .left (xs .left) : ℝ) := by
    rw [stretch_exp h0, Complex.exp_add, Complex.exp_pi_mul_I]
    simp [line, N76_4Rigid.edge, N76_4Rigid.sgn, Real.pi_ne_zero]
  rw [loopPt, clamp_eq h0, stretchS_pt, e, M.edge]

theorem continuous_loopPt (M : Maps D A) : Continuous (loopPt M n₀ xs) := by
  have hc : ContinuousOn (fun q => disc (M.F n₀) (stretchS xs q)) cutH :=
    (M.cont n₀).comp continuousOn_stretchS fun q hq => stretchS_closure hq
  refine hc.comp_continuous (OnePoint.continuous_coe.comp ?_) fun θ => exp_mem_cutH (clamp_mem θ)
  fun_prop

theorem continuous_futureCurve (C : Chain γ D A) (M : Maps D A) (h : Meet γ D n₀ x₀ xs) :
    Continuous (futureCurve M n₀ xs) := by
  refine Continuous.if_le ((continuous_loopPt M).comp (by fun_prop))
    ((N17_2Window.continuous_run A).comp (by fun_prop)) continuous_subtype_val continuous_const
    fun s hs => ?_
  rw [hs, show 2 * π * (1 / 2) = π by ring, loopPt_pi,
    show tmeet M n₀ xs + (2 * (1 / 2) - 1) * (1 - tmeet M n₀ xs) = tmeet M n₀ xs by ring]

/-- The curve takes every value of the seam from the meeting time on. -/
theorem run_mem_range (M : Maps D A) {τ : ℝ} (hτ : τ ∈ Icc (tmeet M n₀ xs) 1)
    (C : Chain γ D A) (h : Meet γ D n₀ x₀ xs) : A.run τ ∈ range (futureCurve M n₀ xs) := by
  have ht := (tmeet_mem (n₀ := n₀) (xs := xs) M)
  have h1 : 0 < 1 - tmeet M n₀ xs := by linarith [ht.2]
  set r := (τ - tmeet M n₀ xs) / (1 - tmeet M n₀ xs) with hr
  have hr0 : 0 ≤ r := div_nonneg (by linarith [hτ.1]) h1.le
  have hr1 : r ≤ 1 := (div_le_one h1).2 (by linarith [hτ.2])
  have e : tmeet M n₀ xs + r * (1 - tmeet M n₀ xs) = τ := by
    rw [hr, div_mul_cancel₀ _ h1.ne']; ring
  refine ⟨⟨(1 + r) / 2, by linarith, by linarith⟩, ?_⟩
  unfold futureCurve
  dsimp only
  by_cases hc : (1 + r) / 2 ≤ 1 / 2
  · have h0 : r = 0 := le_antisymm (by linarith) hr0
    rw [if_pos hc, h0, show 2 * π * ((1 + 0) / 2) = π by ring, loopPt_pi]
    rw [h0, zero_mul, add_zero] at e
    rw [e]
  · rw [if_neg hc, show 2 * ((1 + r) / 2) - 1 = r by ring, e]

theorem loop_mem_range (M : Maps D A) {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    loopPt M n₀ xs θ ∈ range (futureCurve M n₀ xs) := by
  have h2 : (0:ℝ) < 2 * π := by positivity
  have h3 : θ / (2 * π) ≤ 1 / 2 := by
    rw [div_le_iff₀ h2]; linarith [hθ.2]
  refine ⟨⟨θ / (2 * π), div_nonneg hθ.1 h2.le, h3.trans (by norm_num)⟩, ?_⟩
  unfold futureCurve
  rw [if_pos (by exact h3)]
  dsimp only
  rw [mul_div_cancel₀ _ h2.ne']

theorem futureCurve_cases (M : Maps D A) (s : unitInterval) :
    (∃ θ ∈ Icc 0 π, futureCurve M n₀ xs s = loopPt M n₀ xs θ) ∨
      futureCurve M n₀ xs s ∈ A.trace := by
  unfold futureCurve
  split_ifs with hs
  · refine Or.inl ⟨_, ⟨mul_nonneg (by positivity) s.2.1, ?_⟩, rfl⟩
    have := mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ 2 * π by positivity)
    linarith
  · refine Or.inr ⟨_, ?_, rfl⟩
    have ht := (tmeet_mem (n₀ := n₀) (xs := xs) M)
    have h1 : 0 ≤ 2 * (s:ℝ) - 1 := by linarith [not_le.1 hs]
    have h2 : 2 * (s:ℝ) - 1 ≤ 1 := by linarith [s.2.2]
    have h3 : 0 ≤ 1 - tmeet M n₀ xs := by linarith [ht.2]
    exact ⟨add_nonneg ht.1.le (mul_nonneg h1 h3),
      by linarith [mul_le_of_le_one_left h3 h2]⟩

/-! ### The disc system -/

/-- The beads from `n₀` on. -/
def lateSet (D : BeadSequence) (n₀ : ℕ) : Set ℕ := {n | (D n₀).1 ≤ (D n).1}

def famH (n₀ n : ℕ) : Set Sph := if n = n₀ then cutH else closure half

def famI (n₀ n : ℕ) : Set Sph := if n = n₀ then cutI else half

def famG (M : Maps D A) (n₀ : ℕ) (xs : Side → ℝ) (n : ℕ) : Sph → Sph :=
  if n = n₀ then fun q => disc (M.F n₀) (stretchS xs q) else disc (M.F n)

theorem famI_image (M : Maps D A) (n : ℕ) :
    famG M n₀ xs n '' famI n₀ n ⊆ (D n).2.openDisk := by
  unfold famG famI
  split
  · rename_i e
    subst e
    rintro _ ⟨q, hq, rfl⟩
    rw [← M.image]
    exact mem_image_of_mem _ (stretchS_half hq)
  · rw [M.image]

theorem late_lt (C : Chain γ D A) {n : ℕ} (hn : n ∈ lateSet D n₀) (h : n ≠ n₀) :
    (D n₀).1 < (D n).1 :=
  lt_of_le_of_ne hn fun e => h (C.inj e.symm)

theorem openDisk_sub (M : Maps D A) (n : ℕ) : (D n).2.openDisk ⊆ A.traceᶜ := by
  obtain ⟨z, -, e⟩ := M.comp n
  rw [e]
  exact connectedComponentIn_subset _ _

theorem openDisk_eq (C : Chain γ D A) (M : Maps D A) {n k : ℕ} {p : Sph}
    (hn : p ∈ (D n).2.openDisk) (hk : p ∈ (D k).2.openDisk) : n = k := by
  refine C.seam.2.2.1.1.injOn (C.pos n) (C.pos k) ?_
  obtain ⟨z, -, e⟩ := M.comp n
  obtain ⟨w, -, e'⟩ := M.comp k
  change (D n).2.openDisk = (D k).2.openDisk
  rw [e] at hn ⊢
  rw [e'] at hk ⊢
  rw [connectedComponentIn_eq hn, connectedComponentIn_eq hk]

theorem famI_open (M : Maps D A) (n : ℕ) : IsOpen (famG M n₀ xs n '' famI n₀ n) := by
  have key : ∀ (m : ℕ) (V : Set ℂ), IsOpen V → V ⊆ QuantumZipper.H →
      IsOpen (disc (M.F m) '' (pt '' V)) := by
    intro m V hV hVH
    set g : ℂ → ℂ := fun w => Complex.exp (value (M.F m (pt w))) with hg
    have e : disc (M.F m) '' (pt '' V) = pt '' (g '' V) := by
      rw [image_image, image_image]
      rfl
    have hH : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
    have hpre : IsPreconnected QuantumZipper.H :=
      (convex_halfSpace_im_gt 0).isPreconnected
    rw [e]
    refine isOpen_ptImage ?_
    rcases ((M.holo m).analyticOnNhd hH).is_constant_or_isOpen hpre with ⟨c, hc⟩ | ho
    · exfalso
      have h1 : Complex.I ∈ QuantumZipper.H := by change 0 < Complex.I.im; simp
      have h2 : 2 * Complex.I ∈ QuantumZipper.H := by change 0 < (2 * Complex.I).im; simp
      have h3 : disc (M.F m) (pt Complex.I) = disc (M.F m) (pt (2 * Complex.I)) := by
        change pt (g Complex.I) = pt (g (2 * Complex.I))
        rw [show g Complex.I = c from hc _ h1, show g (2 * Complex.I) = c from hc _ h2]
      have h4 := pt_injective (M.inj m (mem_image_of_mem _ h1) (mem_image_of_mem _ h2) h3)
      have := congrArg Complex.im h4
      simp at this
    · exact ho V hVH hV
  unfold famG famI
  split
  · have e : (fun q => disc (M.F n₀) (stretchS xs q)) '' cutI =
        disc (M.F n₀) '' (stretchS xs '' cutI) := (image_image _ _ _).symm
    rw [e, stretchS_image]
    refine key _ _ ?_ fun v hv => hv.1
    have h0 : IsOpen {v : ℂ | 0 < v.im} := isOpen_lt continuous_const Complex.continuous_im
    have hl : Continuous (line xs) := by unfold line; fun_prop
    have hc : ContinuousOn (fun v => ‖v‖ - Real.exp (line xs (angle v))) {v : ℂ | 0 < v.im} := by
      intro v hv
      have hv0 : v ≠ 0 := fun e => by
        have h : 0 < v.im := hv
        rw [e] at h
        simp at h
      have ha : ContinuousAt angle v :=
        Real.continuous_arccos.continuousAt.comp
          (Complex.continuous_re.continuousAt.div continuous_norm.continuousAt
            (norm_ne_zero_iff.2 hv0))
      exact (continuous_norm.continuousAt.sub
        ((Real.continuous_exp.comp hl).continuousAt.comp ha)).continuousWithinAt
    have := hc.isOpen_inter_preimage h0 (isOpen_Ioi (a := (0:ℝ)))
    convert this using 1
    ext v
    simp [sub_pos]
  · exact key n _ (isOpen_lt continuous_const Complex.continuous_im) subset_rfl

theorem future_discs (C : Chain γ D A) (M : Maps D A) (h : Meet γ D n₀ x₀ xs) :
    Discs (futureCurve M n₀ xs) (lateSet D n₀) (famH n₀) (famI n₀) (famG M n₀ xs) := by
  have hopen : ∀ n, famG M n₀ xs n '' famI n₀ n ⊆ (D n).2.openDisk := famI_image M
  refine ⟨continuous_futureCurve C M h, fun n _ => ?_, fun n _ => ?_, fun n _ => ?_,
    fun n _ => ?_, fun n hn q hq hqI => ?_, fun n _ q hq => ?_, fun n _ => famI_open M n,
    fun n _ k _ hne => ?_, fun ε hε => ?_⟩
  · unfold famH; split
    · exact cutH_compact
    · exact isClosed_closure.isCompact
  · unfold famH famI; split
    · exact cutI_sub
    · exact subset_closure
  · unfold famG famH; split
    · exact (M.cont _).comp continuousOn_stretchS fun q hq => stretchS_closure hq
    · exact M.cont _
  · unfold famG famI; split
    · intro q hq q' hq' e
      have e' := M.inj _ (stretchS_half hq) (stretchS_half hq') e
      obtain ⟨w, -, rfl⟩ := hq
      obtain ⟨w', -, rfl⟩ := hq'
      rw [stretch_injective (pt_injective e')]
    · exact M.inj _
  · by_cases e : n = n₀
    · subst e
      simp only [famH, famI, famG, if_true] at hq hqI ⊢
      have hmono : ∀ s y, xs s ≤ y → tmeet M n xs ≤ M.u n s y ∧ M.u n s y ≤ 1 := fun s y hy =>
        ⟨(tmeet_eq C M h s).symm.le.trans ((M.umono n s).monotone hy), (u_mem01 M n s y).2.le⟩
      have far : ∀ (s : Side) (w : ℝ), 1 ≤ |w| → edge s (Real.log |w|) = w →
          disc (M.F n) (stretchS xs (pt (w:ℂ))) = A.run (M.u n s (Real.log |w| + xs s)) →
          disc (M.F n) (stretchS xs (pt (w:ℂ))) ∈ range (futureCurve M n xs) := by
        intro s w hw _ e
        rw [e]
        have hy : xs s ≤ Real.log |w| + xs s := by linarith [Real.log_nonneg hw]
        exact run_mem_range M (hmono s _ hy) C h
      rcases cutH_cases hq with rfl | ⟨w, rfl, hw, hw1⟩
      · rw [stretchS_pole, M.atPole]
        refine run_mem_range M ⟨?_, (M.lt n .right).2.2.le⟩ C h
        have := (u_mem M n .right (xs .right)).2
        rw [tmeet_eq C M h] at this
        exact this.le
      rcases hw.eq_or_lt with him | him
      · have hwr : w = (w.re : ℂ) := Complex.ext rfl (by simp [← him])
        have hn1 : 1 ≤ |w.re| := by rwa [hwr, Complex.norm_real, Real.norm_eq_abs] at hw1
        rcases le_or_gt 0 w.re with hr | hr
        · have hr1 : 1 ≤ w.re := by rwa [abs_of_nonneg hr] at hn1
          have hang : angle (w.re : ℂ) = 0 := by
            rw [angle, Complex.ofReal_re, Complex.norm_of_nonneg hr,
              div_self (by linarith : w.re ≠ 0), Real.arccos_one]
          have es : stretch xs (w.re : ℂ) = (edge .right (Real.log w.re + xs .right) : ℝ) := by
            have : edge .right (Real.log w.re + xs .right) = Real.exp (xs .right) * w.re := by
              simp only [N76_4Rigid.edge, N76_4Rigid.sgn]
              rw [if_neg (by decide), Real.exp_add, Real.exp_log (by linarith), mul_comm]
            rw [this, stretch, hang]
            simp [line]
          have hy : xs .right ≤ Real.log w.re + xs .right := by linarith [Real.log_nonneg hr1]
          rw [hwr, stretchS_pt, es, M.edge]
          exact run_mem_range M (hmono .right _ hy) C h
        · have hr1 : 1 ≤ -w.re := by rwa [abs_of_neg hr] at hn1
          have hang : angle (w.re : ℂ) = π := by
            rw [angle, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hr,
              div_neg, div_self hr.ne, Real.arccos_neg_one]
          have es : stretch xs (w.re : ℂ) = (edge .left (Real.log (-w.re) + xs .left) : ℝ) := by
            have : edge .left (Real.log (-w.re) + xs .left) = Real.exp (xs .left) * w.re := by
              simp only [N76_4Rigid.edge, N76_4Rigid.sgn]
              rw [if_pos rfl, Real.exp_add, Real.exp_log (by linarith)]
              ring
            have el : line xs π = xs .left := by
              unfold line; rw [div_self Real.pi_ne_zero]; ring
            rw [this, stretch, hang, el, Complex.ofReal_mul]
          have hy : xs .left ≤ Real.log (-w.re) + xs .left := by linarith [Real.log_nonneg hr1]
          rw [hwr, stretchS_pt, es, M.edge]
          exact run_mem_range M (hmono .left _ hy) C h
      · have h1 : ‖w‖ = 1 := by
          refine le_antisymm ?_ hw1
          by_contra hlt
          exact hqI ⟨w, ⟨him, not_le.1 hlt⟩, rfl⟩
        have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [h1]; exact one_pos)
        have ha : angle w = Complex.arg w := by
          rw [angle, ← Complex.cos_arg hw0,
            Real.arccos_cos (Complex.arg_nonneg_iff.2 him.le) (Complex.arg_le_pi _)]
        have hmem : angle w ∈ Icc 0 π := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        have hw' : Complex.exp ((angle w : ℝ) * Complex.I) = w := by
          have := Complex.norm_mul_exp_arg_mul_I w
          rwa [h1, Complex.ofReal_one, one_mul, ← ha] at this
        have : disc (M.F n) (stretchS xs (pt w)) = loopPt M n xs (angle w) := by
          rw [loopPt, clamp_eq hmem, hw']
        rw [this]
        exact loop_mem_range M hmem
    · simp only [famH, famI, famG, if_neg e] at hq hqI ⊢
      obtain ⟨s, τ, hτ, et⟩ := bdry_time M n hq hqI
      rw [et]
      refine run_mem_range M ⟨?_, hτ.2.trans (M.lt n s).2.2.le⟩ C h
      exact (tmeet_lt_a C M h (late_lt C hn e) s).le.trans hτ.1
  · rintro ⟨u, hu⟩
    have hp : famG M n₀ xs n q ∈ (D n).2.openDisk := hopen n (mem_image_of_mem _ hq)
    rcases futureCurve_cases M u with ⟨θ, hθ, et⟩ | ht
    swap
    · exact openDisk_sub M n hp (hu ▸ ht)
    have hl : loopPt M n₀ xs θ = famG M n₀ xs n q := et.symm.trans hu
    rw [loopPt, clamp_eq hθ] at hl
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    rcases hsin.eq_or_lt with h0 | h0
    · have : loopPt M n₀ xs θ ∈ A.trace := by
        have h01 : θ = 0 ∨ θ = π := by
          by_contra hc
          rw [not_or] at hc
          exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ.1 (Ne.symm hc.1))
            (lt_of_le_of_ne hθ.2 hc.2)).ne h0
        have ht : A.run (tmeet M n₀ xs) ∈ A.trace :=
          ⟨_, ⟨(tmeet_mem M).1.le, (tmeet_mem M).2.le⟩, rfl⟩
        rcases h01 with e | e <;> rw [e]
        · rwa [loopPt_zero C M h]
        · rwa [loopPt_pi]
      rw [loopPt, clamp_eq hθ, hl] at this
      exact openDisk_sub M n hp this
    have hin : stretchS xs (pt (Complex.exp (θ * Complex.I))) ∈ half := by
      rw [stretchS_pt, pt_mem_half]
      refine stretch_im_pos ?_
      rwa [Complex.exp_ofReal_mul_I_im]
    have h1 : disc (M.F n₀) (stretchS xs (pt (Complex.exp (θ * Complex.I)))) ∈
        (D n₀).2.openDisk := by
      rw [← M.image]; exact mem_image_of_mem _ hin
    rw [hl] at h1
    have e := openDisk_eq C M hp h1
    subst e
    simp only [famI, if_true] at hq
    simp only [famG, if_true] at hl
    have h2 := M.inj _ hin (stretchS_half hq) hl
    obtain ⟨w, hw, rfl⟩ := hq
    have h3 := stretch_injective (pt_injective h2)
    have h4 := hw.2
    rw [← h3, Complex.norm_exp_ofReal_mul_I] at h4
    exact lt_irrefl _ h4
  · obtain ⟨p, hp1, hp2⟩ := hne
    exact openDisk_eq C M (hopen n hp1) (hopen k hp2)
  · refine ((finite_singleton n₀).union (small_beads C M hε)).subset fun n hn => ?_
    by_cases e : n = n₀
    · exact Or.inl e
    obtain ⟨-, q, hq, q', hq', hd⟩ := hn
    simp only [famH, famI, famG, if_neg e] at hq hq' hd
    exact Or.inr ⟨q, hq, q', hq', hd⟩

theorem Discs.reindex {α : unitInterval → Sph} {J J' : Set ℕ} {H I H' I' : ℕ → Set Sph}
    {G G' : ℕ → Sph → Sph} (P : Discs α J' H' I' G') {σ : ℕ → ℕ} (hσ : BijOn σ J J')
    (hH : ∀ n ∈ J, H n = H' (σ n)) (hI : ∀ n ∈ J, I n = I' (σ n))
    (hG : ∀ n ∈ J, G n = G' (σ n)) : Discs α J H I G := by
  have m := fun n (hn : n ∈ J) => hσ.mapsTo hn
  refine ⟨P.curve, fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, fun n hn => ?_,
    fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, fun n hn k hk h => ?_, fun ε hε => ?_⟩
  · rw [hH n hn]; exact P.comp _ (m n hn)
  · rw [hH n hn, hI n hn]; exact P.sub _ (m n hn)
  · rw [hH n hn, hG n hn]; exact P.cont _ (m n hn)
  · rw [hI n hn, hG n hn]; exact P.inj _ (m n hn)
  · rw [hH n hn, hI n hn, hG n hn]; exact P.bdry _ (m n hn)
  · rw [hI n hn, hG n hn]; exact P.off _ (m n hn)
  · rw [hI n hn, hG n hn]; exact P.opn _ (m n hn)
  · rw [hI n hn, hG n hn, hI k hk, hG k hk] at h
    exact hσ.injOn hn hk (P.dis _ (m n hn) _ (m k hk) h)
  · have hf := (P.small ε hε).preimage (f := σ) (hσ.injOn.mono
      (show σ ⁻¹' {n ∈ J' | ∃ q ∈ H' n \ I' n, ∃ q' ∈ H' n \ I' n, ε ≤ dist (G' n q) (G' n q')}
        ∩ J ⊆ J from inter_subset_right) |>.mono (s₁ := σ ⁻¹' {n ∈ J' | ∃ q ∈ H' n \ I' n,
          ∃ q' ∈ H' n \ I' n, ε ≤ dist (G' n q) (G' n q')} ∩ J) subset_rfl)
    refine (((P.small ε hε).subset (s := σ '' {n ∈ J | ∃ q ∈ H n \ I n, ∃ q' ∈ H n \ I n,
      ε ≤ dist (G n q) (G n q')}) ?_).of_finite_image (hσ.injOn.mono fun n hn => hn.1))
    rintro _ ⟨n, ⟨hn, q, hq, q', hq', hd⟩, rfl⟩
    rw [hH n hn, hI n hn] at hq hq'
    rw [hG n hn] at hd
    exact ⟨m n hn, q, hq, q', hq', hd⟩

end IGBlueprint.Lib.N76_5Tail
