import IGBlueprint.Lib.N76_5Discs

/-! The past of an overlap loop as a system of closed discs hung on one curve: the loop, then the
seam from the meeting time back to the start. Only the beads of a chosen set take part, so the
system serves both a finite chain of beads and an infinite one. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N76_5Tail.Init

open IGBlueprint IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N76_4Rigid (edge sgn bdry_cases pt_closure_half pole_closure_half)
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

variable {D : BeadSequence} {A : Curve} {K : Set ℕ} {n₀ : ℕ} {xs : Side → ℝ}

/-- What the beads of the set `K` have to satisfy: times are distinct, later beads have later shore
times, and two beads with a common point are one bead. -/
structure PastData (D : BeadSequence) {A : Curve} (M : Maps D A) (K : Set ℕ) : Prop where
  inj : InjOn (fun n => (D n).1) K
  later : ∀ n ∈ K, ∀ k ∈ K, (D n).1 < (D k).1 → ∀ s x y, M.u n s x < M.u k s y
  disj : ∀ n ∈ K, ∀ k ∈ K, ∀ p, p ∈ (D n).2.openDisk → p ∈ (D k).2.openDisk → n = k

/-- The meeting point of the loop is visited at the same time from both shores. -/
def Meets (M : Maps D A) (n₀ : ℕ) (xs : Side → ℝ) : Prop :=
  ∀ s, M.u n₀ s (xs s) = tmeet M n₀ xs

theorem b_le_a (M : Maps D A) (P : PastData D M K) {n k : ℕ} (hn : n ∈ K) (hk : k ∈ K)
    (hnk : (D n).1 < (D k).1) (s : Side) : M.b n s ≤ M.a k s := by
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
  have := P.later n hn k hk hnk s x y
  rw [hx, hy] at this
  exact lt_irrefl _ (this.trans ((le_max_left _ _).trans_lt hp1))

theorem finite_long (M : Maps D A) (P : PastData D M K) (s : Side) {δ : ℝ} (hδ : 0 < δ) :
    {n | n ∈ K ∧ δ ≤ M.b n s - M.a n s}.Finite := by
  classical
  set I : ℕ → Set ℝ := fun n => if n ∈ K then Ioo (M.a n s) (M.b n s) else ∅ with hI
  have hd : Pairwise (Function.onFun Disjoint I) := by
    intro n k hnk
    simp only [Function.onFun, hI]
    split_ifs with hn hk
    · rcases lt_or_gt_of_ne fun e => hnk (P.inj hn hk e) with h | h
      · exact disjoint_left.2 fun t ht ht' =>
          lt_irrefl t ((ht.2.trans_le (b_le_a M P hn hk h s)).trans ht'.1)
      · exact disjoint_left.2 fun t ht ht' =>
          lt_irrefl t ((ht'.2.trans_le (b_le_a M P hk hn h s)).trans ht.1)
    · exact disjoint_empty _
    · exact empty_disjoint _
    · exact empty_disjoint _
  have hm : ∀ n, MeasurableSet (I n) := fun n => by
    simp only [hI]; split_ifs
    exacts [measurableSet_Ioo, MeasurableSet.empty]
  have h1 : ∑' n, volume (I n) ≤ volume (Ioo (0:ℝ) 1) := by
    rw [← measure_iUnion hd hm]
    refine measure_mono (iUnion_subset fun n => ?_)
    simp only [hI]; split_ifs
    exacts [Ioo_subset_Ioo (M.lt n s).1.le (M.lt n s).2.2.le, empty_subset _]
  have h2 : ∑' n, volume (I n) ≠ ⊤ :=
    (h1.trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne
  refine (ENNReal.finite_const_le_of_tsum_ne_top h2
    (ε := ENNReal.ofReal δ) (by simpa using hδ)).subset fun n hn => ?_
  change ENNReal.ofReal δ ≤ volume (I n)
  simp only [hI, if_pos hn.1]
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_le_ofReal hn.2

theorem small_beads (M : Maps D A) (P : PastData D M K) {ε : ℝ} (hε : 0 < ε) :
    {n | n ∈ K ∧ ∃ q ∈ closure half \ half, ∃ q' ∈ closure half \ half,
      ε ≤ dist (N76_4Rigid.disc (M.F n) q) (N76_4Rigid.disc (M.F n) q')}.Finite := by
  have hu : UniformContinuousOn A.run (Icc (0:ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (N17_2Window.continuous_run A).continuousOn
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 hu (ε / 4) (by positivity)
  refine ((finite_long M P .left hδ).union (finite_long M P .right hδ)).subset ?_
  rintro n ⟨hK, q, hq, q', hq', hd⟩
  by_contra hn
  simp only [mem_union, mem_setOf_eq, not_or, not_and, not_le] at hn
  have near : ∀ r ∈ closure half \ half,
      dist (N76_4Rigid.disc (M.F n) r) (N76_4Rigid.disc (M.F n) (pt 0)) < ε / 4 := by
    intro r hr
    obtain ⟨s, τ, hτ, e⟩ := bdry_time M n hr.1 hr.2
    have hlen : M.b n s - M.a n s < δ := by
      cases s
      · exact hn.1 hK
      · exact hn.2 hK
    have h01 : ∀ t ∈ Icc (M.a n s) (M.b n s), t ∈ Icc (0:ℝ) 1 := fun t ht =>
      ⟨(M.lt n s).1.le.trans ht.1, ht.2.trans (M.lt n s).2.2.le⟩
    rw [e, M.atZero n s]
    refine hu τ (h01 _ hτ) _ (h01 _ (left_mem_Icc.2 (M.lt n s).2.1.le)) ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hτ.1)]
    linarith [hτ.2]
  have h1 := near q hq
  have h2 := near q' hq'
  have := dist_triangle_right (N76_4Rigid.disc (M.F n) q) (N76_4Rigid.disc (M.F n) q')
    (N76_4Rigid.disc (M.F n) (pt 0))
  linarith

/-! ### The inner part of the cut bead -/

def cutH' : Set Sph := closure half ∩ pt '' {w : ℂ | ‖w‖ ≤ 1}

def cutI' : Set Sph := pt '' {w : ℂ | 0 < w.im ∧ ‖w‖ < 1}

theorem cutI'_sub : cutI' ⊆ cutH' := by
  rintro _ ⟨w, ⟨h1, h2⟩, rfl⟩
  exact ⟨subset_closure (pt_mem_half.2 h1), w, h2.le, rfl⟩

theorem cutH'_sub_closure {q : Sph} (h : q ∈ cutH') : q ∈ closure half := h.1

theorem cutH'_compact : IsCompact cutH' := by
  have e : {w : ℂ | ‖w‖ ≤ 1} = closedBall 0 1 := by
    ext w; simp
  unfold cutH'
  rw [e]
  exact ((isCompact_closedBall (0:ℂ) 1).image OnePoint.continuous_coe).inter_left isClosed_closure

theorem cutH'_cases {q : Sph} (h : q ∈ cutH') : ∃ w : ℂ, q = pt w ∧ 0 ≤ w.im ∧ ‖w‖ ≤ 1 := by
  obtain ⟨h1, w, hw, rfl⟩ := h
  exact ⟨w, rfl, im_nonneg_of_closure h1, hw⟩

theorem continuousAt_stretch_zero : ContinuousAt (stretch xs) 0 := by
  have h0 : stretch xs 0 = 0 := by simp [stretch]
  unfold ContinuousAt
  rw [h0]
  refine squeeze_zero_norm
    (a := fun w : ℂ => Real.exp (max (xs .left) (xs .right)) * ‖w‖) (fun w => ?_) ?_
  · rw [stretch, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have h0 : 0 ≤ angle w / π := div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
    have h1 : angle w / π ≤ 1 := (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)
    have e : line xs (angle w) =
        (1 - angle w / π) * xs .right + angle w / π * xs .left := by unfold line; ring
    rw [e]
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (xs .left) (xs .right)) (sub_nonneg.2 h1)
    have h3 := mul_le_mul_of_nonneg_left (le_max_left (xs .left) (xs .right)) h0
    linear_combination h2 + h3
  · have : Tendsto (fun w : ℂ => Real.exp (max (xs .left) (xs .right)) * ‖w‖) (𝓝 0)
        (𝓝 (Real.exp (max (xs .left) (xs .right)) * ‖(0:ℂ)‖)) :=
      (continuous_const.mul continuous_norm).tendsto 0
    simpa using this

theorem continuousOn_stretchS' : ContinuousOn (stretchS xs) cutH' := by
  intro q hq
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨w, rfl, -, -⟩ := cutH'_cases hq
  refine OnePoint.continuousAt_coe.2 (OnePoint.continuous_coe.continuousAt.comp ?_)
  rcases eq_or_ne w 0 with rfl | hw
  · exact continuousAt_stretch_zero
  · exact continuousAt_stretch hw

theorem stretchS_closure' {q : Sph} (hq : q ∈ cutH') : stretchS xs q ∈ closure half := by
  obtain ⟨w, rfl, hw, -⟩ := cutH'_cases hq
  refine pt_closure_half ?_
  rw [stretch, Complex.im_ofReal_mul]
  exact mul_nonneg (Real.exp_pos _).le hw

theorem stretchS_half' {q : Sph} (hq : q ∈ cutI') : stretchS xs q ∈ half := by
  obtain ⟨w, hw, rfl⟩ := hq
  exact pt_mem_half.2 (stretch_im_pos hw.1)

theorem stretchS_image' :
    stretchS xs '' cutI' = pt '' {v : ℂ | 0 < v.im ∧ ‖v‖ < Real.exp (line xs (angle v))} := by
  have key : ∀ w : ℂ, angle (stretch xs w) = angle w ∧
      ‖stretch xs w‖ = Real.exp (line xs (angle w)) * ‖w‖ := fun w =>
    ⟨angle_smul (Real.exp_pos _) w, by
      rw [stretch, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]⟩
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨stretch xs w, ⟨stretch_im_pos hw.1, ?_⟩, rfl⟩
    rw [(key w).1, (key w).2]
    exact mul_lt_of_lt_one_right (Real.exp_pos _) hw.2
  · rintro _ ⟨v, hv, rfl⟩
    set c := (Real.exp (line xs (angle v)))⁻¹ with hc
    have hc0 : 0 < c := inv_pos.2 (Real.exp_pos _)
    have e : stretch xs ((c:ℂ) * v) = v := by
      rw [stretch, angle_smul hc0, hc, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (Real.exp_pos _).ne', Complex.ofReal_one, one_mul]
    refine ⟨pt ((c:ℂ) * v), ⟨_, ⟨?_, ?_⟩, rfl⟩, by rw [stretchS_pt, e]⟩
    · rw [Complex.im_ofReal_mul]; exact mul_pos hc0 hv.1
    · rw [norm_mul, Complex.norm_of_nonneg hc0.le, hc, inv_mul_eq_div,
        div_lt_one (Real.exp_pos _)]
      exact hv.2

/-! ### The curve -/

theorem loopPt_zero (M : Maps D A) (h : Meets M n₀ xs) :
    loopPt M n₀ xs 0 = A.run (tmeet M n₀ xs) := by
  have h0 : (0:ℝ) ∈ Icc 0 π := ⟨le_rfl, Real.pi_pos.le⟩
  have e : stretch xs (Complex.exp ((0:ℝ) * Complex.I)) = (edge .right (xs .right) : ℝ) := by
    rw [stretch_exp h0]
    simp [line, N76_4Rigid.edge, N76_4Rigid.sgn]
  rw [loopPt, clamp_eq h0, stretchS_pt, e, M.edge, h .right]

/-- The loop, then the seam from the meeting time back to the start. -/
def pastCurve (M : Maps D A) (n₀ : ℕ) (xs : Side → ℝ) (s : unitInterval) : Sph :=
  if (s:ℝ) ≤ 1 / 2 then loopPt M n₀ xs (2 * π * s)
  else A.run (tmeet M n₀ xs * (2 - 2 * (s:ℝ)))

theorem continuous_pastCurve (M : Maps D A) : Continuous (pastCurve M n₀ xs) := by
  refine Continuous.if_le ((continuous_loopPt M).comp (by fun_prop))
    ((N17_2Window.continuous_run A).comp (by fun_prop)) continuous_subtype_val continuous_const
    fun s hs => ?_
  rw [hs, show 2 * π * (1 / 2) = π by ring, loopPt_pi,
    show tmeet M n₀ xs * (2 - 2 * (1 / 2)) = tmeet M n₀ xs by ring]

/-- The parameter of the curve at which the seam time `τ` is visited. -/
theorem pastCurve_run (M : Maps D A) {s : unitInterval} (hs : 1 / 2 ≤ (s:ℝ)) :
    pastCurve M n₀ xs s = A.run (tmeet M n₀ xs * (2 - 2 * (s:ℝ))) := by
  unfold pastCurve
  split_ifs with h
  · have e : (s:ℝ) = 1 / 2 := le_antisymm h hs
    rw [e, show 2 * π * (1 / 2) = π by ring, loopPt_pi,
      show tmeet M n₀ xs * (2 - 2 * (1 / 2)) = tmeet M n₀ xs by ring]
  · rfl

theorem run_mem_range (M : Maps D A) {τ : ℝ} (hτ : τ ∈ Icc 0 (tmeet M n₀ xs)) :
    A.run τ ∈ range (pastCurve M n₀ xs) := by
  have ht := (tmeet_mem (n₀ := n₀) (xs := xs) M)
  set r := τ / tmeet M n₀ xs with hr
  have hr0 : 0 ≤ r := div_nonneg hτ.1 ht.1.le
  have hr1 : r ≤ 1 := (div_le_one ht.1).2 hτ.2
  have e : tmeet M n₀ xs * r = τ := by rw [hr, mul_div_cancel₀ _ ht.1.ne']
  refine ⟨⟨1 - r / 2, by linarith, by linarith⟩, ?_⟩
  rw [pastCurve_run M (show 1 / 2 ≤ 1 - r / 2 by linarith)]
  dsimp only
  rw [show (2 - 2 * (1 - r / 2)) = r by ring, e]

theorem loop_mem_range (M : Maps D A) {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    loopPt M n₀ xs θ ∈ range (pastCurve M n₀ xs) := by
  have h2 : (0:ℝ) < 2 * π := by positivity
  have h3 : θ / (2 * π) ≤ 1 / 2 := by
    rw [div_le_iff₀ h2]; linarith [hθ.2]
  refine ⟨⟨θ / (2 * π), div_nonneg hθ.1 h2.le, h3.trans (by norm_num)⟩, ?_⟩
  unfold pastCurve
  rw [if_pos (by exact h3)]
  dsimp only
  rw [mul_div_cancel₀ _ h2.ne']

theorem pastCurve_cases (M : Maps D A) (s : unitInterval) :
    (∃ θ ∈ Icc 0 π, pastCurve M n₀ xs s = loopPt M n₀ xs θ) ∨
      pastCurve M n₀ xs s ∈ A.trace := by
  unfold pastCurve
  split_ifs with hs
  · refine Or.inl ⟨_, ⟨mul_nonneg (by positivity) s.2.1, ?_⟩, rfl⟩
    have := mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ 2 * π by positivity)
    linarith
  · refine Or.inr ⟨_, ?_, rfl⟩
    have ht := (tmeet_mem (n₀ := n₀) (xs := xs) M)
    have h1 : 0 ≤ 2 - 2 * (s:ℝ) := by linarith [s.2.2]
    have h2 : 2 - 2 * (s:ℝ) ≤ 1 := by linarith [not_le.1 hs]
    exact ⟨mul_nonneg ht.1.le h1, (mul_le_of_le_one_right ht.1.le h2).trans ht.2.le⟩

/-! ### The disc system -/

/-- The beads of `K` up to `n₀`. -/
def earlySet (D : BeadSequence) (K : Set ℕ) (n₀ : ℕ) : Set ℕ := {n | n ∈ K ∧ (D n).1 ≤ (D n₀).1}

def famH' (n₀ n : ℕ) : Set Sph := if n = n₀ then cutH' else closure half

def famI' (n₀ n : ℕ) : Set Sph := if n = n₀ then cutI' else half

theorem famI'_image (M : Maps D A) (n : ℕ) :
    famG M n₀ xs n '' famI' n₀ n ⊆ (D n).2.openDisk := by
  unfold famG famI'
  split
  · rename_i e
    subst e
    rintro _ ⟨q, hq, rfl⟩
    rw [← M.image]
    exact mem_image_of_mem _ (stretchS_half' hq)
  · rw [M.image]

theorem disc_open (M : Maps D A) (m : ℕ) {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ QuantumZipper.H) :
    IsOpen (N76_4Rigid.disc (M.F m) '' (pt '' V)) := by
  set g : ℂ → ℂ := fun w => Complex.exp (value (M.F m (pt w))) with hg
  have e : N76_4Rigid.disc (M.F m) '' (pt '' V) = pt '' (g '' V) := by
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
    have h3 : N76_4Rigid.disc (M.F m) (pt Complex.I) =
        N76_4Rigid.disc (M.F m) (pt (2 * Complex.I)) := by
      change pt (g Complex.I) = pt (g (2 * Complex.I))
      rw [show g Complex.I = c from hc _ h1, show g (2 * Complex.I) = c from hc _ h2]
    have h4 := pt_injective (M.inj m (mem_image_of_mem _ h1) (mem_image_of_mem _ h2) h3)
    have := congrArg Complex.im h4
    simp at this
  · exact ho V hVH hV

theorem famI'_open (M : Maps D A) (n : ℕ) : IsOpen (famG M n₀ xs n '' famI' n₀ n) := by
  unfold famG famI'
  split
  · have e : (fun q => N76_4Rigid.disc (M.F n₀) (stretchS xs q)) '' cutI' =
        N76_4Rigid.disc (M.F n₀) '' (stretchS xs '' cutI') := (image_image _ _ _).symm
    rw [e, stretchS_image']
    refine disc_open M _ ?_ fun v hv => hv.1
    have h0 : IsOpen {v : ℂ | 0 < v.im} := isOpen_lt continuous_const Complex.continuous_im
    have hl : Continuous (line xs) := by unfold line; fun_prop
    have hc : ContinuousOn (fun v => Real.exp (line xs (angle v)) - ‖v‖) {v : ℂ | 0 < v.im} := by
      intro v hv
      have hv0 : v ≠ 0 := fun e => by
        have h : 0 < v.im := hv
        rw [e] at h
        simp at h
      have ha : ContinuousAt angle v :=
        Real.continuous_arccos.continuousAt.comp
          (Complex.continuous_re.continuousAt.div continuous_norm.continuousAt
            (norm_ne_zero_iff.2 hv0))
      exact (((Real.continuous_exp.comp hl).continuousAt.comp ha).sub
        continuous_norm.continuousAt).continuousWithinAt
    have := hc.isOpen_inter_preimage h0 (isOpen_Ioi (a := (0:ℝ)))
    convert this using 1
    ext v
    simp [sub_pos]
  · exact disc_open M n (isOpen_lt continuous_const Complex.continuous_im) subset_rfl

theorem past_discs (M : Maps D A) (P : PastData D M K) (hn₀ : n₀ ∈ K) (h : Meets M n₀ xs) :
    Discs (pastCurve M n₀ xs) (earlySet D K n₀) (famH' n₀) (famI' n₀) (famG M n₀ xs) := by
  have hopen : ∀ n, famG M n₀ xs n '' famI' n₀ n ⊆ (D n).2.openDisk := famI'_image M
  have early : ∀ n ∈ earlySet D K n₀, n ≠ n₀ → (D n).1 < (D n₀).1 := fun n hn e =>
    lt_of_le_of_ne hn.2 fun e' => e (P.inj hn.1 hn₀ e')
  refine ⟨continuous_pastCurve M, fun n _ => ?_, fun n _ => ?_, fun n _ => ?_,
    fun n _ => ?_, fun n hn q hq hqI => ?_, fun n hn q hq => ?_, fun n _ => famI'_open M n,
    fun n hn k hk hne => ?_, fun ε hε => ?_⟩
  · unfold famH'; split
    · exact cutH'_compact
    · exact isClosed_closure.isCompact
  · unfold famH' famI'; split
    · exact cutI'_sub
    · exact subset_closure
  · unfold famG famH'; split
    · exact (M.cont _).comp continuousOn_stretchS' fun q hq => stretchS_closure' hq
    · exact M.cont _
  · unfold famG famI'; split
    · intro q hq q' hq' e
      have e' := M.inj _ (stretchS_half' hq) (stretchS_half' hq') e
      obtain ⟨w, -, rfl⟩ := hq
      obtain ⟨w', -, rfl⟩ := hq'
      rw [stretch_injective (pt_injective e')]
    · exact M.inj _
  · by_cases e : n = n₀
    · subst e
      simp only [famH', famI', famG, if_true] at hq hqI ⊢
      have hmono : ∀ s y, y ≤ xs s → 0 ≤ M.u n s y ∧ M.u n s y ≤ tmeet M n xs := fun s y hy =>
        ⟨(u_mem01 M n s y).1.le, ((M.umono n s).monotone hy).trans (h s).le⟩
      obtain ⟨w, rfl, hw, hw1⟩ := cutH'_cases hq
      rcases hw.eq_or_lt with him | him
      · have hwr : w = (w.re : ℂ) := Complex.ext rfl (by simp [← him])
        have hn1 : |w.re| ≤ 1 := by rwa [hwr, Complex.norm_real, Real.norm_eq_abs] at hw1
        rcases lt_trichotomy w.re 0 with hr | hr | hr
        · have hr1 : -w.re ≤ 1 := by rwa [abs_of_neg hr] at hn1
          have hang : angle (w.re : ℂ) = π := by
            rw [angle, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hr,
              div_neg, div_self hr.ne, Real.arccos_neg_one]
          have es : stretch xs (w.re : ℂ) = (edge .left (Real.log (-w.re) + xs .left) : ℝ) := by
            have : edge .left (Real.log (-w.re) + xs .left) = Real.exp (xs .left) * w.re := by
              simp only [N76_4Rigid.edge, N76_4Rigid.sgn]
              rw [if_pos trivial, Real.exp_add, Real.exp_log (by linarith)]
              ring
            have el : line xs π = xs .left := by
              unfold line; rw [div_self Real.pi_ne_zero]; ring
            rw [this, stretch, hang, el, Complex.ofReal_mul]
          have hy : Real.log (-w.re) + xs .left ≤ xs .left := by
            linarith [Real.log_nonpos (by linarith : 0 ≤ -w.re) hr1]
          rw [hwr, stretchS_pt, es, M.edge]
          exact run_mem_range M (hmono .left _ hy)
        · have ew : w = 0 := by rw [hwr, hr, Complex.ofReal_zero]
          have es : stretch xs 0 = 0 := by simp [stretch]
          rw [ew, stretchS_pt, es, M.atZero n .right]
          exact run_mem_range M ⟨(M.lt n .right).1.le,
            (u_mem M n .right (xs .right)).1.le.trans (h .right).le⟩
        · have hr1 : w.re ≤ 1 := by rwa [abs_of_pos hr] at hn1
          have hang : angle (w.re : ℂ) = 0 := by
            rw [angle, Complex.ofReal_re, Complex.norm_of_nonneg hr.le, div_self hr.ne',
              Real.arccos_one]
          have es : stretch xs (w.re : ℂ) = (edge .right (Real.log w.re + xs .right) : ℝ) := by
            have : edge .right (Real.log w.re + xs .right) = Real.exp (xs .right) * w.re := by
              simp only [N76_4Rigid.edge, N76_4Rigid.sgn]
              rw [if_neg (by decide), Real.exp_add, Real.exp_log hr, mul_comm]
            rw [this, stretch, hang]
            simp [line]
          have hy : Real.log w.re + xs .right ≤ xs .right := by
            linarith [Real.log_nonpos hr.le hr1]
          rw [hwr, stretchS_pt, es, M.edge]
          exact run_mem_range M (hmono .right _ hy)
      · have h1 : ‖w‖ = 1 := by
          refine le_antisymm hw1 ?_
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
        have : N76_4Rigid.disc (M.F n) (stretchS xs (pt w)) = loopPt M n xs (angle w) := by
          rw [loopPt, clamp_eq hmem, hw']
        rw [this]
        exact loop_mem_range M hmem
    · simp only [famH', famI', famG, if_neg e] at hq hqI ⊢
      obtain ⟨s, τ, hτ, et⟩ := bdry_time M n hq hqI
      rw [et]
      refine run_mem_range M ⟨(M.lt n s).1.le.trans hτ.1, ?_⟩
      have h1 := b_le_a M P hn.1 hn₀ (early n hn e) s
      have h2 := (u_mem M n₀ s (xs s)).1
      rw [h s] at h2
      exact hτ.2.trans (h1.trans h2.le)
  · rintro ⟨u, hu⟩
    have hp : famG M n₀ xs n q ∈ (D n).2.openDisk := hopen n (mem_image_of_mem _ hq)
    rcases pastCurve_cases M u with ⟨θ, hθ, et⟩ | ht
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
        · rwa [loopPt_zero M h]
        · rwa [loopPt_pi]
      rw [loopPt, clamp_eq hθ, hl] at this
      exact openDisk_sub M n hp this
    have hin : stretchS xs (pt (Complex.exp (θ * Complex.I))) ∈ half := by
      rw [stretchS_pt, pt_mem_half]
      refine stretch_im_pos ?_
      rwa [Complex.exp_ofReal_mul_I_im]
    have h1 : N76_4Rigid.disc (M.F n₀) (stretchS xs (pt (Complex.exp (θ * Complex.I)))) ∈
        (D n₀).2.openDisk := by
      rw [← M.image]; exact mem_image_of_mem _ hin
    rw [hl] at h1
    have e := P.disj n hn.1 n₀ hn₀ _ hp h1
    subst e
    simp only [famI', if_true] at hq
    simp only [famG, if_true] at hl
    have h2 := M.inj _ hin (stretchS_half' hq) hl
    obtain ⟨w, hw, rfl⟩ := hq
    have h3 := stretch_injective (pt_injective h2)
    have h4 := hw.2
    rw [← h3, Complex.norm_exp_ofReal_mul_I] at h4
    exact lt_irrefl _ h4
  · obtain ⟨p, hp1, hp2⟩ := hne
    exact P.disj n hn.1 k hk.1 p (hopen n hp1) (hopen k hp2)
  · refine ((finite_singleton n₀).union (small_beads M P hε)).subset fun n hn => ?_
    by_cases e : n = n₀
    · exact Or.inl e
    obtain ⟨hn, q, hq, q', hq', hd⟩ := hn
    simp only [famH', famI', famG, if_neg e] at hq hq' hd
    exact Or.inr ⟨hn.1, q, hq, q', hq', hd⟩

end IGBlueprint.Lib.N76_5Tail.Init
