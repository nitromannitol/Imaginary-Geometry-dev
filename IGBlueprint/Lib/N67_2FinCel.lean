import IGBlueprint.Lib.N47_2FinRnd
import IGBlueprint.Lib.N41_1FinWind
import IGBlueprint.Lib.N15_3Access
import IGBlueprint.Lib.N5_2FinN
import IGBlueprint.Lib.ExtYuBranch
import IGBlueprint.Lib.Koebe

/-!
# Node 67.2: the argument along the two sides of one disk

`cell_arg`: `G` is continuous on the closed half-plane, finite, holomorphic and injective in the open half-plane, and does not take the value `z` on the
boundary. Then the arguments of `G - z` along the positive and the negative axis, from `0` to the pole, differ by a full turn if `G` takes the value `z`
inside, and by nothing otherwise.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N67_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1Fin (hd dh dh_hd hd_dh)
open IGBlueprint.Lib.N47_2Fin (mem_cdisc mem_chalf dth_roundIn roundIn_pole roundIn_pt roundIn_self continuousOn_roundIn injOn_dth dth_mem norm_hd dth_hd)
open IGBlueprint.Lib.N41_1Fin (exists_log argOf_exp)

/-- The points of a closed shore. -/
theorem cl_ray {s : Side} {x : Sph} (hx : x ∈ closure s.physicalRay) : x = pole ∨ ∃ r : ℝ, 0 ≤ s.sign * r ∧ x = realPt r := by
  induction x using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe z =>
    right
    have h1 : z ∈ closure (pt ⁻¹' s.physicalRay) := by
      rw [show (pt : ℂ → Sph) = OnePoint.some from rfl,
        ← OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_eq_closure_preimage OnePoint.continuous_coe]
      exact hx
    have h2 : IsClosed {z : ℂ | z.im = 0 ∧ 0 ≤ s.sign * z.re} :=
      (isClosed_eq Complex.continuous_im continuous_const).inter (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re))
    have h3 : pt ⁻¹' s.physicalRay ⊆ {z : ℂ | z.im = 0 ∧ 0 ≤ s.sign * z.re} := by
      rintro w ⟨r, hr, e⟩
      rw [← OnePoint.coe_injective e]
      exact ⟨Complex.ofReal_im r, by rw [Complex.ofReal_re]; exact le_of_lt hr⟩
    obtain ⟨h4, h5⟩ := closure_minimal h3 h2 h1
    exact ⟨z.re, h5, congrArg pt (Complex.ext (by simp) (by simpa using h4))⟩

/-- An argument of a number, continuous off the positive axis. -/
def ar (w : ℂ) : ℝ := (-w).arg - π

theorem ar_of {w : ℂ} (h : w ≠ 0) : ArgOf (ar w) w := by
  refine ⟨h, ?_⟩
  have h1 := Complex.norm_mul_exp_arg_mul_I (-w)
  rw [norm_neg] at h1
  have h2 : cis (ar w) = -Complex.exp ((-w).arg * Complex.I) := by
    unfold cis ar
    push_cast
    rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
  rw [h2]; linear_combination h1

section Ray

variable {u : ℂ} (hu : u ∈ H)
include hu

/-- The round coordinate of a boundary point. -/
theorem rnd_real (r : ℝ) : value (roundIn u (realPt r)) = hd u r := by
  rw [show realPt r = pt (r : ℂ) from rfl, roundIn_pt hu (by simp)]; rfl

theorem rnd_pole : value (roundIn u pole) = 1 := by rw [roundIn_pole hu]; rfl

theorem rnd_cont : ContinuousOn (fun x => value (roundIn u x)) (closure half) := fun x hx =>
  (WindSwap.continuousAt_value fun e => N47_2Fin.pole_cdisc (e ▸ (dth_roundIn hu hx).1)).comp_continuousWithinAt (continuousOn_roundIn hu x hx)

theorem rnd_pt {x : Sph} (hx : x ∈ closure half) : ‖value (roundIn u x)‖ ≤ 1 ∧ diskToHalf u (pt (value (roundIn u x))) = x := by
  obtain ⟨h1, h2⟩ := dth_roundIn hu hx
  have h3 : pt (value (roundIn u x)) = roundIn u x := by
    generalize roundIn u x = y at h1
    induction y using OnePoint.rec with
    | infty => exact absurd h1 N47_2Fin.pole_cdisc
    | coe w => rfl
  rw [← h3] at h1 h2
  exact ⟨mem_cdisc.1 h1, h2⟩

omit hu in
theorem hd_im (r : ℝ) : (hd u r).im = -(2 * u.im * (r - u.re)) / Complex.normSq (r - star u) := by
  unfold hd
  rw [Complex.div_im]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Near the pole the shore `s` is on one side of the real axis of the disc. -/
theorem rnd_near (s : Side) : ∀ᶠ x in 𝓝[closure s.physicalRay] pole, x = pole ∨ s.sign * (value (roundIn u x)).im < 0 := by
  have h1 := N15_3Acc.nhds_pole_of (|u.re| + 1)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with x hx hx'
  rcases cl_ray hx' with h | ⟨r, hr, rfl⟩
  · exact Or.inl h
  refine Or.inr ?_
  have h2 : |u.re| + 1 < |r| := by
    rcases hx with h | ⟨w, hw, e⟩
    · exact absurd h (OnePoint.coe_ne_infty _)
    · rw [OnePoint.coe_injective e, mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real, not_le] at hw; exact hw
  have hp : (0 : ℝ) < u.im := hu
  have hne : (r : ℂ) - star u ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this; exact hp.ne' this
  rw [rnd_real hu, hd_im, ← mul_div_assoc]
  refine div_neg_of_neg_of_pos ?_ (Complex.normSq_pos.2 hne)
  have h3 := neg_abs_le u.re
  have h4 := le_abs_self u.re
  cases s
  · have h5 : r ≤ 0 := by simpa [Side.sign] using hr
    rw [abs_of_nonpos h5] at h2
    simp only [Side.sign]; nlinarith
  · have h5 : 0 ≤ r := by simpa [Side.sign] using hr
    rw [abs_of_nonneg h5] at h2
    simp only [Side.sign]; nlinarith

/-- The argument of the round coordinate along a shore. -/
def rar (u : ℂ) (s : Side) (x : Sph) : ℝ := if x = pole then s.select (-(2 * π)) 0 else ar (value (roundIn u x))

theorem rnd_one {x : Sph} (hx : x ∈ closure half) (h : value (roundIn u x) = 1) : x = pole := by
  rw [← (rnd_pt hu hx).2, h, N47_2Fin.dth_one]

theorem rnd_circle {s : Side} {x : Sph} (hx : x ∈ closure s.physicalRay) : ‖value (roundIn u x)‖ = 1 := by
  rcases cl_ray hx with rfl | ⟨r, -, rfl⟩
  · rw [rnd_pole hu, norm_one]
  · rw [rnd_real hu]
    unfold hd
    have hne : (r : ℂ) - star u ≠ 0 := fun h => by
      have := congrArg Complex.im h
      have hp : (0 : ℝ) < u.im := hu
      simp at this; exact hp.ne' this
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hne)]
    rw [show (r : ℂ) - star u = star ((r : ℂ) - u) by simp, norm_star]

theorem rar_of {s : Side} {x : Sph} (hx : x ∈ closure s.physicalRay) : ArgOf (rar u s x) (value (roundIn u x)) := by
  unfold rar
  split_ifs with h
  · subst h
    rw [rnd_pole hu]
    refine ⟨one_ne_zero, ?_⟩
    unfold cis
    cases s
    · simp only [Side.select, ite_true, norm_one, Complex.ofReal_one, one_mul]
      push_cast
      rw [neg_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    · simp [Side.select]
  · exact ar_of fun h0 => by have := rnd_circle hu hx; rw [h0, norm_zero] at this; exact zero_ne_one this

theorem rar_cont (s : Side) : ContinuousOn (rar u s) (closure s.physicalRay) := by
  intro x hx
  have hcl := N5_2Fin.ray_closure_half s
  have hc := (rnd_cont hu x (hcl hx)).mono hcl
  by_cases h : x = pole
  · subst h
    have h1 : Tendsto (fun x => -value (roundIn u x)) (𝓝[closure s.physicalRay] pole) (𝓝 (-1)) := by
      have h0 : Tendsto (fun x => value (roundIn u x)) (𝓝[closure s.physicalRay] pole) (𝓝 (value (roundIn u pole))) := hc
      rw [rnd_pole hu] at h0
      exact h0.neg
    have h2 : rar u s pole = s.select (-(2 * π)) 0 := ite_eq_left rfl
    -- off the pole
    have key : Tendsto (fun x => ar (value (roundIn u x))) (𝓝[closure s.physicalRay \ {pole}] pole) (𝓝 (s.select (-(2 * π)) 0)) := by
      have hle : 𝓝[closure s.physicalRay \ {pole}] pole ≤ 𝓝[closure s.physicalRay] pole := nhdsWithin_mono _ sdiff_subset
      have h3 := h1.mono_left hle
      have h4 : ∀ᶠ x in 𝓝[closure s.physicalRay \ {pole}] pole, s.sign * (value (roundIn u x)).im < 0 := by
        filter_upwards [hle (rnd_near hu s), self_mem_nhdsWithin] with x hx1 hx2 using hx1.resolve_left hx2.2
      unfold ar
      cases s
      · have h5 := Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := -1) (by simp) (by simp)
        have h6 : Tendsto (fun x => (-value (roundIn u x)).arg) (𝓝[closure Side.left.physicalRay \ {pole}] pole) (𝓝 (-π)) := by
          refine h5.comp (tendsto_nhdsWithin_iff.2 ⟨h3, h4.mono fun x hx => ?_⟩)
          have : -1 * (value (roundIn u x)).im < 0 := hx
          show (-value (roundIn u x)).im < 0
          rw [Complex.neg_im]; linarith
        have h7 := h6.sub_const π
        rwa [show -π - π = Side.left.select (-(2 * π)) (0 : ℝ) by simp [Side.select]; ring] at h7
      · have h5 := Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (z := -1) (by simp) (by simp)
        have h6 : Tendsto (fun x => (-value (roundIn u x)).arg) (𝓝[closure Side.right.physicalRay \ {pole}] pole) (𝓝 (-1 : ℂ).arg) := by
          refine Tendsto.comp h5 (tendsto_nhdsWithin_iff.2 ⟨h3, h4.mono fun x hx => ?_⟩)
          have : 1 * (value (roundIn u x)).im < 0 := hx
          show 0 ≤ (-value (roundIn u x)).im
          rw [Complex.neg_im]; linarith
        rw [Complex.arg_neg_one] at h6
        have h7 := h6.sub_const π
        rwa [show π - π = Side.right.select (-(2 * π)) (0 : ℝ) by simp [Side.select]] at h7
    rw [← continuousWithinAt_sdiff_self]
    unfold ContinuousWithinAt
    rw [h2]
    refine key.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using (ite_eq_right hy.2).symm
  · have h1 : ContinuousWithinAt (fun x => ar (value (roundIn u x))) (closure s.physicalRay) x := by
      unfold ar
      refine ContinuousWithinAt.sub ?_ continuousWithinAt_const
      refine (Complex.continuousAt_arg ?_).comp_continuousWithinAt hc.neg
      rw [Complex.mem_slitPlane_iff]
      by_contra hn
      push Not at hn
      have h3 := rnd_circle hu hx
      have h4 : value (roundIn u x) = 1 := by
        obtain ⟨h5, h6⟩ := hn
        rw [Complex.neg_re] at h5; rw [Complex.neg_im, neg_eq_zero] at h6
        have h7 : value (roundIn u x) = ((value (roundIn u x)).re : ℂ) := Complex.ext rfl (by simpa using h6)
        rw [h7, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h3
        rw [h7, h3, Complex.ofReal_one]
      exact h (rnd_one hu (hcl hx) h4)
    refine h1.congr_of_eventuallyEq ?_ (ite_eq_right h)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h)] with y hy using ite_eq_right hy

/-- Points of the open disc go into the open half-plane. -/
theorem dh_half {w : ℂ} (hw : ‖w‖ < 1) : diskToHalf u (pt w) = pt (dh u w) ∧ dh u w ∈ H := by
  have hp : (0 : ℝ) < u.im := hu
  have h1 : w ≠ 1 := fun h => by rw [h, norm_one] at hw; exact lt_irrefl _ hw
  refine ⟨N33_1Fin.diskToHalf_pt h1, ?_⟩
  show 0 < (dh u w).im
  rw [N33_1Fin.dh_im]
  have h2 : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  exact div_pos (mul_pos hp (by linarith)) (Complex.normSq_pos.2 (sub_ne_zero.2 (Ne.symm h1)))

omit hu in
theorem dh_diff : DifferentiableOn ℂ (dh u) (ball 0 1) := by
  intro w hw
  have h1 : 1 - w ≠ 0 := fun h => by
    rw [mem_ball_zero_iff, show w = 1 by linear_combination -h, norm_one] at hw; exact lt_irrefl _ hw
  unfold dh
  exact (DifferentiableAt.div (by fun_prop) (by fun_prop) h1).differentiableWithinAt

variable {G : SphereMap} {z : ℂ}

/-- `G - z` in the coordinate of the disc. -/
def dsk (u : ℂ) (G : SphereMap) (z w : ℂ) : ℂ := value (G (diskToHalf u (pt w))) - z

theorem dsk_cont (hc : ContinuousOn G (closure half)) (hp : ∀ x ∈ closure half, G x ≠ pole) : ContinuousOn (dsk u G z) (closedBall 0 1) := by
  intro w hw
  have h1 : diskToHalf u (pt w) ∈ closure half := dth_mem hu (mem_closedBall_zero_iff.1 hw)
  refine ContinuousWithinAt.sub ?_ continuousWithinAt_const
  have h2 : ContinuousWithinAt (fun w : ℂ => diskToHalf u (pt w)) (closedBall 0 1) w :=
    ((N59_2Fin.continuous_diskToHalf u hu).comp OnePoint.continuous_coe).continuousWithinAt
  have h3 : ContinuousWithinAt (fun w : ℂ => G (diskToHalf u (pt w))) (closedBall 0 1) w :=
    ContinuousWithinAt.comp (g := G) (t := closure half) (hc _ h1) h2 fun v hv => dth_mem hu (mem_closedBall_zero_iff.1 hv)
  exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun w : ℂ => G (diskToHalf u (pt w))) (WindSwap.continuousAt_value (hp _ h1)) h3

theorem dsk_diff (hd : DifferentiableOn ℂ (localCoord G) H) : DifferentiableOn ℂ (dsk u G z) (ball 0 1) := by
  have h1 : DifferentiableOn ℂ (fun w => localCoord G (dh u w) - z) (ball 0 1) :=
    (hd.comp dh_diff fun w hw => (dh_half hu (mem_ball_zero_iff.1 hw)).2).sub_const z
  refine h1.congr fun w hw => ?_
  unfold dsk localCoord
  rw [(dh_half hu (mem_ball_zero_iff.1 hw)).1]; rfl

theorem dsk_eq {x : Sph} (hx : x ∈ closure half) : dsk u G z (value (roundIn u x)) = value (G x) - z := by
  unfold dsk; rw [(rnd_pt hu hx).2]

/-- A zero is a point where the value `z` is taken. -/
theorem dsk_zero (hp : ∀ x ∈ closure half, G x ≠ pole) {w : ℂ} (hw : ‖w‖ ≤ 1) (h : dsk u G z w = 0) : G (diskToHalf u (pt w)) = pt z := by
  have h1 := hp _ (dth_mem hu hw)
  have h2 : value (G (diskToHalf u (pt w))) = z := sub_eq_zero.1 h
  generalize G (diskToHalf u (pt w)) = y at h1 h2
  induction y using OnePoint.rec with
  | infty => exact absurd rfl h1
  | coe v => exact congrArg pt h2

end Ray

section Cell

variable {G : SphereMap} {z : ℂ}

/-- The arguments along the two shores, from a factor `w ^ n` and a logarithm. -/
theorem arg_of {u : ℂ} (hu : u ∈ H) {n : ℕ} {L : ℂ → ℂ} (hL : Continuous L)
    (h : ∀ w ∈ closedBall (0 : ℂ) 1, dsk u G z w = w ^ n * Complex.exp (L w)) :
    ∃ A : Side → Sph → ℝ, (∀ s, ContinuousOn (A s) (closure s.physicalRay)) ∧
      (∀ s, ∀ x ∈ closure s.physicalRay, ArgOf (A s x) (value (G x) - z)) ∧
      A .right pole - A .right (pt 0) - (A .left pole - A .left (pt 0)) = n * fullTurn := by
  refine ⟨fun s x => n * rar u s x + (L (value (roundIn u x))).im, fun s => ?_, fun s x hx => ?_, ?_⟩
  · exact (continuousOn_const.mul (rar_cont hu s)).add
      ((Complex.continuous_im.comp hL).comp_continuousOn ((rnd_cont hu).mono (N5_2Fin.ray_closure_half s)))
  · have hx' := N5_2Fin.ray_closure_half s hx
    have h1 := rar_of hu hx
    have hn : ‖value (roundIn u x)‖ = 1 := rnd_circle hu hx
    have h2 : value (roundIn u x) = Complex.exp (rar u s x * Complex.I) := by
      have := h1.2; rw [hn, Complex.ofReal_one, one_mul] at this; exact this
    rw [← dsk_eq hu hx', h _ (mem_closedBall_zero_iff.2 (rnd_pt hu hx').1)]
    have h3 := argOf_exp ((n * rar u s x : ℝ) * Complex.I + L (value (roundIn u x)))
    have h4 : ((n * rar u s x : ℝ) * Complex.I + L (value (roundIn u x))).im = n * rar u s x + (L (value (roundIn u x))).im := by
      rw [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
    rw [h4, Complex.exp_add] at h3
    have h5 : Complex.exp ((n * rar u s x : ℝ) * Complex.I) = value (roundIn u x) ^ n := by
      conv_rhs => rw [h2, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rwa [h5] at h3
  · have h0 : pt 0 ≠ pole := OnePoint.coe_ne_infty _
    have h1 : ∀ s, rar u s pole = s.select (-(2 * π)) 0 := fun s => ite_eq_left rfl
    have h2 : ∀ s, rar u s (pt 0) = ar (value (roundIn u (pt 0))) := fun s => ite_eq_right h0
    show n * rar u .right pole + _ - (n * rar u .right (pt 0) + _) - (n * rar u .left pole + _ - (n * rar u .left (pt 0) + _)) = _
    rw [h1, h1, h2, h2]
    simp only [Side.select, ite_true, reduceCtorEq, ite_false]
    unfold fullTurn; ring

/-- **The arguments along the two sides of one disk.** -/
theorem cell_arg (hc : ContinuousOn G (closure half)) (hp : ∀ x ∈ closure half, G x ≠ pole) (hd : DifferentiableOn ℂ (localCoord G) H)
    (hi : InjOn G half) (hz : ∀ x ∈ frontier half, G x ≠ pt z) :
    ∃ A : Side → Sph → ℝ, (∀ s, ContinuousOn (A s) (closure s.physicalRay)) ∧
      (∀ s, ∀ x ∈ closure s.physicalRay, ArgOf (A s x) (value (G x) - z)) ∧
      A .right pole - A .right (pt 0) - (A .left pole - A .left (pt 0)) = if pt z ∈ G '' half then fullTurn else 0 := by
  have hin : ∀ {u : ℂ}, u ∈ H → ∀ w ∈ closedBall (0 : ℂ) 1, dsk u G z w = 0 → diskToHalf u (pt w) ∈ half ∧ G (diskToHalf u (pt w)) = pt z := by
    intro u hu w hw h
    have hw' := mem_closedBall_zero_iff.1 hw
    have h1 := dsk_zero hu hp hw' h
    refine ⟨by_contra fun hn => hz _ ?_ h1, h1⟩
    rw [N1_1.isOpen_half.frontier_eq]; exact ⟨dth_mem hu hw', hn⟩
  by_cases h : pt z ∈ G '' half
  · obtain ⟨_, ⟨ζ, hζ, rfl⟩, e⟩ := h
    have h0 : dsk ζ G z 0 = 0 := by
      unfold dsk
      rw [(dh_half hζ (by simp)).1, show dh ζ 0 = ζ by simp [dh], e]; exact sub_self z
    have huniq : ∀ w ∈ closedBall (0 : ℂ) 1, dsk ζ G z w = 0 → w = 0 := fun w hw hw0 => by
      obtain ⟨h1, h2⟩ := hin hζ w hw hw0
      have h3 : diskToHalf ζ (pt w) = diskToHalf ζ (pt 0) := by
        rw [(dh_half hζ (w := 0) (by simp)).1, show dh ζ 0 = ζ by simp [dh]]
        exact hi h1 ⟨ζ, hζ, rfl⟩ (h2.trans e.symm)
      exact OnePoint.coe_injective (injOn_dth hζ (mem_cdisc.2 (mem_closedBall_zero_iff.1 hw)) (mem_cdisc.2 (by simp)) h3)
    have hD := dsk_diff (z := z) hζ hd
    have hD0 : DifferentiableAt ℂ (dsk ζ G z) 0 := hD.differentiableAt (ball_mem_nhds _ one_pos)
    have hder : deriv (dsk ζ G z) 0 ≠ 0 := by
      refine Koebe.deriv_ne_zero hD (fun a ha b hb hab => ?_) (mem_ball_self one_pos)
      have ha' := dh_half hζ (mem_ball_zero_iff.1 ha)
      have hb' := dh_half hζ (mem_ball_zero_iff.1 hb)
      have h1 : value (G (diskToHalf ζ (pt a))) = value (G (diskToHalf ζ (pt b))) := sub_left_injective hab
      have hv : ∀ {x y : Sph}, x ≠ pole → y ≠ pole → value x = value y → x = y := fun {x y} hx hy hxy => by
        induction x using OnePoint.rec with
        | infty => exact absurd rfl hx
        | coe x => 
          induction y using OnePoint.rec with
          | infty => exact absurd rfl hy
          | coe y => exact congrArg pt hxy
      have hah : diskToHalf ζ (pt a) ∈ half := by rw [ha'.1]; exact ⟨_, ha'.2, rfl⟩
      have hbh : diskToHalf ζ (pt b) ∈ half := by rw [hb'.1]; exact ⟨_, hb'.2, rfl⟩
      have h2 := hi hah hbh (hv (hp _ (subset_closure hah)) (hp _ (subset_closure hbh)) h1)
      exact OnePoint.coe_injective (injOn_dth hζ (mem_cdisc.2 (mem_ball_zero_iff.1 ha).le) (mem_cdisc.2 (mem_ball_zero_iff.1 hb).le) h2)
    have hψ : ContinuousOn (dslope (dsk ζ G z) 0) (closedBall 0 1) :=
      (continuousOn_dslope (closedBall_mem_nhds _ one_pos)).2 ⟨dsk_cont hζ hc hp, hD0⟩
    have hmul : ∀ w, dsk ζ G z w = w * dslope (dsk ζ G z) 0 w := fun w => by
      by_cases hw : w = 0
      · rw [hw, h0, zero_mul]
      · rw [dslope_of_ne _ hw, slope_def_field, h0, sub_zero, sub_zero, mul_div_cancel₀ _ hw]
    obtain ⟨L, hL, he⟩ := exists_log hψ fun w hw => by
      by_cases h1 : w = 0
      · rw [h1, dslope_same]; exact hder
      · exact fun h2 => h1 (huniq w hw (by rw [hmul w, h2, mul_zero]))
    obtain ⟨A, a1, a2, a3⟩ := arg_of (G := G) (z := z) hζ (n := 1) hL fun w hw => by rw [pow_one, he w hw]; exact hmul w
    refine ⟨A, a1, a2, a3.trans ?_⟩
    rw [ite_eq_left ⟨_, ⟨ζ, hζ, rfl⟩, e⟩]; simp
  · have hI : Complex.I ∈ H := show (0 : ℝ) < Complex.I.im by simp
    obtain ⟨L, hL, he⟩ := exists_log (dsk_cont (z := z) hI hc hp) fun w hw h0 => h ⟨_, hin hI w hw h0⟩
    obtain ⟨A, a1, a2, a3⟩ := arg_of (G := G) (z := z) hI (n := 0) hL fun w hw => by rw [pow_zero, one_mul, he w hw]
    refine ⟨A, a1, a2, a3.trans ?_⟩
    rw [ite_eq_right h]; simp

end Cell

end IGBlueprint.Lib.N67_2Fin
