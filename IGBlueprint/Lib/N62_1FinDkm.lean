import IGBlueprint.Targets
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N7_1Heights
import IGBlueprint.Lib.N21_3CenterChart

/-!
# Node 62.1: the mean of a word seen from an interior target

Copy of `IGBlueprint/Lib/N35_3DiskMean.lean` (nitromannitol/Imaginary-Geometry-dev, main at e0962a75), which is not in
this tree. Only the imports and the namespace are changed.

* `mean_formula`: the mean of a word as a sum of arguments over its marks.
* `arg_disk`: the argument of a mark seen through the disk chart `(u - z conj u)/(1 - z)`.
* `harmonic_circular`: the circle word of an interior target, as sums over the same marks.
* `mean_disk`: the pulled mean minus the argument term is the mean of the circle word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N62_1Fin.Dk

open InteractingSLE LQGMetric

/-! ### The mean of a word -/

/-- The sum of the arguments of `z` seen from the marks, with their weights. -/
def argSum (l : Marks) (g : ℝ → ℝ) : ℝ := (l.map fun m => m.2 * g m.1).sum

theorem argSum_get (l : Marks) (g : ℝ → ℝ) :
    ∑ i : Fin l.length, (l.get i).2 * g (l.get i).1 = argSum l g :=
  Fin.sum_univ_fun_getElem l (fun m => m.2 * g m.1)

theorem argSum_affine (l : Marks) (g h : ℝ → ℝ) (b : ℝ) :
    argSum l (fun x => g x + h x - b) =
      argSum l g + argSum l h - (l.map Prod.snd).sum * b := by
  unfold argSum
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

/-- The explicit mean of an ordered word. -/
theorem mean_formula {w : Word} (hw : w.ordered) (K : ℝ) {z : ℂ} (hz : z ∈ H) :
    w.mean K z = (π*(1 + w.total .right) - 2*z.arg - argSum w.left (fun x => (z-x).arg) -
      argSum w.right (fun x => (z-x).arg))/Real.sqrt K := by
  have hF := Impl.isBoundedHarmonicExtension_forceExt K (Ito.weightWord w.ρL w.ρR) w.xL w.xR
  have hspec : Impl.IsBoundedHarmonicExtension
      (Impl.forceBoundaryData K (Ito.weightWord w.ρL w.ρR) w.xL w.xR)
      (Impl.forceJumpSet (Ito.weightWord w.ρL w.ρR) w.xL w.xR) (w.mean K) := N4_1.mean_spec' K w
  have he : w.mean K z = Impl.forceExt K (Ito.weightWord w.ρL w.ρR) w.xL w.xR z :=
    Impl.eqOn_of_isBoundedHarmonicExtension
      (Impl.forceJumpSet_finite (Ito.weightWord w.ρL w.ρR) w.xL w.xR) hF hspec hz
  have hL : ∀ i, w.xL i ≤ 0 := fun i => hw.2.1 i
  have hR : ∀ i, 0 ≤ w.xR i := fun i => hw.2.2.2 i
  rw [he]
  unfold Impl.forceExt
  have h1 : ∀ i : Fin w.left.length, w.ρL i * (1 - Impl.jumpExt (min 0 (w.xL i)) z) =
      (w.left.get i).2 * (z - ((w.left.get i).1 : ℝ)).arg * π⁻¹ := fun i => by
    rw [min_eq_right (hL i), Impl.jumpExt_eq]
    change (w.left.get i).2 * (1 - (1 - (z - ((w.left.get i).1 : ℝ)).arg / π)) = _
    rw [div_eq_mul_inv]
    ring
  have h2 : ∀ i : Fin w.right.length, w.ρR i * Impl.jumpExt (max 0 (w.xR i)) z =
      (w.right.get i).2 - (w.right.get i).2 * (z - ((w.right.get i).1 : ℝ)).arg * π⁻¹ :=
    fun i => by
      rw [max_eq_right (hR i), Impl.jumpExt_eq]
      change (w.right.get i).2 * (1 - (z - ((w.right.get i).1 : ℝ)).arg / π) = _
      rw [div_eq_mul_inv]
      ring
  have h3 : ∑ i : Fin w.left.length, w.ρL i * (1 - Impl.jumpExt (min 0 (w.xL i)) z) =
      argSum w.left (fun x => (z-x).arg) * π⁻¹ := by
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_mul,
      argSum_get w.left (fun x => (z-x).arg)]
  have h4 : ∑ i : Fin w.right.length, w.ρR i * Impl.jumpExt (max 0 (w.xR i)) z =
      w.total .right - argSum w.right (fun x => (z-x).arg) * π⁻¹ := by
    rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_sub_distrib, ← Finset.sum_mul,
      argSum_get w.right (fun x => (z-x).arg)]
    rfl
  change π / Real.sqrt K * (-1 + 2 * Impl.jumpExt 0 z -
    ∑ i : Fin w.left.length, w.ρL i * (1 - Impl.jumpExt (min 0 (w.xL i)) z) +
    ∑ i : Fin w.right.length, w.ρR i * Impl.jumpExt (max 0 (w.xR i)) z) = _
  rw [h3, h4, Impl.jumpExt_eq, Complex.ofReal_zero, sub_zero]
  have hpi := Real.pi_ne_zero
  field_simp
  ring

/-! ### The disk chart of an interior point -/

def diskChart (u z : ℂ) : ℂ := (u - z*star u)/(1-z)

def halfChart (u z : ℂ) : ℂ := (z-u)/(z-star u)

theorem one_sub_ne {z : ℂ} (hz : z ∈ D) : 1 - z ≠ 0 := fun h => by
  have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  rw [← sub_eq_zero.1 h, norm_one] at h1
  exact lt_irrefl _ h1

theorem sub_star_ne {u z : ℂ} (hu : u ∈ H) (hz : z ∈ H) : z - star u ≠ 0 := fun h => by
  have h1 : (z - star u).im = 0 := by rw [h]; rfl
  have hu' : 0 < u.im := hu
  have hz' : 0 < z.im := hz
  rw [Complex.sub_im, Complex.star_def, Complex.conj_im] at h1
  linarith

theorem diskChart_im (u z : ℂ) :
    (diskChart u z).im = u.im*(1 - Complex.normSq z)/Complex.normSq (1-z) := by
  unfold diskChart
  rw [Complex.div_im, ← sub_div]
  congr 1
  simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im, Complex.normSq_apply]
  ring

theorem diskChart_mem {u z : ℂ} (hu : u ∈ H) (hz : z ∈ D) : diskChart u z ∈ H := by
  change 0 < (diskChart u z).im
  have hu' : 0 < u.im := hu
  have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have h2 : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  rw [diskChart_im]
  exact div_pos (mul_pos hu' (by linarith)) (Complex.normSq_pos.2 (one_sub_ne hz))

theorem halfChart_mem {u z : ℂ} (hu : u ∈ H) (hz : z ∈ H) : halfChart u z ∈ D := by
  have hu' : 0 < u.im := hu
  have hz' : 0 < z.im := hz
  have h0 := sub_star_ne hu hz
  have h1 : Complex.normSq (z-u) < Complex.normSq (z-star u) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    nlinarith [mul_pos hu' hz']
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h1
  have h2 : ‖z-u‖ < ‖z-star u‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h1
  refine mem_ball_zero_iff.2 ?_
  unfold halfChart
  rw [norm_div]
  exact (div_lt_one (norm_pos_iff.2 h0)).2 h2

theorem sub_conj_ne {u : ℂ} (hu : u ∈ H) : u - star u ≠ 0 := sub_star_ne hu hu

theorem half_disk {u z : ℂ} (hu : u ∈ H) (hz : z ∈ D) : halfChart u (diskChart u z) = z := by
  have h1 := one_sub_ne hz
  have h2 := sub_star_ne hu (diskChart_mem hu hz)
  unfold halfChart
  rw [div_eq_iff h2]
  unfold diskChart
  field_simp
  ring

theorem disk_half {u z : ℂ} (hu : u ∈ H) (hz : z ∈ H) : diskChart u (halfChart u z) = z := by
  have h1 := sub_star_ne hu hz
  have h2 := one_sub_ne (halfChart_mem hu hz)
  unfold diskChart
  rw [div_eq_iff h2]
  unfold halfChart
  field_simp
  ring

theorem localCoord_disk {u z : ℂ} (hz : z ∈ D) :
    localCoord (diskToHalf u) z = diskChart u z := by
  have h1 : z ≠ 1 := fun h => one_sub_ne hz (by rw [h, sub_self])
  change value (if z = 1 then pole else pt ((u-z*star u)/(1-z))) = _
  rw [if_neg h1]
  rfl

theorem isOpen_D : IsOpen D := Metric.isOpen_ball

theorem local_disk {u z : ℂ} (hz : z ∈ D) :
    localCoord (diskToHalf u) =ᶠ[𝓝 z] diskChart u :=
  Filter.eventuallyEq_of_mem (isOpen_D.mem_nhds hz) fun _ hy => localCoord_disk hy

theorem hasDerivAt_disk {u z : ℂ} (hz : z ∈ D) :
    HasDerivAt (diskChart u) ((u-star u)/(1-z)^2) z := by
  have h1 : HasDerivAt (fun y : ℂ => u - y*star u) (-star u) z := by
    simpa using ((hasDerivAt_id z).mul_const (star u)).const_sub u
  have h2 : HasDerivAt (fun y : ℂ => 1 - y) (-1) z := (hasDerivAt_id z).const_sub 1
  refine (h1.div h2 (one_sub_ne hz)).congr_deriv ?_
  congr 1
  ring

theorem differentiableAt_half {u z : ℂ} (hu : u ∈ H) (hz : z ∈ H) :
    DifferentiableAt ℂ (halfChart u) z :=
  (differentiableAt_id.sub_const u).div (differentiableAt_id.sub_const (star u))
    (sub_star_ne hu hz)

/-! ### Arguments in the disk chart -/

theorem star_eq_cis (a : ℂ) : star a = a*cis (-(2*a.arg)) := by
  have h1 : a = (‖a‖ : ℂ)*Complex.exp (a.arg*Complex.I) := (Complex.norm_mul_exp_arg_mul_I a).symm
  have h2 : star a = (‖a‖ : ℂ)*Complex.exp (-(a.arg*Complex.I)) := by
    conv_lhs => rw [h1]
    rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [h2]
  conv_rhs => rw [h1]
  unfold cis
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring_nf
  rw [Complex.norm_mul_exp_arg_mul_I]
  ring

theorem abs_arg_one_sub {z c : ℂ} (hz : z ∈ D) (hc : ‖c‖ = 1) : |(1 - z*c).arg| < π/2 := by
  refine Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ?_)
  have h1 : ‖z*c‖ < 1 := by
    rw [norm_mul, hc, mul_one]
    exact mem_ball_zero_iff.1 hz
  have h2 := (Complex.re_le_norm (z*c)).trans_lt h1
  rw [Complex.sub_re, Complex.one_re]
  linarith

/-- A mark seen through the disk chart. -/
theorem arg_disk {u z : ℂ} (hu : u ∈ H) (hz : z ∈ D) (x : ℝ) :
    (diskChart u z - x).arg =
      (u-x).arg + (1 - z*cis (-(2*(u-x).arg))).arg - (1-z).arg := by
  set a : ℂ := u - x with ha
  have hu' : 0 < u.im := hu
  have haim : 0 < a.im := by rw [ha, Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hu'
  have ha0 : a ≠ 0 := fun h => by rw [h] at haim; exact lt_irrefl _ haim
  set c : ℂ := cis (-(2*a.arg)) with hc
  have hcn : ‖c‖ = 1 := Lib.norm_cis _
  have h1 := one_sub_ne hz
  have hA := abs_arg_one_sub hz hcn
  have hB : |(1 - z).arg| < π/2 := by
    simpa only [mul_one] using abs_arg_one_sub hz (norm_one (α := ℂ))
  have hc0 : 1 - z*c ≠ 0 := fun h => by
    have h2 : ‖z*c‖ < 1 := by
      rw [norm_mul, hcn, mul_one]
      exact mem_ball_zero_iff.1 hz
    rw [← sub_eq_zero.1 h, norm_one] at h2
    exact lt_irrefl _ h2
  have he : diskChart u z - x = a*(1 - z*c)/(1-z) := by
    have hs : a*c = star u - x := by
      rw [hc, ← star_eq_cis, ha, star_sub, Complex.star_def,
        Complex.conj_ofReal]
    unfold diskChart
    rw [eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]
    calc u - z*star u - x*(1-z) = (u - x) - z*(star u - x) := by ring
      _ = a*(1 - z*c) := by rw [← hs, ← ha]; ring
  have hang : ((diskChart u z - x).arg : Real.Angle) =
      ((a.arg + (1 - z*c).arg - (1-z).arg : ℝ) : Real.Angle) := by
    rw [he, Complex.arg_div_coe_angle (mul_ne_zero ha0 hc0) h1,
      Complex.arg_mul_coe_angle ha0 hc0, Real.Angle.coe_sub, Real.Angle.coe_add]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  have hm : 0 < (diskChart u z - x).im := by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact diskChart_mem hu hz
  have b1 := Complex.arg_nonneg_iff.2 hm.le
  have b2 := Complex.arg_le_pi (diskChart u z - x)
  have b3 := Complex.arg_nonneg_iff.2 haim.le
  have b3' : a.arg ≠ 0 := fun h => haim.ne' (Complex.arg_eq_zero_iff.1 h).2
  have b4 := Complex.arg_le_pi a
  obtain ⟨b5, b6⟩ := abs_lt.1 hA
  obtain ⟨b7, b8⟩ := abs_lt.1 hB
  have b9 : 0 < a.arg := lt_of_le_of_ne b3 b3'.symm
  have hpi := Real.pi_pos
  have k1 : (k : ℝ) < 1 := by nlinarith
  have k2 : (-1 : ℝ) < k := by nlinarith
  have k1' : k < 1 := by exact_mod_cast k1
  have k2' : -1 < k := by exact_mod_cast k2
  have k0 : k = 0 := by omega
  rw [k0, Int.cast_zero, mul_zero] at hk
  linarith

/-! ### The circle word -/

theorem list_harmonic (a : CircleWord) (K C : ℝ) (z : ℂ) :
    a.harmonic K C z = C - (a.w + (∑ i, a.ρ i * a.v i)/2)/Real.sqrt K -
      2/Real.sqrt K * (1-z*cis (-a.w)).arg -
      (a.data.map fun p => p.2.1/Real.sqrt K * (1-z*cis (-p.1)).arg).sum := by
  unfold CircleWord.harmonic
  congr 1
  exact Fin.sum_univ_fun_getElem a.data
    (fun p => p.2.1/Real.sqrt K * (1-z*cis (-p.1)).arg)

theorem cis_neg_add_turn (x : ℝ) : cis (-(x+fullTurn)) = cis (-x) := by
  unfold cis fullTurn
  rw [show ((-(x+2*π) : ℝ) : ℂ)*Complex.I = ((-x : ℝ) : ℂ)*Complex.I - 2*π*Complex.I by
    push_cast; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

theorem cis_neg_turn : cis (-fullTurn) = 1 := by
  have h := cis_neg_add_turn 0
  rw [zero_add] at h
  rw [h]
  unfold cis
  simp

theorem sum_right (u z : ℂ) (K : ℝ) (l : Marks) :
    ((l.map fun p => (2*(u-(p.1 : ℝ)).arg, p.2, (0 : ℤ))).map fun p : ℝ × ℝ × ℤ =>
      p.2.1/Real.sqrt K * (1-z*cis (-p.1)).arg).sum =
      argSum l (fun x => (1-z*cis (-(2*(u-x).arg))).arg)/Real.sqrt K := by
  unfold argSum
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

theorem sum_left (u z : ℂ) (K : ℝ) (l : Marks) :
    ((l.map fun p => (2*(u-(p.1 : ℝ)).arg+fullTurn, p.2, (0 : ℤ))).map fun p : ℝ × ℝ × ℤ =>
      p.2.1/Real.sqrt K * (1-z*cis (-p.1)).arg).sum =
      argSum l (fun x => (1-z*cis (-(2*(u-x).arg))).arg)/Real.sqrt K := by
  unfold argSum
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, cis_neg_add_turn]
    ring

theorem argSum_cons_zero (l : Marks) (g : ℝ → ℝ) : argSum ((0,0) :: l) g = argSum l g := by
  unfold argSum
  simp

theorem argSum_reverse (l : Marks) (g : ℝ → ℝ) : argSum l.reverse g = argSum l g := by
  unfold argSum
  rw [List.map_reverse, List.sum_reverse]

/-- The circle word of an interior target, up to a constant. -/
theorem harmonic_circular (w : Word) (K : ℝ) (u : ℂ) :
    ∃ c : ℝ, ∀ (C : ℝ) (z : ℂ), (w.circular K u).harmonic K C z = C - c -
      (2*(1-z*cis (-(2*(u-(0 : ℝ)).arg))).arg +
        argSum w.left (fun x => (1-z*cis (-(2*(u-x).arg))).arg) +
        argSum w.right (fun x => (1-z*cis (-(2*(u-x).arg))).arg) +
        w.balance K*(1-z).arg)/Real.sqrt K := by
  refine ⟨((w.circular K u).w + (∑ i, (w.circular K u).ρ i * (w.circular K u).v i)/2)/
    Real.sqrt K, fun C z => ?_⟩
  rw [list_harmonic]
  have h1 : (w.circular K u).w = 2*(u-(0 : ℝ)).arg := rfl
  have h2 : ((w.circular K u).data.map fun p => p.2.1/Real.sqrt K * (1-z*cis (-p.1)).arg).sum =
      argSum w.right (fun x => (1-z*cis (-(2*(u-x).arg))).arg)/Real.sqrt K +
      w.balance K/Real.sqrt K*(1-z).arg +
      argSum w.left (fun x => (1-z*cis (-(2*(u-x).arg))).arg)/Real.sqrt K := by
    change ((((0,0) :: w.right).map (fun p : ℝ × ℝ => (2*(u-(p.1 : ℝ)).arg, p.2, (0 : ℤ))) ++
      [(fullTurn, w.balance K, 0)] ++ ((0,0) :: w.left).reverse.map
        (fun p : ℝ × ℝ => (2*(u-(p.1 : ℝ)).arg+fullTurn, p.2, (0 : ℤ)))).map
        fun p : ℝ × ℝ × ℤ => p.2.1/Real.sqrt K * (1-z*cis (-p.1)).arg).sum = _
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append, sum_right, sum_left,
      argSum_reverse, argSum_cons_zero, argSum_cons_zero]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, cis_neg_turn,
      mul_one]
  rw [h2]
  have h3 : ∀ y : ℝ, (1-z*cis (-(w.circular K u).w)).arg = y ↔
      (1-z*cis (-(2*(u-(0 : ℝ)).arg))).arg = y := fun y => by rw [h1]
  rw [(h3 _).2 rfl]
  ring

/-- The pulled mean, corrected by the argument term, is the mean of the circle word. -/
theorem mean_disk {w : Word} (hw : w.ordered) {K : ℝ} (hK : 0 < K) {u : ℂ} (hu : u ∈ H)
    {z : ℂ} (hz : z ∈ D) :
    w.mean K (diskChart u z) + -chi K*(π/2 - 2*(1-z).arg) =
      (w.circular K u).harmonic K (w.diskConstant K u) z := by
  obtain ⟨c, hc⟩ := harmonic_circular w K u
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
  have hsq : Real.sqrt K*Real.sqrt K = K := Real.mul_self_sqrt hK.le
  have hz0 : ∀ l : Marks, argSum l (fun _ => 0) = 0 := fun l => by
    unfold argSum
    simp
  have hC : w.diskConstant K u = w.mean K u - chi K*(π/2) + c := by
    change w.mean K u - chi K*(π/2) - (w.circular K u).harmonic K 0 0 = _
    rw [hc]
    simp only [zero_mul, sub_zero, Complex.arg_one, hz0, mul_zero, add_zero, zero_div]
    ring
  have hd : (diskChart u z).arg = (diskChart u z - (0 : ℝ)).arg := by
    rw [Complex.ofReal_zero, sub_zero]
  have hu0 : u.arg = (u - (0 : ℝ)).arg := by rw [Complex.ofReal_zero, sub_zero]
  rw [hc, hC, mean_formula hw K (diskChart_mem hu hz), mean_formula hw K hu, hd, hu0]
  simp only [arg_disk hu hz]
  have hl : (w.left.map Prod.snd).sum = w.total .left := (N7_1H.total_eq w .left).symm
  have hr : (w.right.map Prod.snd).sum = w.total .right := (N7_1H.total_eq w .right).symm
  rw [argSum_affine, argSum_affine, hl, hr]
  have hchi : chi K = 2/Real.sqrt K - Real.sqrt K/2 := rfl
  have hb : w.balance K = K-6-w.total .left-w.total .right := rfl
  rw [hchi, hb]
  generalize argSum w.left (fun x => (u-x).arg) = A1
  generalize argSum w.right (fun x => (u-x).arg) = A2
  generalize argSum w.left (fun x => (1-z*cis (-(2*(u-x).arg))).arg) = A3
  generalize argSum w.right (fun x => (1-z*cis (-(2*(u-x).arg))).arg) = A4
  generalize (1-z).arg = B
  field_simp
  rw [show Real.sqrt K^2 = K by rw [pow_two, hsq]]
  ring

end IGBlueprint.Lib.N62_1Fin.Dk
