import IGBlueprint.Lib.N78_MhdDef
import IGBlueprint.Lib.N4_1CorrA
import IGBlueprint.Lib.N79_1EdgeLog
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N78_EdgeAngle

/-!
# Node 78.1, the means: the boundary values of the extended edge angle on the outer edge

Taken over from the other group (team/w3, commit 627cb14e, `Lib/N78_1EdgeExt.lean`), text and names unchanged, in the name space of this prefix. (l. 615 to 1012)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mye

open IGBlueprint IGBlueprint.E3

namespace Piece

/-! ### The Poisson integral of the upper half plane -/

/-- The half-plane Poisson kernel in real coordinates. -/
theorem kernel_eq (z : ℂ) (u : ℝ) :
    InteractingSLE.poissonKernelH z u = z.im / (π * ((u - z.re) ^ 2 + z.im ^ 2)) := by
  unfold InteractingSLE.poissonKernelH
  rw [InteractingSLE.PoissonH.norm_sub_ofReal_sq]

/-- The Poisson integral at `z` is the integral of the kernel at `i` against the data moved to the scale of `z`. -/
theorem integral_rescale (f : ℝ → ℝ) {z : ℂ} (hz : 0 < z.im) :
    ∫ u, InteractingSLE.poissonKernelH z u * f u =
      ∫ v, InteractingSLE.poissonKernelH Complex.I v * f (z.re + z.im * v) := by
  have h1 : ∫ u, InteractingSLE.poissonKernelH z u * f u =
      ∫ u, InteractingSLE.poissonKernelH z (z.re + u) * f (z.re + u) :=
    (integral_add_left_eq_self (μ := volume) (fun u => InteractingSLE.poissonKernelH z u * f u) z.re).symm
  have h2 : ∫ v, InteractingSLE.poissonKernelH z (z.re + z.im * v) * f (z.re + z.im * v) =
      z.im⁻¹ * ∫ u, InteractingSLE.poissonKernelH z (z.re + u) * f (z.re + u) := by
    have := Measure.integral_comp_mul_left
      (fun u => InteractingSLE.poissonKernelH z (z.re + u) * f (z.re + u)) z.im
    rw [abs_of_pos (inv_pos.2 hz), smul_eq_mul] at this
    exact this
  have h3 : ∀ v : ℝ, InteractingSLE.poissonKernelH Complex.I v * f (z.re + z.im * v) =
      z.im * (InteractingSLE.poissonKernelH z (z.re + z.im * v) * f (z.re + z.im * v)) := by
    intro v
    rw [kernel_eq, kernel_eq, Complex.I_re, Complex.I_im]
    have hD : π * ((z.re + z.im * v - z.re) ^ 2 + z.im ^ 2) = z.im ^ 2 * (π * ((v - 0) ^ 2 + 1 ^ 2)) := by
      ring
    have hs : z.im ≠ 0 := hz.ne'
    have hD1 : π * ((v - 0) ^ 2 + 1 ^ 2) ≠ 0 := by positivity
    have key : ∀ F : ℝ, z.im * (z.im / (z.im ^ 2 * (π * ((v - 0) ^ 2 + 1 ^ 2))) * F) =
        1 / (π * ((v - 0) ^ 2 + 1 ^ 2)) * F := by
      intro F
      field_simp
    rw [hD, key]
  calc ∫ u, InteractingSLE.poissonKernelH z u * f u
      = ∫ u, InteractingSLE.poissonKernelH z (z.re + u) * f (z.re + u) := h1
    _ = z.im * ∫ v, InteractingSLE.poissonKernelH z (z.re + z.im * v) * f (z.re + z.im * v) := by
        rw [h2, ← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul]
    _ = ∫ v, InteractingSLE.poissonKernelH Complex.I v * f (z.re + z.im * v) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun v => (h3 v).symm)

/-- The Poisson integral of a bounded measurable function tends to its value at every boundary point where the
function is continuous. -/
theorem poisson_limit {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ u, |f u| ≤ M) {x : ℝ}
    (hx : ContinuousAt f x) :
    Tendsto (fun z : ℂ => ∫ u, InteractingSLE.poissonKernelH z u * f u)
      (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (f x)) := by
  have hIH : Complex.I ∈ QuantumZipper.H := by show (0 : ℝ) < Complex.I.im; simp
  have hPnn : ∀ v, 0 ≤ InteractingSLE.poissonKernelH Complex.I v := fun v => by
    rw [kernel_eq, Complex.I_re, Complex.I_im]; positivity
  have hPform : InteractingSLE.poissonKernelH Complex.I = fun v : ℝ => 1 / (π * ((v - 0) ^ 2 + 1 ^ 2)) := by
    funext v; rw [kernel_eq, Complex.I_re, Complex.I_im]
  have hPc : Continuous (InteractingSLE.poissonKernelH Complex.I) := by
    rw [hPform]; exact continuous_const.div (by fun_prop) (fun v => by positivity)
  have hlim : Tendsto (fun z : ℂ => ∫ v, InteractingSLE.poissonKernelH Complex.I v * f (z.re + z.im * v))
      (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (∫ v, InteractingSLE.poissonKernelH Complex.I v * f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun v => InteractingSLE.poissonKernelH Complex.I v * M) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun z =>
        (hPc.measurable.mul (hf.comp (by fun_prop : Measurable fun v : ℝ => z.re + z.im * v))).aestronglyMeasurable
    · exact Eventually.of_forall fun z => Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hPnn v)]
        exact mul_le_mul_of_nonneg_left (hb _) (hPnn v)
    · exact (InteractingSLE.integrable_poissonKernelH hIH).mul_const M
    · refine Eventually.of_forall fun v => ?_
      have hc0 : Tendsto (fun z : ℂ => z.re + z.im * v) (𝓝 (x : ℂ)) (𝓝 ((x : ℂ).re + (x : ℂ).im * v)) :=
        (Complex.continuous_re.add (Complex.continuous_im.mul continuous_const)).tendsto _
      rw [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hc0
      exact (hx.tendsto.comp (hc0.mono_left nhdsWithin_le_nhds)).const_mul _
  have hval : ∫ v, InteractingSLE.poissonKernelH Complex.I v * f x = f x := by
    rw [integral_mul_const, InteractingSLE.integral_poissonKernelH hIH, one_mul]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (integral_rescale f hz).symm

/-! ### The disk lift at the outer edge -/

/-- The defining properties of the chosen logarithm `diskLift` of the disk coordinate. -/
theorem lift_spec (I : AnnularCut) (hI : I.marked) :
    DifferentiableOn ℂ I.diskLift I.openStrip ∧ (∀ w ∈ I.openStrip, Complex.exp (I.diskLift w) = I.diskLog w) ∧
      Tendsto I.diskLift (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) :=
  Classical.epsilon_spec (AnnularCut.exists_strip_log I hI.2.2.2.1 (AnnularCut.diskLog_facts I hI).1
    (fun w hw => ((AnnularCut.diskLog_facts I hI).2.1 w hw).2) hI.2.2.2.2.2.2.2.2.1)

/-- Every point of the outer edge is a limit of points of the open strip. -/
theorem strip_neBot (I : AnnularCut) (hI : I.marked) (y : ℝ) :
    (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)).NeBot := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have ec : Continuous fun ε : ℝ => (I.modulus : ℂ) + y * Complex.I - ε := by fun_prop
  have el : Tendsto (fun ε : ℝ => (I.modulus : ℂ) + y * Complex.I - ε) (𝓝[>] 0)
      (𝓝 ((I.modulus : ℂ) + y * Complex.I)) := by
    have := (ec.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  refine mem_closure_of_tendsto el ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hm)] with ε h0 h1
  show ((I.modulus : ℂ) + y * Complex.I - ε).re ∈ Ioo 0 I.modulus
  have h0' : 0 < ε := h0
  have h1' : ε < I.modulus := h1
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  exact ⟨by linarith, by linarith⟩

/-- At every height of the outer edge the disk lift tends to `i` times the edge angle. -/
theorem lift_tendsto (I : AnnularCut) (hI : I.marked) (y : ℝ) :
    Tendsto I.diskLift (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
      (𝓝 (Complex.I * (I.edgeAngle y : ℂ))) := by
  obtain ⟨-, -, g, hg, -, hgz, hgr, -⟩ := AnnularCut.edge_local I hI y
  have hm : 0 < I.modulus := hI.2.2.2.1
  set r := min I.modulus 1 with hr
  have rp : 0 < r := lt_min hm one_pos
  have φc : Continuous fun w : ℂ => -Complex.I * (w - (I.modulus : ℂ)) := by fun_prop
  have φp : -Complex.I * (((I.modulus : ℂ) + y * Complex.I) - (I.modulus : ℂ)) = y := by
    rw [add_sub_cancel_left]; linear_combination (-(y : ℂ)) * Complex.I_sq
  have key : ∀ᶠ w in 𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I),
      I.diskLift w = Complex.I * g (-Complex.I * (w - (I.modulus : ℂ))) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds _ rp)] with w hw hb
    have hb' : -Complex.I * (w - (I.modulus : ℂ)) ∈ Metric.ball (y : ℂ) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have e : -Complex.I * (w - (I.modulus : ℂ)) - (y : ℂ) =
          -Complex.I * (w - ((I.modulus : ℂ) + y * Complex.I)) := by
        linear_combination (-(y : ℂ)) * Complex.I_sq
      rw [e, norm_mul, norm_neg, Complex.norm_I, one_mul, ← dist_eq_norm]
      exact hb
    have him : 0 < (-Complex.I * (w - (I.modulus : ℂ))).im := by
      have h' : w.re < I.modulus := hw.2
      simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, zero_add]
      linarith
    have hw' : (I.modulus : ℂ) + Complex.I * (-Complex.I * (w - (I.modulus : ℂ))) = w := by
      linear_combination (-(w - (I.modulus : ℂ))) * Complex.I_sq
    have := (hgz _ hb' him).1
    rw [hw'] at this
    exact this
  have gc : ContinuousAt g (y : ℂ) := hg.continuousOn.continuousAt (Metric.ball_mem_nhds _ rp)
  have hφt : Tendsto (fun w : ℂ => -Complex.I * (w - (I.modulus : ℂ)))
      (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (y : ℂ)) := by
    have := (φc.tendsto ((I.modulus : ℂ) + y * Complex.I)).mono_left
      (nhdsWithin_le_nhds (s := I.openStrip))
    rwa [φp] at this
  have t : Tendsto (fun w : ℂ => Complex.I * g (-Complex.I * (w - (I.modulus : ℂ))))
      (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (Complex.I * (I.edgeAngle y : ℂ))) := by
    rw [← hgr y ⟨by linarith, by linarith⟩]
    exact (gc.tendsto.comp hφt).const_mul _
  exact t.congr' (key.mono fun w h => h.symm)

/-- At every height of the outer edge the disk coordinate tends to the point of the circle at the edge angle. -/
theorem log_tendsto (I : AnnularCut) (hI : I.marked) (y : ℝ) :
    Tendsto I.diskLog (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
      (𝓝 (Complex.exp (Complex.I * (I.edgeAngle y : ℂ)))) :=
  ((Complex.continuous_exp.tendsto _).comp (lift_tendsto I hI y)).congr'
    (eventually_mem_nhdsWithin.mono fun w hw => (lift_spec I hI).2.1 w hw)

/-- The disk coordinate does not change under a full turn of the strip. -/
theorem log_periodic (I : AnnularCut) (w : ℂ) : I.diskLog (w + fullTurn * Complex.I) = I.diskLog w := by
  have h : Complex.exp (w + fullTurn * Complex.I - I.modulus) = Complex.exp (w - I.modulus) := by
    rw [show w + (fullTurn : ℂ) * Complex.I - I.modulus = (w - I.modulus) + 2 * π * Complex.I by
      unfold fullTurn; push_cast; ring]
    exact Complex.exp_periodic _
  unfold AnnularCut.diskLog AnnularCut.logPoint
  rw [h]

/-- The edge angle vanishes at height `0`. -/
theorem angle_zero (I : AnnularCut) (hI : I.marked) : I.edgeAngle 0 = 0 := by
  have h1 := lift_tendsto I hI 0
  have h0 : (I.modulus : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = I.modulus := by simp
  have := strip_neBot I hI 0
  have h2 := (lift_spec I hI).2.2
  rw [← h0] at h2
  have := tendsto_nhds_unique h1 h2
  simpa using this

/-- The point of the circle at the edge angle comes back after a full turn of the height. -/
theorem exp_angle_periodic (I : AnnularCut) (hI : I.marked) (y : ℝ) :
    Complex.exp (Complex.I * I.edgeAngle (y + fullTurn)) = Complex.exp (Complex.I * I.edgeAngle y) := by
  have := strip_neBot I hI y
  have h1 := log_tendsto I hI (y + fullTurn)
  have h2 := log_tendsto I hI y
  have shift : Tendsto (fun w : ℂ => w + (fullTurn : ℂ) * Complex.I)
      (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
      (𝓝[I.openStrip] ((I.modulus : ℂ) + ((y + fullTurn : ℝ) : ℂ) * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous (fun w : ℂ => w + (fullTurn : ℂ) * Complex.I) := by fun_prop
      have e : (I.modulus : ℂ) + ((y + fullTurn : ℝ) : ℂ) * Complex.I =
          ((I.modulus : ℂ) + (y : ℂ) * Complex.I) + (fullTurn : ℂ) * Complex.I := by push_cast; ring
      rw [e]
      exact (hc.tendsto _).mono_left nhdsWithin_le_nhds
    · refine eventually_mem_nhdsWithin.mono fun w hw => ?_
      have hw' : w.re ∈ Ioo 0 I.modulus := hw
      show (w + (fullTurn : ℂ) * Complex.I).re ∈ Ioo 0 I.modulus
      simpa using hw'
  have h3 := h1.comp shift
  rw [show I.diskLog ∘ (fun w : ℂ => w + (fullTurn : ℂ) * Complex.I) = I.diskLog from
    funext fun w => log_periodic I w] at h3
  exact tendsto_nhds_unique h3 h2

/-- A point `exp (i a)` is `1` exactly when `a` is a whole number of turns. -/
theorem exp_I_eq_one {a : ℝ} : Complex.exp (Complex.I * a) = 1 ↔ ∃ n : ℤ, a = fullTurn * n := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h : ((a : ℂ) - ((fullTurn * n : ℝ) : ℂ)) * Complex.I = 0 := by
      unfold fullTurn; push_cast; linear_combination hn
    rcases mul_eq_zero.1 h with h | h
    · exact Complex.ofReal_injective (sub_eq_zero.1 h)
    · exact absurd h Complex.I_ne_zero
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    unfold fullTurn; push_cast; ring

/-- Strictly inside the first turn the edge angle is not a whole number of turns. -/
theorem exp_angle_ne_one (I : AnnularCut) (hI : I.marked) {y : ℝ} (hy : y ∈ Ioo 0 fullTurn) :
    Complex.exp (Complex.I * I.edgeAngle y) ≠ 1 := by
  obtain ⟨a, ha, hlim⟩ := hI.2.2.2.2.2.2.2.2.2.2 y hy
  have := strip_neBot I hI y
  have e := tendsto_nhds_unique (log_tendsto I hI y) hlim
  rw [e]
  have hc : cis a = Complex.exp (Complex.I * a) := by rw [cis, mul_comm]
  rw [hc, ne_eq, exp_I_eq_one]
  rintro ⟨n, hn⟩
  have hT : fullTurn = 2 * π := rfl
  rw [hT] at ha hn
  have ha1 : 0 < a := ha.1
  have ha2 : a < 2 * π := ha.2
  have h1 : (0 : ℝ) < n := by nlinarith [Real.pi_pos]
  have h2 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have h1' : (0 : ℤ) < n := by exact_mod_cast h1
  have h2' : n < 1 := by exact_mod_cast h2
  omega

/-- The point of the circle at the edge angle comes back after any whole number of turns. -/
theorem exp_turns (I : AnnularCut) (hI : I.marked) (t : ℝ) (k : ℤ) :
    Complex.exp (Complex.I * I.edgeAngle (t + fullTurn * k)) = Complex.exp (Complex.I * I.edgeAngle t) := by
  induction k using Int.induction_on
  · simp
  next i hi =>
    rw [show t + fullTurn * (((i : ℤ) + 1 : ℤ) : ℝ) = t + fullTurn * ((i : ℤ) : ℝ) + fullTurn by push_cast; ring,
      exp_angle_periodic I hI]
    exact hi
  next i hi =>
    rw [← hi, show t + fullTurn * ((-(i : ℤ) : ℤ) : ℝ) = (t + fullTurn * ((-(i : ℤ) - 1 : ℤ) : ℝ)) + fullTurn by
      push_cast; ring, exp_angle_periodic I hI]

/-- The edge angle is a whole number of turns exactly at the heights which are whole numbers of turns. -/
theorem exp_one_iff (I : AnnularCut) (hI : I.marked) (t : ℝ) :
    Complex.exp (Complex.I * I.edgeAngle t) = 1 ↔ ∃ k : ℤ, t = fullTurn * k := by
  have hT : 0 < fullTurn := by unfold fullTurn; positivity
  constructor
  · intro h
    by_contra hk
    have hfl := Int.floor_le (t / fullTurn)
    have hfl2 := Int.lt_floor_add_one (t / fullTurn)
    rw [le_div_iff₀ hT] at hfl
    rw [div_lt_iff₀ hT] at hfl2
    have hs0 : 0 ≤ t - fullTurn * ⌊t / fullTurn⌋ := by linarith
    have hs1 : t - fullTurn * ⌊t / fullTurn⌋ < fullTurn := by linarith
    have hsne : t - fullTurn * ⌊t / fullTurn⌋ ≠ 0 := fun h0 => hk ⟨⌊t / fullTurn⌋, by linarith⟩
    have e := exp_turns I hI (t - fullTurn * ⌊t / fullTurn⌋) ⌊t / fullTurn⌋
    rw [sub_add_cancel] at e
    exact exp_angle_ne_one I hI ⟨lt_of_le_of_ne hs0 (Ne.symm hsne), hs1⟩ (e.symm.trans h)
  · rintro ⟨k, rfl⟩
    have e := exp_turns I hI 0 k
    rw [zero_add, angle_zero I hI] at e
    simpa using e

/-- A continuous strictly increasing function that is a whole number of turns exactly at the whole numbers of
turns, and vanishes at `0`, fixes every whole number of turns. -/
theorem fixes_turns {A : ℝ → ℝ} (hA : StrictMono A) (hcA : Continuous A)
    (hZ : ∀ t, (∃ n : ℤ, A t = fullTurn * n) ↔ ∃ k : ℤ, t = fullTurn * k) (h0 : A 0 = 0) (k : ℤ) :
    A (fullTurn * k) = fullTurn * k := by
  have hT : 0 < fullTurn := by unfold fullTurn; positivity
  have between : ∀ (k : ℤ) (c : ℝ), fullTurn * k < c → c < fullTurn * k + fullTurn →
      ¬ ∃ m : ℤ, c = fullTurn * m := by
    rintro k c h1 h2 ⟨m, rfl⟩
    have a1 : (k : ℝ) < m := lt_of_mul_lt_mul_left h1 hT.le
    have a2 : (m : ℝ) < k + 1 :=
      lt_of_mul_lt_mul_left (by linarith : fullTurn * (m : ℝ) < fullTurn * ((k : ℝ) + 1)) hT.le
    have b1 : k < m := by exact_mod_cast a1
    have b2 : m < k + 1 := by exact_mod_cast a2
    omega
  have up : ∀ k : ℤ, A (fullTurn * (k : ℝ)) = fullTurn * k →
      A (fullTurn * ((k + 1 : ℤ) : ℝ)) = fullTurn * ((k + 1 : ℤ) : ℝ) := by
    intro k hk
    push_cast
    obtain ⟨n, hn⟩ := (hZ (fullTurn * ((k : ℝ) + 1))).2 ⟨k + 1, by simp⟩
    have hlt : fullTurn * (k : ℝ) < fullTurn * ((k : ℝ) + 1) := by linarith
    have h1 : A (fullTurn * k) < A (fullTurn * ((k : ℝ) + 1)) := hA hlt
    rw [hk, hn] at h1
    have kn : k < n := by
      have : (k : ℝ) < n := lt_of_mul_lt_mul_left h1 hT.le
      exact_mod_cast this
    have hnk : n = k + 1 := by
      by_contra hne
      have kn2 : k + 1 < n := by omega
      have r2 : fullTurn * ((k : ℝ) + 1) < fullTurn * n := by
        have : (k : ℝ) + 1 < n := by exact_mod_cast kn2
        exact mul_lt_mul_of_pos_left this hT
      obtain ⟨c, hc, hAc⟩ := intermediate_value_Ioo hlt.le hcA.continuousOn
        (show fullTurn * ((k : ℝ) + 1) ∈ Ioo (A (fullTurn * k)) (A (fullTurn * ((k : ℝ) + 1))) by
          rw [hk, hn]; exact ⟨hlt, r2⟩)
      exact between k c hc.1 (by linarith [hc.2]) ((hZ c).1 ⟨k + 1, by push_cast; exact hAc⟩)
    rw [hn, hnk]
    simp
  have down : ∀ k : ℤ, A (fullTurn * ((k + 1 : ℤ) : ℝ)) = fullTurn * ((k + 1 : ℤ) : ℝ) →
      A (fullTurn * (k : ℝ)) = fullTurn * k := by
    intro k hk
    push_cast at hk
    obtain ⟨n, hn⟩ := (hZ (fullTurn * (k : ℝ))).2 ⟨k, rfl⟩
    have hlt : fullTurn * (k : ℝ) < fullTurn * ((k : ℝ) + 1) := by linarith
    have h1 : A (fullTurn * k) < A (fullTurn * ((k : ℝ) + 1)) := hA hlt
    rw [hk, hn] at h1
    have nk : n < k + 1 := by
      have : (n : ℝ) < k + 1 := lt_of_mul_lt_mul_left h1 hT.le
      exact_mod_cast this
    have hnk : n = k := by
      by_contra hne
      have nk2 : n < k := by omega
      have r2 : fullTurn * (n : ℝ) < fullTurn * k :=
        mul_lt_mul_of_pos_left (by exact_mod_cast nk2) hT
      obtain ⟨c, hc, hAc⟩ := intermediate_value_Ioo hlt.le hcA.continuousOn
        (show fullTurn * (k : ℝ) ∈ Ioo (A (fullTurn * k)) (A (fullTurn * ((k : ℝ) + 1))) by
          rw [hk, hn]; exact ⟨r2, hlt⟩)
      exact between k c hc.1 (by linarith [hc.2]) ((hZ c).1 ⟨k, hAc⟩)
    rw [hn, hnk]
  induction k using Int.induction_on
  · simpa using h0
  next i hi => exact up _ hi
  next i hi => exact down _ (by rw [sub_add_cancel]; exact hi)

/-- A strictly increasing function fixing every whole number of turns stays within one turn of the identity. -/
theorem angle_bound {A : ℝ → ℝ} (hA : StrictMono A)
    (hfix : ∀ k : ℤ, A (fullTurn * k) = fullTurn * k) (u : ℝ) : |A u - u| ≤ fullTurn := by
  have hT : 0 < fullTurn := by unfold fullTurn; positivity
  have hfl := Int.floor_le (u / fullTurn)
  have hfl2 := Int.lt_floor_add_one (u / fullTurn)
  rw [le_div_iff₀ hT] at hfl
  rw [div_lt_iff₀ hT] at hfl2
  have f1 := hfix ⌊u / fullTurn⌋
  have f2 := hfix (⌊u / fullTurn⌋ + 1)
  push_cast at f2
  have m1 : A (fullTurn * ⌊u / fullTurn⌋) ≤ A u := hA.monotone (by linarith)
  have m2 : A u ≤ A (fullTurn * ((⌊u / fullTurn⌋ : ℝ) + 1)) := hA.monotone (by linarith)
  rw [abs_le]
  constructor <;> linarith

end Piece

/-- On the outer edge, both the extension `edgeExt` and the imaginary part of the disk lift tend to the edge angle.
The edge angle gains exactly one turn per turn of the height, so `edgeAngle u - u` is bounded and continuous, and the
half-plane Poisson integral of it takes its values on the boundary. -/
theorem edgeExt_outer (I : AnnularCut) (hI : I.marked) (y : ℝ) :
    Tendsto I.edgeExt (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (I.edgeAngle y)) ∧
      Tendsto (fun w => (I.diskLift w).im) (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
        (𝓝 (I.edgeAngle y)) := by
  have hcont : Continuous I.edgeAngle := AnnularCut.edgeAngle_continuous I hI
  have hmono : StrictMono I.edgeAngle := AnnularCut.edgeAngle_mono I hI
  have hfix := Piece.fixes_turns hmono hcont
    (fun t => Piece.exp_I_eq_one.symm.trans (Piece.exp_one_iff I hI t)) (Piece.angle_zero I hI)
  have hbd : ∀ u, |I.edgeAngle u - u| ≤ fullTurn := Piece.angle_bound hmono hfix
  refine ⟨?_, ?_⟩
  · have hfc : Continuous fun u => I.edgeAngle u - u := hcont.sub continuous_id
    have hP := Piece.poisson_limit (f := fun u => I.edgeAngle u - u) hfc.measurable hbd
      (hfc.continuousAt (x := y))
    have hφ : Tendsto (fun w : ℂ => -Complex.I * (w - (I.modulus : ℂ)))
        (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : Continuous (fun w : ℂ => -Complex.I * (w - (I.modulus : ℂ))) := by fun_prop
        have e : -Complex.I * (((I.modulus : ℂ) + y * Complex.I) - (I.modulus : ℂ)) = y := by
          rw [add_sub_cancel_left]; linear_combination (-(y : ℂ)) * Complex.I_sq
        have := (hc.tendsto ((I.modulus : ℂ) + y * Complex.I)).mono_left
          (nhdsWithin_le_nhds (s := I.openStrip))
        rwa [e] at this
      · refine eventually_mem_nhdsWithin.mono fun w hw => ?_
        show 0 < (-Complex.I * (w - (I.modulus : ℂ))).im
        have h' : w.re < I.modulus := hw.2
        simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.sub_re,
          Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, zero_add]
        linarith
    have him : Tendsto (fun w : ℂ => w.im) (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 y) := by
      have := (Complex.continuous_im.tendsto ((I.modulus : ℂ) + y * Complex.I)).mono_left
        (nhdsWithin_le_nhds (s := I.openStrip))
      simpa using this
    have h3 : Tendsto (fun w : ℂ => w.im + ∫ u, InteractingSLE.poissonKernelH (-Complex.I * (w - (I.modulus : ℂ))) u *
        (I.edgeAngle u - u)) (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
        (𝓝 (y + (I.edgeAngle y - y))) := him.add (hP.comp hφ)
    rw [show y + (I.edgeAngle y - y) = I.edgeAngle y by ring] at h3
    exact h3
  · have h := (Complex.continuous_im.tendsto _).comp (Piece.lift_tendsto I hI y)
    have e : (Complex.I * (I.edgeAngle y : ℂ)).im = I.edgeAngle y := by simp
    rw [e] at h
    exact h

/-! ### The turning at the outer edge -/

end IGBlueprint.Lib.N78_Mye
