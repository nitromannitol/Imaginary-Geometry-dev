import IGBlueprint.Lib.N67_1FinExc
import IGBlueprint.Lib.N59_1FinFld
import IGBlueprint.Lib.N5_3LiftDivide

/-!
# Node 67.1: the field and the argument under the exchange

`Swp k y gA gB`: `gA` is the field `gB` seen through `ζ ↦ -1/ζ`, with the argument which is zero at the real points on the side of `y`.
`cross_lift`, `cross_field`, `cross_flat`: the argument of the coordinate change `P` of `Cross`, the relation of the two fields in the charts, and the limit of the
argument at free points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (isOpen_uh)
open QuantumZipper (Hbar)

/-- `gA` is `gB` seen through the exchange; the argument is zero at real points on the side of `y`. -/
def Swp (k y : ℝ) (gA gB : HField) : Prop := gA = coordField hWin (fun ζ => -ζ⁻¹) (fun ζ => -2 * Complex.arg (y * ζ)) (chi k) gB

variable {r r' x y ρ : ℝ} {σ : Side} {T T' U : Set ℂ} {fA fB P : ℂ → ℂ} {θA θB : ℂ → ℝ}

/-- The argument of the coordinate change. -/
def turnOf (y : ℝ) (fA P : ℂ → ℂ) (θA θB : ℂ → ℝ) (z : ℂ) : ℝ := (-2 * Complex.arg (y * fA z) + θA z) - θB (P z)

theorem h_ne {z : ℂ} (hz : z ∈ H) : z ≠ 0 := fun h => by rw [h] at hz; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)

theorem inv_diff : DifferentiableOn ℂ (fun ζ : ℂ => -ζ⁻¹) H := fun _ hz => ((hasDerivAt_inv (h_ne hz)).neg).differentiableAt.differentiableWithinAt

theorem inv_inj : InjOn (fun ζ : ℂ => -ζ⁻¹) H := fun _ _ _ _ h => inv_injective (neg_injective h)

theorem inv_up : MapsTo (fun ζ : ℂ => -ζ⁻¹) H H := fun z hz => by
  have h1 : 0 < z.im := hz
  show 0 < (-z⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos h1 (Complex.normSq_pos.2 (h_ne hz))

theorem arg_slit {y : ℝ} (hy : y ≠ 0) {z : ℂ} (hz : z ∈ H) : (y : ℂ) * z ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
  rw [Complex.im_ofReal_mul]
  exact mul_ne_zero hy (ne_of_gt hz)

theorem arg_cont {y : ℝ} (hy : y ≠ 0) : ContinuousOn (fun ζ : ℂ => -2 * Complex.arg (y * ζ)) H := fun z hz => by
  have h1 : ContinuousAt (fun ζ : ℂ => (y : ℂ) * ζ) z := continuousAt_const.mul continuousAt_id
  exact (continuousAt_const.mul (ContinuousAt.comp (g := Complex.arg) (f := fun ζ : ℂ => (y : ℂ) * ζ) (Complex.continuousAt_arg (arg_slit hy hz)) h1)).continuousWithinAt

theorem cross_lift (hy : y ≠ 0) (hA : Plate fA θA) (hB : Plate fB θB) (hU : IsOpen U) (hP : Cross σ fA fB U P) :
    Lift (U ∩ H) P (turnOf y fA P θA θB) := by
  have ho : IsOpen (U ∩ H) := hU.inter isOpen_uh
  have hm : MapsTo P (U ∩ H) H := fun z hz => hP.up z hz.1 hz.2
  refine ⟨ContinuousOn.sub (ContinuousOn.add ?_ (hA.lift.1.mono inter_subset_right)) (hB.lift.1.comp (hP.diff.continuousOn.mono inter_subset_left) hm),
    fun z hz => ?_⟩
  · exact (arg_cont hy).comp (hA.hol.continuousOn.mono inter_subset_right) fun z hz => hA.up hz.2
  have hfz : fA z ∈ H := hA.up hz.2
  have hf0 := h_ne hfz
  have hdz := hP.diff.differentiableAt (hU.mem_nhds hz.1)
  have hdA := hA.hol.differentiableAt (isOpen_uh.mem_nhds hz.2)
  have hdB := hB.hol.differentiableAt (isOpen_uh.mem_nhds (hm hz))
  have h1 : fB ∘ P =ᶠ[𝓝 z] fun w => -(fA w)⁻¹ := by
    filter_upwards [ho.mem_nhds hz] with w hw
    exact (hP.eq w hw.1 (H_sub hw.2)).2
  have h2 : deriv fB (P z) * deriv P z = deriv fA z / fA z ^ 2 := by
    have h3 : HasDerivAt (fun w => -(fA w)⁻¹) (-(-deriv fA z / fA z ^ 2)) z := (hdA.hasDerivAt.inv hf0).neg
    rw [← deriv_comp z hdB hdz, h1.deriv_eq, h3.deriv, neg_div, neg_neg]
  have a1 := argOf_sq (e := 1) one_pos hy hf0
  have a2 := N4_5X.argOf_mul a1 (hA.lift.2 z hz.2)
  have h3 : ((1 : ℝ) : ℂ) / fA z ^ 2 * deriv fA z = deriv fA z / fA z ^ 2 := by push_cast; ring
  rw [h3, ← h2] at a2
  have a3 := N5_3LiftDivide.argOf_quotient a2 (hB.lift.2 _ (hm hz))
  rwa [mul_div_cancel_left₀ _ (hB.lift.2 _ (hm hz)).1] at a3

theorem cross_field (hy : y ≠ 0) (hA : Plate fA θA) (hB : Plate fB θB) (hU : IsOpen U) (hP : Cross σ fA fB U P) {k : ℝ} {gA gB : HField}
    (hg : Swp k y gA gB) : restrictField (upWin hU) (coordField hWin fA θA (chi k) gA) =
      coordField (upWin hU) P (turnOf y fA P θA θB) (chi k) (coordField hWin fB θB (chi k) gB) := by
  have hle : upWin hU ≤ hWin := fun z hz => hz.2
  have hm : MapsTo P (points (upWin hU)) (points hWin) := fun z hz => hP.up z hz.1 hz.2
  have hl := cross_lift hy hA hB hU hP
  have h0 : coordField hWin fA θA (chi k) gA = coordField hWin (fun z => -(fA z)⁻¹) (fun z => -2 * Complex.arg (y * fA z) + θA z) (chi k) gB := by
    rw [show gA = _ from hg]
    exact N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hWin) (chi k) (f := fun ζ => -ζ⁻¹) (a := fun ζ => -2 * Complex.arg (y * ζ))
      inv_diff inv_inj inv_up (arg_cont hy) hA.hol hA.inj hA.up hA.lift.1 (fun z _ => rfl) (fun z _ => rfl) gB
  have hc : ContinuousOn (fun z => -2 * Complex.arg (y * fA z) + θA z) H :=
    ((arg_cont hy).comp hA.hol.continuousOn hA.up).add hA.lift.1
  rw [h0]
  have h1 := N21_2.restrictField_pullAdd (U := hWin) (V := hWin) (f := fun z => -(fA z)⁻¹) (b := fun z => -chi k * (-2 * Complex.arg (y * fA z) + θA z)) hle
    (inv_diff.comp hA.hol hA.up) (inv_inj.comp hA.inj hA.up) (inv_up.comp hA.up) (continuousOn_const.mul hc) gB
  refine h1.trans ?_
  exact (N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := upWin hU) (chi k) hB.hol hB.inj hB.up hB.lift.1
    (hP.diff.mono fun z (hz : z ∈ U ∩ H) => hz.1) (hP.inj.mono fun z (hz : z ∈ U ∩ H) => hz.1) hm hl.1
    (fun z (hz : z ∈ U ∩ H) => (hP.eq z hz.1 (H_sub hz.2)).2) (fun z _ => by unfold turnOf; ring) gB).symm

/-- The argument of the coordinate change is zero at free points close to the tip. -/
theorem cross_flat (tA : Tip r σ T x fA θA) (tB : Tip r' σ T' (-x⁻¹) fB θB) (hy : ρ < |y|) (hU : IsOpen U) (hP : Cross σ fA fB U P)
    (hsub : ∀ z ∈ U, z ∈ Hbar → fA z ∈ ball (y : ℂ) ρ) {w : ℝ} (hw : w ∈ σ.ray) (hwU : (w : ℂ) ∈ U) :
    Tendsto (turnOf y fA P θA θB) (𝓝[H] (w : ℂ)) (𝓝 0) := by
  have nz : ∀ {w : ℝ}, w ∈ σ.ray → w ≠ 0 := fun {w} h1 h2 => by
    rw [h2] at h1; exact absurd (show (0 : ℝ) < σ.sign * 0 from h1) (by simp)
  have h1 := tA.flat w (nz hw) (tA.free w hw)
  obtain ⟨h2, h3⟩ := hP.ray w hw hwU
  have h4 := tB.flat _ (nz h3) (tB.free _ h3)
  rw [← h2] at h4
  have h5 : Tendsto P (𝓝[H] (w : ℂ)) (𝓝[H] (P w)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((hP.diff.differentiableAt (hU.mem_nhds hwU)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hwU)] with z hz hz'
      exact hP.up z hz' hz
  have h6 : Tendsto (fun z => -2 * Complex.arg (y * fA z)) (𝓝[H] (w : ℂ)) (𝓝 0) := by
    have h7 := real_of (tA.im_ray hw)
    have h8 := hsub _ hwU (real_mem w)
    have h9 : 0 < y * (fA w).re := by
      rw [h7, mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h8
      have h10 : -(|y| * |(fA w).re - y|) ≤ y * ((fA w).re - y) := by rw [← abs_mul]; exact neg_abs_le _
      have h12 : 0 < |y| := (abs_nonneg _).trans_lt (h8.trans hy)
      have h11 : |y| * |(fA w).re - y| < |y| * |y| := mul_lt_mul_of_pos_left (h8.trans hy) h12
      rw [abs_mul_abs_self] at h11
      nlinarith
    have h10 : (y : ℂ) * fA w = ((y * (fA w).re : ℝ) : ℂ) := by rw [Complex.ofReal_mul, ← h7]
    have h11 : (y : ℂ) * fA w ∈ Complex.slitPlane := by rw [h10]; exact Complex.ofReal_mem_slitPlane.2 h9
    have h12 : Tendsto (fun z => (y : ℂ) * fA z) (𝓝[H] (w : ℂ)) (𝓝 ((y : ℂ) * fA w)) :=
      (((tA.plate.cont w (real_mem w)).tendsto.mono_left (nhdsWithin_mono _ H_sub))).const_mul _
    have h13 := ((Complex.continuousAt_arg h11).tendsto.comp h12).const_mul (-2 : ℝ)
    rw [h10, Complex.arg_ofReal_of_nonneg h9.le, mul_zero] at h13
    exact h13
  have := (h6.add h1).sub (h4.comp h5)
  rwa [add_zero, sub_zero] at this

end IGBlueprint.Lib.N67_1Fin
