import IGBlueprint.Lib.N72_4FinMrgPts
import IGBlueprint.Lib.N72_4FinCst
import InteractingSLE.Spec.Supplement.R6RefPhase

/-!
# Node 72.4, the wall seen as a chord: the argument on the flat side

`zero_of`: a field with the boundary value `b` at a real point is the field `F`, which has the same boundary value `b`, in a real coordinate `Θ`. Then the lift
`θ` of the argument of the derivative of `Θ` tends to zero at this point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N53_3Fin.Rd (RdAt HB HB_pts HB_le hb_mono)
open QuantumZipper (Hbar)
open QuantumZipper.CA (schwarzReflect)

theorem rd_id {F : HField} {J : Set ℝ} {b y : ℝ} (hJ : IsOpen J) (hb : boundaryValue F J b) (hy : y ∈ J) : RdAt F (fun z => z) (fun _ => 0) y b := by
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hJ y hy
  rw [Real.ball_eq_Ioo] at h1
  have hle : HB y ε ≤ hWin := fun z hz => by
    have : z ∈ points (HB y ε) := hz
    rw [HB_pts] at this; exact this.2
  refine ⟨ε, hε, differentiableOn_id, fun _ _ _ _ e => e, fun z hz => hle (show z ∈ points (HB y ε) by rw [HB_pts]; exact hz), continuousOn_const, ?_⟩
  rw [N27_3Fin.pullAdd_self hle]
  exact N62_8Fin.bv_restrict hle (HB_pts y ε) hb h1 fun t ht => ht

theorem reflect_up {Θ : ℂ → ℂ} {z : ℂ} (hz : 0 ≤ z.im) : schwarzReflect Θ z = Θ z := by
  simp [schwarzReflect, hz]

/-- **The argument on the flat side.** -/
theorem zero_of {k b y δ ε : ℝ} (hk : 0 < chi k) {Θ : ℂ → ℂ} {θ : ℂ → ℝ} {F : HField} {J : Set ℝ} (hδ : 0 < δ) (hc : ContinuousOn Θ (hbc y δ))
    (hd : DifferentiableOn ℂ Θ (points (hb y δ))) (hi : InjOn Θ (points (hb y δ))) (hm : MapsTo Θ (points (hb y δ)) H)
    (hre : ∀ t ∈ Ioo (y-δ) (y+δ), (Θ t).im = 0) (hl : Lift (points (hb y δ)) Θ θ) (hJ : IsOpen J) (hF : boundaryValue F J b) (hy : (Θ y).re ∈ J)
    (hε : 0 < ε) (hεδ : ε ≤ δ) (hf : boundaryValue (coordField (HB y ε) Θ θ (chi k) F) (Ioo (y-ε) (y+ε)) b) :
    Tendsto θ (𝓝[points (hb y δ)] (y : ℂ)) (𝓝 0) := by
  have hpt : ∀ z, z ∈ points (hb y δ) ↔ z ∈ QuantumZipper.H ∩ ball (y : ℂ) δ := fun z => by
    rw [mem_hb, mem_inter_iff, mem_ball, dist_eq_norm]; exact Iff.rfl
  have hset : points (hb y δ) = QuantumZipper.H ∩ ball (y : ℂ) δ := ext hpt
  have hcl : hbc y δ = Hbar ∩ ball (y : ℂ) δ := by
    ext z; rw [mem_inter_iff, mem_ball, dist_eq_norm]; exact Iff.rfl
  have hR : InteractingSLE.R16.IsRealBoundaryConformal Θ y δ := by
    refine ⟨hset ▸ hd, hcl ▸ hc, fun z hz h0 => ?_, hset ▸ hm, hset ▸ hi⟩
    have e : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h0)
    rw [e]
    refine hre _ ?_
    rw [e, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz
    constructor <;> linarith [hz.1, hz.2]
  set K := schwarzReflect Θ with hK
  have hy0 : (y : ℂ) ∈ ball (y : ℂ) δ := mem_ball_self hδ
  have hRH : N59_2Fin.RH K y δ := ⟨hR.differentiableOn_schwarzReflect, fun t ht => (hR.im_schwarzReflect ht).2.1 (Complex.ofReal_im t)⟩
  have hdp := (hR.deriv_schwarzReflect_pos hy0).2
  -- a disc where the derivative has a positive real part
  obtain ⟨r, hr, hrδ, hpos⟩ : ∃ r > 0, r ≤ δ ∧ ∀ z ∈ ball (y : ℂ) r, 0 < (deriv K z).re := by
    have h1 : ContinuousAt (fun z => (deriv K z).re) y := Complex.continuous_re.continuousAt.comp
      ((hRH.diff.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds hy0))
    obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually (lt_mem_nhds hdp))
    exact ⟨min r δ, lt_min hr hδ, min_le_right _ _, fun z hz => h3 z (ball_subset_ball (min_le_left _ _) hz)⟩
  have hRr : N59_2Fin.RH K y r := ⟨hRH.diff.mono (ball_subset_ball hrδ), fun t ht => hRH.real t (ball_subset_ball hrδ ht)⟩
  have ha := N59_2Fin.continuousOn_arg_deriv hRr hpos
  have hsub : ∀ z ∈ QuantumZipper.H ∩ ball (y : ℂ) r, z ∈ points (hb y δ) := fun z hz => (hpt z).2 ⟨hz.1, ball_subset_ball hrδ hz.2⟩
  have hder : ∀ z ∈ QuantumZipper.H ∩ ball (y : ℂ) r, deriv K z = deriv Θ z := fun z hz => by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz.1] with w hw
    exact reflect_up (le_of_lt hw)
  -- the difference of the lifts
  have hconn : IsPreconnected (QuantumZipper.H ∩ ball (y : ℂ) r) := ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  obtain ⟨z₀, hz₀⟩ : (QuantumZipper.H ∩ ball (y : ℂ) r).Nonempty := by
    refine ⟨(y : ℂ) + ((r/2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · show 0 < ((y : ℂ) + ((r/2 : ℝ) : ℂ) * Complex.I).im
      simp; exact hr
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
  have hA : ∀ z ∈ QuantumZipper.H ∩ ball (y : ℂ) r, ArgOf (Complex.arg (deriv K z)) (deriv Θ z) := fun z hz => by
    rw [← hder z hz]
    exact N59_2Fin.argOf_principal fun h => by have := hpos z hz.2; rw [h] at this; exact lt_irrefl _ this
  obtain ⟨n, hn⟩ := arg_int (hl.2 z₀ (hsub z₀ hz₀)) (hA z₀ hz₀)
  have key : ∀ z ∈ QuantumZipper.H ∩ ball (y : ℂ) r, θ z = Complex.arg (deriv K z) + 2 * π * n := fun z hz => by
    have := N27_4Fin.lift_diff hconn (hl.1.mono hsub) (ha.mono inter_subset_right) (fun z hz => hl.2 z (hsub z hz)) hA hz hz₀
    rw [hn] at this; linarith
  -- the height
  have hKy : K y = ((Θ y).re : ℝ) := by
    rw [hK, reflect_up (Complex.ofReal_im y).ge]
    exact Complex.ext rfl (by rw [hre y ⟨by linarith, by linarith⟩]; simp)
  have hg := (rd_id hJ hF hy).germ (x := y) (κ := K) (R := r) (γ := fun z => -chi k * (Complex.arg (deriv K z) + 2 * π * n)) (c := -chi k * (2 * π * n)) hr hRr
    (fun z hz => (hR.im_schwarzReflect (ball_subset_ball hrδ hz.1)).1 hz.2)
    (fun z hz h0 => (hR.im_schwarzReflect (ball_subset_ball hrδ hz)).2.2 h0) hdp hKy
    (continuousOn_const.mul ((ha.mono inter_subset_left).add continuousOn_const)) fun t ht => by
      rw [N59_2Fin.arg_deriv_real hRr hpos t ht, zero_add]
  have hg2 := hg.congr (f' := Θ) (g' := fun z => -chi k * θ z) hr (fun z hz => (reflect_up (le_of_lt hz.2)).symm) fun z hz => by
    show -chi k * θ z = 0 + _
    rw [key z ⟨hz.2, hz.1⟩, zero_add]
  obtain ⟨e, he, a1, a2, a3, a4, a5⟩ := hg2.small hε
  have hsube : N53_3Fin.Rd.hb y ε ⊆ points (hb y δ) := fun z hz => (hpt z).2 ⟨hz.2, ball_subset_ball hεδ hz.1⟩
  have hf' := N53_3Fin.Rd.bv_small (U := hWin) he.2 (hd.mono hsube) (hi.mono hsube) (fun z hz => hm (hsube hz)) (continuousOn_const.mul (hl.1.mono hsube)) hf
  have e1 := N59_2Fin.boundaryValue_unique isOpen_Ioo ⟨y, by constructor <;> linarith [he.1]⟩ a5 hf'
  have hn0 : (n : ℝ) = 0 := by
    have h2 : chi k * (2 * π * n) = 0 := by linarith
    have h3 : 2 * π * (n : ℝ) = 0 := (mul_eq_zero.1 h2).resolve_left hk.ne'
    exact (mul_eq_zero.1 h3).resolve_left (by positivity)
  -- the limit
  have h1 : Tendsto (fun z => Complex.arg (deriv K z)) (𝓝[points (hb y δ)] (y : ℂ)) (𝓝 0) := by
    have := (ha.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))).tendsto
    rw [N59_2Fin.arg_deriv_real hRr hpos y (mem_ball_self hr)] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (y : ℂ) hr)] with z hz hz'
  rw [key z ⟨((hpt z).1 hz).1, hz'⟩, hn0]; ring

end IGBlueprint.Lib.N72_4Fin.Mg
