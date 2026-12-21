import IGBlueprint.Lib.N3_2RawDriverBand
import InteractingSLE.Spec.ZhanGT4.D9Bound
import InteractingSLE.Spec.ZhanGT4.TwoTime2Dslope
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4 QuantumZipper

/-- A divided difference of a bounded derivative on a convex
holomorphic ball inherits its derivative bound, including at
the diagonal. -/
theorem norm_dslope_le_of_derivative {f : ℂ→ℂ} {a : ℂ} {r M : ℝ}
    (hr : 0<r) (hfd : DifferentiableOn ℂ f (ball a r))
    (hM : ∀ z∈ball a r,‖deriv f z‖≤M) {z : ℂ} (hz : z∈ball a r) :
    ‖dslope f a z‖≤M := by
  rw [dslope_eq_integral isOpen_ball (convex_ball _ _) hfd (mem_ball_self hr) hz]
  have hseg (θ : ℝ) (hθ : θ∈Icc 0 1) : a+(θ:ℂ)*(z-a)∈ball a r := by
    have h := (convex_ball a r) (mem_ball_self hr) hz (sub_nonneg.2 hθ.2) hθ.1 (by ring)
    convert h using 1
    simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=1) (f:=fun θ : ℝ=>deriv f (a+(θ:ℂ)*(z-a)))
    (fun θ hθ=>hM _ (hseg θ (by simpa [uIcc_of_le zero_le_one] using hθ)))
  simpa using h

/-- Uniform nonvanishing of the driver divided difference and
bounds for the removable time derivative of the own map follow
from the protected real derivative and the native Cauchy bounds.
All radii and constants are chosen before the path. -/
theorem exists_own_dHat_bounds {r m : ℝ} (hr : 0<r) (hm : 0<m) :
    ∃ R>0,∃ C>0,R≤r/32 ∧
      ∀ {W U a : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ} {T t : ℝ}
        (h : OwnData W K φ T a U),t∈Icc 0 T→
        Disjoint (ball (W t:ℂ) r) ((fun z=>fwdMap W t z+W t) '' K)→
        m≤(deriv (ownExt W U a φ t) (W t)).re→
        ∀ z∈ball (W t:ℂ) (2*R),
          m/2≤‖dslope (ownExt W U a φ t) (W t) z‖ ∧
          ‖dHat (ownExt W U a φ t) (W t) z‖≤C ∧
          ‖deriv (dHat (ownExt W U a φ t) (W t)) z‖≤C := by
  let Q := 384/r
  let R := min (r/32) (m/(8*Q))
  have hQ : 0<Q := by dsimp [Q];positivity
  have hR : 0<R := lt_min (by positivity) (by positivity)
  have hRr : R≤r/32 := min_le_left _ _
  let B := 2*(Q*(96+96)+96*Q)/(m/2)
  let C := B+B/R+1
  have hB : 0<B := by dsimp [B];positivity
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨R,hR,C,hC,hRr,?_⟩
  intro W U a K φ T t h ht hdisj hlow z hz
  let c : ℂ := W t
  let f := ownExt W U a φ t
  let q := dslope f c
  have hfd : DifferentiableOn ℂ f (ball c (r/2)) := (h.ownExt_props ht hdisj).1
  have hq : DifferentiableOn ℂ q (ball c (r/2)) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds c (by positivity : 0<r/2))).2 hfd
  have hqB (v : ℂ) (hv : v∈ball c (r/2)) : ‖q v‖≤96 :=
    norm_dslope_le_of_derivative (half_pos hr) hfd
      (fun w hw=>h.norm_deriv_ownExt_le ht hdisj hw) hv
  have hqD (v : ℂ) (hv : v∈ball c (r/4)) : ‖deriv q v‖≤Q := by
    have hh := norm_deriv_le_of_norm_le_ball hq hqB
      (show v∈ball c (r/2/2) by rwa [show r/2/2=r/4 by ring])
    dsimp [Q]
    convert hh using 1 <;> ring
  have hsmall : ball c (4*R)⊆ball c (r/4) := ball_subset_ball (by linarith)
  have hqLo (v : ℂ) (hv : v∈ball c (4*R)) : m/2≤‖q v‖ := by
    have hsub : closedBall c (4*R)⊆ball c (r/4) := closedBall_subset_ball (by linarith)
    have hqC : ‖q c‖≥m := by
      rw [show q c=deriv f c from dslope_same _ _]
      exact hlow.trans (Complex.re_le_norm _)
    have hbd := (convex_closedBall c (4*R)).norm_image_sub_le_of_norm_deriv_le
      (fun w hw=>hq.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) (hsub hw))))
      (fun w hw=>hqD w (hsub hw)) (mem_closedBall_self (by positivity)) (ball_subset_closedBall hv)
    have hvc := mem_ball.1 hv
    rw [dist_eq_norm] at hvc
    have hR' : R≤m/(8*Q) := min_le_right _ _
    have hprod : 4*R*Q≤m/2 := by
      have hh := (le_div_iff₀ (show 0<8*Q by positivity)).1 hR'
      nlinarith
    have hbd' : ‖q v-q c‖≤m/2 :=
      hbd.trans ((mul_le_mul_of_nonneg_left hvc.le hQ.le).trans (by simpa [mul_comm] using hprod))
    have htri := norm_sub_norm_le (q c) (q v)
    rw [norm_sub_rev] at htri
    linarith
  have hqne (v : ℂ) (hv : v∈ball c (4*R)) : q v≠0 :=
    norm_pos_iff.1 ((half_pos hm).trans_le (hqLo v hv))
  have huB (v : ℂ) (hv : v∈ball c (r/4)) : ‖dslope q c v‖≤Q :=
    norm_dslope_le_of_derivative (by positivity) (hq.mono (ball_subset_ball (by linarith))) hqD hv
  have hBnd (v : ℂ) (hv : v∈ball c (4*R)) : ‖dHat f c v‖≤B := by
    have hv4 := hsmall hv
    have hv2 := ball_subset_ball (show r/4≤r/2 by linarith) hv4
    have hc2 := mem_ball_self (show 0<r/2 by positivity)
    unfold dHat
    change ‖2*(-dslope q c v*(q v+q c)-q v*deriv q v)/q v‖≤B
    rw [norm_div,norm_mul,Complex.norm_ofNat]
    have hnum : ‖-dslope q c v*(q v+q c)-q v*deriv q v‖≤Q*(96+96)+96*Q := by
      calc
        _≤‖-dslope q c v*(q v+q c)‖+‖q v*deriv q v‖ := norm_sub_le _ _
        _≤_ := by
          rw [norm_mul,norm_neg,norm_mul]
          exact add_le_add (mul_le_mul (huB v hv4)
            ((norm_add_le _ _).trans (add_le_add (hqB v hv2) (hqB c hc2))) (norm_nonneg _) hQ.le)
            (mul_le_mul (hqB v hv2) (hqD v hv4) (norm_nonneg _) (by norm_num))
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by norm_num))
      (half_pos hm) (hqLo v hv)
  have hDh : DifferentiableOn ℂ (dHat f c) (ball c (4*R)) :=
    differentiableOn_dHat isOpen_ball (mem_ball_self (by positivity))
      (hfd.mono (hsmall.trans (ball_subset_ball (by linarith)))) hqne
  have hder := norm_deriv_le_of_norm_le_ball hDh hBnd
    (show z∈ball c (4*R/2) by rwa [show 4*R/2=2*R by ring])
  have hz' : z∈ball c (4*R) := ball_subset_ball (by positivity) hz
  refine ⟨hqLo z hz',(hBnd z hz').trans (by dsimp [C];positivity),?_⟩
  calc ‖deriv (dHat f c) z‖≤2*B/(4*R) := hder
    _≤C := by dsimp [C];field_simp [hR.ne'];nlinarith

end IGBlueprint.Lib.N3_2
