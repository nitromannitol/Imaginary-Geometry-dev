import IGBlueprint.Lib.N4_1BVReflect
import InteractingSLE.Spec.Sec7.R5LiftOrder
import QuantumZipper.Proofs.Complex.BasicsCayley
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! Rectification of a reflected round coordinate at one contact point. The normalized
half-plane coordinate has a genuine local image collar, even if the original target
boundary has complicated geometry. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex Metric
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N4_1BVFlat

open QuantumZipper (H)
open QuantumZipper.CA (cayleyInv)
open IGBlueprint.Lib.N4_1

/-- An analytic extension into the circle along the genuine diameter can be rotated and
mapped to the half-plane so the contact value is zero and the image contains an open
half-ball there. -/
theorem local_collar_of_round_extension {g G : ℂ → ℂ} {x r : ℝ} (hr : 0 < r)
    (hG : DifferentiableOn ℂ G (ball (x : ℂ) r))
    (hEq : EqOn G g (ball (x : ℂ) r ∩ H))
    (hreal : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → ‖G z‖ = 1)
    (hmap : MapsTo g (ball (x : ℂ) r ∩ H) (ball (0 : ℂ) 1)) :
    ∃ β : ℂ, ‖β‖ = 1 ∧ Tendsto (fun z => cayleyInv (β*g z)) (𝓝[H] (x : ℂ)) (𝓝 0) ∧
      ∃ ε > 0, ball (0 : ℂ) ε ∩ H ⊆ (fun z => cayleyInv (β*g z)) '' (ball (x : ℂ) r ∩ H) := by
  have hxB : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self hr
  have hxN := hreal x hxB (ofReal_im x)
  let β := -conj (G x)
  have hβ : ‖β‖ = 1 := by simp [β,hxN]
  have hβx : β * G x = -1 := by
    change -conj (G x) * G x = -1
    rw [neg_mul, mul_comm (conj (G x)) (G x), mul_conj',hxN]
    norm_num
  have hGc : ContinuousAt (fun z => β*G z) (x : ℂ) :=
    continuousAt_const.mul ((hG.differentiableAt (isOpen_ball.mem_nhds hxB)).continuousAt)
  have h₁ : ∀ᶠ z in 𝓝 (x : ℂ), β*G z ≠ 1 :=
    hGc.tendsto.eventually (isOpen_ne.mem_nhds (by rw [hβx]; norm_num))
  obtain ⟨s,hs,hss⟩ := Metric.eventually_nhds_iff.1 h₁
  let R := min s r / 2
  have hR : 0 < R := by positivity
  have hRr : R < r := by dsimp [R]; linarith [min_le_right s r]
  have hRs : R < s := by dsimp [R]; linarith [min_le_left s r]
  let B := ball (x : ℂ) R
  have hBr : B ⊆ ball (x : ℂ) r := ball_subset_ball hRr.le
  have hn (z : ℂ) (hz : z ∈ B) : β*G z ≠ 1 := hss (ball_subset_ball hRs.le hz)
  let F := fun z : ℂ => cayleyInv (β*G z)
  have hFd : DifferentiableOn ℂ F B := by
    intro z hz
    have h := QuantumZipper.CA.differentiableAt_cayleyInv (hn z hz)
    exact (h.comp z ((hG.differentiableAt (isOpen_ball.mem_nhds (hBr hz))).const_mul β)).differentiableWithinAt
  have hF0 : F x = 0 := by
    change cayleyInv (β*G x) = 0
    rw [hβx]
    simp [cayleyInv]
  have hFr (z : ℂ) (hz : z ∈ B) (hzi : z.im = 0) : (F z).im = 0 := by
    have hN : ‖β*G z‖ = 1 := by rw [norm_mul,hβ,hreal z (hBr hz) hzi,mul_one]
    change (cayleyInv (β*G z)).im = 0
    rw [QuantumZipper.CA.im_cayleyInv,hN]
    norm_num
  have hfEq (z : ℂ) (hz : z ∈ B) (hzi : 0 < z.im) : F z = cayleyInv (β*g z) := by
    change cayleyInv (β*G z) = _
    rw [hEq ⟨hBr hz,hzi⟩]
  have hFp (z : ℂ) (hz : z ∈ B) (hzi : 0 < z.im) : 0 < (F z).im := by
    rw [hfEq z hz hzi]
    apply QuantumZipper.CA.cayleyInv_mem_H
    rw [mem_ball_zero_iff,norm_mul,hβ,one_mul]
    exact mem_ball_zero_iff.1 (hmap ⟨hBr hz,hzi⟩)
  obtain ⟨P,hP,hPF,hPc⟩ := reflection_conj F x R hR (hFd.continuousOn.mono inter_subset_left)
    (hFd.mono inter_subset_left) hFr
  have hx : (x : ℂ) ∈ B := mem_ball_self hR
  have hPx : P x = 0 := (hPF x hx (by simp)).trans hF0
  have hPr (z : ℂ) (hz : z ∈ B) (hzi : z.im = 0) : (P z).im = 0 := by rw [hPF z hz hzi.ge]; exact hFr z hz hzi
  have hPp (z : ℂ) (hz : z ∈ H ∩ B) : 0 < (P z).im := by rw [hPF z hz.2 hz.1.le]; exact hFp z hz.2 hz.1
  have hPnc : ¬ ∀ᶠ z in 𝓝 (x : ℂ), P z = P x := by
    intro h
    obtain ⟨η,hη,hηg⟩ := Metric.eventually_nhds_iff.1 h
    let d := min η R / 2
    have hd : 0 < d := by positivity
    have hdη : d < η := by dsimp [d]; linarith [min_le_left η R]
    have hdR : d < R := by dsimp [d]; linarith [min_le_right η R]
    let z := (x : ℂ) + (d : ℂ)*I
    have hdist : dist z (x : ℂ) = d := by
      rw [Complex.dist_eq]
      change ‖(x : ℂ)+(d : ℂ)*I-(x : ℂ)‖ = d
      rw [add_sub_cancel_left,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hd]
    have hzH : z ∈ H := by change 0 < z.im; simpa [z] using hd
    have he := hηg (show dist z (x : ℂ) < η by rw [hdist]; exact hdη)
    have hp := hPp z ⟨hzH,show dist z (x : ℂ) < R by rw [hdist]; exact hdR⟩
    rw [he,hPx,zero_im] at hp
    exact (lt_irrefl _) hp
  have hder := InteractingSLE.Sec7.R5Lift.deriv_ne_zero_of_real_of_im_pos hR hP hPr hPp hPnc
  have hstrict : HasStrictDerivAt P (deriv P x) x :=
    ((hP.analyticAt (isOpen_ball.mem_nhds hx)).contDiffAt (n := 1)).hasStrictDerivAt one_ne_zero
  have hImg : P '' B ∈ 𝓝 (0 : ℂ) := by
    rw [← hPx,← hstrict.map_nhds_eq hder]
    exact Filter.image_mem_map (ball_mem_nhds _ hR)
  obtain ⟨ε,hε,hεP⟩ := Metric.mem_nhds_iff.1 hImg
  refine ⟨β,hβ,?_,ε,hε,?_⟩
  · have hcont := (hFd.differentiableAt (isOpen_ball.mem_nhds hx)).continuousAt.tendsto
    rw [hF0] at hcont
    refine (hcont.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds _ hR),self_mem_nhdsWithin] with z hz hzi
    exact hfEq z hz hzi
  · rintro y ⟨hy,hyH⟩
    obtain ⟨z,hz,rfl⟩ := hεP hy
    have hzpos : 0 < z.im := by
      rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
      · exact (not_lt_of_ge (show 0 ≤ (P z).im from hyH.le) (im_neg_of_lower hFp hPc hz hneg)).elim
      · exact ((show 0 < (P z).im from hyH).ne' (hPr z hz hzero)).elim
      · exact hpos
    exact ⟨z,⟨hBr hz,hzpos⟩,(hfEq z hz hzpos).symm.trans (hPF z hz hzpos.le).symm⟩

end IGBlueprint.Lib.N4_1BVFlat
