import IGBlueprint.Lib.N24_5RayCore
import Mathlib.Analysis.Complex.Schwarz

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint N24_5Ray

/-- The normalized radius at infinity is strictly ordered when the
reciprocal exterior domains are strictly nested. The equality case
of Schwarz gives the identity transition, hence cannot occur on a
proper subdomain. -/
theorem reciprocal_capacity_strict {K L : Set ℂ} {s t : ℝ}
    {f g : SphereMap} (hK : (0:ℂ)∈K) (hL : (0:ℂ)∈L)
    (hf : reciprocalDisk K s f) (hg : reciprocalDisk L t g)
    (hsub : recip g '' D ⊂ recip f '' D) : s<t := by
  have hDo : IsOpen D := isOpen_ball
  have h0 : (0:ℂ)∈D := mem_ball_self one_pos
  have hd := differentiableOn_recip hf hK
  have hi := injOn_recip hf hK
  set E := QuantumZipper.CA.univalentOPH hDo hd hi
  let F : ℂ→ℂ := fun z=>E.symm (recip g z)
  have himg : ∀ z∈D,recip g z∈recip f '' D := fun z hz=>hsub.1 (mem_image_of_mem _ hz)
  have hFD : MapsTo F D D := by
    intro z hz
    have h : recip g z∈E.target := himg z hz
    exact E.map_target h
  have hFd : DifferentiableOn ℂ F D :=
    (QuantumZipper.CA.differentiableOn_univalentOPH_symm hDo hd hi).comp
      (differentiableOn_recip hg hL) himg
  have hF0 : F 0=0 := by
    change E.symm (recip g 0)=0
    calc
      E.symm (recip g 0)=E.symm (recip f 0) := by rw [recip_zero hg,recip_zero hf]
      _=0 := QuantumZipper.CA.univalentOPH_symm_apply_apply hDo hd hi h0
  have hcomp (z : ℂ) (hz : z∈D) : recip f (F z)=recip g z :=
    QuantumZipper.CA.univalentOPH_apply_symm_apply hDo hd hi (himg z hz)
  have hmap : MapsTo F (ball 0 1) (closedBall (F 0) 1) := by
    rw [hF0]
    exact fun z hz=>ball_subset_closedBall (hFD hz)
  have hnorm : ‖deriv F 0‖≤1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hFd hmap one_pos
  have hstrict : ‖deriv F 0‖<1 := by
    by_contra hn
    have he : ‖deriv F 0‖=1 := le_antisymm hnorm (le_of_not_gt hn)
    have hAffine := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hFd hmap h0
      (show ‖dslope F 0 0‖=(1:ℝ)/1 by simpa only [dslope_same,div_one] using he)
    have hsurj : SurjOn F D D := by
      intro y hy
      have hn0 : deriv F 0≠0 := fun h=>by rw [h,norm_zero] at he;norm_num at he
      let z := y/deriv F 0
      have hz : z∈D := by
        change dist z 0<1
        rw [dist_zero_right]
        change ‖y/deriv F 0‖<1
        rw [norm_div,he,div_one]
        exact mem_ball_zero_iff.1 hy
      refine ⟨z,hz,?_⟩
      simp only [hAffine hz,hF0,sub_zero,zero_add,dslope_same,smul_eq_mul]
      exact div_mul_cancel₀ y hn0
    apply hsub.2
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := hsurj hy
    exact ⟨z,hz,(hcomp z hz).symm⟩
  have hev : recip g=ᶠ[𝓝 0] recip f ∘ F := by
    filter_upwards [hDo.mem_nhds h0] with z hz
    exact (hcomp z hz).symm
  have hchain : deriv (recip g) 0=deriv (recip f) 0*deriv F 0 := by
    rw [hev.deriv_eq,deriv_comp 0
      (by rw [hF0];exact hd.differentiableAt (hDo.mem_nhds h0))
      (hFd.differentiableAt (hDo.mem_nhds h0)),hF0]
  have ef : deriv (recip f) 0=(Real.exp (-s):ℂ) := hf.2.2
  have eg : deriv (recip g) 0=(Real.exp (-t):ℂ) := hg.2.2
  rw [ef,eg] at hchain
  have h := congrArg norm hchain
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)] at h
  have hh : Real.exp (-t)<Real.exp (-s) := by
    rw [h]
    exact mul_lt_of_lt_one_right (Real.exp_pos _) hstrict
  have hst := Real.exp_lt_exp.1 hh
  linarith

end IGBlueprint.Lib.N24_3
