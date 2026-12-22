import IGBlueprint.Lib.N21_3Kern
import IGBlueprint.Lib.N24_3Capacity
import IGBlueprint.Lib.N24_3LogGenerator

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N24_5Ray SphereTopology

/-- The normalized inverse increment of the two actual nested
exterior charts. The derivative normalization is exactly the
difference of the actual logarithmic capacities. -/
theorem actual_normalized_increment {K L : Set ℂ} {s t : ℝ}
    {f g : SphereMap} (hK : (0:ℂ)∈K) (hL : (0:ℂ)∈L)
    (hf : reciprocalDisk K s f) (hg : reciprocalDisk L t g)
    (hsub : recip g '' D⊆recip f '' D) :
    ∃ F : ℂ→ℂ,DifferentiableOn ℂ F D ∧ InjOn F D ∧ MapsTo F D D ∧
      F 0=0 ∧ deriv F 0=Complex.exp (-((t-s:ℝ):ℂ)) ∧
      ∀ z∈D,f (pt (F z))=g (pt z) := by
  have hDo : IsOpen D := isOpen_ball
  have h0 : (0:ℂ)∈D := mem_ball_self one_pos
  have hd := differentiableOn_recip hf hK
  have hi := injOn_recip hf hK
  let E := QuantumZipper.CA.univalentOPH hDo hd hi
  let F := fun z=>E.symm (recip g z)
  have himg : ∀ z∈D,recip g z∈recip f '' D := fun z hz=>hsub (mem_image_of_mem _ hz)
  have hFD : MapsTo F D D := fun z hz=>E.map_target (himg z hz)
  have hFd : DifferentiableOn ℂ F D :=
    (QuantumZipper.CA.differentiableOn_univalentOPH_symm hDo hd hi).comp
      (differentiableOn_recip hg hL) himg
  have hF0 : F 0=0 := by
    change E.symm (recip g 0)=0
    rw [recip_zero hg]
    have h := QuantumZipper.CA.univalentOPH_symm_apply_apply hDo hd hi h0
    rw [recip_zero hf] at h
    exact h
  have hcomp (z : ℂ) (hz : z∈D) : recip f (F z)=recip g z :=
    QuantumZipper.CA.univalentOPH_apply_symm_apply hDo hd hi (himg z hz)
  have hFi : InjOn F D := by
    intro z hz w hw he
    exact injOn_recip hg hL hz hw ((hcomp z hz).symm.trans
      ((congrArg (recip f) he).trans (hcomp w hw)))
  have hev : recip g=ᶠ[𝓝 0] recip f∘F := by
    filter_upwards [hDo.mem_nhds h0] with z hz
    exact (hcomp z hz).symm
  have hchain : deriv (recip g) 0=deriv (recip f) 0*deriv F 0 := by
    rw [hev.deriv_eq,deriv_comp 0
      (by rw [hF0];exact hd.differentiableAt (hDo.mem_nhds h0))
      (hFd.differentiableAt (hDo.mem_nhds h0)),hF0]
  have ef : deriv (recip f) 0=(Real.exp (-s):ℂ) := hf.2.2
  have eg : deriv (recip g) 0=(Real.exp (-t):ℂ) := hg.2.2
  rw [ef,eg] at hchain
  have hder : deriv F 0=Complex.exp (-((t-s:ℝ):ℂ)) := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (-s)))
    rw [←hchain,←Complex.ofReal_neg,←Complex.ofReal_exp,←Complex.ofReal_mul,←Real.exp_add]
    congr 2
    ring
  refine ⟨F,hFd,hFi,hFD,hF0,hder,?_⟩
  intro z hz
  have hfn : f (pt (F z))≠pt 0 := fun he=>
    (IGBlueprint.Lib.N21_3.unboundedComp_subset K (hf.1.1.2.2.1.mapsTo (mem_image_of_mem pt (hFD hz)))) ⟨0,hK,he.symm⟩
  have hgn : g (pt z)≠pt 0 := fun he=>
    (IGBlueprint.Lib.N21_3.unboundedComp_subset L (hg.1.1.2.2.1.mapsTo (mem_image_of_mem pt hz))) ⟨0,hL,he.symm⟩
  have h := congrArg (fun z : ℂ=>invert (pt z)) (hcomp z hz)
  rw [show invert (pt (recip f (F z)))=f (pt (F z)) from IGBlueprint.Lib.N21_3.invert_pt_value_invert hfn,
    show invert (pt (recip g z))=g (pt z) from IGBlueprint.Lib.N21_3.invert_pt_value_invert hgn] at h
  exact h

/-- Coordinate transitions commute with the actual normalized
nested inverse increments. This also identifies the relative
filled-hull complement on the full target disk. -/
theorem nested_increment_conjugacy {f g f' g' : SphereMap}
    {W : Sph→ Sph} {F G A B : ℂ→ℂ}
    (hF : MapsTo F D D) (hG : MapsTo G D D)
    (hA : BijOn A D D) (hB : BijOn B D D)
    (hf' : InjOn f' disc)
    (hfg : ∀ z∈D,f (pt (F z))=g (pt z))
    (hfg' : ∀ z∈D,f' (pt (G z))=g' (pt z))
    (hAeq : ∀ z∈D,f' (pt (A z))=W (f (pt z)))
    (hBeq : ∀ z∈D,g' (pt (B z))=W (g (pt z))) :
    (∀ z∈D,G (B z)=A (F z)) ∧ G '' D=A '' (F '' D) ∧
      D\(G '' D)=A '' (D\(F '' D)) := by
  have he (z : ℂ) (hz : z∈D) : G (B z)=A (F z) := by
    apply OnePoint.coe_injective
    apply hf' (mem_image_of_mem pt (hG (hB.mapsTo hz)))
      (mem_image_of_mem pt (hA.mapsTo (hF hz)))
    rw [hfg' (B z) (hB.mapsTo hz),hBeq z hz,hAeq (F z) (hF hz),hfg z hz]
  have hEq : G '' D=A '' (F '' D) := by
    calc G '' D=G '' (B '' D) := congrArg (Set.image G) hB.image_eq.symm
      _=A '' (F '' D) := by
        rw [image_image,image_image]
        exact Set.image_congr (fun z hz=>he z hz)
  refine ⟨he,hEq,?_⟩
  calc D\(G '' D)=A '' D\(A '' (F '' D)) := by rw [hA.image_eq,hEq]
    _=A '' (D\(F '' D)) := (hA.injOn.image_sdiff_subset hF.image_subset).symm

end IGBlueprint.Lib.N24_3
