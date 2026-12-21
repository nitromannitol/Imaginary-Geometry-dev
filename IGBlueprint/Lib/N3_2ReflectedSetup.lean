import IGBlueprint.Lib.N3_2OneSeedTwoView
import InteractingSLE.Spec.Restart.FCKerDReflChart
import InteractingSLE.Foundations.Loewner.Reflect
import InteractingSLE.Spec.Sec7.FlowReflectCoupling

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper
open LP (reflectC)
open Restart.FCPlumb.FCKerD

/-- Reflecting the physical sources through their midpoint converts
the original right-hand row to the left-hand column. Protection
and the exact stopped Loewner hulls are carried by this isometry. -/
def sourceReflection (p : ℝ) (z : ℂ) : ℂ := reflectC z+p

theorem sourceReflection_apply_apply (p : ℝ) (z : ℂ) :
    sourceReflection p (sourceReflection p z)=z := by
  unfold sourceReflection LP.reflectC
  simp
  ring

theorem sourceReflection_injective (p : ℝ) : Function.Injective (sourceReflection p) :=
  Function.LeftInverse.injective (sourceReflection_apply_apply p)

theorem sourceReflection_isometry (p : ℝ) : Isometry (sourceReflection p) := by
  intro x y
  simp [sourceReflection,LP.isometry_reflectC.edist_eq]

theorem sourceReflection_real (p x : ℝ) : sourceReflection p (x:ℂ)=((p-x:ℝ):ℂ) := by
  rw [sourceReflection,LP.reflectC_ofReal]
  push_cast
  ring

theorem sourceReflection_image_ball (p : ℝ) (z : ℂ) (r : ℝ) :
    sourceReflection p '' ball z r=ball (sourceReflection p z) r := by
  ext w
  constructor
  · rintro ⟨v,hv,rfl⟩
    rwa [mem_ball,(sourceReflection_isometry p).dist_eq]
  · intro hw
    refine ⟨sourceReflection p w,?_,sourceReflection_apply_apply p w⟩
    rw [mem_ball,←(sourceReflection_isometry p).dist_eq,sourceReflection_apply_apply p]
    exact hw

theorem fwdHull_sourceReflection (p : ℝ) (W : ℝ→ℝ) (T : ℝ) :
    fwdHull (fun t=>p-W t) T=sourceReflection p '' fwdHull W T := by
  have hEq : (fun t=>p-W t)=(fun t=>(-W) t-(-p)) := by funext t;simp;ring
  rw [hEq,fwdHull_sub_const,LP.fwdHull_neg,image_image]
  congr 1
  funext z
  simp [sourceReflection]

theorem isHPHull_sourceReflection {K : Set ℂ} (hK : IsHPHull K) (p : ℝ) :
    IsHPHull (sourceReflection p '' K) := by
  have h := isHPHull_transl (isHPHull_image_reflectC hK) p
  simpa [transl,sourceReflection,image_image,Function.comp_def] using h

theorem reflected_protected_pair {H₁ H₂ : Set ℂ} {δ p q dd : ℝ}
    (h : A1SeedField.IsProtectedPair H₁ H₂ δ p q dd)
    (h0 : ((0:ℝ):ℂ)∈closure H₁) :
    A1SeedField.IsProtectedPair (sourceReflection p '' H₂) (sourceReflection p '' H₁) δ p (p-q) dd := by
  refine ⟨isHPHull_sourceReflection h.hull₂ p,isHPHull_sourceReflection h.hull₁ p,h.sep_pos,?_,?_ ,
    sub_pos.2 h.prot_lt,by linarith [h.prot_pos],h.rad_pos,?_⟩
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨z,hz,rfl⟩
    rw [←dist_eq_norm,(sourceReflection_isometry p).dist_eq,dist_eq_norm,norm_sub_rev]
    exact h.sep z hz a ha
  · have hh := (sourceReflection_isometry p).continuous.image_closure_subset_closure_image
      (mem_image_of_mem _ h0)
    rwa [sourceReflection_real,sub_zero] at hh
  · rw [←sourceReflection_real,←sourceReflection_image_ball,←image_union,union_comm H₂ H₁]
    exact disjoint_image_of_injective (sourceReflection_injective p) h.prot

theorem seed_coordinate_reflection {W V : ℝ→ℝ} {T : ℝ} (h : IsSeedCoordinate W V T) (p : ℝ) :
    IsSeedCoordinate (fun t=>p-W t) (fun t=>p-V t) T := by
  have hEq : (fun t : ℝ=>2/((p-V t)-(p-W t)))=fun t=> -(2/(V t-W t)) := by
    funext t
    rw [show p-V t-(p-W t)= -(V t-W t) by ring,div_neg]
  refine ⟨continuousOn_const.sub h.cont,by rw [h.zero],?_,?_,?_⟩
  · intro t ht he
    exact h.ne t ht (by linarith)
  · intro t ht
    rw [hEq]
    exact (h.integrable t ht).neg
  · intro t ht
    rw [hEq,intervalIntegral.integral_neg]
    linarith [h.eq t ht]

theorem OneSeedViewSetup.reflected {H₁ H₂ : Set ℂ} {δ p q dd Tm S T : ℝ}
    {W₁ W₂ : ℝ→ℝ} (h : OneSeedViewSetup H₁ H₂ δ p q dd Tm W₁ W₂ S T)
    (h0 : ((0:ℝ):ℂ)∈closure H₁) :
    OneSeedViewSetup (sourceReflection p '' H₂) (sourceReflection p '' H₁) δ p (p-q) dd Tm
      (fun t=>p-W₂ t) (fun t=>p-W₁ t) T S := by
  refine ⟨reflected_protected_pair h.pp h0,continuous_const.sub h.cont₂,by rw [h.zero₂,sub_self],
    h.pos₂,h.le₂,?_,continuous_const.sub h.cont₁,by rw [h.zero₁,sub_zero],h.pos₁,h.le₁,?_⟩
  · rw [fwdHull_sourceReflection];exact image_mono h.K₂
  · rw [fwdHull_sourceReflection];exact image_mono h.K₁

end IGBlueprint.Lib.N3_2
