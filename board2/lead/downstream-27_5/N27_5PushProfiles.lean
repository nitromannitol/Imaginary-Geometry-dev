import IGBlueprint.Lib.N27_5CollarProfiles
import IGBlueprint.Lib.N59_2LocalPushBase
import IGBlueprint.Lib.N59_2RescaleTest
import IGBlueprint.Lib.N28_3MobiusRescaled

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Function
namespace IGBlueprint.Lib.N27_5PushProfiles
open N28_3 N27_5CollarProfiles N59_2

/-- The rescaled profile of the exact pushed test has the physical
Jacobian weight and the conjugated height-rescaled inverse map. -/
theorem rescaled_push_profile {U V : Window} {F G : ℂ→ℂ} {O : Set ℂ}
    (hO : IsOpen O) (hF : DifferentiableOn ℂ F O) (hG : DifferentiableOn ℂ G (points V))
    (hFG : ∀ z∈points V,F (G z)=z)
    (hGF : ∀ w∈O,F w∈points V → G (F w)=w)
    {P : Test V→Test U}
    (hPs : ∀ φ,tsupport (P φ : ℂ→ℝ)⊆G '' points V)
    (hPj : ∀ (φ : Test V) z,z∈points V → P φ (G z)*‖deriv G z‖^2=φ z)
    (Φ : PlaneTest) (n : ℕ) (hs : tsupport (localThin Φ n)⊆points V)
    {z : ℂ} (hz : restoreHeight (((2:ℝ)^n)⁻¹,z)∈O) :
    let D := (2:ℝ)^n
    let hD : 0<D := by dsimp [D]; positivity
    let w := verticalScale D⁻¹ (inv_ne_zero hD.ne') z
    rescaleTest (P (asTest V (localThin Φ n))) hD z =
      Φ (verticalScale D hD.ne' (F w))*‖deriv F w‖^2 := by
  intro D hD w
  have hw : w∈O := by
    have he : w=restoreHeight (D⁻¹,z) := by apply Complex.ext <;> simp [w]
    rwa [he]
  rw [rescaleTest_apply (d:=D),N59_2.local_push_formula hO hF hG hFG hGF hPs hPj _ hw]
  have hh := thin_asTest_apply Φ (d:=D) hD hs (F w)
  have he : ((F w).re:ℂ)+(D*(F w).im:ℝ)*I=verticalScale D hD.ne' (F w) := by apply Complex.ext <;> simp
  have hφ : asTest V (localThin Φ n) (F w)=D*Φ (verticalScale D hD.ne' (F w)) := by
    change (asTest V (fun q : ℂ => D*Φ (q.re+(D*q.im:ℝ)*I))) (F w)=_
    rw [hh,he]
  rw [hφ,←mul_assoc,←mul_assoc D⁻¹ D,inv_mul_cancel₀ hD.ne',one_mul]

/-- The forward conjugated height-rescaling sends the support of the
exact Jacobian-pushed thin test into its prescribed compact image. -/
theorem rescaled_push_support {U V : Window} {G : ℂ→ℂ}
    {P : Test V→Test U}
    (hPs : ∀ φ,tsupport (P φ : ℂ→ℝ)⊆G '' points V)
    (hPj : ∀ (φ : Test V) z,z∈points V → P φ (G z)*‖deriv G z‖^2=φ z)
    (hG : DifferentiableOn ℂ G (points V)) (hi : InjOn G (points V))
    (Φ : PlaneTest) (n : ℕ) (hs : tsupport (localThin Φ n)⊆points V)
    {K L : Set ℂ} (hK : tsupport Φ⊆K) (hL : IsCompact L)
    (hmap : MapsTo (fun z => verticalScale ((2:ℝ)^n) (ne_of_gt (by positivity : 0<(2:ℝ)^n))
      (G (verticalScale (((2:ℝ)^n)⁻¹) (inv_ne_zero (ne_of_gt (by positivity : 0<(2:ℝ)^n))) z))) K L) :
    tsupport (rescaleTest (P (asTest V (localThin Φ n))) (by positivity : 0<(2:ℝ)^n))⊆L := by
  let D := (2:ℝ)^n
  have hD : 0<D := by dsimp [D]; positivity
  let φ := asTest V (localThin Φ n)
  let Ψ := rescaleTest (P φ) hD
  apply closure_minimal _ hL.isClosed
  intro z hz
  have hzT : z∈tsupport Ψ := subset_tsupport _ hz
  obtain ⟨w,hw,hzw⟩ := rescaleTest_support (P φ) hD hzT
  obtain ⟨v,hv,he⟩ := hPs φ hw
  have hPnz : P φ w≠0 := by
    intro h
    apply hz
    change Ψ z=0
    rw [rescaleTest_apply (d:=D),←hzw]
    have hvw : verticalScale D⁻¹ (inv_ne_zero hD.ne') (verticalScale D hD.ne' w)=w := by apply Complex.ext <;> simp [←mul_assoc,inv_mul_cancel₀ hD.ne']
    rw [hvw,h,mul_zero]
  have hj := hPj φ v hv
  rw [he] at hj
  have hdn := QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hG hi hv
  have hφnz : φ v≠0 := by rw [←hj]; exact mul_ne_zero hPnz (pow_ne_zero _ (norm_ne_zero_iff.2 hdn))
  have htest := thin_asTest_apply Φ (d:=D) hD hs v
  have he' : ((v.re:ℂ)+(D*v.im:ℝ)*I)=verticalScale D hD.ne' v := by apply Complex.ext <;> simp
  have hΦnz : Φ (verticalScale D hD.ne' v)≠0 := by
    intro hz'
    apply hφnz
    change (asTest V (fun q : ℂ => D*Φ (q.re+(D*q.im:ℝ)*I))) v=0
    rw [htest,he',hz',mul_zero]
  have hLmem := hmap (hK (subset_tsupport _ hΦnz))
  change verticalScale D hD.ne' (G (verticalScale D⁻¹ (inv_ne_zero hD.ne') (verticalScale D hD.ne' v)))∈L at hLmem
  have hiv : verticalScale D⁻¹ (inv_ne_zero hD.ne') (verticalScale D hD.ne' v)=v := by apply Complex.ext <;> simp [←mul_assoc,inv_mul_cancel₀ hD.ne']
  rwa [hiv,he,hzw] at hLmem

end IGBlueprint.Lib.N27_5PushProfiles

#print axioms IGBlueprint.Lib.N27_5PushProfiles.rescaled_push_profile
#print axioms IGBlueprint.Lib.N27_5PushProfiles.rescaled_push_support
