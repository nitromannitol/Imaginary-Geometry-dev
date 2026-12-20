import IGBlueprint.Lib.N59_2ThinSupport
import IGBlueprint.Lib.N59_2LiteralTransport

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Function
namespace IGBlueprint.Lib.N59_2
open N28_3

/-- The Jacobian-pushed test is represented by the inverse chart on
any open local inverse neighborhood. -/
theorem local_push_formula {U V : Window} {F G : ℂ→ℂ} {O : Set ℂ}
    (hO : IsOpen O) (hF : DifferentiableOn ℂ F O) (hG : DifferentiableOn ℂ G (points V))
    (hFG : ∀ z∈points V,F (G z)=z)
    (hGF : ∀ w∈O,F w∈points V → G (F w)=w)
    {P : Test V→Test U}
    (hPs : ∀ φ,tsupport (P φ : ℂ→ℝ)⊆G '' points V)
    (hPj : ∀ (φ : Test V) z,z∈points V → P φ (G z)*‖deriv G z‖^2=φ z)
    (φ : Test V) {w : ℂ} (hw : w∈O) : P φ w=φ (F w)*‖deriv F w‖^2 := by
  by_cases hz : F w∈points V
  · have hp := hPj φ (F w) hz
    rw [hGF w hw hz] at hp
    have hFd := (hF w hw).differentiableAt (hO.mem_nhds hw)
    have hnear := hFd.continuousAt.eventually_mem (V.isOpen.mem_nhds hz)
    have he : G ∘ F =ᶠ[𝓝 w] id := ((hO.eventually_mem hw).and hnear).mono fun z hz => hGF z hz.1 hz.2
    have hderG := (hG _ hz).differentiableAt (V.isOpen.mem_nhds hz)
    have hj := ((hderG.hasDerivAt.comp w hFd.hasDerivAt).congr_of_eventuallyEq he.symm).deriv
    have hmul : deriv G (F w)*deriv F w=1 := by rw [←hj]; exact (hasDerivAt_id w).deriv
    have hn := congrArg (fun z : ℂ => ‖z‖^2) hmul
    rw [norm_mul,mul_pow,norm_one,one_pow] at hn
    calc
      P φ w = P φ w*(‖deriv G (F w)‖^2*‖deriv F w‖^2) := by rw [hn,mul_one]
      _ = _ := by rw [←mul_assoc,hp]
  · have hφ : φ (F w)=0 := image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h))
    have hP : P φ w=0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      obtain ⟨z,hz',he⟩ := hPs φ h
      exact hz (by rw [←he,hFG z hz']; exact hz')
    rw [hφ,hP,zero_mul]

/-- The rescaled profile of the exact pushed test has the physical
Jacobian weight and the conjugated height-rescaled inverse map. -/
theorem local_rescaled_push_profile {U V : Window} {F G : ℂ→ℂ} {O : Set ℂ}
    (hO : IsOpen O) (hF : DifferentiableOn ℂ F O) (hG : DifferentiableOn ℂ G (points V))
    (hFG : ∀ z∈points V,F (G z)=z)
    (hGF : ∀ w∈O,F w∈points V → G (F w)=w)
    {P : Test V→Test U}
    (hPs : ∀ φ,tsupport (P φ : ℂ→ℝ)⊆G '' points V)
    (hPj : ∀ (φ : Test V) z,z∈points V → P φ (G z)*‖deriv G z‖^2=φ z)
    (Φ : PlaneTest) (n : ℕ) (hs : tsupport (thinTest Φ n)⊆points V)
    {z : ℂ} (hz : restoreHeight (((2:ℝ)^n)⁻¹,z)∈O) :
    let D := (2:ℝ)^n
    let hD : 0<D := by dsimp [D]; positivity
    let w := verticalScale D⁻¹ (inv_ne_zero hD.ne') z
    rescaleTest (P (asTest V (thinTest Φ n))) hD z =
      Φ (verticalScale D hD.ne' (F w))*‖deriv F w‖^2 := by
  intro D hD w
  have hw : w∈O := by
    have he : w=restoreHeight (D⁻¹,z) := by apply Complex.ext <;> simp [w]
    rwa [he]
  rw [rescaleTest_apply (d:=D),local_push_formula hO hF hG hFG hGF hPs hPj _ hw]
  have hh := thin_asTest_apply Φ (d:=D) hD hs (F w)
  have he : ((F w).re:ℂ)+(D*(F w).im:ℝ)*I=verticalScale D hD.ne' (F w) := by apply Complex.ext <;> simp
  have hφ : asTest V (thinTest Φ n) (F w)=D*Φ (verticalScale D hD.ne' (F w)) := by
    change (asTest V (fun q : ℂ => D*Φ (q.re+(D*q.im:ℝ)*I))) (F w)=_
    rw [hh,he]
  rw [hφ,←mul_assoc,←mul_assoc D⁻¹ D,inv_mul_cancel₀ hD.ne',one_mul]

/-- The forward conjugated height-rescaling sends the support of the
exact Jacobian-pushed thin test into its prescribed compact image. -/
theorem local_rescaled_push_support {U V : Window} {G : ℂ→ℂ}
    {P : Test V→Test U}
    (hPs : ∀ φ,tsupport (P φ : ℂ→ℝ)⊆G '' points V)
    (hPj : ∀ (φ : Test V) z,z∈points V → P φ (G z)*‖deriv G z‖^2=φ z)
    (hG : DifferentiableOn ℂ G (points V)) (hi : InjOn G (points V))
    (Φ : PlaneTest) (n : ℕ) (hs : tsupport (thinTest Φ n)⊆points V)
    {K L : Set ℂ} (hK : tsupport Φ⊆K) (hL : IsCompact L)
    (hmap : MapsTo (fun z => verticalScale ((2:ℝ)^n) (ne_of_gt (by positivity : 0<(2:ℝ)^n))
      (G (verticalScale (((2:ℝ)^n)⁻¹) (inv_ne_zero (ne_of_gt (by positivity : 0<(2:ℝ)^n))) z))) K L) :
    tsupport (rescaleTest (P (asTest V (thinTest Φ n))) (by positivity : 0<(2:ℝ)^n))⊆L := by
  let D := (2:ℝ)^n
  have hD : 0<D := by dsimp [D]; positivity
  let φ := asTest V (thinTest Φ n)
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

end IGBlueprint.Lib.N59_2
