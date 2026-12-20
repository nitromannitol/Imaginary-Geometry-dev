import IGBlueprint.Lib.N59_2LiteralTransport
import IGBlueprint.Lib.N28_3MobiusBank
import IGBlueprint.Lib.N59_2RescaledCompact

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
open QuantumZipper.CA
namespace IGBlueprint.Lib.N59_2
open N28_3

/-- For an actual test transported by the inverse real Möbius map,
the pointwise push formula holds on the entire open half-plane, even
outside the local chart window. -/
theorem mobius_push_formula {U V : Window} {a b c d : ℝ}
    (hdet : 0<a*d-b*c)
    (hVH : points V⊆H)
    {P : Test V→Test U}
    (hPs : ∀ φ,tsupport (P φ : ℂ→ℝ)⊆realMobius d (-b) (-c) a '' points V)
    (hPj : ∀ (φ : Test V) z,z∈points V →
      P φ (realMobius d (-b) (-c) a z)*‖deriv (realMobius d (-b) (-c) a) z‖^2=φ z)
    (φ : Test V) {w : ℂ} (hw : w∈H) :
    P φ w=φ (realMobius a b c d w)*‖deriv (realMobius a b c d) w‖^2 := by
  let F := realMobius d (-b) (-c) a
  let G := realMobius a b c d
  have hdet' : 0<d*a-(-b)*(-c) := by nlinarith
  have hGw : G w∈H := realMobius_mem_H hdet hw
  have hFG : F (G w)=w := realMobius_inv_apply hdet hw
  have hGF (z : ℂ) (hz : z∈H) : G (F z)=z := by
    have h := realMobius_inv_apply hdet' hz
    simpa only [neg_neg] using h
  by_cases hz : G w∈points V
  · have hp := hPj φ (G w) hz
    change P φ (F (G w))*‖deriv F (G w)‖^2=φ (G w) at hp
    rw [hFG] at hp
    have hderF := (hasDerivAt_realMobius (a:=d) (b:=-b) (realMobius_denom_ne_zero hdet' hGw)).differentiableAt.hasDerivAt
    have hderG := (hasDerivAt_realMobius (a:=a) (b:=b) (realMobius_denom_ne_zero hdet hw)).differentiableAt.hasDerivAt
    have he : F ∘ G =ᶠ[𝓝 w] id := (QuantumZipper.isOpen_H.eventually_mem hw).mono
      (fun z hz => realMobius_inv_apply hdet hz)
    have hj := ((hderF.comp w hderG).congr_of_eventuallyEq he.symm).deriv
    have hmul : deriv F (G w)*deriv G w=1 := by
      rw [←hj]
      exact (hasDerivAt_id w).deriv
    have hn := congrArg (fun z : ℂ => ‖z‖^2) hmul
    rw [norm_mul,mul_pow,norm_one,one_pow] at hn
    calc
      P φ w = P φ w*(‖deriv F (G w)‖^2*‖deriv G w‖^2) := by rw [hn,mul_one]
      _ = _ := by rw [←mul_assoc,hp]
  · have hφ : φ (G w)=0 := image_eq_zero_of_notMem_tsupport
      (fun h => hz (φ.tsupport_subset h))
    have hP : P φ w=0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      obtain ⟨v,hv,he⟩ := hPs φ h
      have hv' := hGF v (hVH hv)
      change F v=w at he
      rw [he] at hv'
      exact hz (hv'.symm ▸ hv)
    rw [hφ,hP,zero_mul]

/-- Rescaling the pushed thin test yields the exact rescaled inverse
Möbius profile and its physical Jacobian weight. -/
theorem rescaled_mobius_push_profile {U V : Window} {a b c d : ℝ}
    (hdet : 0<a*d-b*c) (hVH : points V⊆H)
    {P : Test V→Test U}
    (hPs : ∀ φ,tsupport (P φ : ℂ→ℝ)⊆realMobius d (-b) (-c) a '' points V)
    (hPj : ∀ (φ : Test V) z,z∈points V →
      P φ (realMobius d (-b) (-c) a z)*‖deriv (realMobius d (-b) (-c) a) z‖^2=φ z)
    (Φ : PlaneTest) (n : ℕ) (hs : tsupport (thinTest Φ n)⊆points V)
    {z : ℂ} (hz : z∈H) :
    let t := ((2:ℝ)^n)⁻¹
    let w := restoreHeight (t,z)
    rescaleTest (P (asTest V (thinTest Φ n))) (by positivity : 0<(2:ℝ)^n) z =
      Φ (rescaledMobius a b c d (t,z)) *
        Complex.normSq (((a:ℂ)*d-b*c)/((c:ℂ)*w+d)^2) := by
  intro t w
  let D := (2:ℝ)^n
  have hD : 0<D := by dsimp [D]; positivity
  have hw : w∈H := by
    change 0<w.im
    rw [restoreHeight_im]
    exact mul_pos (inv_pos.2 hD) hz
  have hrest : verticalScale D⁻¹ (inv_ne_zero hD.ne') z=w := by
    apply Complex.ext <;> simp [w,t,D]
  rw [rescaleTest_apply (d:=D),hrest,mobius_push_formula hdet hVH hPs hPj _ hw]
  have hThin := thin_asTest_apply Φ (d:=D) hD hs (realMobius a b c d w)
  have hEq : verticalScale D hD.ne' (realMobius a b c d w)=rescaledMobius a b c d (t,z) := by
    apply restoreHeight_injective t (inv_ne_zero hD.ne')
    change restoreHeight (t,verticalScale D hD.ne' (realMobius a b c d w))=restoreHeight (t,rescaledMobius a b c d (t,z))
    rw [restore_rescaledMobius]
    exact restoreHeight_verticalScale D hD _
  have hval : asTest V (thinTest Φ n) (realMobius a b c d w)=D*Φ (rescaledMobius a b c d (t,z)) := by
    have hh : ((realMobius a b c d w).re:ℂ)+
        (D*(realMobius a b c d w).im:ℝ)*I=verticalScale D hD.ne' (realMobius a b c d w) := by
      apply Complex.ext <;> simp
    change (asTest V (fun q : ℂ => D*Φ (q.re+(D*q.im:ℝ)*I))) (realMobius a b c d w)=_
    rw [hThin,hh,hEq]
  rw [hval,(hasDerivAt_realMobius (realMobius_denom_ne_zero hdet hw)).deriv,Complex.normSq_eq_norm_sq]
  rw [←mul_assoc,←mul_assoc D⁻¹ D,inv_mul_cancel₀ hD.ne',one_mul]

/-- Uniform support of the rescaled pushed test follows from the
forward rescaled Möbius image of its original compact support. -/
theorem rescaled_mobius_push_support {U V : Window} {a b c d : ℝ}
    (hdet : 0<a*d-b*c) (hVH : points V⊆H)
    {P : Test V→Test U}
    (hPs : ∀ φ,tsupport (P φ : ℂ→ℝ)⊆realMobius d (-b) (-c) a '' points V)
    (hPj : ∀ (φ : Test V) z,z∈points V →
      P φ (realMobius d (-b) (-c) a z)*‖deriv (realMobius d (-b) (-c) a) z‖^2=φ z)
    (Φ : PlaneTest) (n : ℕ) (hs : tsupport (thinTest Φ n)⊆points V)
    {K L : Set ℂ} (hK : tsupport Φ⊆K) (hL : IsCompact L)
    (hmap : MapsTo (fun z => rescaledMobius d (-b) (-c) a (((2:ℝ)^n)⁻¹,z)) K L) :
    tsupport (rescaleTest (P (asTest V (thinTest Φ n))) (by positivity : 0<(2:ℝ)^n))⊆L := by
  let D := (2:ℝ)^n
  have hD : 0<D := by dsimp [D]; positivity
  let φ := P (asTest V (thinTest Φ n))
  let Ψ := rescaleTest φ hD
  have hdet' : 0<d*a-(-b)*(-c) := by nlinarith
  have hφH : tsupport φ⊆H := by
    rintro z hz
    obtain ⟨v,hv,rfl⟩ := hPs _ hz
    exact realMobius_mem_H hdet' (hVH hv)
  have hΨH : tsupport Ψ⊆H := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := rescaleTest_support φ hD hz
    change 0<(verticalScale D hD.ne' v).im
    rw [verticalScale_im]
    exact mul_pos hD (hφH hv)
  apply closure_minimal _ hL.isClosed
  intro z hz
  have hzH := hΨH (subset_tsupport _ hz)
  have he := rescaled_mobius_push_profile hdet hVH hPs hPj Φ n hs hzH
  dsimp at he
  have hΦ : Φ (rescaledMobius a b c d (D⁻¹,z))≠0 := by
    intro h
    exact hz (by change Ψ z=0; rw [he,h,zero_mul])
  have hzL := hmap (hK (subset_tsupport _ hΦ))
  have hinv := rescaledMobius_inverse hdet (inv_pos.2 hD) (z:=z) hzH
  change rescaledMobius d (-b) (-c) a (D⁻¹,rescaledMobius a b c d (D⁻¹,z))∈L at hzL
  rwa [hinv] at hzL

end IGBlueprint.Lib.N59_2
