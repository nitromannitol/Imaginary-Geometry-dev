import IGBlueprint.Lib.N59_2MobiusProfileActual
import IGBlueprint.Lib.N59_2MobiusUniform
import IGBlueprint.Lib.N59_2RealCompositionBound
import IGBlueprint.Lib.N59_2RescaledJacobian

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped ContDiff
open QuantumZipper.CA
namespace IGBlueprint.Lib.N59_2
open N28_3

theorem mobius_uniform_det {a b c d : ℝ} (hdet : 0<a*d-b*c)
    {L : Set ℂ} (hL : IsCompact L) (hLH : L⊆H)
    (hden : ∀ z∈L,c*z.re+d≠0) :
    ∃ δ>0,∀ t∈Ioc (0:ℝ) 1,∀ z∈L,
      δ≤|(fderiv ℝ (fun w => rescaledMobius a b c d (t,w)) z).det| := by
  let W (p : ℝ × ℂ) := Complex.normSq (((a:ℂ)*d-b*c)/((c:ℂ)*restoreHeight p+d)^2)
  let S : Set (ℝ × ℂ) := Icc (0:ℝ) 1×ˢL
  have hS : IsCompact S := isCompact_Icc.prod hL
  have hclear (p : ℝ × ℂ) (hp : p∈S) : (c:ℂ)*restoreHeight p+d≠0 := by
    rcases p with ⟨t,z⟩
    intro h
    have he := congrArg Complex.re h
    exact hden z hp.2 (by simpa only [add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,restoreHeight_re,Complex.zero_re] using he)
  have hpos (p : ℝ × ℂ) (hp : p∈S) : 0<W p := by
    apply Complex.normSq_pos.2
    exact div_ne_zero (by exact_mod_cast hdet.ne') (pow_ne_zero _ (hclear p hp))
  have hcont : ContinuousOn W S := by
    have hc := (mobius_weight_smooth a b c d).continuousOn.mono hclear
    exact Complex.continuous_re.continuousOn.comp hc (mapsTo_univ _ _)
  by_cases he : S.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hS.exists_isMinOn he hcont
    refine ⟨W p,hpos p hp,fun t ht z hz => ?_⟩
    rw [rescaled_mobius_det hdet ht.1 (hLH hz),abs_of_nonneg (Complex.normSq_nonneg _)]
    exact hmin ⟨⟨ht.1.le,ht.2⟩,hz⟩
  · refine ⟨1,zero_lt_one,fun t ht z hz => ?_⟩
    exact (he ⟨(t,z),⟨⟨ht.1.le,ht.2⟩,hz⟩⟩).elim

/-- A compactly supported uniformly H³-bounded family retains a uniform
H³ bound under exact thin-strip Jacobian push through a real Möbius map. -/
theorem mobius_profile_norm_uniform {a b c d : ℝ} (hdet : 0<a*d-b*c)
    {U V : Window} (hVH : points V⊆H)
    {P : Test V→Test U}
    (hPs : ∀ φ,tsupport (P φ : ℂ→ℝ)⊆realMobius d (-b) (-c) a '' points V)
    (hPj : ∀ (φ : Test V) z,z∈points V →
      P φ (realMobius d (-b) (-c) a z)*‖deriv (realMobius d (-b) (-c) a) z‖^2=φ z)
    {L : Set ℂ} (hL : IsCompact L) (hLH : L⊆H)
    (hden : ∀ z∈L,c*z.re+d≠0)
    (Φ : ℕ→PlaneTest) {B : ℝ} (hB : ∀ n,sobolevSq 3 (Φ n)≤B)
    (hS : ∀ᶠ n in atTop, tsupport (thinTest (Φ n) n)⊆points V ∧
      tsupport (rescaleTest (P (asTest V (thinTest (Φ n) n))) (by positivity : 0<(2:ℝ)^n))⊆L) :
    ∃ C : ℝ,∀ᶠ n in atTop,
      sobolevSq 3 (rescaleTest (P (asTest V (thinTest (Φ n) n))) (by positivity : 0<(2:ℝ)^n))≤C := by
  obtain ⟨D,hD,hder⟩ := mobius_uniform_derivatives (a:=a) (b:=b) (c:=c) (d:=d) hL hden
  obtain ⟨δ,hδ,hJac⟩ := mobius_uniform_det hdet hL hLH hden
  let C := (2*Real.pi)^8*(81*((48*D^4)^2*4/δ)*(256*(2*Real.pi)^6))
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨C*B,?_⟩
  filter_upwards [hS] with n hn
  let t := ((2:ℝ)^n)⁻¹
  have ht : t∈Ioc (0:ℝ) 1 := ⟨by dsimp [t]; positivity,
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩
  let f z := rescaledMobius a b c d (t,z)
  let w z := (Complex.normSq (((a:ℂ)*d-b*c)/((c:ℂ)*restoreHeight (t,z)+d)^2):ℂ)
  let Ψ := rescaleTest (P (asTest V (thinTest (Φ n) n))) (by positivity : 0<(2:ℝ)^n)
  have hc (z : ℂ) (hz : z∈H) : (c:ℂ)*restoreHeight (t,z)+d≠0 := by
    apply realMobius_denom_ne_zero hdet
    change 0<(restoreHeight (t,z)).im
    rw [restoreHeight_im]
    exact mul_pos ht.1 hz
  have hf : ContDiffOn ℝ 3 f H :=
    ((contDiffOn_rescaledMobius a b c d).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun z hz => hc z hz)).of_le (by decide)
  have hw : ContDiffOn ℝ 3 w H :=
    ((mobius_weight_smooth a b c d).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun z hz => hc z hz)).of_le (by decide)
  have hi : InjOn f L := by
    intro z hz y hy he
    have h := congrArg (fun v => rescaledMobius d (-b) (-c) a (t,v)) he
    rw [rescaledMobius_inverse hdet ht.1 (hLH hz),
      rescaledMobius_inverse hdet ht.1 (hLH hy)] at h
    exact h
  have he (z : ℂ) (hz : z∈H) : (Ψ z:ℂ)=w z*((Φ n) (f z):ℂ) := by
    have h := rescaled_mobius_push_profile hdet hVH hPs hPj (Φ n) n hn.1 hz
    change Ψ z=(Φ n) (f z)*(w z).re at h
    have he := congrArg Complex.ofReal h
    have hwreal : ((w z).re:ℂ)=w z := by
      dsimp only [w]
      rw [Complex.ofReal_re]
    simpa only [Complex.ofReal_mul,hwreal,mul_comm] using he
  have hB' := real_weighted_comp_H3 hL QuantumZipper.isOpen_H hLH hn.2 he hf hw hi hD hδ
      (fun z hz j _ hj => (hder t ⟨ht.1.le,ht.2⟩ z hz j hj).1)
      (fun z hz j hj => (hder t ⟨ht.1.le,ht.2⟩ z hz j hj).2) (hJac t ht)
  exact hB'.trans (mul_le_mul_of_nonneg_left (hB n) hC)

end IGBlueprint.Lib.N59_2
