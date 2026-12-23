import IGBlueprint.Lib.N72_8FinRidDefs
import IGBlueprint.Lib.N72_8FinMirGeo
import IGBlueprint.Lib.N72_8FinGoiSee

/-!
# Node 72.8, `MirStep'`: fields on windows under the mirror

`rT`: the mirrored test. `pull_mir`: a field pulled back by a mirrored chart is the mirrored field. `plane_mir`: the field of the reflected pair in the plane of the banks, on a
mirrored window, is the mirrored field of the pair.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Mi

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (Reflects reflected reverseDriver)
open IGBlueprint.Lib.N72_6Fin.Mir (star2 turn_star strength_eq)
open IGBlueprint.Lib.N43_3Fin (sigma_H)
open IGBlueprint.Lib.N72_4Fin (mf_apply mf_unique ct ct_apply)

variable {U U' V V' : Window}

/-- The mirrored window: `V'` is `V` seen in the mirror. -/
def Rd2 (V V' : Window) : Prop := ∀ z, z ∈ points V' ↔ -star z ∈ points V

theorem rd2_rd (V : Window) : Rd2 V (rd V) := fun _ => Iff.rfl

/-- The mirrored test. -/
def rT (h : Rd2 V V') (φ : Test V') : Test V :=
  ⟨fun z => φ (-star z), φ.contDiff.comp N43_3Fin.sigma.contDiff, φ.hasCompactSupport.comp_homeomorph N43_3Fin.sigma.toHomeomorph, by
    have e : tsupport (fun z => φ (-star z)) = N43_3Fin.sigma ⁻¹' tsupport (φ : ℂ → ℝ) := tsupport_comp_eq_preimage φ N43_3Fin.sigma.toHomeomorph
    rw [e]
    intro z hz
    have h1 := (h _).1 (φ.tsupport_subset hz : -star z ∈ points V')
    rwa [star2] at h1⟩

theorem rT_apply (h : Rd2 V V') (φ : Test V') (z : ℂ) : rT h φ z = φ (-star z) := rfl

theorem int_rT (h : Rd2 V V') (c : ℂ → ℝ) (φ : Test V') : ∫ z, c z * rT h φ z = ∫ z, c (-star z) * φ z := by
  rw [← N43_3Fin.mp_sigma.integral_comp N43_3Fin.emb_sigma]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show c (-star z) * φ (-star (-star z)) = _
  rw [star2]

theorem int_test {c : ℂ → ℝ} (hc : ContinuousOn c (points V)) (φ : Test V) : Integrable fun z => c z * φ z := by
  refine Continuous.integrable_of_hasCompactSupport ?_ φ.hasCompactSupport.mul_left
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport φ
  · exact (hc.continuousAt (V.isOpen.mem_nhds (φ.tsupport_subset hz))).mul φ.continuous.continuousAt
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with w hw
    rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]

/-- **A field in a mirrored chart is the mirrored field.** -/
theorem pull_mir {f f' : ℂ → ℂ} {c c' : ℂ → ℝ} {g : Fld U} {g' : Fld U'} {ρ : ℂ → ℂ} {m : ℝ} (T : Test U' → Test U) (hT : ∀ ψ w, T ψ w = ψ (ρ w))
    (hρ : Function.Involutive ρ) (hg : ∀ ψ, g' ψ = -g (T ψ) + m * ∫ z, ψ z)
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) (hm : MapsTo f (points V) (points U)) (hb : ContinuousOn c (points V))
    (hd' : DifferentiableOn ℂ f' (points V')) (hi' : InjOn f' (points V')) (hm' : MapsTo f' (points V') (points U')) (hb' : ContinuousOn c' (points V'))
    (hV : Rd2 V V') (h1 : ∀ z ∈ points V', f' z = ρ (f (-star z))) (h2 : ∀ z ∈ points V', ‖deriv f' z‖ = ‖deriv f (-star z)‖)
    (h3 : ∀ z ∈ points V', c' z + m = -c (-star z)) (φ : Test V') : pullAdd V' f' c' g' φ = -pullAdd V f c g (rT hV φ) := by
  obtain ⟨P, p1, p2, p3, p4⟩ := N4_6FieldCompose.pullAdd_rule (U := U) (V := V) hd hi hm hb
  obtain ⟨Q, q1, q2, q3, q4⟩ := N4_6FieldCompose.pullAdd_rule (U := U') (V := V') hd' hi' hm' hb'
  rw [p2, q2, hg]
  have hV' : ∀ {z}, z ∈ points V → -star z ∈ points V' := fun hz => (hV _).2 (by rwa [star2])
  have hQ : T (Q φ) = P (rT hV φ) := DFunLike.ext _ _ fun w => by
    rw [hT]
    by_cases hw : w ∈ f '' points V
    · obtain ⟨y, hy, rfl⟩ := hw
      have k1 := p4 (rT hV φ) y hy
      have k2 := q4 φ (-star y) (hV' hy)
      rw [h1 _ (hV' hy), h2 _ (hV' hy), star2] at k2
      rw [rT_apply, ← k2] at k1
      have k3 : deriv f y ≠ 0 := QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn V.isOpen hd hi hy
      exact (mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 k3)) k1).symm
    · refine (image_eq_zero_of_notMem_tsupport fun k => hw ?_).trans (image_eq_zero_of_notMem_tsupport fun k => hw (p1 _ k)).symm
      obtain ⟨z, hz, e⟩ := q1 _ k
      exact ⟨-star z, (hV z).1 hz, hρ.injective (by rw [← h1 z hz, e])⟩
  have hi : ∫ z, Q φ z = ∫ z, φ z := by
    have := q3 (fun _ => 1) φ
    simpa only [one_mul] using this
  have hc : ∫ z, c z * rT hV φ z = -m * (∫ z, φ z) - ∫ z, c' z * φ z := by
    rw [int_rT, ← integral_const_mul, ← integral_sub ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _) (int_test hb' φ)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    by_cases hz : z ∈ points V'
    · rw [show c (-star z) = -(c' z + m) by rw [h3 z hz, neg_neg]]; ring
    · rw [image_eq_zero_of_notMem_tsupport fun k => hz (φ.tsupport_subset k)]; ring
  rw [hQ, hi, hc]; ring

/-- The mirrored map has the mirrored derivative. -/
theorem deriv_mir {f f' : ℂ → ℂ} (h : ∀ z ∈ points V', f' z = -star (f (-star z))) {z : ℂ} (hz : z ∈ points V') : deriv f' z = star (deriv f (-star z)) := by
  rw [← N43_5Fin.deriv_mirror]
  exact Filter.EventuallyEq.deriv_eq (by filter_upwards [V'.isOpen.mem_nhds hz] with w hw using h w hw)

theorem deriv_cj {f f' : ℂ → ℂ} (h : ∀ z ∈ points V', f' z = star (f (-star z))) {z : ℂ} (hz : z ∈ points V') : ‖deriv f' z‖ = ‖deriv f (-star z)‖ := by
  have e : deriv f' z = deriv (fun z => -(-star (f (-star z)))) z :=
    Filter.EventuallyEq.deriv_eq (by filter_upwards [V'.isOpen.mem_nhds hz] with w hw; rw [neg_neg]; exact h w hw)
  rw [e, deriv.fun_neg, N43_5Fin.deriv_mirror, norm_neg, norm_star]

/-! ### The plane of the banks -/

variable {p : ConeProfile} {x : DiskPair} {g : DiskField}

theorem proj_mir (z : ℂ) : localCoord coneProjection z = star (localCoord coneProjection (-star z)) := by
  have h := N72_6Fin.cone_mir (pt (-star z))
  rw [N1_1.mirror_pt, star2] at h
  show value (coneProjection (pt z)) = star (value (coneProjection (pt (-star z))))
  rw [h]
  generalize coneProjection (pt (-star z)) = q
  induction q using OnePoint.rec with
  | infty => exact (star_zero ℂ).symm
  | coe w => rfl

theorem corr_mir {z : ℂ} (hz : z ∈ H) : Goi.corr p z + -(3 * period (dual p.K) / 2) = -Goi.corr (reflected p) (-star z) := by
  unfold Goi.corr
  rw [turn_star, N43_3Fin.arg_sigma hz, strength_eq p rfl, show (reflected p).K = p.K from rfl, show (reflected p).b = -p.b from rfl, Complex.star_def, Complex.conj_im, Complex.conj_re]
  unfold period
  ring

/-- **The field in the plane of the banks under the mirror.** -/
theorem plane_mir (hg : Reflects p x g) (hV : Rd2 V V') (h1 : points V ⊆ H) (h1' : points V' ⊆ H) (hi : InjOn (localCoord coneProjection) (points V))
    (hi' : InjOn (localCoord coneProjection) (points V')) (φ : Test V') :
    Goi.plane p x V' φ = -Goi.plane (reflected p) (reverseDriver p x.1, g) V (rT hV φ) := by
  obtain ⟨d, m⟩ := Goi.proj_facts h1
  obtain ⟨d', m'⟩ := Goi.proj_facts h1'
  refine pull_mir (ρ := star) (m := -(3 * period (dual p.K) / 2)) ct (fun ψ w => ct_apply ψ w) star_involutive (fun ψ => ?_) d hi m (Goi.corr_cont.mono h1) d' hi' m' (Goi.corr_cont.mono h1') hV
    (fun z _ => proj_mir z) (fun z hz => deriv_cj (fun z _ => proj_mir z) hz) (fun z hz => corr_mir (h1' hz)) φ
  show -x.2 ψ = -(-g (ct ψ)) + _
  have e : ct (ct ψ) = ψ := DFunLike.ext _ _ fun z => by rw [ct_apply, ct_apply, Complex.conj_conj]
  have hi : ∫ z, ct ψ z = ∫ z, ψ z := by
    have h := N72_4Fin.against_ct (fun _ => 1) ψ
    unfold against at h
    simpa using h
  rw [mf_unique hg, mf_apply, e, hi]; ring

end IGBlueprint.Lib.N72_8Fin.Mi
