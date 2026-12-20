import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N21_2PullRestrict

set_option autoImplicit false
noncomputable section
open Set Topology
namespace IGBlueprint.Lib.N62_4
open N4_6FieldCompose N4_6FieldRead

/-- Equality of the two original local field records is covariant under
any regular common change of coordinates. -/
theorem pullAdd_common_change {U V W : Window} {F G T : ℂ → ℂ} {a b c : ℂ → ℝ}
    {h₁ h₂ : Fld U}
    (hF : DifferentiableOn ℂ F (points V)) (hFi : InjOn F (points V)) (hFm : MapsTo F (points V) (points U))
    (hG : DifferentiableOn ℂ G (points V)) (hGi : InjOn G (points V)) (hGm : MapsTo G (points V) (points U))
    (hT : DifferentiableOn ℂ T (points W)) (hTi : InjOn T (points W)) (hTm : MapsTo T (points W) (points V))
    (ha : ContinuousOn a (points V)) (hb : ContinuousOn b (points V)) (hc : ContinuousOn c (points W))
    (he : pullAdd V F a h₁=pullAdd V G b h₂) :
    pullAdd W (F ∘ T) (fun z=>a (T z)+c z) h₁=pullAdd W (G ∘ T) (fun z=>b (T z)+c z) h₂ := by
  rw [←pullAdd_comp hF hFi hFm ha hT hTi hTm hc,←pullAdd_comp hG hGi hGm hb hT hTi hTm hc,he]

/-- Inverting the first coordinate turns equality of the original sector
pullbacks into equality of the physical field and its transported second
field, with the actual additive argument correction. -/
theorem pullAdd_inverse_transition {U V W : Window} (hWU : W≤U) {F G I T : ℂ → ℂ}
    {a b c : ℂ → ℝ} {h₁ h₂ : Fld U}
    (hF : DifferentiableOn ℂ F (points V)) (hFi : InjOn F (points V)) (hFm : MapsTo F (points V) (points U))
    (hG : DifferentiableOn ℂ G (points V)) (hGi : InjOn G (points V)) (hGm : MapsTo G (points V) (points U))
    (hI : DifferentiableOn ℂ I (points W)) (hIi : InjOn I (points W)) (hIm : MapsTo I (points W) (points V))
    (ha : ContinuousOn a (points V)) (hb : ContinuousOn b (points V))
    (hFiI : EqOn (F ∘ I) id (points W)) (hGiI : EqOn (G ∘ I) T (points W))
    (hcor : EqOn (fun z=>b (I z)-a (I z)) c (points W))
    (he : pullAdd V F a h₁=pullAdd V G b h₂) :
    restrictField W h₁=pullAdd W T c h₂ := by
  have h := pullAdd_common_change hF hFi hFm hG hGi hGm hI hIi hIm ha hb
    ((ha.comp hI.continuousOn hIm).neg) he
  change pullAdd W (F ∘ I) (fun z=>a (I z)+ -a (I z)) h₁ =
    pullAdd W (G ∘ I) (fun z=>b (I z)+ -a (I z)) h₂ at h
  have h0 : EqOn (fun z=>a (I z)+ -a (I z)) (fun _=>0) (points W) := fun z _=>add_neg_cancel _
  have hc : EqOn (fun z=>b (I z)+ -a (I z)) c (points W) := fun z hz=>by simpa [sub_eq_add_neg] using hcor hz
  rwa [pullAdd_congr_on h₁ hFiI h0,pullAdd_congr_on h₂ hGiI hc,N21_2.pullAdd_id_restrict hWU] at h

end IGBlueprint.Lib.N62_4
