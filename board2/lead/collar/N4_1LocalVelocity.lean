import IGBlueprint.Lib.N4_1FlowReflection
import IGBlueprint.Lib.N4_1JointHolomorphic

/-! Joint analytic derivatives and chart velocity on an arbitrary
compact local time interval. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N4_1

theorem continuousOn_local_velocity {a b : ℝ} {O : Set ℂ} {f : ℝ → ℂ → ℂ} {w : ℝ → ℝ}
    (ho : IsOpen O) (hc : Convex ℝ O)
    (hw : ContinuousOn w (Icc a b)) (hwO : ∀ t ∈ Icc a b, (w t : ℂ) ∈ O)
    (hf : ∀ t ∈ Icc a b, DifferentiableOn ℂ (f t) O)
    (hi : ∀ t ∈ Icc a b, InjOn (f t) O) (ha : ∀ t ∈ Icc a b, deriv (f t) (w t) ≠ 0)
    (h₁ : ContinuousOn (fun p : ℝ × ℂ => deriv (f p.1) p.2) (Icc a b ×ˢ O))
    (h₂ : ContinuousOn (fun p : ℝ × ℂ => deriv (deriv (f p.1)) p.2) (Icc a b ×ˢ O)) :
    ContinuousOn (fun p : ℝ × ℂ => chartVelocity (f p.1) (w p.1) p.2) (Icc a b ×ˢ O) := by
  let F := fun t => f (t+a)
  let W := fun t => w (t+a)
  have hsub (t : ℝ) (ht : t∈Icc 0 (b-a)) : t+a∈Icc a b :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hmap : MapsTo (fun p : ℝ × ℂ => (p.1+a,p.2)) (Icc 0 (b-a) ×ˢ O) (Icc a b ×ˢ O) :=
    fun p hp => ⟨hsub _ hp.1,hp.2⟩
  have hcont : ContinuousOn (fun p : ℝ × ℂ => (p.1+a,p.2)) (Icc 0 (b-a) ×ˢ O) :=
    ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
  have hv := velocity_on_slab ho hc (w := W) (f := F)
    (hw.comp (continuous_id.add continuous_const).continuousOn hsub)
    (fun t ht => hwO _ (hsub t ht)) (fun t ht => hf _ (hsub t ht))
    (fun t ht => hi _ (hsub t ht)) (fun t ht => ha _ (hsub t ht))
    (h₁.comp hcont hmap) (h₂.comp hcont hmap)
  have hm : MapsTo (fun p : ℝ × ℂ => (p.1-a,p.2)) (Icc a b ×ˢ O) (Icc 0 (b-a) ×ˢ O) :=
    fun p hp => ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,hp.2⟩
  have h := hv.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn hm
  simpa [F,W,Function.comp_def] using h

theorem continuousOn_third_deriv_family {J : Set ℝ} (hJ : IsCompact J) {O : Set ℂ} (hO : IsOpen O)
    {f : ℝ → ℂ → ℂ} (hf : ∀ t∈J, DifferentiableOn ℂ (f t) O)
    (hc : ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (J ×ˢ O)) :
    ContinuousOn (fun p : ℝ × ℂ => deriv (deriv (deriv (f p.1))) p.2) (J ×ˢ O) :=
  continuousOn_deriv_family hJ hO (fun t ht => ((hf t ht).deriv hO).deriv hO)
    (continuousOn_second_deriv_family hJ hO hf hc)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.continuousOn_local_velocity
#print axioms IGBlueprint.Lib.N4_1.continuousOn_third_deriv_family
