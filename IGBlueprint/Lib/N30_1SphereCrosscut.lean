import IGBlueprint.Lib.N30_1CollarRestriction
import IGBlueprint.Lib.N30_1AvoidPoint

/-! An extended spherical disk chart produces a planar auxiliary arc
between distinct finite boundary values, avoiding the preimage of infinity
even when the original complementary domain contains infinity. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N30_1SphereCrosscut

theorem exists_planar_crosscut {F : SphereMap} {U : Region}
    (hF : Extended F disc U) {p q : ℂ} (hp : pt p ∈ frontier U)
    (hq : pt q ∈ frontier U) (hpq : p ≠ q) :
    ∃ w : ℝ → ℂ, IsArcFrom w p q ∧ MapsTo pt (arcInt w) U := by
  have hsurj := N30_1CollarRestriction.frontier_subset_image_unitCircle_sphere hF
  obtain ⟨_,⟨a,ha,rfl⟩,hap⟩ := hsurj hp
  obtain ⟨_,⟨b,hb,rfl⟩,hbq⟩ := hsurj hq
  have hab : a ≠ b := fun h => hpq (OnePoint.coe_injective (hap.symm.trans (h ▸ hbq)))
  have hpo : pt p ∉ U := (hF.1.2.1.1.frontier_eq ▸ hp).2
  have hqo : pt q ∉ U := (hF.1.2.1.1.frontier_eq ▸ hq).2
  have hRex : ∃ R : ℝ → ℂ, IsArcFrom R a b ∧ arcInt R ⊆ D ∧
      ∀ z ∈ arcInt R, F (pt z) ≠ pole := by
    by_cases h : pole ∈ U
    · obtain ⟨_,⟨c,hc,rfl⟩,hcF⟩ := hF.1.2.2.1.surjOn h
      obtain ⟨R,hR,hRavoid⟩ := N30_1AvoidPoint.exists_disk_crosscut_avoiding ha hb hab c
      refine ⟨R,hR,hRavoid.trans sdiff_subset,?_⟩
      intro z hz he
      have hz' := hRavoid hz
      exact hz'.2 (mem_singleton_iff.2 (OnePoint.coe_injective (hF.1.2.2.1.injOn ⟨_,hz'.1,rfl⟩ ⟨_,hc,rfl⟩ (he.trans hcF.symm))))
    · obtain ⟨R,hR,hRavoid⟩ := N30_1AvoidPoint.exists_disk_crosscut_avoiding ha hb hab (0 : ℂ)
      refine ⟨R,hR,hRavoid.trans sdiff_subset,fun z hz he => ?_⟩
      exact h (he ▸ hF.1.2.2.1.mapsTo ⟨_,(hRavoid hz).1,rfl⟩)
  obtain ⟨R,hR,hRD,hRfin⟩ := hRex
  have hends (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t ∈ Ioo 0 1 ∨ t = 0 ∨ t = 1 := by
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inr (Or.inl h.symm)
    rcases ht.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inr h')
    · exact Or.inl ⟨h,h'⟩
  have hF0 : F (pt (R 0)) = pt p := by rw [hR.2.2.1,hap]
  have hF1 : F (pt (R 1)) = pt q := by rw [hR.2.2.2,hbq]
  let f : ℝ → Sph := F ∘ pt ∘ R
  let w : ℝ → ℂ := value ∘ f
  have hf0 : f 0 = pt p := hF0
  have hf1 : f 1 = pt q := hF1
  have hRcl : MapsTo (pt ∘ R) (Icc (0 : ℝ) 1) (closure disc) := by
    intro t ht
    rcases hends t ht with ht' | rfl | rfl
    · exact subset_closure ⟨_,hRD ⟨t,ht',rfl⟩,rfl⟩
    · rw [Function.comp_apply,hR.2.2.1]
      exact image_closure_subset_closure_image OnePoint.continuous_coe
        ⟨a,by change a ∈ closure (ball (0 : ℂ) 1); rw [closure_ball _ one_ne_zero]; exact sphere_subset_closedBall ha,rfl⟩
    · rw [Function.comp_apply,hR.2.2.2]
      exact image_closure_subset_closure_image OnePoint.continuous_coe
        ⟨b,by change b ∈ closure (ball (0 : ℂ) 1); rw [closure_ball _ one_ne_zero]; exact sphere_subset_closedBall hb,rfl⟩
  have hfc : ContinuousOn f (Icc 0 1) := hF.2.comp (OnePoint.continuous_coe.comp_continuousOn hR.1) hRcl
  have hfin (t : ℝ) (ht : t ∈ Icc 0 1) : f t ≠ pole := by
    rcases hends t ht with ht | rfl | rfl
    · exact hRfin (R t) ⟨t,ht,rfl⟩
    · change F (pt (R 0)) ≠ pole; rw [hF0]; exact OnePoint.coe_ne_infty p
    · change F (pt (R 1)) ≠ pole; rw [hF1]; exact OnePoint.coe_ne_infty q
  have hwc : ContinuousOn w (Icc 0 1) := fun t ht =>
    (N30_1Approach.continuousAt_value (hfin t ht)).comp_continuousWithinAt (hfc t ht)
  have hpt (t : ℝ) (ht : t ∈ Icc 0 1) : pt (w t) = f t := by
    change pt (value (f t)) = f t
    induction h : f t using OnePoint.rec with
    | infty => exact (hfin t ht h).elim
    | coe z => rfl
  have hfU (t : ℝ) (ht : t ∈ Ioo 0 1) : f t ∈ U :=
    hF.1.2.2.1.mapsTo ⟨_,hRD ⟨t,ht,rfl⟩,rfl⟩
  have hw0 : w 0 = p := by change value (F (pt (R 0))) = p; rw [hF0]; rfl
  have hw1 : w 1 = q := by change value (F (pt (R 1))) = q; rw [hF1]; rfl
  have hinj : InjOn w (Icc 0 1) := by
    intro t ht u hu he
    have hfEq : f t = f u := by rw [← hpt t ht,← hpt u hu,he]
    rcases hends t ht with ht' | rfl | rfl
    · rcases hends u hu with hu' | rfl | rfl
      · exact hR.2.1 ht hu (OnePoint.coe_injective (hF.1.2.2.1.injOn
          ⟨_,hRD ⟨t,ht',rfl⟩,rfl⟩ ⟨_,hRD ⟨u,hu',rfl⟩,rfl⟩ hfEq))
      · exact (hpo (hf0 ▸ hfEq ▸ hfU t ht')).elim
      · exact (hqo (hf1 ▸ hfEq ▸ hfU t ht')).elim
    · rcases hends u hu with hu' | rfl | rfl
      · exact (hpo (hf0 ▸ hfEq.symm ▸ hfU u hu')).elim
      · rfl
      · exact (hpq (hw0.symm.trans (he.trans hw1))).elim
    · rcases hends u hu with hu' | rfl | rfl
      · exact (hqo (hf1 ▸ hfEq.symm ▸ hfU u hu')).elim
      · exact (hpq (hw0.symm.trans (he.symm.trans hw1))).elim
      · rfl
  refine ⟨w,⟨hwc,hinj,hw0,hw1⟩,?_⟩
  rintro z ⟨t,ht,rfl⟩
  rw [hpt t (Ioo_subset_Icc_self ht)]
  exact hfU t ht

end IGBlueprint.Lib.N30_1SphereCrosscut
