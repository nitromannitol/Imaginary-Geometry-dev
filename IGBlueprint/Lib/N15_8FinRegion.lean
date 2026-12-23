import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N6_6Region

/-!
# Node 15.8: two charts of one region

`region_at`: two regions off a closed set, relatively closed there, with a common real boundary point
off the set, are equal. `chord_strip`: a chart continuous up to the boundary and an injective one with
the same region and ends differ by a dilation. `match_charts`: both facts for charts which send the end
of the positive ray to reals below `1`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology
open SupercriticalConformalCovariance (IsConformalBijection)


namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N17_2Chart

variable {T : Set Sph} {D E : Region} {x : Sph}

theorem region_eq (hd : IsRegion D) (he : IsRegion E) (hd' : D ⊆ half \ T) (he' : E ⊆ half \ T)
    (hD : closure D ∩ (half \ T) ⊆ D) (hE : closure E ∩ (half \ T) ⊆ E) (hi : (D ∩ E).Nonempty) :
    D = E := by
  refine Subset.antisymm
    (hd.2.isPreconnected.subset_of_closure_inter_subset he.1 hi ?_)
    (he.2.isPreconnected.subset_of_closure_inter_subset hd.1 (by rwa [inter_comm]) ?_)
  · exact (inter_subset_inter_right _ hd').trans hE
  · exact (inter_subset_inter_right _ he').trans hD

theorem half_near (hT : IsClosed T) (hd : IsOpen D) (hD : closure D ∩ (half \ T) ⊆ D) {x : ℝ}
    (hx : realPt x ∉ T) (hxD : realPt x ∈ closure D) (hd' : D ⊆ half) :
    ∃ U : Region, IsOpen U ∧ realPt x ∈ U ∧ U ∩ half ⊆ D := by
  have hcl : IsClosed (pt ⁻¹' T) := hT.preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl (x:ℂ) hx
  let U := pt '' Metric.ball (x:ℂ) ε
  have ho : IsOpen U := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
  have hxu : realPt x ∈ U := ⟨_, Metric.mem_ball_self hε, rfl⟩
  refine ⟨U, ho, hxu, ?_⟩
  have heq : U ∩ half = pt '' (Metric.ball (x:ℂ) ε ∩ IGBlueprint.H) := by
    unfold U half
    exact (Set.image_inter (show Function.Injective pt from OnePoint.coe_injective)).symm
  have hcon : IsPreconnected (U ∩ half) := by
    rw [heq]
    exact ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image pt
      OnePoint.continuous_coe.continuousOn
  obtain ⟨y, hyU, hyD⟩ := mem_closure_iff.1 hxD U ho hxu
  refine hcon.subset_of_closure_inter_subset hd ⟨y, ⟨hyU, hd' hyD⟩, hyD⟩ ?_
  rintro _ ⟨hz, ⟨z, hzB, rfl⟩, hzh⟩
  exact hD ⟨hz, hzh, hball hzB⟩

theorem region_at (hT : IsClosed T) (hd : IsRegion D) (he : IsRegion E) (hd' : D ⊆ half \ T)
    (he' : E ⊆ half \ T) (hD : closure D ∩ (half \ T) ⊆ D) (hE : closure E ∩ (half \ T) ⊆ E)
    {x : ℝ} (hx : realPt x ∉ T) (hxD : realPt x ∈ closure D) (hxE : realPt x ∈ closure E) :
    D = E := by
  obtain ⟨U, ho, hu, hsub⟩ := half_near hT hd.1 hD hx hxD (hd'.trans sdiff_subset)
  obtain ⟨y, hyU, hyE⟩ := mem_closure_iff.1 hxE U ho hu
  exact region_eq hd he hd' he' hD hE ⟨y, hsub ⟨hyU, (he' hyE).1⟩, hyE⟩

/-- A chart continuous up to the boundary and an injective one with the same region and ends. -/
theorem chord_strip {f g : SphereMap} {U : Region} {x y : Sph} (hU : pole ∉ U)
    (hf : ChordChart f U x y) (hg : StripChart g U x y) :
    ∃ a : ℝ, 0 < a ∧ EqOn f (g ∘ dilation a) (closure half) := by
  have hne : ∀ {z : ℂ}, 0 < z.im → f (pt z) ≠ pole := fun hz h => by
    have hm := hf.1.1.2.2.1.mapsTo (mem_half.2 hz)
    rw [h] at hm
    exact hU hm
  have hfp : ∀ {z : ℂ}, 0 < z.im → f (pt z) = pt (localCoord f z) := fun hz => (pt_value (hne hz)).symm
  have hF : IsConformalBijection (localCoord f) QuantumZipper.H {w | pt w ∈ U} := by
    have hbij := hf.1.1.2.2.1
    refine ⟨fun z hz => (hf.1.1.2.2.2.2 z (mem_half.2 hz) (hne hz)).differentiableWithinAt, ?_, ?_, ?_⟩
    · intro z hz
      show pt (localCoord f z) ∈ U
      rw [← hfp hz]
      exact hbij.mapsTo (mem_half.2 hz)
    · intro z₁ h₁ z₂ h₂ h
      have h' : f (pt z₁) = f (pt z₂) := by rw [hfp h₁, hfp h₂, h]
      exact OnePoint.coe_injective (hbij.injOn (mem_half.2 h₁) (mem_half.2 h₂) h')
    · intro w hw
      obtain ⟨p, hp, hpw⟩ := hbij.surjOn hw
      obtain ⟨z, hz, rfl⟩ := hp
      refine ⟨z, hz, ?_⟩
      show value (f (pt z)) = w
      rw [hpw]
      rfl
  have hG := conformal hU hg
  set θ := Function.invFunOn (localCoord g) QuantumZipper.H ∘ localCoord f with hθ
  have hθc : IsConformalBijection θ QuantumZipper.H QuantumZipper.H :=
    InteractingSLE.isConformalBijection_comp
      (InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hG) hF
  have hGθ : ∀ z ∈ QuantumZipper.H, localCoord g (θ z) = localCoord f z := fun z hz =>
    (Function.invFunOn_pos (hG.2.surjOn (hF.2.mapsTo hz))).2
  have key : ∀ z ∈ QuantumZipper.H, g (pt (θ z)) = f (pt z) := fun z hz => by
    rw [chart_pt hU hg (hθc.2.mapsTo hz), hfp hz]
    exact congrArg pt (hGθ z hz)
  have hft : Tendsto (fun z => f (pt z)) (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝 y) := by
    have h1 : Tendsto pt (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝[closure half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := OnePoint.tendsto_coe_infty (X := ℂ)
        rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h
        exact h.mono_left inf_le_left
      · filter_upwards [mem_inf_of_right (mem_principal_self QuantumZipper.H)] with z hz
        exact subset_closure (mem_half.2 hz)
    have h2 := (hf.1.2 pole pole_mem).tendsto.comp h1
    rw [hf.2.2] at h2
    exact h2
  have hinf : Tendsto θ (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (cobounded ℂ) := by
    have hcob : comap pt (𝓝 pole) = cobounded ℂ := by
      rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]
      exact OnePoint.comap_coe_nhds_infty
    refine (tendsto_comap_iff.2 ?_).mono_right hcob.le
    apply tendsto_nhds_of_unique_mapClusterPt
    intro q hq
    have hmap : map (pt ∘ θ) (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) ≤ 𝓟 half := by
      refine tendsto_principal.2 ?_
      filter_upwards [mem_inf_of_right (mem_principal_self QuantumZipper.H)] with z hz
      exact mem_half.2 (hθc.2.mapsTo hz)
    have hqc : q ∈ closure half := mem_closure_iff_clusterPt.2 (ClusterPt.mono hq hmap)
    have hlim : Tendsto (g ∘ (pt ∘ θ)) (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝 y) := by
      refine hft.congr' ?_
      filter_upwards [mem_inf_of_right (mem_principal_self QuantumZipper.H)] with z hz
      exact (key z hz).symm
    have hcl : MapClusterPt (g q) (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (g ∘ (pt ∘ θ)) := by
      refine MapClusterPt.tendsto_comp' ?_ hq
      refine (hg.1.1.2 q hqc).tendsto.mono_left ?_
      exact inf_le_inf_left _ (hmap.trans (principal_mono.2 subset_closure))
    have hgq : g q = y := eq_of_nhds_neBot (ClusterPt.mono hcl hlim)
    exact hg.2 hqc pole_mem (hgq.trans hg.1.2.2.symm)
  obtain ⟨a, b, ha, hab⟩ := N1_1.affine_of_aut_H hθc hinf
  have hEq : EqOn f (g ∘ aff a b) half := by
    rintro _ ⟨z, hz, rfl⟩
    show f (pt z) = g (aff a b (pt z))
    rw [aff_pt, ← hab z hz, key z hz]
  have hEqc : EqOn f (g ∘ aff a b) (closure half) :=
    hEq.of_subset_closure hf.1.2 (hg.1.1.2.comp (continuous_aff ha b).continuousOn
      (mapsTo_aff ha b)) subset_closure subset_rfl
  have hb : b = 0 := by
    have h0 := hEqc pt_zero_mem
    have h1 : g (aff a b (pt 0)) = g (pt 0) := h0.symm.trans (hf.2.1.trans hg.1.2.1.symm)
    have h2 := hg.2 (mapsTo_aff ha b pt_zero_mem) pt_zero_mem h1
    rw [aff_pt] at h2
    have h3 : (a : ℂ) * 0 + b = 0 := OnePoint.coe_injective h2
    simpa using h3
  subst hb
  refine ⟨a, ha, ?_⟩
  rw [dilation_eq]
  exact hEqc

theorem contReal : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal

theorem tendsto_real_top : Tendsto realPt atTop (𝓝[closure half] pole) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall N9_8.realPt_mem_closure_half⟩
  show Tendsto (fun x : ℝ => pt (x : ℂ)) atTop (𝓝 pole)
  apply N1_1.tendsto_pole_of_norm
  simp only [Complex.norm_real, Real.norm_eq_abs]
  exact tendsto_abs_atTop_atTop

/-- The end of the positive ray, read in the reals. -/
theorem real_end {f : SphereMap} (hf : ContinuousOn f (closure half)) (hp : f pole = realPt 1) {a : ℝ}
    (h : ∀ s, a < s → ∃ u < 1, f (realPt s) = realPt u) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Ioi a) ∧ Tendsto φ atTop (𝓝 1) ∧
      ∀ s, a < s → φ s < 1 ∧ f (realPt s) = realPt (φ s) := by
  refine ⟨fun s => (value (f (realPt s))).re, ?_, ?_, fun s hs => ?_⟩
  · intro s hs
    obtain ⟨u, -, hu⟩ := h s hs
    have h1 : ContinuousAt (fun q => (value q).re) (f (realPt s)) := by
      rw [hu]
      exact Complex.continuous_re.continuousAt.comp (N4_5.continuousAt_value (OnePoint.coe_ne_infty _))
    refine ContinuousAt.continuousWithinAt ?_
    have h2 : Continuous fun s => f (realPt s) :=
      hf.comp_continuous contReal N9_8.realPt_mem_closure_half
    exact ContinuousAt.comp (f := fun s => f (realPt s)) (g := fun q => (value q).re) h1
      h2.continuousAt
  · have h1 : ContinuousAt (fun q => (value q).re) (f pole) := by
      rw [hp]
      exact Complex.continuous_re.continuousAt.comp (N4_5.continuousAt_value (OnePoint.coe_ne_infty _))
    have h2 := h1.tendsto.comp ((hf pole pole_mem).tendsto.comp tendsto_real_top)
    rw [hp] at h2
    exact h2
  · obtain ⟨u, hu1, hu⟩ := h s hs
    show (value (f (realPt s))).re < 1 ∧ f (realPt s) = realPt (value (f (realPt s))).re
    rw [hu]
    exact ⟨hu1, rfl⟩

/-- **Two charts of regions off one closed set which reach `1` from below along the positive ray.** -/
theorem match_charts (hT : IsClosed T) {f g : SphereMap} (hf : ChordChart f D x (realPt 1))
    (hg : StripChart g E x (realPt 1)) (hd' : D ⊆ half \ T) (he' : E ⊆ half \ T)
    (hD : closure D ∩ (half \ T) ⊆ D) (hE : closure E ∩ (half \ T) ⊆ E) {a b : ℝ}
    (ha : ∀ s, a < s → ∃ u < 1, f (realPt s) = realPt u)
    (hb : ∀ s, b < s → (∃ u < 1, g (realPt s) = realPt u) ∧ g (realPt s) ∉ T) :
    ∃ d : ℝ, 0 < d ∧ EqOn f (g ∘ dilation d) (closure half) := by
  obtain ⟨φ, h1, h2, h3⟩ := real_end hf.1.2 hf.2.2 ha
  obtain ⟨ψ, k1, k2, k3⟩ := real_end hg.1.1.2 hg.1.2.2 fun s hs => (hb s hs).1
  have key : ∃ s t, a < s ∧ b < t ∧ φ s = ψ t := by
    have hr : ∀ {φ : ℝ → ℝ} {a c : ℝ}, ContinuousOn φ (Ioi a) → Tendsto φ atTop (𝓝 1) →
        φ (a + 1) ≤ c → c < 1 → ∃ s, a < s ∧ φ s = c := by
      intro φ a c h1 h2 hc hc1
      obtain ⟨S, hS⟩ := (h2.eventually (lt_mem_nhds hc1)).exists_forall_of_atTop
      have hm : a + 1 ≤ max S (a + 1) := le_max_right _ _
      obtain ⟨s, hs, he⟩ := intermediate_value_Icc hm
        (h1.mono fun s hs => show a < s by linarith [hs.1])
        (show c ∈ Icc (φ (a + 1)) (φ (max S (a + 1))) from ⟨hc, (hS _ (le_max_left _ _)).le⟩)
      exact ⟨s, by linarith [hs.1], he⟩
    rcases le_total (φ (a + 1)) (ψ (b + 1)) with h | h
    · obtain ⟨s, hs, he⟩ := hr h1 h2 h (k3 (b + 1) (by linarith)).1
      exact ⟨s, b + 1, hs, by linarith, he⟩
    · obtain ⟨t, ht, he⟩ := hr k1 k2 h (h3 (a + 1) (by linarith)).1
      exact ⟨a + 1, t, by linarith, ht, he.symm⟩
  obtain ⟨s, t, hs, ht, he⟩ := key
  have hcf : f (realPt s) ∈ closure D := by
    rw [← hf.1.1.2.2.1.image_eq]
    exact hf.1.2.image_closure ⟨_, N9_8.realPt_mem_closure_half s, rfl⟩
  have hcg : g (realPt t) ∈ closure E := by
    rw [← hg.1.1.1.2.2.1.image_eq]
    exact hg.1.1.2.image_closure ⟨_, N9_8.realPt_mem_closure_half t, rfl⟩
  have hx := (hb t ht).2
  rw [(h3 s hs).2, he] at hcf
  rw [(k3 t ht).2] at hcg hx
  have hreg := region_at hT hf.1.1.2.1 hg.1.1.1.2.1 hd' he' hD hE hx hcf hcg
  subst hreg
  refine chord_strip (fun h => ?_) hf hg
  obtain ⟨z, -, hz⟩ := (hd' h).1
  exact OnePoint.coe_ne_infty z hz

end IGBlueprint.Lib.N15_8Fin
