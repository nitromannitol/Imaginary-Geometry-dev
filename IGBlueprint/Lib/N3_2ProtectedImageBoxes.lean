import IGBlueprint.Lib.N3_2UniformImageBoxes
import IGBlueprint.Lib.N3_2ActualExtendedCorrection
import IGBlueprint.Lib.N3_2CornerSize

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open QuantumZipper InteractingSLE.ZhanGT4

/-- Actual protected image fields on a fixed frozen column have
uniform map bounds and a lower first-derivative bound from the
physical enclosure. This includes time zero, independently of the
positive restart bands used for the source drift. -/
theorem protected_image_boxes {H₁ H₂ : Set ℂ} {δ p q dd Tm : ℝ}
    (hp : A1SeedField.IsProtectedPair H₁ H₂ δ p q dd) :
    ∃ R>0,∃ C≥0,∃ m>0,∀ {S T : ℝ} {W₁ W₂ V₁ V₂ : ℝ→ℝ}
      (h : OneSeedViewSetup H₁ H₂ δ p q dd Tm W₁ W₂ S T)
      (hV₁ : IsSeedCoordinate W₁ V₁ S) (hV₂ : IsSeedCoordinate W₂ V₂ T)
      (hord₁ : ∀ x∈Icc 0 S,W₁ x≤V₁ x) (hord₂ : ∀ y∈Icc 0 T,V₂ y≤W₂ y)
      {y e s₀ : ℝ} (hy : y∈Ioc 0 T) (he : 0≤e) (hs₀ : s₀≤S),
      let U := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
      let a := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
      let F (j : ℕ) (t x : ℝ) := (deriv^[j] (ownExt W₁ U a (frzChart W₂ y) t) x).re
      let Ft (t x : ℝ) := (dHat (ownExt W₁ U a (frzChart W₂ y) t) (W₁ t) x).re
      (∀ t∈Icc e s₀,(∃ b c,Icc b c⊆Icc e s₀ ∧ Icc b c∈𝓝[Icc e s₀] t ∧ t∈Icc b c ∧
        IsLogField (F 0) (F 1) (F 2) (F 3) Ft b c (W₁ t) R C) ∧
        Ft t (W₁ t)= -3*F 2 t (W₁ t)) ∧
        (∀ t∈Icc 0 S,m≤F 1 t (W₁ t) ∧ F 1 t (W₁ t)≤C) := by
  obtain ⟨r,r',B,B',hr,hr',-,-,hInt⟩ := OneSeedViewSetup.uniform_both_seed_interval_bounds (Tm:=Tm) hp
  obtain ⟨m,L,hm,hL,hD⟩ := exists_corner_derivative_bounds (Tm:=Tm) hp
  obtain ⟨M,hM,hSize⟩ := exists_actual_corner_size (Tm:=Tm) hp
  obtain ⟨R,hR,C,hC,hBox⟩ := uniform_image_boxes hr hm hM.le
  let K := max C L
  have hK : 0≤K := hC.trans (le_max_left _ _)
  refine ⟨R,hR,K,hK,m,hm,?_⟩
  intro S T W₁ W₂ V₁ V₂ h hV₁ hV₂ hord₁ hord₂ y e s₀ hy he hs₀ U a F Ft
  have hy' := Ioc_subset_Icc_self hy
  obtain ⟨hs,-⟩ := h.sOwn hy'
  obtain ⟨hInt₁,-⟩ := hInt h hV₁ hV₂
  have hI : Icc e s₀⊆Icc 0 S := fun t ht=>⟨he.trans ht.1,ht.2.trans hs₀⟩
  have hclear (t : ℝ) (ht : t∈Icc e s₀) : Disjoint (ball (W₁ t:ℂ) r)
      ((fun z=>fwdMap W₁ t z+W₁ t) '' fwdHull W₂ y) :=
    (hInt₁ t (hI ht) y hy' (W₁ t) left_mem_uIcc).1
  have hder (t : ℝ) (ht : t∈Icc 0 S) : m≤F 1 t (W₁ t) ∧ F 1 t (W₁ t)≤L :=
    (hD h hV₁ hV₂ t ht y hy').1
  have hsize (t : ℝ) (ht : t∈Icc e s₀) : |(ownExt W₁ U a (frzChart W₂ y) t (W₁ t)).re|≤M :=
    (hSize h hV₁ hV₂ hord₁ hord₂ t (hI ht) y hy).1
  refine ⟨fun t ht=>?_,fun t ht=>⟨(hder t ht).1,(hder t ht).2.trans (le_max_right _ _)⟩⟩
  obtain ⟨⟨b,c,hJ,hn,ht',hf⟩,hTime⟩ := hBox hs hI hclear (fun s hs'=>(hder s (hI hs')).1) hsize t ht
  refine ⟨⟨b,c,hJ,hn,ht',{hf with Knonneg:=hK,bound:=?_}⟩,hTime⟩
  intro u hu x hx
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hf.bound u hu x hx
  exact ⟨h₀.trans (le_max_left _ _),h₁.trans (le_max_left _ _),h₂.trans (le_max_left _ _),
    h₃.trans (le_max_left _ _),h₄.trans (le_max_left _ _)⟩

end IGBlueprint.Lib.N3_2
