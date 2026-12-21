import IGBlueprint.Lib.N3_2NormalizedObservation
import IGBlueprint.Lib.N3_2ActualColumnTrace
import InteractingSLE.Spec.ZhanGT4.A2Part3PCFinSmall

set_option autoImplicit false
noncomputable section
open Set Topology Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE QuantumZipper InteractingSLE.ZhanGT4 InteractingSLE.Zhan.Retarget

/-- In a simple interior source prefix its actual filled Loewner hull
is exactly the positive-time range. -/
theorem source_simple_prefix_hull {W : ℝ→ℝ} (hW : Continuous W) {S : ℝ} (hS : 0≤S)
    {η : ℝ→ℂ} (hη0 : η 0=0) (hηc : ContinuousOn η (Icc 0 S))
    (hηinj : InjOn η (Icc 0 S)) (hηH : MapsTo η (Ioc 0 S) H)
    (hηfill : IsFilling (fwdHull W S) (η '' Icc 0 S)) :
    fwdHull W S=η '' Ioc 0 S := by
  have hK := isHPHull_fwdHull hW hS
  have hcompact := isCompact_Icc.image_of_continuousOn hηc
  have he := (fillH_eq_iff_isFilling_of_isClosed hcompact.isBounded hcompact.isClosed hK).1 hηfill
  rw [he,YuanCharacterisation.fillH_image_eq hS hηc hηinj hη0 hηH]

/-- At every strict protected prefix, the actual normalized image
hull is the normalized positive-time physical trace range. This is
the exact identity needed by the stopped Borel sampled capacity. -/
theorem actual_column_sample_hull {H₁ H₂ : Set ℂ} {δ p q dd Tm S T : ℝ}
    {W₁ W₂ V₁ V₂ : ℝ→ℝ} (h : OneSeedViewSetup H₁ H₂ δ p q dd Tm W₁ W₂ S T)
    (h0 : ((0:ℝ):ℂ)∈closure H₁)
    (hV₁ : IsSeedCoordinate W₁ V₁ S) (hV₂ : IsSeedCoordinate W₂ V₂ T)
    (hord₁ : ∀ x∈Icc 0 S,W₁ x≤V₁ x) (hord₂ : ∀ y∈Icc 0 T,V₂ y≤W₂ y)
    (hsep₁ : ∀ x∈Ioc 0 S,W₁ x<V₁ x) (hsep₂ : ∀ y∈Ioc 0 T,V₂ y<W₂ y)
    {y : ℝ} (hy : y∈Ioc 0 T) {η : ℝ→ℂ}
    (hη0 : η 0=0) (hηc : ContinuousOn η (Icc 0 S)) (hηinj : InjOn η (Icc 0 S))
    (hηH : MapsTo η (Ioc 0 S) H) (hηfill : ∀ t∈Icc 0 S,IsFilling (fwdHull W₁ t) (η '' Icc 0 t)) :
    let U := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
    let a := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
    let φ := frzChart W₂ y
    let c t := intermediateCornerAt W₁ U a V₁ φ (V₂ y) (W₂ y) t
    let A t := (c t).A
    let J t := (c t).A1
    let O t := (c t).O
    let α := combinedRetargetAlpha A J O
    let β := combinedRetargetBeta A J O
    let v t := (α t*J t/(O t-A t)^2)^2
    let D t := β t+α t/(O t-A t)
    let M t (z : ℂ) := (β t:ℂ)+(α t:ℂ)/((O t:ℂ)-z)
    let E t := M 0 (φ (η t))
    ∃ W : ℝ→ℝ,Continuous W ∧ W 0=0 ∧
      (∀ t∈Icc 0 (clk v S),W t=D (invClk v t)) ∧
      ∀ t∈Ico 0 S,E '' Ioc 0 t=fwdHull W (clk v t) := by
  intro U a φ c A J O α β v D M E
  obtain ⟨hs,-⟩ := h.sOwn (Ioc_subset_Icc_self hy)
  obtain ⟨W,hWc,hW0,hWe,hW⟩ := actual_column_hull h h0 hV₁ hV₂ hord₁ hord₂ hsep₁ hsep₂ hy
  refine ⟨W,hWc,hW0,hWe,fun t ht=>?_⟩
  have hti : t∈Icc 0 S := ⟨ht.1,ht.2.le⟩
  have hK := source_simple_prefix_hull h.cont₁ ht.1 hη0 (hηc.mono (Icc_subset_Icc_right ht.2.le))
    (hηinj.mono (Icc_subset_Icc_right ht.2.le)) (hηH.mono_left (Ioc_subset_Ioc_right ht.2.le))
    (hηfill t hti)
  rw [hW t ht,hs.img t hti,hK,image_image,image_image]
  rfl

end IGBlueprint.Lib.N3_2
