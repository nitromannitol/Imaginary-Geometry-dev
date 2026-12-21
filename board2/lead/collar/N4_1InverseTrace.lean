import IGBlueprint.Lib.N4_1ProtectedFilling
import IGBlueprint.Lib.N4_1MappedApprox

/-! A reference trace contained in the common closed image cap can be
read in the original launch coordinate, including nonsimple contacts.
The inverse-filled hulls are strictly increasing because their
forward images are the strictly increasing reference hulls. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem inverse_trace_driver {C : Set ℂ} (hC : IsCompact C) (hCH : C⊆Hbar)
    (hfillC : fillH C⊆C) (hzero : 0∈C)
    {a l r : ℝ} (ha : 0<a) (hl : l≤r) (hr : r<a) {E : Set ℂ} {φ : ℂ → ℂ}
    (hE : IsHPHull E) (hφ : IsMapOut E φ)
    (hc : ∀ y∈Icc (Sec7.targetChangeReal a l) (Sec7.targetChangeReal a r), (y:ℂ)∉closure E)
    (hCU : C⊆targetChartDomain a l r E)
    {η : ℝ → ℂ} {T : ℝ} (hT : 0<T) (hη : Sec6.HasSimpleApproxOn η T)
    (hηc : ContinuousOn η (Icc 0 T)) (hη0 : η 0=0)
    (hηC : MapsTo η (Icc 0 T) (targetInitialChart a φ '' C))
    (hmono : StrictMonoOn (fun t => fillH (η '' Icc 0 t)) (Icc 0 T)) :
    let f := targetInitialChart a φ
    ∃ (g : ℂ → ℂ) (W s : ℝ → ℝ), Continuous W ∧ W 0=0 ∧
      ContinuousOn (g ∘ η) (Icc 0 T) ∧ (g ∘ η) 0=0 ∧
      MapsTo (g ∘ η) (Icc 0 T) C ∧ (∀ t∈Icc 0 T, f (g (η t))=η t) ∧
      s 0=0 ∧ StrictMonoOn s (Icc 0 T) ∧ ContinuousOn s (Icc 0 T) ∧
      ∀ t∈Icc 0 T, fwdHull W (s t)=fillH ((g ∘ η) '' Icc 0 t) := by
  intro f
  obtain ⟨D,g,ε,hD,hε,hCD,hgc,hgi,hgH,hgf,hfg,hcol⟩ :=
    target_initial_inverse hC hCH ha hl hr hE hφ hc hCU
  have hf0 : f 0=0 := by
    apply Complex.ext
    · simp [f,targetInitialChart,Sec7.targetChange]
    · exact (targetInitialChart_local ha hl hr hE hφ hc).2.2.2 0 (hCU hzero) (by simp)
  have hg0 : g 0=0 := (congrArg g hf0).symm.trans (hgf 0 hzero)
  have hηD : MapsTo η (Icc 0 T) D := fun t ht => hCD (hηC ht)
  have hζc : ContinuousOn (g ∘ η) (Icc 0 T) := hgc.comp hηc hηD
  have hζ0 : (g ∘ η) 0=0 := by simp [Function.comp_def,hη0,hg0]
  have hζC : MapsTo (g ∘ η) (Icc 0 T) C := by
    intro t ht
    obtain ⟨x,hx,he⟩ := hηC ht
    change g (η t)∈C
    rw [← he,hgf x hx]
    exact hx
  have hback : ∀ t∈Icc 0 T, f (g (η t))=η t := fun t ht => (hfg _ (hηD ht)).2
  have hfill (t : ℝ) (ht : t∈Icc 0 T) :
      f '' fillH ((g ∘ η) '' Icc 0 t)=fillH (η '' Icc 0 t) := by
    have hsub : Icc (0:ℝ) t⊆Icc 0 T := Icc_subset_Icc_right ht.2
    have hcomp : IsCompact ((g ∘ η) '' Icc 0 t) := isCompact_Icc.image_of_continuousOn (hζc.mono hsub)
    have hA : IsHPHull (fillH ((g ∘ η) '' Icc 0 t)) :=
      YuanCharacterisation.isHPHull_fillH_image (hζc.mono hsub) ht.1 hζ0
    have h := protected_chart_filling hC hCH hfillC hcomp
      (image_subset_iff.2 (fun _ hu => hζC (hsub hu))) hA ha hl hr hE hφ hc hCU
    rw [← h,image_image]
    congr 1
    exact EqOn.image_eq fun u hu => hback u (hsub hu)
  have hstrict : StrictMonoOn (fun t => fillH ((g ∘ η) '' Icc 0 t)) (Icc 0 T) := by
    intro u hu v hv huv
    apply lt_of_le_of_ne (fillH_mono (image_mono (Icc_subset_Icc_right huv.le)))
    intro he
    have he' := congrArg (fun K => f '' K) he
    rw [hfill u hu,hfill v hv] at he'
    exact (hmono hu hv huv).ne he'
  obtain ⟨W,hW,hW0,s,hs0,hsm,hsc,hshull⟩ := mapped_loewner_of_simple_approx hT hη hηc hη0
    hD hηD hgc hgi hg0 hgH
    ⟨ε,hε,fun z hz t ht hd => by
      obtain ⟨x,hx,he⟩ := hηC ht
      exact hcol z hz x hx (he ▸ hd)⟩ hstrict
  exact ⟨g,W,s,hW,hW0,hζc,hζ0,hζC,hback,hs0,hsm,hsc,hshull⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.inverse_trace_driver
