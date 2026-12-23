import IGBlueprint.Lib.N34_4DiskFactorAe
import IGBlueprint.Lib.N34_4DiskEvent
import IGBlueprint.Lib.N34_4LensWindow

/-! Node 34.4, `bandNoise`, `disk_joint`: the factorization of one pair of tests on the event
of the disk lens, from the split of the field across the walls. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N34_4

open IGBlueprint
open IGBlueprint.Lib.N34_3 (rightEvent rightLens)

variable {Ω : Type} [MeasurableSpace Ω]

/-- An event of the data has a version in the reading of the data. -/
theorem exists_readSigma_version {H : Type} [MeasurableSpace H] {P : Measure Ω}
    {F : Ω → H} (hF : AEMeasurable F P) {S : Set H} (hS : MeasurableSet S) :
    ∃ E : Set Ω, MeasurableSet[readSigma P F] E ∧ E =ᵐ[P] F ⁻¹' S := by
  have hn : NullMeasurableSet (F ⁻¹' S) P := hF.nullMeasurableSet_preimage hS
  refine ⟨toMeasurable P (F ⁻¹' S),
    MeasurableSpace.measurableSet_generateFrom ⟨measurableSet_toMeasurable _ _, F ⁻¹' S,
      ⟨S, hS, rfl⟩, ?_⟩, hn.toMeasurable_ae_eq⟩
  exact eventuallyEq_set.1 hn.toMeasurable_ae_eq

/-- On the event of the disk lens, for one test in its window and one off its closure and
every event of the walls, the first test factors off with its conditional mean. -/
theorem disk_factor_walls (k : ℝ) (P : Measure Ω) [IsFiniteMeasure P] (z w : ℂ)
    (h : Ω → PlaneField) (L R : Ω → Ray)
    (hh : AEMeasurable (wallSection k L h) P)
    (hg : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e)
    (hs : wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z)
    (hb : Recovers (rightEvent k P z h w) (wallData L R)
      (fun x => (rightLens k z w L R x).chartCode))
    (hdisj : ∀ᵐ x ∂P, Disjoint (points ((ordinaryContour k (h x)).openSide z .left))
      (points ((ordinaryContour k (h x)).openSide z .right))) :
    ∃ M : Ω → PlaneField, AEMeasurable M P ∧
      (∀ B, MeasurableSet B → Known P (readSigma P (wallData L R)) (M ⁻¹' B)) ∧
      ∀ (φ χ : PlaneTest) (A : Set Walls), MeasurableSet A →
        ∫ x in wallData L R ⁻¹' A ∩
            {x | tsupport φ ⊆ points ((rightLens k z w L R x).window z) ∧
              Disjoint (tsupport χ) (closure (points ((rightLens k z w L R x).window z)))},
            cis (wallSection k L h x φ) * cis (wallSection k L h x χ)
            ∂(rightEvent k P z h w)
          = ∫ x in wallData L R ⁻¹' A ∩
            {x | tsupport φ ⊆ points ((rightLens k z w L R x).window z) ∧
              Disjoint (tsupport χ) (closure (points ((rightLens k z w L R x).window z)))},
            charGaussian (M x φ) (greenCov (points ((rightLens k z w L R x).window z)) φ φ) *
              cis (wallSection k L h x χ) ∂(rightEvent k P z h w) := by
  obtain ⟨-, f, hf, hae⟩ := hb
  obtain ⟨hF, g, hgm, hgae⟩ := hs.1 Side.right
  obtain ⟨M, hM, -⟩ := hs.2
  refine ⟨M, hM.1, hM.2.1, fun φ χ A hA => ?_⟩
  set F := wallData L R with hFdef
  set S1 : Set Walls := g ⁻¹' {d : Window | ({w} : Set ℂ) ⊆ points d} with hS1def
  set S2 : Set Walls := (fun q => (f q).1) ⁻¹' {d : Window |
      tsupport φ ⊆ (fun x => x + z) '' (Complex.exp '' points d) ∧
        Disjoint (tsupport χ) (closure ((fun x => x + z) '' (Complex.exp '' points d)))}
    with hS2def
  have hS1 : MeasurableSet S1 := hgm (measurableSet_window_contains isCompact_singleton)
  have hS2 : MeasurableSet S2 := (measurable_fst.comp hf) (measurableSet_disk_event z φ χ)
  have hE0 : {x | w ∈ points ((ordinaryContour k (h x)).openSide z .right)}
      =ᵐ[P] F ⁻¹' S1 := by
    refine eventuallyEq_set.2 ?_
    filter_upwards [hgae] with x hx
    show w ∈ points ((ordinaryContour k (h x)).openSide z .right)
      ↔ ({w} : Set ℂ) ⊆ points (g (F x))
    rw [hx, singleton_subset_iff]
    rfl
  have hJ : rightEvent k P z h w = P.restrict (F ⁻¹' S1) := Measure.restrict_congr_set hE0
  have hn1 : NullMeasurableSet (F ⁻¹' S1) P := hF.nullMeasurableSet_preimage hS1
  rw [hJ] at hae ⊢
  have hae' := (ae_restrict_iff'₀ hn1).1 hae
  have hC : ∀ x, f (F x) = (rightLens k z w L R x).chartCode →
      points ((rightLens k z w L R x).window z)
        = (fun x => x + z) '' (Complex.exp '' points (f (F x)).1) := by
    intro x hx
    rw [hx]
    exact ((Homeomorph.addRight z).isOpenMap _ (Complex.isOpenMap_exp _
      (rightLens k z w L R x).dom.isOpen)).interior_eq
  obtain ⟨E, hE, hEae⟩ := exists_readSigma_version hF (hS1.inter hS2)
  obtain ⟨A1, hA1, hA1ae⟩ := exists_readSigma_version hF hA
  have hgood : ∀ᵐ x ∂P, x ∈ E →
      IsOpen (points ((rightLens k z w L R x).window z)) ∧
      IsOpen ((points ((ordinaryContour k (h x)).openSide z .left) ∪
        points ((ordinaryContour k (h x)).openSide z .right)) \
          points ((rightLens k z w L R x).window z)) ∧
      points ((rightLens k z w L R x).window z)
        ⊆ points ((ordinaryContour k (h x)).openSide z .left) ∪
          points ((ordinaryContour k (h x)).openSide z .right) ∧
      (points ((rightLens k z w L R x).window z)).Nonempty ∧
      tsupport φ ⊆ points ((rightLens k z w L R x).window z) ∧
      Disjoint (tsupport χ) (closure (points ((rightLens k z w L R x).window z))) := by
    filter_upwards [eventuallyEq_set.1 hEae, hg, hgae, hae', hdisj] with x h1 h2 h3 h4 h5 hx
    have hx' : F x ∈ S1 ∩ S2 := h1.1 hx
    have hw : w ∈ points ((ordinaryContour k (h x)).openSide z .right) := by
      have := hx'.1
      change ({w} : Set ℂ) ⊆ points (g (F x)) at this
      rw [h3] at this
      exact this rfl
    have hcomp := rightLens_isComp k z w L R x (ordinaryContour k (h x)) (h2 .right) hw
    have hsp := isComp_split ((ordinaryContour k (h x)).openSide z .right).isOpen
      ((ordinaryContour k (h x)).openSide z .left).isOpen h5 hcomp
    have h2' := hx'.2
    change tsupport φ ⊆ (fun x => x + z) '' (Complex.exp '' points (f (F x)).1) ∧
      Disjoint (tsupport χ)
        (closure ((fun x => x + z) '' (Complex.exp '' points (f (F x)).1))) at h2'
    rw [← hC x (h4 hx'.1)] at h2'
    exact ⟨hsp.1, hsp.2.2.1, hsp.2.1, hsp.2.2.2, h2'⟩
  have key := disk_factor_pair_ae F hh hM φ χ hE hgood
    (A := A1 ∩ E) (hA1.inter hE) inter_subset_right
  have hT : (F ⁻¹' A ∩
      {x | tsupport φ ⊆ points ((rightLens k z w L R x).window z) ∧
        Disjoint (tsupport χ) (closure (points ((rightLens k z w L R x).window z)))} : Set Ω)
      =ᵐ[P.restrict (F ⁻¹' S1)] F ⁻¹' (A ∩ S2) := by
    refine eventuallyEq_set.2 ((ae_restrict_iff'₀ hn1).2 ?_)
    filter_upwards [hae'] with x h4 hx1
    refine and_congr Iff.rfl ?_
    show (_ ∧ _) ↔ (_ ∧ _)
    rw [hC x (h4 hx1)]
  have hmeas : NullMeasurableSet (F ⁻¹' (A ∩ S2)) (P.restrict (F ⁻¹' S1)) :=
    (hF.nullMeasurableSet_preimage (hA.inter hS2)).mono_ac
      Measure.restrict_le_self.absolutelyContinuous
  have e : (A1 ∩ E : Set Ω) =ᵐ[P] (F ⁻¹' (A ∩ S2) ∩ F ⁻¹' S1 : Set Ω) := by
    refine eventuallyEq_set.2 ?_
    filter_upwards [eventuallyEq_set.1 hA1ae, eventuallyEq_set.1 hEae] with x h1 h2
    constructor
    · rintro ⟨ha, hx⟩
      exact ⟨⟨h1.1 ha, (h2.1 hx).2⟩, (h2.1 hx).1⟩
    · rintro ⟨⟨ha, hx2⟩, hx1⟩
      exact ⟨h1.2 ha, h2.2 ⟨hx1, hx2⟩⟩
  rw [setIntegral_congr_set e, setIntegral_congr_set e] at key
  rw [setIntegral_congr_set hT, setIntegral_congr_set hT, Measure.restrict_restrict₀ hmeas]
  exact key

end IGBlueprint.Lib.N34_4
