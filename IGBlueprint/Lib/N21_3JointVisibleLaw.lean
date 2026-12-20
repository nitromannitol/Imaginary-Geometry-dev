import IGBlueprint.Lib.N21_3VisibleDecode
import IGBlueprint.Lib.N21_3CanonicalRead
import Mathlib.MeasureTheory.Constructions.Projective

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N21_2

theorem allRecord_joint_law {p : Seed} (hp : p.good) {J K : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (hK : PlanePrescription p K)
    (hrec : ∀ t : ℝ,J.map (fun x=>(VisibleRecord p t x,x.2))=K.map (fun x=>(VisibleRecord p t x,x.2))) :
    J.map (fun x=>(allVisibleRecords p x,x.2))=K.map (fun x=>(allVisibleRecords p x,x.2)) := by
  haveI := hJ.1
  haveI := hK.1
  let R (x : PlanePair p) := (allVisibleRecords p x,x.2)
  have hR : Measurable R := (measurable_allVisibleRecords p).prodMk measurable_snd
  have hrect (A : Set (ℕ→WholeRec)) (hA : MeasurableSet A) (B : Set (WPField p.r)) (hB : MeasurableSet B) :
      J.map R (A×ˢB)=K.map R (A×ˢB) := by
    let C : Set (PlanePair p) := Prod.snd ⁻¹' B
    have hC : MeasurableSet C := measurable_snd hB
    let P := (J.restrict C).map (allVisibleRecords p)
    let Q := (K.restrict C).map (allVisibleRecords p)
    have hPQ : P=Q := by
      let μ (I : Finset ℕ) := P.map I.restrict
      haveI (I : Finset ℕ) : IsFiniteMeasure (μ I) := inferInstance
      apply IsProjectiveLimit.unique (P:=μ) (fun I=>rfl)
      intro I
      let t := I.sup id
      let F (z : WholeRec) (i : I) := recMap p.ρ (i:ℝ) z
      have hF : Measurable F := Measurable.of_eval fun i=>measurable_recMap p.ρ (i:ℝ)
      have he : I.restrict ∘ allVisibleRecords p=F ∘ VisibleRecord p t := by
        funext x i
        exact record_eq (visibleRay p x.1) p.ρ (Nat.cast_le.2 (Finset.le_sup (f:=id) i.2))
      let S (z : WholeRec×WPField p.r) := F z.1
      have hS : Measurable S := hF.comp measurable_fst
      have hMap (L : Measure (PlanePair p)) :
          ((L.restrict C).map (allVisibleRecords p)).map I.restrict=
            ((L.map (fun x=>(VisibleRecord p t x,x.2))).restrict (Prod.snd ⁻¹' B)).map S := by
        -- Keep the record and field together until restricting by B.
        rw [Measure.map_map (Finset.measurable_restrict I) (measurable_allVisibleRecords p),he]
        ext D hD
        rw [Measure.map_apply (hF.comp (measurable_visibleRecord p t)) hD,
          Measure.restrict_apply ((hF.comp (measurable_visibleRecord p t)) hD),
          Measure.map_apply hS hD,Measure.restrict_apply (hS hD),
          Measure.map_apply ((measurable_visibleRecord p t).prodMk measurable_snd) ((hS hD).inter (measurable_snd hB))]
        rfl
      change Q.map I.restrict=P.map I.restrict
      rw [show Q=(K.restrict C).map (allVisibleRecords p) from rfl,
        show P=(J.restrict C).map (allVisibleRecords p) from rfl,hMap K,hMap J,
        hrec t]
    have hh := congrArg (fun L : Measure (ℕ→WholeRec)=>L A) hPQ
    change (J.restrict C).map (allVisibleRecords p) A=(K.restrict C).map (allVisibleRecords p) A at hh
    rw [Measure.map_apply (measurable_allVisibleRecords p) hA,Measure.map_apply (measurable_allVisibleRecords p) hA,
      Measure.restrict_apply (measurable_allVisibleRecords p hA),Measure.restrict_apply (measurable_allVisibleRecords p hA)] at hh
    rw [Measure.map_apply hR (hA.prod hB),Measure.map_apply hR (hA.prod hB)]
    exact hh
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A,hA,B,hB,rfl⟩
    exact hrect A hA B hB
  · simpa using hrect _ MeasurableSet.univ _ MeasurableSet.univ

theorem visible_joint_law {p : Seed} (hp : p.good) {J K : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (hK : PlanePrescription p K)
    (hrec : ∀ t : ℝ,J.map (fun x=>(VisibleRecord p t x,x.2))=K.map (fun x=>(VisibleRecord p t x,x.2))) :
    J.map (fun x=>(visibleRay p x.1,x.2))=K.map (fun x=>(visibleRay p x.1,x.2)) := by
  let R (x : PlanePair p) := (allVisibleRecords p x,x.2)
  let D (z : (ℕ→WholeRec)×WPField p.r) := (decodeVisibleHistory z.1,z.2)
  have hR : Measurable R := (measurable_allVisibleRecords p).prodMk measurable_snd
  have hD : Measurable D := (measurable_decodeVisibleHistory.comp measurable_fst).prodMk measurable_snd
  have hE (L : Measure (PlanePair p)) (hL : PlanePrescription p L) :
      D ∘ R=ᵐ[L] fun x=>(visibleRay p x.1,x.2) := by
    filter_upwards [hL.2.2.1] with x hx
    exact Prod.ext (decodeVisibleHistory_actual hx) rfl
  have h := congrArg (Measure.map D) (allRecord_joint_law hp hJ hK hrec)
  rw [Measure.map_map hD hR,Measure.map_map hD hR,Measure.map_congr (hE J hJ),Measure.map_congr (hE K hK)] at h
  exact h

theorem plane_prescription_unique {p : Seed} (hp : p.good) {J K : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (hK : PlanePrescription p K) (hKray : K.map Prod.fst=p.rayLaw)
    (hKcanon : ∀ᵐ x∂K,x.1.canonical)
    (hrec : ∀ t : ℝ,J.map (fun x=>(VisibleRecord p t x,x.2))=K.map (fun x=>(VisibleRecord p t x,x.2))) :
    J.map (markless p)=K.map (markless p) ∧
    (p.ρ≠0 ∨ (∀ᵐ x∂J,x.1.canonical)→J=K) := by
  have h := visible_joint_law hp hJ hK hrec
  by_cases hr : p.ρ=0
  · have hMark : J.map (markless p)=K.map (markless p) := by
      rw [show markless p=(fun x=>(visibleRay p x.1,x.2)) from funext fun x=>by simp [markless,visibleRay,hr]]
      exact h
    refine ⟨hMark,fun H=>?_⟩
    have hJcanon := H.resolve_left (by simpa [hr])
    let D (x : PlanePair p) : PlanePair p := (restoreCanonicalMark x.1,x.2)
    have hD : Measurable D := (measurable_restoreCanonicalMark.comp measurable_fst).prodMk measurable_snd
    have hMm : Measurable (markless p) := (measurable_forget.comp measurable_fst).prodMk measurable_snd
    have hE (L : Measure (PlanePair p)) (hL : PlanePrescription p L) (hC : ∀ᵐ x∂L,x.1.canonical) :
        D ∘ markless p=ᵐ[L] id := by
      filter_upwards [ae_restoreCanonicalMark hp hL hK hKray hC] with x hx
      exact Prod.ext hx rfl
    have he := congrArg (Measure.map D) hMark
    rw [Measure.map_map hD hMm,Measure.map_map hD hMm,Measure.map_congr (hE J hJ hJcanon),Measure.map_congr (hE K hK hKcanon),Measure.map_id,Measure.map_id] at he
    exact he
  · have hJK : J=K := by simpa [visibleRay,hr,Prod.mk.eta,Measure.map_id] using h
    exact ⟨congrArg (Measure.map (markless p)) hJK,fun _=>hJK⟩

end IGBlueprint.Lib.N21_3
