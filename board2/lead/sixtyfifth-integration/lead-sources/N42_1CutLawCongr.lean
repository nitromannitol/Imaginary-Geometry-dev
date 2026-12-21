import IGBlueprint.Lib.N42_1Spec
import IGBlueprint.Lib.N21_1DiskJointStop
import IGBlueprint.Lib.RMkGiven

/-! Almost-sure equality of outward cursors preserves the entire frozen
cut law, including its live restriction, completed read sigma field,
and safe-event observation with its unsafe outcome. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N42_1CutLawCongr

private theorem recover_congr {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {R : X → HField} {A B : X → Y} (h : Recovers P R A)
    (he : A=ᵐ[P] B) : Recovers P R B := by
  obtain ⟨hm,F,hF,hEq⟩ := h
  refine ⟨hm,F,hF,?_⟩
  filter_upwards [hEq,he] with x hx hy
  exact hx.trans hy

/-- All four clauses are invariant under equality under the original
full law; the restriction is changed by measure congruence. -/
theorem cutLaw_congr (k : ℝ) (b : Steps) {f g : HField → Outward}
    (he : f=ᵐ[b.law] g) (h : N42_1Spec.cutLaw k b f) : N42_1Spec.cutLaw k b g := by
  let P := b.law
  let Z (f : HField → Outward) := Outward.info ∘ f
  let Y (f : HField → Outward) := fun x => (Z f x,(f x).state.w,(f x).state.last)
  let X (f : HField → Outward) := fun x => shift (f x).state.h ((f x).state.last*chi k)
  let A (f : HField → Outward) := fun x => H \ (f x).state.past.finiteTrace
  let E (f : HField → Outward) : Set HField := {x | (f x).state.done=false}
  have hZ : Z f=ᵐ[P] Z g := he.mono fun x hx => congrArg Outward.info hx
  have hE : E f=ᵐ[P] E g := he.mono fun x hx => by simp only [E,mem_setOf_eq,hx]
  have hQ : P.restrict (E f)=P.restrict (E g) := Measure.restrict_congr_set hE
  have hY : Y f=ᵐ[P.restrict (E f)] Y g := ae_restrict_of_ae
    (he.mono fun x hx => by simp only [Y,Z,Function.comp_apply,hx])
  have hX : X f=ᵐ[P.restrict (E f)] X g := ae_restrict_of_ae
    (he.mono fun x hx => by simp only [X,hx])
  have hA : A f=ᵐ[P] A g := he.mono fun x hx => by simp only [A,hx]
  have hG := N21_1Pair.disk_readSigma_congr hZ
  obtain ⟨hRec,hGiven,⟨M,hMean,hHarm⟩,hProj⟩ := h
  refine ⟨recover_congr hRec hZ,?_,⟨M,?_,?_⟩,?_⟩
  · change Given (P.restrict (E g)) (Y g) (X g) (fun z=>z.2.1.field k)
    rw [←hQ]
    exact RMk.given_congr hGiven hY hX
  · change GreenGiven P (readSigma P (Z g)) id M (A g)
    rw [←hG]
    refine ⟨hMean.1,hMean.2.1,fun φ=>?_⟩
    refine (hMean.2.2 φ).trans (hA.mono fun x hx=>?_ )
    change charGaussian (M x φ) (greenCov (A f x) φ φ) = charGaussian (M x φ) (greenCov (A g x) φ φ)
    rw [hx]
  · filter_upwards [hHarm,hA] with x hx hEq
    change HarmonicDist (M x) (A f x) at hx
    change HarmonicDist (M x) (A g x)
    rwa [←hEq]
  · intro n v hv
    apply recover_congr (hProj n v hv)
    filter_upwards [hZ,hA] with x hz ha
    change (if ∀ i, tsupport (v i)⊆A f x then some (Z f x) else none) =
      if ∀ i, tsupport (v i)⊆A g x then some (Z g x) else none
    rw [ha,hz]

end IGBlueprint.Lib.N42_1CutLawCongr

#print axioms IGBlueprint.Lib.N42_1CutLawCongr.cutLaw_congr
