import IGBlueprint.Lib.N21_2SequenceUnique
import IGBlueprint.PlaneGrowth

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2

variable {Y : Type} [MeasurableSpace Y]

/-- The laws of all cuts determine the law of the ray sequence and shared field
when every earlier cut is recovered from each later cut. -/
theorem ray_field_sequence_unique {J K : Measure ((ℕ→PlaneRay)×Y)}
    [IsProbabilityMeasure J] [IsProbabilityMeasure K]
    (μ : ℕ→Measure (PlaneRay×Y)) (r : ℕ→ℕ→PlaneRay→PlaneRay)
    (hJ : ∀ n,J.map (fun x=>(x.1 n,x.2))=μ n)
    (hK : ∀ n,K.map (fun x=>(x.1 n,x.2))=μ n)
    (hr : ∀ n m,n≤m → AEMeasurable (fun x : PlaneRay×Y=>(r n m x.1,x.2)) (μ m))
    (hcJ : ∀ᵐ x∂J,∀ n m,n≤m → r n m (x.1 m)=x.1 n)
    (hcK : ∀ᵐ x∂K,∀ n m,n≤m → r n m (x.1 m)=x.1 n) : J=K := by
  let f (n m : ℕ) : PlaneRay×Y→PlaneRay×Y :=
    if h : n≤m then (hr n m h).mk _ else id
  have hf (n m : ℕ) (h : n≤m) : Measurable (f n m) := by
    simpa only [f,dif_pos h] using (hr n m h).measurable_mk
  have hfa (n m : ℕ) (h : n≤m) : f n m=ᵐ[μ m] (fun x=>(r n m x.1,x.2)) := by
    simpa only [f,dif_pos h] using (hr n m h).ae_eq_mk.symm
  let I (x : (ℕ→PlaneRay)×Y) (n : ℕ) := (x.1 n,x.2)
  have hcoord (n : ℕ) : Measurable (I · n) :=
    ((measurable_pi_apply n).comp measurable_fst).prodMk measurable_snd
  have hI : Measurable I := @Measurable.of_eval _ ℕ (fun _=>PlaneRay×Y) _ (fun _=>inferInstance) _ hcoord
  have hL {L : Measure ((ℕ→PlaneRay)×Y)} (hL : ∀ n,L.map (fun x=>(x.1 n,x.2))=μ n)
      (hcL : ∀ᵐ x∂L,∀ n m,n≤m → r n m (x.1 m)=x.1 n) :
      ∀ᵐ x∂L,∀ n m,n≤m → f n m (I x m)=I x n := by
    have he (n m : ℕ) : ∀ᵐ x∂L,∀ h : n≤m,f n m (I x m)=(r n m (x.1 m),x.2) := by
      by_cases h : n≤m
      · have hh : ∀ᵐ z∂L.map (I · m), f n m z=(r n m z.1,z.2) := hL m ▸ hfa n m h
        filter_upwards [ae_of_ae_map (hcoord m).aemeasurable hh] with x hx
        exact fun _=>hx
      · exact ae_of_all _ fun _ h'=>False.elim (h h')
    filter_upwards [ae_all_iff.2 fun n=>ae_all_iff.2 (he n),hcL] with x hx hy n m h
    rw [hx n m h,hy n m h]
  -- Apply finite-dimensional uniqueness through the highest coordinate, using
  -- the compatible restrictions on the original sample rather than descent of
  -- a predicate through a non-standard-Borel plane-ray space.
  let P := J.map I
  let Q := K.map I
  let M (F : Finset ℕ) := P.map F.restrict
  haveI : IsFiniteMeasure P := inferInstance
  haveI : IsFiniteMeasure Q := inferInstance
  haveI (F : Finset ℕ) : IsFiniteMeasure (M F) := inferInstance
  have hPQ : P=Q := by
    apply IsProjectiveLimit.unique (P:=M) (fun _=>rfl)
    intro F
    let m := F.sup id
    let G (z : PlaneRay×Y) (i : F) := f i.val m z
    have hG : Measurable G := Measurable.of_eval fun i=>hf i.val m (Finset.le_sup (f:=id) i.2)
    have hJK (L : Measure ((ℕ→PlaneRay)×Y)) (hL' : ∀ n,L.map (fun x=>(x.1 n,x.2))=μ n)
        (hcL : ∀ᵐ x∂L,∀ n m,n≤m → r n m (x.1 m)=x.1 n) :
        (L.map I).map F.restrict=(μ m).map G := by
      have he : F.restrict ∘ I =ᵐ[L] G ∘ (I · m) := by
        filter_upwards [hL hL' hcL] with x hx
        funext i
        exact (hx i.val m (Finset.le_sup (f:=id) i.2)).symm
      have hF : Measurable (F.restrict : (ℕ→PlaneRay×Y)→(F→PlaneRay×Y)) :=
        Measurable.of_eval fun i=>measurable_pi_apply i.val
      rw [Measure.map_map hF hI,Measure.map_congr he,←Measure.map_map hG (hcoord m),hL' m]
    exact (hJK K hK hcK).trans (hJK J hJ hcJ).symm
  let D (x : ℕ→PlaneRay×Y) : (ℕ→PlaneRay)×Y := (fun n=>(x n).1,(x 0).2)
  have hD : Measurable D := (Measurable.of_eval fun n=>(measurable_pi_apply n).fst).prodMk (measurable_pi_apply 0).snd
  have h := congrArg (Measure.map D) hPQ
  change (J.map I).map D=(K.map I).map D at h
  rw [Measure.map_map hD hI,Measure.map_map hD hI,show D ∘ I=id from rfl,Measure.map_id,Measure.map_id] at h
  exact h

end IGBlueprint.Lib.N22_1
