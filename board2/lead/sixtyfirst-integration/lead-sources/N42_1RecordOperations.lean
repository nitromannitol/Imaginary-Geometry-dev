import IGBlueprint.Lib.N42_1ChartRead
import IGBlueprint.Lib.N42_1ListCode
import IGBlueprint.Lib.N4_6RandomMap
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N5_2L

/-! The operations on a retained outward record are Borel in the coded
closed chart, path, finite log and real connector. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology
open scoped Classical NNReal

namespace IGBlueprint.Lib.N42_1RecordOperations

open N42_1ChartRead
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

/-- The directed image of a curve in its closed half-plane chart. -/
def mapCurve (F : C(K,Sph)) (c : Curve) : Curve :=
  Curve.ofRaw (N4_6RandomMap.rawImage F c)

theorem measurable_mapCurve : Measurable fun p : C(K,Sph) × Curve => mapCurve p.1 p.2 :=
  CurveBorel.continuous_ofRaw.measurable.comp
    (N4_6RandomMap.measurable_rawImage isClosed_closure.isCompact ⟨pole,N1_1.pole_mem_closure_half⟩)

theorem mapCurve_eq {F : C(K,Sph)} {f : SphereMap} (hf : ContinuousOn f (closure half))
    (he : ∀ z : K, F z = f z) {c : Curve} (hc : c.trace ⊆ closure half) :
    mapCurve F c = c.map f :=
  N4_6RandomMap.rawImage_eq isClosed_closure.isCompact hf he hc

/-- Real translation of the closed half-plane is Borel as a chart code. -/
def translateCode (x : ℝ) : C(K,Sph) :=
  ⟨fun z => translate (x:ℂ) z,(N5_2.continuous_translate _).comp continuous_subtype_val⟩

theorem measurable_translateCode : Measurable translateCode := by
  apply ContinuousMap.measurable_iff_eval.2
  intro z
  obtain ⟨z,hz⟩ := z
  induction z using OnePoint.rec with
  | infty => exact measurable_const
  | coe z =>
    change Measurable fun x : ℝ => pt (z+(x:ℂ))
    exact OnePoint.continuous_coe.measurable.comp (Complex.continuous_ofReal.measurable.const_add z)

/-- Composition of continuous codes agrees with the literal chart
composition on the closed half-plane. -/
def compCode : C(K,Sph) × C(K,Sph) → C(K,Sph) := Classical.choose exists_comp_code

theorem measurable_compCode : Measurable compCode := (Classical.choose_spec exists_comp_code).1

theorem compCode_eq {F G : C(K,Sph)} (hg : ∀ z, G z ∈ closure half) (z : K) :
    compCode (F,G) z = F ⟨G z,hg z⟩ := by
  unfold compCode
  rw [(Classical.choose_spec exists_comp_code).2 F G hg z]
  simp [eval,hg z]

theorem translateCode_maps (x : ℝ) (z : K) : translateCode x z ∈ closure half :=
  N5_2L.translate_closure (by simp : ((x:ℂ)).im=0) z.2

/-- The real directed connector, with a Borel read of its endpoint. -/
def rawLine (x : ℝ) : RawCurve :=
  ⟨fun u => realPt ((u:ℝ)*x), (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp
    (continuous_subtype_val.mul_const x)⟩

theorem measurable_rawLine : Measurable rawLine := by
  apply ContinuousMap.measurable_iff_eval.2
  intro u
  exact (OnePoint.continuous_coe.measurable.comp Complex.continuous_ofReal.measurable).comp
    (measurable_id.const_mul (u:ℝ))

theorem linePiece_eq (x : ℝ) : Curve.ofRaw (rawLine x) = linePiece 0 x := by
  unfold linePiece
  apply (N1_2.ofFun_eq_ofRaw _).symm
  intro u
  change realPt ((u:ℝ)*x) = realPt (0+(u:ℝ)*(x-0))
  simp

/-- Appending a record event is measurable even when the log length
is a variable observation. -/
theorem measurable_snoc {A : Type} [MeasurableSpace A] :
    Measurable fun p : List A × A => p.1 ++ [p.2] := by
  apply measurable_comap_iff.2
  refine measurable_pi_iff.2 fun i => ?_
  change Measurable (fun p : List A × A => (p.1 ++ [p.2])[i]?)
  have hlen := N42_1ListCode.measurable_length.comp (measurable_fst : Measurable (Prod.fst : List A × A → List A))
  have he : (fun p : List A × A => (p.1 ++ [p.2])[i]?) = fun p =>
      if i < p.1.length then p.1[i]? else if i=p.1.length then some p.2 else none := by
    funext p
    by_cases h : i<p.1.length
    · simp [List.getElem?_append_left,h]
    · have hi : p.1.length ≤ i := le_of_not_gt h
      rw [List.getElem?_append_right hi]
      by_cases h' : i=p.1.length
      · simp [h,h']
      · have hd : 0 < i - p.1.length := Nat.sub_pos_of_lt (lt_of_le_of_ne hi (Ne.symm h'))
        simp [h,h',Nat.ne_of_gt hd]
  rw [he]
  exact Measurable.ite (measurableSet_lt measurable_const hlen)
    ((N42_1ListCode.measurable_get i).comp measurable_fst)
    (Measurable.ite (measurableSet_eq_fun measurable_const hlen)
      (N21_3.measurable_some_comp measurable_snd) measurable_const)

/-- Taking a fixed initial portion of a variable-length log is Borel. -/
theorem measurable_take {A : Type} [MeasurableSpace A] (d : A) (n : ℕ) :
    Measurable fun l : List A => l.take n := by
  let f (l : List A) := (min n l.length,fun i => l.getD i d)
  have hf : Measurable f := (measurable_const.min N42_1ListCode.measurable_length).prodMk
    (measurable_pi_iff.2 fun i => N42_1ListCode.measurable_getD d i)
  have he : (fun l : List A => l.take n) = N42_1ListCode.decode ∘ f := by
    funext l
    unfold f N42_1ListCode.decode
    refine List.ext_getElem (by simp [Nat.min_comm]) fun i hi hj => ?_
    have hil : i < l.length := by rw [List.length_take] at hi; omega
    simp [List.getD_eq_getElem?_getD,List.getElem_take,hil]
  rw [he]
  exact N42_1ListCode.measurable_decode.comp hf

end IGBlueprint.Lib.N42_1RecordOperations

#print axioms IGBlueprint.Lib.N42_1RecordOperations.measurable_mapCurve
#print axioms IGBlueprint.Lib.N42_1RecordOperations.compCode_eq
#print axioms IGBlueprint.Lib.N42_1RecordOperations.measurable_snoc
#print axioms IGBlueprint.Lib.N42_1RecordOperations.measurable_take
