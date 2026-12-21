import IGBlueprint.Lib.N20_1T
import IGBlueprint.Lib.N21_2RationalStop
import IGBlueprint.Lib.N4_1StoppedReads
import Mathlib.MeasureTheory.Constructions.Polish.Basic

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The first closed level of a continuous observation has a Borel
read from fixed rational probes. The value is correct whenever the
actual level is reached in finite time. -/
theorem exists_measurable_closedClock {X : Type*} [MeasurableSpace X]
    (f : X→ℝ≥0→ℝ) (F : ℚ≥0→X→ℝ) (hF : ∀ d,Measurable (F d)) :
    ∃ T : X→ℝ≥0,Measurable T ∧ ∀ a,Continuous (f a) →
      (∀ d : ℚ≥0,F d a=f a d) → {t | 1≤f a t}.Nonempty →
      T a=sInf {t | 1≤f a t} := by
  let A (d : ℚ≥0) : Set X := {a | ∀ n : ℕ,∃ e : ℚ≥0,e≤d ∧ 1-1/((n:ℝ)+1)<F e a}
  have hA (d : ℚ≥0) : MeasurableSet (A d) := by
    have he : A d=⋂ n : ℕ,⋃ e : ℚ≥0,{a | e≤d ∧ 1-1/((n:ℝ)+1)<F e a} := by
      ext a; simp [A]
    rw [he]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun e =>
      (MeasurableSet.const _).inter (measurableSet_lt measurable_const (hF e))
  let E := fun a => ⨅ d : ℚ≥0,if a∈A d then ((d:ℝ≥0):ℝ≥0∞) else ⊤
  have hE : Measurable E := Measurable.iInf fun d =>
    Measurable.ite (hA d) measurable_const measurable_const
  refine ⟨fun a=>(E a).toNNReal,hE.ennreal_toNNReal,fun a hc hf hn=>?_⟩
  let S := {t : ℝ≥0 | 1≤f a t}
  have hS : IsClosed S := isClosed_Ici.preimage hc
  have hbounded : BddBelow S := ⟨0,fun t _=>zero_le t⟩
  have hmin : sInf S∈S := hS.csInf_mem hn hbounded
  have hAlo (d : ℚ≥0) (hd : a∈A d) : sInf S≤(d:ℝ≥0) := by
    obtain ⟨m,hm,hmmax⟩ := isCompact_Icc.exists_isMaxOn
      (⟨0,le_rfl,zero_le _⟩ : (Icc (0:ℝ≥0) (d:ℝ≥0)).Nonempty) hc.continuousOn
    have hM : 1≤f a m := by
      by_contra! hbad
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.2 hbad)
      obtain ⟨e,he,heval⟩ := hd n
      rw [hf] at heval
      have hle := hmmax (show (e:ℝ≥0)∈Icc 0 (d:ℝ≥0) from ⟨zero_le _,by exact_mod_cast he⟩)
      linarith
    exact (csInf_le hbounded hM).trans hm.2
  have hAhi (d : ℚ≥0) (hd : sInf S<(d:ℝ≥0)) : a∈A d := by
    intro n
    let U := {t : ℝ≥0 | t<(d:ℝ≥0)}∩{t | 1-1/((n:ℝ)+1)<f a t}
    have hU : IsOpen U := (isOpen_lt continuous_id continuous_const).inter (isOpen_lt continuous_const hc)
    have hUne : U.Nonempty := ⟨sInf S,hd,(sub_lt_self _ (by positivity)).trans_le hmin⟩
    obtain ⟨e,he⟩ := InteractingSLE.LocalExt.dense_range_coe_nnrat.exists_mem_open hU hUne
    exact ⟨e,by exact_mod_cast he.1.le,by rw [hf]; exact he.2⟩
  have hEq : E a=(sInf S:ℝ≥0∞) := by
    apply le_antisymm
    · by_contra! hh
      obtain ⟨b,hb,hbE⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hh
      obtain ⟨_,⟨d,rfl⟩,hd,hdb⟩ := InteractingSLE.LocalExt.dense_range_coe_nnrat.exists_between (ENNReal.coe_lt_coe.1 hb)
      have h := iInf_le (fun d : ℚ≥0=>if a∈A d then ((d:ℝ≥0):ℝ≥0∞) else ⊤) d
      rw [if_pos (hAhi d hd)] at h
      exact hbE.not_ge (h.trans (ENNReal.coe_le_coe.2 hdb.le))
    · apply le_iInf
      intro d
      split_ifs with hd
      · exact ENNReal.coe_le_coe.2 (hAlo d hd)
      · exact le_top
  rw [hEq,ENNReal.toNNReal_coe]

/-- The finite closed-level hit is a Borel event even when the first
hitting clock is only specified on the regular continuous-path locus. -/
theorem exists_measurable_closedHit {X : Type*} [MeasurableSpace X]
    (f : X→ℝ≥0→ℝ) (F : ℚ≥0→X→ℝ) (hF : ∀ d,Measurable (F d)) :
    ∃ E : Set X,MeasurableSet E ∧ ∀ a,Continuous (f a) →
      (∀ d : ℚ≥0,F d a=f a d) → (a∈E ↔ {t | 1≤f a t}.Nonempty) := by
  let A (m : ℕ) := {a : X | ∀ n : ℕ,∃ d : ℚ≥0,(d:ℝ≥0)≤m ∧ 1-1/((n:ℝ)+1)<F d a}
  have hA (m : ℕ) : MeasurableSet (A m) := by
    have he : A m=⋂ n : ℕ,⋃ d : ℚ≥0,{a | (d:ℝ≥0)≤m ∧ 1-1/((n:ℝ)+1)<F d a} := by
      ext a;simp [A]
    rw [he]
    exact MeasurableSet.iInter fun n=>MeasurableSet.iUnion fun d=>
      (MeasurableSet.const _).inter (measurableSet_lt measurable_const (hF d))
  refine ⟨⋃ m,A m,MeasurableSet.iUnion hA,fun a hc hf=>?_⟩
  constructor
  · intro ha
    obtain ⟨m,hm⟩ := mem_iUnion.1 ha
    obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn
      (⟨0,le_rfl,zero_le _⟩ : (Icc (0:ℝ≥0) m).Nonempty) hc.continuousOn
    refine ⟨t,?_⟩
    by_contra! hbad
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.2 hbad)
    obtain ⟨d,hd,hval⟩ := hm n
    rw [hf] at hval
    have hle := hmax (show (d:ℝ≥0)∈Icc 0 m from ⟨zero_le _,hd⟩)
    linarith
  · rintro ⟨t,ht⟩
    obtain ⟨m,hm⟩ := exists_nat_gt t
    apply mem_iUnion.2
    refine ⟨m,fun n=>?_⟩
    let U := {s : ℝ≥0 | s<m}∩{s | 1-1/((n:ℝ)+1)<f a s}
    have hU : IsOpen U := (isOpen_lt continuous_id continuous_const).inter (isOpen_lt continuous_const hc)
    have hUne : U.Nonempty := ⟨t,hm,(sub_lt_self _ (by positivity)).trans_le ht⟩
    obtain ⟨d,hd⟩ := InteractingSLE.LocalExt.dense_range_coe_nnrat.exists_mem_open hU hUne
    exact ⟨d,hd.1.le,by rw [hf];exact hd.2⟩

/-- Recover a continuous physical curve from its countable dense read.
The decoder is defined on every code via the measurable inverse of the
continuous injective evaluation map. -/
theorem exists_measurable_curve_read {X : Type*} [MeasurableSpace X]
    (F : X→unitInterval→Sph) (hm : ∀ u,Measurable (fun a=>F a u)) :
    ∃ G : X→Curve,Measurable G ∧ ∀ a (g : RawCurve),
      (∀ u,F a u=g u) → G a=Curve.ofRaw g := by
  let d := denseSeq unitInterval
  let C := fun g : RawCurve => fun n : ℕ=>g (d n)
  have hc : Continuous C := continuous_pi fun n => ContinuousMap.continuous_eval_const _
  have hi : Function.Injective C := by
    intro g h he
    apply ContinuousMap.ext
    intro u
    have hcl : IsClosed {u : unitInterval | g u=h u} := isClosed_eq g.continuous h.continuous
    have hsub : range d⊆{u | g u=h u} := by rintro _ ⟨n,rfl⟩; exact congrFun he n
    exact (hcl.closure_subset_iff.2 hsub) (denseRange_denseSeq _ u)
  let B := hc.measurableEmbedding hi
  let R := fun a => fun n : ℕ=>F a (d n)
  have hR : Measurable R := measurable_pi_lambda _ fun n => hm (d n)
  refine ⟨fun a=>Curve.ofRaw (B.invFun (R a)),CurveBorel.continuous_ofRaw.measurable.comp
    (B.measurable_invFun.comp hR),fun a g he=>?_⟩
  have h : R a=C g := funext fun n=>he (d n)
  rw [h,B.leftInverse_invFun]

end IGBlueprint.Lib.N28_2
