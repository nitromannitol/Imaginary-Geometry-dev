import IGBlueprint.CommonGate
import IGBlueprint.Lib.N4_1SegmentTaylor
import IGBlueprint.Lib.N4_2
import IGBlueprint.Lib.N5_3LiftDivide
import IGBlueprint.Lib.N10_1Cut
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The common conformal gate chart has one genuine real divided-
 difference lift, including its diagonal limit. The divided difference
extends continuously to the diagonal by the exact segment integral of
its derivative. A logarithm on the convex two-coordinate domain is
symmetric by continuation from the diagonal. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
open scoped Classical unitInterval

namespace IGBlueprint.Lib.N27_5GateLift
open N4_1 N4_2

/-- The library divided difference is the same quotient as `dslope`,
including the derivative on the diagonal. -/
theorem dd_eq_dslope (f : ℂ→ℂ) (z w : ℂ) : N4_2.dd f z w=dslope f z w := by
  by_cases h : w=z
  · subst w
    simp [N4_2.dd,dslope_same]
  · rw [N4_2.dd,if_neg h.symm,dslope_of_ne f h,slope_def_field]
    field_simp [sub_ne_zero.2 h,sub_ne_zero.2 h.symm] <;> ring

/-- Joint continuity of the divided difference of a holomorphic map on
an open convex domain, including the derivative on the diagonal. -/
theorem continuousOn_dslope_pair {U : Set ℂ} {f : ℂ→ℂ}
    (ho : IsOpen U) (hc : Convex ℝ U) (hf : DifferentiableOn ℂ f U) :
    ContinuousOn (fun p : ℂ×ℂ=>dslope f p.1 p.2) (U×ˢ U) := by
  simp_rw [←dd_eq_dslope]
  exact N4_2.continuousOn_dd ho hf

/-- The symmetric quotient is nonvanishing on all ordered pairs in a
univalent complex chart. -/
theorem dslope_pair_ne_zero {U : Set ℂ} {f : ℂ→ℂ} (ho : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hi : InjOn f U) {z w : ℂ} (hz : z∈U) (hw : w∈U) :
    dslope f z w≠0 := by
  by_cases he : w=z
  · subst w
    rw [dslope_same]
    exact QuantumZipper.CA.deriv_ne_zero_of_injOn ho hf hi hz
  · rw [dslope_of_ne f he,slope_def_field]
    exact div_ne_zero (sub_ne_zero.2 (hi.ne hw hz he)) (sub_ne_zero.2 he)

theorem dslope_pair_symm (f : ℂ→ℂ) (z w : ℂ) : dslope f z w=dslope f w z := by
  by_cases he : w=z
  · subst w;rfl
  · rw [dslope_of_ne f he,dslope_of_ne f he.symm,slope_def_field,slope_def_field]
    field_simp [sub_ne_zero.2 he,sub_ne_zero.2 he.symm] <;> ring

/-- A single normalized analytic divided-difference lift is symmetric
and its diagonal is the derivative lift on the same domain. -/
theorem exists_pair_diagonal_lift_full_at {U : Set ℂ} {f : ℂ→ℂ}
    (ho : IsOpen U) (hc : Convex ℝ U) {u : ℂ} (hu : u∈U)
    (hf : DifferentiableOn ℂ f U) (hi : InjOn f U) :
    ∃ a : ℂ→ℝ,∃ L : ℂ→ℂ→ℝ,Lift U f a ∧ PairLift U f L ∧
      (∀ z∈U,Tendsto (L z) (𝓝[≠] z) (𝓝 (a z))) ∧
      ContinuousOn (Function.uncurry L) (U×ˢ U) ∧ (∀ z∈U,L z z=a z) ∧ a u=(deriv f u).arg := by
  have hDeriv : ∀ z∈U,deriv f z≠0 := fun z hz=>QuantumZipper.CA.deriv_ne_zero_of_injOn ho hf hi hz
  obtain ⟨a,hac,haBase,haArg⟩ := N5_3LiftBase.exists_arg_lift_convex hc
    (hf.deriv ho).continuousOn hDeriv hu (N4_2.argOf_arg (hDeriv u hu))
  have ha : Lift U f a := ⟨hac,haArg⟩
  obtain ⟨b,hbc,hbArg,hbDiag⟩ := N5_3LiftDivide.exists_dd_lift hc ho hu hf hi hDeriv ha
  let L (z w : ℂ) := b (z,w)
  have hL : ContinuousOn (Function.uncurry L) (U×ˢ U) := hbc
  have hSwap : ContinuousOn (fun p : ℂ×ℂ=>b (p.2,p.1)) (U×ˢ U) :=
    hbc.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun p hp=>⟨hp.2,hp.1⟩)
  have hArg (p : ℂ×ℂ) (hp : p∈U×ˢ U) : ArgOf (b p) (dslope f p.1 p.2) := by
    rw [←dd_eq_dslope]
    exact hbArg p hp
  have hArgSwap (p : ℂ×ℂ) (hp : p∈U×ˢ U) : ArgOf (b (p.2,p.1)) (dslope f p.1 p.2) := by
    rw [dslope_pair_symm]
    exact hArg (p.2,p.1) ⟨hp.2,hp.1⟩
  have hSym := N5_3LiftBase.arg_lifts_eqOn (hc.prod hc).isPreconnected hbc hSwap hArg hArgSwap
    (show (u,u)∈U×ˢ U from ⟨hu,hu⟩) rfl
  refine ⟨a,L,ha,⟨hL.mono (fun p hp=>⟨hp.1,hp.2.1⟩),?_⟩,?_,hL,hbDiag,haBase⟩
  · intro z hz w hw hn
    refine ⟨?_,hSym (show (z,w)∈U×ˢ U from ⟨hz,hw⟩)⟩
    have h := hArg (z,w) ⟨hz,hw⟩
    simpa [L,dslope_of_ne f hn.symm,slope_def_field] using h
  · intro z hz
    have hc' : ContinuousOn (L z) U := hL.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun w hw=>⟨hz,hw⟩)
    have h := (hc'.continuousAt (ho.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds
    change Tendsto (L z) (𝓝[≠] z) (𝓝 (L z z)) at h
    rwa [show L z z=a z from hbDiag z hz] at h

theorem exists_pair_diagonal_lift_full {U : Set ℂ} {f : ℂ→ℂ}
    (ho : IsOpen U) (hc : Convex ℝ U) (hne : U.Nonempty)
    (hf : DifferentiableOn ℂ f U) (hi : InjOn f U) :
    ∃ a : ℂ→ℝ,∃ L : ℂ→ℂ→ℝ,Lift U f a ∧ PairLift U f L ∧
      (∀ z∈U,Tendsto (L z) (𝓝[≠] z) (𝓝 (a z))) ∧
      ContinuousOn (Function.uncurry L) (U×ˢ U) ∧ ∀ z∈U,L z z=a z := by 
  obtain ⟨u,hu⟩ := hne
  obtain ⟨a,L,ha,hL,hDiag,hCont,hEq,_⟩ := exists_pair_diagonal_lift_full_at ho hc hu hf hi
  exact ⟨a,L,ha,hL,hDiag,hCont,hEq⟩

/-- The diagonal limit form of the full continuous lift. -/
theorem exists_pair_diagonal_lift {U : Set ℂ} {f : ℂ→ℂ}
    (ho : IsOpen U) (hc : Convex ℝ U) (hne : U.Nonempty)
    (hf : DifferentiableOn ℂ f U) (hi : InjOn f U) :
    ∃ a : ℂ→ℝ,∃ L : ℂ→ℂ→ℝ,Lift U f a ∧ PairLift U f L ∧
      ∀ z∈U,Tendsto (L z) (𝓝[≠] z) (𝓝 (a z)) := by
  obtain ⟨a,L,ha,hL,hDiag,_,_⟩ := exists_pair_diagonal_lift_full ho hc hne hf hi
  exact ⟨a,L,ha,hL,hDiag⟩

/-- Restrict the single global lift to the normalized observation cap.
All of the frozen GateChart.good conditions, including the diagonal
limits and the actual image containment, follow at once. -/
theorem exists_good_gateChart {cap O : Window} {f : ℂ→ℂ}
    (hCap : points cap⊆H) (hConn : IsConnected (points cap))
    (hf : DifferentiableOn ℂ f H) (hi : InjOn f H) (hm : MapsTo f (points cap) (points O)) :
    ∃ C : GateChart,C.cap=cap ∧ C.map=f ∧ C.good O := by
  obtain ⟨a,L,ha,hL,hDiag⟩ := exists_pair_diagonal_lift QuantumZipper.isOpen_H N10_1.convex_H
    ⟨Complex.I,by simp [QuantumZipper.H]⟩ hf hi
  refine ⟨⟨cap,f,L,a⟩,rfl,rfl,hCap,hConn,hf.mono hCap,hi.mono hCap,hm,?_ ,?_,?_⟩
  · exact ⟨ha.1.mono hCap,fun z hz=>ha.2 z (hCap hz)⟩
  · exact ⟨hL.1.mono (fun p hp=>⟨hCap hp.1,hCap hp.2.1,hp.2.2⟩),
      fun z hz w hw hn=>hL.2 z (hCap hz) w (hCap hw) hn⟩
  · exact fun z hz=>hDiag z (hCap hz)

end IGBlueprint.Lib.N27_5GateLift

#print axioms IGBlueprint.Lib.N27_5GateLift.dd_eq_dslope
#print axioms IGBlueprint.Lib.N27_5GateLift.continuousOn_dslope_pair
#print axioms IGBlueprint.Lib.N27_5GateLift.exists_pair_diagonal_lift_full_at
#print axioms IGBlueprint.Lib.N27_5GateLift.exists_pair_diagonal_lift_full
#print axioms IGBlueprint.Lib.N27_5GateLift.exists_pair_diagonal_lift
#print axioms IGBlueprint.Lib.N27_5GateLift.exists_good_gateChart
