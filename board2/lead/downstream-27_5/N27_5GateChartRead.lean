import IGBlueprint.Lib.N27_5GateLift
import IGBlueprint.Lib.N29_2AnalyticReadCore
import IGBlueprint.Lib.N21_3Meas

/-! A single Borel real divided-difference lift of a normalized
common chart. It reads the actual continuous argument along
straight segments from the fixed diagonal base (i,i); the
diagonal is the derivative lift. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
open scoped Classical

namespace IGBlueprint.Lib.N27_5GateChartRead
open N27_5GateLift N29_2 N21_3

def seg (z : ℂ) (t : ℝ) : ℂ :=
  (1-max 0 (min t 1)) • I+(max 0 (min t 1)) • z

theorem seg_mem {z : ℂ} (hz : z∈H) (t : ℝ) : seg z t∈H :=
  N10_1.convex_H (show I∈H by simp [QuantumZipper.H]) hz
    (sub_nonneg.2 (max_le (by norm_num) (min_le_right _ _))) (le_max_left _ _) (by ring)

theorem continuous_seg (z : ℂ) : Continuous (seg z) := by unfold seg;fun_prop

def ddRead (f : ℂ→ℂ) (z w : ℂ) : ℂ :=
  if z=w then derivativeRead f z else (f w-f z)/(w-z)

theorem ddRead_eq {f : ℂ→ℂ} (hf : DifferentiableOn ℂ f H) {z w : ℂ}
    (hz : z∈H) (hw : w∈H) : ddRead f z w=dslope f z w := by
  by_cases he : z=w
  · subst w
    rw [ddRead,if_pos rfl,derivativeRead_eq (hf.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)),dslope_same]
  · rw [ddRead,if_neg he,dslope_of_ne f he.symm,slope_def_field]

def turnRead (f : ℂ→ℂ) (z w : ℂ) : ℝ :=
  (derivativeRead f I).arg+liftInc (fun t=>
    let a := ddRead f (seg z t) (seg w t)
    a/(‖a‖:ℂ)) 0 1

/-- The derivative read remains measurable at a varying point when
the entire chart evaluation is jointly Borel. -/
theorem derivativeRead_joint {Ω : Type} [MeasurableSpace Ω] {f : Ω→ℂ→ℂ}
    (hf : Measurable (fun p : Ω×ℂ=>f p.1 p.2)) :
    Measurable (fun p : Ω×ℂ=>derivativeRead (f p.1) p.2) := by
  have h (n : ℕ) : Measurable (fun p : Ω×ℂ=>(n:ℂ)*(f p.1 (p.2+(n:ℂ)⁻¹)-f p.1 p.2)) :=
    ((hf.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub hf).const_mul _
  exact (StronglyMeasurable.limUnder fun n=>(h n).stronglyMeasurable).measurable

theorem ddRead_joint {Ω : Type} [MeasurableSpace Ω] {f : Ω→ℂ→ℂ}
    (hf : Measurable (fun p : Ω×ℂ=>f p.1 p.2)) :
    Measurable (fun p : Ω×ℂ×ℂ=>ddRead (f p.1) p.2.1 p.2.2) := by
  refine Measurable.ite (measurableSet_eq_fun measurable_snd.fst measurable_snd.snd) ?_ ?_
  · exact (derivativeRead_joint hf).comp (measurable_fst.prodMk measurable_snd.fst)
  · exact ((hf.comp (measurable_fst.prodMk measurable_snd.snd)).sub
      (hf.comp (measurable_fst.prodMk measurable_snd.fst))).div
      (measurable_snd.snd.sub measurable_snd.fst)

theorem turnRead_joint {Ω : Type} [MeasurableSpace Ω] {f : Ω→ℂ→ℂ}
    (hf : Measurable (fun p : Ω×ℂ=>f p.1 p.2)) :
    Measurable (fun p : Ω×ℂ×ℂ=>turnRead (f p.1) p.2.1 p.2.2) := by
  let A (p : Ω×ℂ×ℂ) (t : ℝ) := ddRead (f p.1) (seg p.2.1 t) (seg p.2.2 t)
  have hA (t : ℝ) : Measurable (fun p=>A p t) := by
    apply (ddRead_joint hf).comp
    refine measurable_fst.prodMk (?_.prodMk ?_)
    · exact (measurable_const.add (measurable_snd.fst.const_smul _))
    · exact (measurable_const.add (measurable_snd.snd.const_smul _))
  let R (p : Ω×ℂ×ℂ) (t : ℝ) := (A p t/(‖A p t‖:ℂ),(0:ℂ))
  have hR : Measurable R := Measurable.of_eval fun t=>
    ((hA t).div (Complex.continuous_ofReal.measurable.comp (hA t).norm)).prodMk measurable_const
  have hb : Measurable (fun p : Ω×ℂ×ℂ=>(derivativeRead (f p.1) I).arg) :=
    Complex.measurable_arg.comp ((derivativeRead_joint hf).comp (measurable_fst.prodMk measurable_const))
  exact hb.add ((measurable_liftInc 0 1).comp hR)

/-- The Borel read is exactly a single globally normalized lift,
including the correct real branch at the diagonal base. -/
theorem turnRead_full_spec {f : ℂ→ℂ} (hf : DifferentiableOn ℂ f H) (hi : InjOn f H) :
    Lift H f (fun z=>turnRead f z z) ∧ PairLift H f (turnRead f) ∧
      (∀ z∈H,Tendsto (turnRead f z) (𝓝[≠] z) (𝓝 (turnRead f z z))) ∧
      ContinuousOn (Function.uncurry (turnRead f)) (H×ˢ H) ∧
      ∀ z∈H,∀ w∈H,ArgOf (turnRead f z w) (dslope f z w) := by
  have hI : I∈H := by simp [QuantumZipper.H]
  obtain ⟨a,L,ha,hL,hDiag,hCont,hEq,hBase⟩ :=
    exists_pair_diagonal_lift_full_at QuantumZipper.isOpen_H N10_1.convex_H hI hf hi
  have hRead {z w : ℂ} (hz : z∈H) (hw : w∈H) : turnRead f z w=L z w := by
    let V (t : ℝ) := L (seg z t) (seg w t)
    have hV : Continuous V := hCont.comp_continuous ((continuous_seg z).prodMk (continuous_seg w))
      (fun t=>⟨seg_mem hz t,seg_mem hw t⟩)
    have hArg (u v : ℂ) (hu : u∈H) (hv : v∈H) : ArgOf (L u v) (ddRead f u v) := by
      rw [ddRead_eq hf hu hv]
      by_cases he : u=v
      · subst v
        rw [dslope_same,hEq u hu]
        exact ha.2 u hu
      · rw [dslope_of_ne f he.symm,slope_def_field]
        exact (hL.2 u hu v hv he).1
    have hPhase : (fun t=>ddRead f (seg z t) (seg w t)/(‖ddRead f (seg z t) (seg w t)‖:ℂ))=
        fun t=>cis (V t) := by
      funext t
      obtain ⟨h0,he⟩ := hArg _ _ (seg_mem hz t) (seg_mem hw t)
      exact (div_eq_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))).2 (by rw [mul_comm];exact he)
    have hEnd : V (0+1)=L z w := by simp [V,seg]
    have hStart : V 0=a I := by simp [V,seg,hEq I hI]
    rw [turnRead,derivativeRead_eq (hf.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hI)),
      hPhase,liftInc_eq hV 0 (by norm_num : (0:ℝ)≤1),hEnd,hStart,hBase]
    ring
  refine ⟨⟨ha.1.congr (fun z hz=>(hRead hz hz).trans (hEq z hz)),?_⟩,?_ ,?_,
    hCont.congr (fun p hp=>hRead hp.1 hp.2),?_⟩
  · intro z hz
    rw [hRead hz hz,hEq z hz]
    exact ha.2 z hz
  · refine ⟨hL.1.congr (fun p hp=>hRead hp.1 hp.2.1),?_⟩
    intro z hz w hw hne
    rw [hRead hz hw,hRead hw hz]
    exact hL.2 z hz w hw hne
  · intro z hz
    rw [hRead hz hz,hEq z hz]
    refine (hDiag z hz).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (QuantumZipper.isOpen_H.mem_nhds hz)] with w hw
    exact (hRead hz hw).symm
  · intro z hz w hw
    rw [hRead hz hw]
    by_cases he : z=w
    · subst w
      rw [dslope_same,hEq z hz]
      exact ha.2 z hz
    · rw [dslope_of_ne f he.symm,slope_def_field]
      exact (hL.2 z hz w hw he).1

theorem turnRead_spec {f : ℂ→ℂ} (hf : DifferentiableOn ℂ f H) (hi : InjOn f H) :
    Lift H f (fun z=>turnRead f z z) ∧ PairLift H f (turnRead f) ∧
      ∀ z∈H,Tendsto (turnRead f z) (𝓝[≠] z) (𝓝 (turnRead f z z)) :=
  let h := turnRead_full_spec hf hi
  ⟨h.1,h.2.1,h.2.2.1⟩

end IGBlueprint.Lib.N27_5GateChartRead

#print axioms IGBlueprint.Lib.N27_5GateChartRead.turnRead_joint
#print axioms IGBlueprint.Lib.N27_5GateChartRead.turnRead_spec

#print axioms IGBlueprint.Lib.N27_5GateChartRead.turnRead_full_spec
