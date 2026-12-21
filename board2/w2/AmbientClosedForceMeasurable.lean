import IGBlueprint.Lib.N4_1ClosedForcePath
import Mathlib.MeasureTheory.Integral.SetToL1.DominatedConvergence

/-! Closed force equations and the zero collision-time condition admit
a Borel certificate using rational times and integrable primitives. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N4_1

theorem ambient_closed_force_measurable {Y : Type} [MeasurableSpace Y]
    {W V : Y → ℝ → ℝ} {T : Y → ℝ}
    (hW : Measurable (Function.uncurry W)) (hV : Measurable (Function.uncurry V))
    (hVc : ∀ y, Continuous (V y)) (hT : Measurable T) :
    MeasurableSet {y | 0<T y ∧ ClosedForce (W y) (V y) (T y)} := by
  let f (y : Y) (t : ℝ) := 2/(V y t-W y t)
  have hfm : Measurable (Function.uncurry f) := measurable_const.div (hV.sub hW)
  let S : Set (Y × ℝ) := {p | 0<p.2 ∧ p.2≤T p.1}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (hT.comp measurable_fst))
  let g (y : Y) (t : ℝ) := (Ioc 0 (T y)).indicator (f y) t
  have hgm : Measurable (Function.uncurry g) := hfm.indicator hS
  have hi : MeasurableSet {y | Integrable (g y) volume} :=
    _root_.measurableSet_integrable (μ:=volume) hgm.stronglyMeasurable
  have hIff (y : Y) (hy : 0<T y) : Integrable (g y) ↔ IntervalIntegrable (f y) volume 0 (T y) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le]
    exact integrable_indicator_iff measurableSet_Ioc
  let E (r : ℚ) : Set Y := {y | (r:ℝ)∈Icc 0 (T y) → V y r=V y 0+∫ t in Ioc 0 (r:ℝ), f y t}
  have hE (r : ℚ) : MeasurableSet (E r) := by
    have hm (t : ℝ) : Measurable (fun y => V y t) := hV.comp (measurable_id.prodMk measurable_const)
    have hJ : Measurable (fun y => ∫ t in Ioc 0 (r:ℝ), f y t) :=
      hfm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 (r:ℝ))) |>.measurable
    have hdom : MeasurableSet {y : Y | (r:ℝ)∈Icc 0 (T y)} :=
      (measurableSet_le (measurable_const (a:=(0:ℝ))) (measurable_const (a:=(r:ℝ)))).inter
        (measurableSet_le (measurable_const (a:=(r:ℝ))) hT)
    have he : E r={y : Y | (r:ℝ)∈Icc 0 (T y)}ᶜ ∪
        {y | V y r=V y 0+∫ t in Ioc 0 (r:ℝ), f y t} := by
      ext y
      simp only [E,mem_setOf_eq,mem_union,mem_compl_iff]
      tauto
    rw [he]
    exact hdom.compl.union (measurableSet_eq_fun (hm r) ((hm 0).add hJ))
  let C : Set (Y × ℝ) := {p | p.2∈Ioo 0 (T p.1) ∧ W p.1 p.2=V p.1 p.2}
  have hC : MeasurableSet C := ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (hT.comp measurable_fst))).inter (measurableSet_eq_fun hW hV)
  have hcoll : Measurable (fun y => volume {t : ℝ | t∈Ioo 0 (T y) ∧ W y t=V y t}) :=
    measurable_measure_prodMk_left hC
  have hc : MeasurableSet {y | volume {t : ℝ | t∈Ioo 0 (T y) ∧ W y t=V y t}=0} :=
    measurableSet_eq_fun hcoll measurable_const
  have he : {y | 0<T y ∧ ClosedForce (W y) (V y) (T y)}=
      {y | 0<T y} ∩ {y | Integrable (g y) volume} ∩ (⋂ r, E r) ∩
        {y | volume {t : ℝ | t∈Ioo 0 (T y) ∧ W y t=V y t}=0} := by
    ext y
    constructor
    · rintro ⟨hpos,hf⟩
      refine ⟨⟨⟨hpos,(hIff y hpos).2 hf.integral⟩,mem_iInter.2 fun r hr => ?_⟩,?_⟩
      · rw [←intervalIntegral.integral_of_le hr.1]
        exact hf.eq r hr
      · change volume {t : ℝ | t∈Ioo 0 (T y) ∧ W y t=V y t}=0
        have hn : ∀ᵐ t : ℝ, ¬(t∈Ioo 0 (T y) ∧ W y t=V y t) := by
          filter_upwards [hf.ode] with t ht
          exact fun h => (ht h.1).1 h.2
        simpa only [not_not] using ae_iff.1 hn
    · rintro ⟨⟨⟨hpos,hgi⟩,hr⟩,hzero⟩
      change 0<T y at hpos
      change volume {t : ℝ | t∈Ioo 0 (T y) ∧ W y t=V y t}=0 at hzero
      have hint := (hIff y hpos).1 hgi
      have hcont := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
      rw [uIcc_of_le hpos.le] at hcont
      have hEq : EqOn (V y) (fun t => V y 0+∫ u in (0:ℝ)..t, f y u) (Icc 0 (T y)) := by
        let D := Set.range ((↑) : ℚ → ℝ) ∩ Ioo 0 (T y)
        have hD : Icc 0 (T y)⊆closure D := by
          rw [←closure_Ioo hpos.ne]
          apply closure_minimal _ isClosed_closure
          simpa only [D,inter_comm] using (Rat.denseRange_cast (𝕜:=ℝ)).open_subset_closure_inter (isOpen_Ioo : IsOpen (Ioo 0 (T y)))
        have heD : EqOn (V y) (fun t => V y 0+∫ u in (0:ℝ)..t, f y u) D := by
          rintro t ⟨⟨r,rfl⟩,ht⟩
          have hh := (mem_iInter.1 hr r) (Ioo_subset_Icc_self ht)
          change V y r=V y 0+∫ u in (0:ℝ)..(r:ℝ), f y u
          rw [intervalIntegral.integral_of_le ht.1.le]
          exact hh
        exact heD.of_subset_closure (hVc y).continuousOn (continuousOn_const.add hcont)
          (fun _ ht => Ioo_subset_Icc_self ht.2) hD
      refine ⟨hpos,hint,hEq,?_,?_⟩
      · have hc₀ : AbsolutelyContinuousOnInterval (fun _ : ℝ => V y 0) 0 (T y) :=
          (show ContDiffOn ℝ 1 (fun _ : ℝ => V y 0) (uIcc 0 (T y)) from contDiffOn_const).absolutelyContinuousOnInterval
        apply (hc₀.add (hint.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr
        rw [uIcc_of_le hpos.le]
        exact hEq.symm
      · have hno : ∀ᵐ t : ℝ, ¬(t∈Ioo 0 (T y) ∧ W y t=V y t) := by
          apply ae_iff.2
          simpa only [not_not] using hzero
        filter_upwards [hint.ae_hasDerivAt_integral,hno] with t ht hn hti
        have hmem : t∈uIcc 0 (T y) := by rw [uIcc_of_le hpos.le]; exact Ioo_subset_Icc_self hti
        refine ⟨fun h => hn ⟨hti,h⟩,((ht hmem 0 left_mem_uIcc).const_add (V y 0)).congr_of_eventuallyEq ?_⟩
        filter_upwards [Ioo_mem_nhds hti.1 hti.2] with u hu
        exact hEq (Ioo_subset_Icc_self hu)
  rw [he]
  exact (((measurableSet_lt measurable_const hT).inter hi).inter (MeasurableSet.iInter hE)).inter hc

end IGBlueprint.Lib.N4_1
