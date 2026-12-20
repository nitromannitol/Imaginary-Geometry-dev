import IGBlueprint.S04Path
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N4_5
import Mathlib.Topology.ExtendFrom

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Function
namespace IGBlueprint.Lib.N59_2

/-- The literal derivative lift at a fresh real access is fixed by a
crosscut to a regular zero-lift access with the same endpoint order. -/
theorem crosscut_calibrates_lift {U : Set ℂ} {F : SphereMap} {p q : ℝ} {C : Curve}
    (hU : IsRegion U) (hu : U⊆H) (hF : DifferentiableOn ℂ (localCoord F) U)
    (hI : InjOn F (pt '' U)) (hH : MapsTo F (pt '' U) half)
    (hp : UpperCollar U F p) (hq : UpperCollar U F q)
    (hc : Crosscut half C) (h0 : C.start=realPt p) (h1 : C.finish=realPt q)
    (hin : C.openTrace⊆pt '' U) (himage : Crosscut half (C.map F))
    {a : ℂ→ℝ} (ha : Lift U (localCoord F) a) {m : ℝ}
    (hplim : Tendsto a (𝓝[H] (p:ℂ)) (𝓝 m))
    (hqlim : Tendsto a (𝓝[H] (q:ℂ)) (𝓝 0))
    (horder : 0<(q-p)*((value (F (realPt q))).re-(value (F (realPt p))).re)) : m=0 := by
  let w : ℝ→ℂ := value ∘ C.run
  have hwm : MapsTo w (Ioo 0 1) U := by
    intro t ht
    obtain ⟨z,hz,he⟩ := hin ⟨t,ht,rfl⟩
    change value (C.run t)∈U
    rw [←he]
    exact hz
  have hwc : ContinuousOn w (Ioo 0 1) := by
    intro t ht
    obtain ⟨z,hz,he⟩ := hin ⟨t,ht,rfl⟩
    have hfin : C.run t≠pole := by rw [←he]; exact OnePoint.coe_ne_infty z
    exact ((N4_5.continuousAt_value hfin).comp (N17_2Window.continuous_run C).continuousAt).continuousWithinAt
  have hw0 : w 0=(p:ℂ) := by change value C.start=(p:ℂ); rw [h0]; rfl
  have hw1 : w 1=(q:ℂ) := by change value C.finish=(q:ℂ); rw [h1]; rfl
  have hco0 : ContinuousAt w 0 := by
    apply (N4_5.continuousAt_value ?_).comp (N17_2Window.continuous_run C).continuousAt
    change C.start≠pole
    rw [h0]
    exact OnePoint.coe_ne_infty _
  have hco1 : ContinuousAt w 1 := by
    apply (N4_5.continuousAt_value ?_).comp (N17_2Window.continuous_run C).continuousAt
    change C.finish≠pole
    rw [h1]
    exact OnePoint.coe_ne_infty _
  have hlim0 : Tendsto (a ∘ w) (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 m) := by
    apply hplim.comp
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,mem_of_superset self_mem_nhdsWithin (fun t ht => hu (hwm ht))⟩
    rw [←hw0]
    exact hco0.tendsto.mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto (a ∘ w) (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 0) := by
    apply hqlim.comp
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,mem_of_superset self_mem_nhdsWithin (fun t ht => hu (hwm ht))⟩
    rw [←hw1]
    exact hco1.tendsto.mono_left nhdsWithin_le_nhds
  have hcl : closure (Ioo (0:ℝ) 1)=unitInterval := closure_Ioo zero_ne_one
  let b := extendFrom (Ioo (0:ℝ) 1) (a ∘ w)
  have hbEq : EqOn b (a ∘ w) (Ioo 0 1) := extendFrom_extends (ha.1.comp hwc hwm)
  have hb0 : b 0=m := extendFrom_eq (hcl.symm ▸ unitInterval.zero_mem) hlim0
  have hb1 : b 1=0 := extendFrom_eq (hcl.symm ▸ unitInterval.one_mem) hlim1
  have hbc : ContinuousOn b unitInterval := by
    apply continuousOn_extendFrom (hcl.symm ▸ subset_rfl)
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h|h
    · subst t; exact ⟨m,hlim0⟩
    rcases eq_or_lt_of_le ht.2 with h'|h'
    · subst t; exact ⟨0,hlim1⟩
    exact ⟨a (w t),((ha.1.comp hwc hwm) t ⟨h,h'⟩).tendsto⟩
  have hbarg (t : ℝ) (ht : t∈Ioo 0 1) : ArgOf (b t) (deriv (localCoord F) (value (C.run t))) := by
    rw [hbEq ht]
    exact ha.2 _ (hwm ht)
  have hh := (n4_2 U F p q C hU hu hF hI hH hp hq hc h0 h1 hin himage b hbc hb1 hbarg).1 horder
  exact hb0.symm.trans hh

end IGBlueprint.Lib.N59_2
