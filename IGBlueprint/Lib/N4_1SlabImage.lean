import IGBlueprint.Lib.N4_1SlabClock

/-! Continuity of the image driver. The common clock is a quotient map
onto its range on the compact interval. No inverse regularity is needed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} {T : ℝ≥0} (p : SharedSlab ι T)

theorem mapped_cont : ContinuousOn (fun t => p.W (p.s t)) (Icc 0 (T : ℝ)) := by
  let x : ℂ := p.w 0
  have hx : x ∈ p.O := p.driver_mem 0 (left_mem_Icc.mpr T.coe_nonneg)
  have hf := (chart_flow_reflection p.opened T.coe_nonneg p.driver_mem p.hol p.inj
    p.velocity p.flow x hx).1.domRestrict
  have hc : Continuous fun u : Icc (0 : ℝ) T × ℂ => ((u.1 : ℝ),u.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hm : MapsTo (fun u : Icc (0 : ℝ) T × ℂ => ((u.1 : ℝ),u.2))
      (univ ×ˢ p.O) (Icc 0 (T : ℝ) ×ˢ p.O) := fun u h => ⟨u.1.property,h.2⟩
  have hw : Continuous fun u : Icc (0 : ℝ) T => (p.w u : ℂ) :=
    Complex.continuous_ofReal.comp p.cont.domRestrict
  have hd := continuous_dslope_family (f := fun u : Icc (0 : ℝ) T => p.f u)
    p.opened p.convex (continuous_const (y := x)) hw (fun _ => hx)
    (fun u => p.driver_mem _ u.property) (fun u => p.hol _ u.property)
    (p.first.comp hc.continuousOn hm)
  apply continuousOn_iff_continuous_domRestrict.mpr
  refine (Complex.continuous_re.comp (((hw.sub (continuous_const (y := x))).smul hd).add hf)).congr ?_
  intro u
  change (((p.w u : ℂ) - x) • dslope (p.f u) x (p.w u) + p.f u x).re = _
  rw [sub_smul_dslope,sub_add_cancel,p.mapped _ u.property,Complex.ofReal_re]
  all_goals rfl

theorem image_cont : ContinuousOn p.W (Icc 0 (p.s T)) := by
  let g : Icc (0 : ℝ) T → Icc 0 (p.s T) := fun t => ⟨_,p.clock_mem t.property⟩
  have hs : Function.Surjective g := by
    intro u
    obtain ⟨t,ht,he⟩ := p.read_clock u.property
    exact ⟨⟨t,t.coe_nonneg,ht⟩,Subtype.ext he⟩
  have hc : Continuous g := p.clock.domRestrict.subtype_mk _
  have hq := IsQuotientMap.of_surjective_continuous hs hc
  exact continuousOn_iff_continuous_domRestrict.mpr (hq.continuous_iff.mpr p.mapped_cont.domRestrict)

end IGBlueprint.Lib.N4_1.SharedSlab
