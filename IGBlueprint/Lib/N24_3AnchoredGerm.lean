import IGBlueprint.Lib.N24_3RestartGermExperiment

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N22_1
open QuantumZipper.GermZeroOne

/-- The completed absolute source filtration is right-continuous in each
fixed-integer anchored experiment stopped at the original geometric exit. -/
theorem anchored_exit_right_germ (p : Seed) (hp : p.good) (s : ℝ) (i : ℤ)
    (V : Window) (hV0 : 0∈points V) (hVb : Bornology.IsBounded (points V)) :
    let ν := p.rayLaw.map (fun e=>(anchoredRay s i e).exitRay V)
    ∀ A : Set PlaneRay,
      (∀ n,Known ν (observed (fun e=>e.absolute (s+epsSeq n))) A)→
      Known ν (observed (fun e=>e.absolute s)) A := by
  let ν := p.rayLaw.map (fun e=>(anchoredRay s i e).exitRay V)
  let H (e : PlaneRay) := encodePlanePast (e.past s)
  let F (e : PlaneRay) := (H e,e.inward s)
  let μ := p.rayLaw.map H
  have hPL := rayLaw_planeLaw p hp
  letI := hPL.1
  have hG := (hPL.2.2 s).2.2
  have hH : AEMeasurable H p.rayLaw := measurable_encodePlanePast.comp_aemeasurable hG.1.snd.fst
  have hF : AEMeasurable F p.rayLaw := hH.prodMk hG.2.1
  haveI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hH).2 inferInstance
  obtain ⟨K,hK,hPair,hLaw,hStrong⟩ := exists_coded_restart_kernel p hp s
  letI := hK
  let Q := μ⊗ₘK
  obtain ⟨Y,hYm,hYc,hYe,hYν⟩ := exists_coded_anchored_exit p hp s i V hPair
  have hGeom : ∀ᵐ e∂p.rayLaw,
      e∈planeCont ∧ ((anchoredRay s i e).exitRay V).stoppedAt V ∧
        ((anchoredRay s i e).exitRay V).exitTime V=(anchoredRay s i e).exitTime V := by
    filter_upwards [hPL.2.1] with e he
    have hc : e∈planeCont := ⟨continuous_of_generated he.1,he.2.1⟩
    have ha : anchoredRay s i e∈planeCont := liftRay_cont hc _
    have hhit : ∃ t,(anchoredRay s i e).η t∉points V := generated_has_exit (e:=e) he.1 hV0 hVb
    obtain ⟨hT,hS⟩ := exitRay_stopped_of_hit hV0 ha.1.2 (he.1 0).1 hhit
    exact ⟨hc,hS,hT⟩
  let B (e : PlaneRay) := encodePlanePast ((planeContinuous e).past s)
  have hBm : Measurable B := measurable_encodePlanePast.comp
    (measurable_record_of_cont measurable_planeContinuous planeContinuous_cont measurable_const p.ρ).snd.fst
  let E₀ := hitPast V
  have hE₀ := measurableSet_hitPast V
  have hRead (t : ℝ) : Measurable (fun x=>strictAbsoluteRead t (Y x)) :=
    (measurable_strictAbsoluteRead t).comp hYm
  have hReadEq (t : ℝ) (x : PlanePastCode×Radial) : strictAbsoluteRead t (Y x)=(Y x).absolute t := by
    rw [strictAbsoluteRead,planeContinuous,if_pos (hYc x)]
  have hInitial : ∀ᵐ x∂Q,(Y x).absolute s∉E₀→ B ((Y x).absolute s)=x.1 := by
    have hm : MeasurableSet {x : PlanePastCode×Radial| strictAbsoluteRead s (Y x)∉E₀→ B (strictAbsoluteRead s (Y x))=x.1} := by
      convert (hRead s hE₀).union (measurableSet_eq_fun (hBm.comp (hRead s)) measurable_fst) using 1
      ext x; simp only [mem_setOf_eq,mem_union,mem_preimage]; tauto
    have h := (ae_map_iff hF hm).2 (show ∀ᵐ e∂p.rayLaw,
      strictAbsoluteRead s (Y (F e))∉E₀→ B (strictAbsoluteRead s (Y (F e)))= (F e).1 by
      filter_upwards [hYe,hGeom] with e hy hg
      rw [hReadEq,hy]
      let a := anchoredRay s i e
      let z := a.exitRay V
      have hz : z∈planeCont := by
        have h : Y (F e)∈planeCont := hYc (F e)
        rw [show Y (F e)=z from hy] at h
        exact h
      intro hn
      have ht : s< z.exitTime V := lt_of_not_ge fun h=>hn ((hitPast_absolute_iff hz hg.2.1.1 hg.2.1.2.1).2 h)
      have hza : z.absolute s=a.absolute s := by
        have hT : z.exitTime V=a.exitTime V := hg.2.2
        change (a.absolute (a.exitTime V)).absolute s=a.absolute s
        rw [absolute_absolute,min_eq_right (hT ▸ ht.le)]
      rw [hza]
      dsimp only [B]
      rw [planeContinuous,if_pos]
      · change encodePlanePast ((a.absolute s).record p.ρ s).2.1=H e
        rw [absolute_record]
        erw [liftRay_record]
        rfl
      · have hl : a∈planeCont := liftRay_cont hg.1 _
        exact ⟨⟨hl.1.1.comp (continuous_const.min continuous_id),
          hl.1.2.comp (continuous_const.min continuous_id)⟩,
          hl.2.comp (continuous_const.min continuous_id)⟩)
    rw [hPair] at h
    exact h.mono fun x hx=>by simpa only [hReadEq] using hx
  have hFrozen (n : ℕ) : ∀ᵐ x∂Q,(Y x).absolute s∈E₀→(Y x).absolute (s+epsSeq n)=(Y x).absolute s := by
    have hm : MeasurableSet {x : PlanePastCode×Radial|strictAbsoluteRead s (Y x)∈E₀→
        strictAbsoluteRead (s+epsSeq n) (Y x)=strictAbsoluteRead s (Y x)} := by
      convert (hRead s hE₀).compl.union (measurableSet_continuous_ray_eq (hRead _) (hRead _)
        (fun x=>by rw [hReadEq];exact ⟨⟨(hYc x).1.1.comp (continuous_const.min continuous_id),
          (hYc x).1.2.comp (continuous_const.min continuous_id)⟩,(hYc x).2.comp (continuous_const.min continuous_id)⟩)
        (fun x=>by rw [hReadEq];exact ⟨⟨(hYc x).1.1.comp (continuous_const.min continuous_id),
          (hYc x).1.2.comp (continuous_const.min continuous_id)⟩,(hYc x).2.comp (continuous_const.min continuous_id)⟩)) using 1
      ext x; simp only [mem_setOf_eq,mem_union,mem_compl_iff,mem_preimage]; tauto
    have h := (ae_map_iff hF hm).2 (show ∀ᵐ e∂p.rayLaw,
      strictAbsoluteRead s (Y (F e))∈E₀→ strictAbsoluteRead (s+epsSeq n) (Y (F e))=strictAbsoluteRead s (Y (F e)) by
      filter_upwards [hYe,hGeom] with e hy hg
      simp only [hReadEq,hy]
      let z := (anchoredRay s i e).exitRay V
      have hz : z∈planeCont := by
        have h : Y (F e)∈planeCont := hYc (F e)
        rw [show Y (F e)=z from hy] at h
        exact h
      intro h
      rw [show Y (F e)=z from hy] at h ⊢
      have ht : z.exitTime V≤ s := (hitPast_absolute_iff hz hg.2.1.1 hg.2.1.2.1).1 h
      have hz2 : z.exitRay V=z := hg.2.1.2.2
      have hzs : z=z.absolute (z.exitTime V) := hz2.symm
      rw [hzs]
      simp only [absolute_absolute,min_eq_left (ht.trans (le_add_of_nonneg_right (epsSeq n).coe_nonneg)),min_eq_left ht])
    rw [hPair] at h
    exact h.mono fun x hx=>by simpa only [hReadEq] using hx
  have hLater (n : ℕ) : ∃ f : PlanePastCode×RadialPast→ PlaneRay,Measurable f ∧
      ∀ᵐ x∂Q,f (x.1,x.2.past (epsSeq n))=(Y x).absolute (s+epsSeq n) := by
    obtain ⟨d,hdm,hde⟩ := exists_anchored_later_exit_read p hp s (epsSeq n) V hV0 hVb
    let f (x : PlanePastCode×RadialPast) := planeContinuous (d ((x.1,i),x.2))
    have hfm : Measurable f := measurable_planeContinuous.comp (hdm.comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
    let J (x : PlanePastCode×Radial) := f (x.1,x.2.past (epsSeq n))
    have hJm : Measurable J := hfm.comp (measurable_fst.prodMk ((measurable_radial_past _).comp measurable_snd))
    have hm := measurableSet_continuous_ray_eq hJm (hRead (s+epsSeq n))
      (fun x=>planeContinuous_cont _) (fun x=>by rw [hReadEq];exact ⟨⟨(hYc x).1.1.comp (continuous_const.min continuous_id),
        (hYc x).1.2.comp (continuous_const.min continuous_id)⟩,(hYc x).2.comp (continuous_const.min continuous_id)⟩)
    have h := (ae_map_iff hF hm).2 (show ∀ᵐ e∂p.rayLaw,J (F e)=strictAbsoluteRead (s+epsSeq n) (Y (F e)) by
      filter_upwards [hde i,hYe] with e hd hy
      rw [hReadEq,hy]
      change planeContinuous (d ((H e,i),(e.inward s).past (epsSeq n)))=_
      rw [hd,←hy,planeContinuous,if_pos]
      exact ⟨⟨(hYc (F e)).1.1.comp (continuous_const.min continuous_id),
        (hYc (F e)).1.2.comp (continuous_const.min continuous_id)⟩,(hYc (F e)).2.comp (continuous_const.min continuous_id)⟩)
    rw [hPair] at h
    exact ⟨f,hfm,h.mono fun x hx=>by simpa only [J,hReadEq] using hx⟩
  intro _ A hA
  exact absolute_right_germ_of_restart K hLaw hStrong hYm (ae_of_all Q hYc)
    (hYν.symm ▸ Measure.AbsolutelyContinuous.rfl) s hBm hE₀ hInitial hFrozen hLater hA

end IGBlueprint.Lib.N24_3
