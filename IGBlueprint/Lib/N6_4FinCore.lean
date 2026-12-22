import IGBlueprint.Lib.N6_4FinPair
import IGBlueprint.Lib.N6_4FinGlue

/-!
# Node 6.4: the common part of two resampling laws

`common_part`: the resampling laws of two holders with the same ends off the shore have a common
part. Every disk but one is common to both holders, with one law; in the special disk the law is
replaced by the law of `exists_common`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace IGBlueprint.Lib.N6_4Fin
open IGBlueprint N6_6Region N5_3Fin

variable {σ : Side} {c d : Curve} {p q : Pocket} {α β α' β' k b₀ : ℝ} {w : Word}

theorem rep_other (h : Cleft σ c d α β α' β') (hp : p.ofChord c) (hs : p.side = σ)
    (hf : p.first = α) (hl : p.last = β) {i : Disks σ c} (hi : i ≠ diskOf hp hs) :
    ¬((representative i).first = α ∧ (representative i).last = β) := by
  rintro ⟨h1, h2⟩
  obtain ⟨hr, hrs, hrd⟩ := rep_info i
  refine hi (Subtype.ext ?_)
  rw [← hrd]
  exact dom_of_times h.hc hr hrs hp hs (h1.trans hf.symm) (h2.trans hl.symm)

theorem exists_other (h : Cleft σ c d α β α' β') (hp : p.ofChord c) (hs : p.side = σ)
    (hf : p.first = α) (hl : p.last = β) (hq : q.ofChord d) (hqs : q.side = σ)
    (hf' : q.first = α') (hl' : q.last = β') (i : {i : Disks σ c // i ≠ diskOf hp hs}) :
    ∃ j : {j : Disks σ d // j ≠ diskOf hq hqs}, j.1.val = i.1.val := by
  obtain ⟨hr, hrs, hrd⟩ := rep_info i.1
  obtain ⟨q', hq', hqs', hd', hn', -⟩ := disk_transfer h hr hrs (rep_other h hp hs hf hl i.2)
  refine ⟨⟨diskOf hq' hqs', fun he => hn' ?_⟩, hd'.trans hrd⟩
  have h1 : q'.dom = q.dom := congrArg Subtype.val he
  have h2 := times_of_dom h.hd hq' hq h1
  exact ⟨h2.1.trans hf', h2.2.trans hl'⟩

/-- The arm laws of a common disk agree. -/
theorem armLaw_other (hk : 0 < k) (hw : w.legal) (hb : -2 < b₀) (h : Cleft σ c d α β α' β')
    (hp : p.ofChord c) (hs : p.side = σ) (hf : p.first = α) (hl : p.last = β)
    {i : Disks σ c} (hi : i ≠ diskOf hp hs) {j : Disks σ d} (hij : j.val = i.val) :
    armLaw k w b₀ i = armLaw k w b₀ j := by
  obtain ⟨hr, hrs, hrd⟩ := rep_info i
  obtain ⟨hr', hrs', hrd'⟩ := rep_info j
  obtain ⟨q', hq', hqs', hd', -, he, hx⟩ := disk_transfer h hr hrs (rep_other h hp hs hf hl hi)
  obtain ⟨e1, e2⟩ := same_marks h.hd hr' hq' (hrd'.trans (hij.trans (hrd.symm.trans hd'.symm)))
  exact arm_transfer hk hr hr' (hrs.trans hrs'.symm) (hrd.trans (hij.symm.trans hrd'.symm))
    (he.symm.trans e1.symm) (hx.symm.trans e2.symm) (armWord_spec hw hb i).2 (armWord_spec hw hb j).2

theorem common_part (hk : flowing k) (hL : LaunchClause k) (hC : CorrClause k) (hw : w.legal)
    (hb : -2 < b₀) (hc : Good c) (hd : Good d) (hn : noRealInterval c σ)
    (hm : SameEndsOff σ c d) :
    CommonPart (N5_3Fin.resample k w b₀ σ hc) (N5_3Fin.resample k w b₀ σ hd) := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  obtain ⟨a, b, u, v, ha, hab, hb1, hu, huv, hv, hi, hf, hsh⟩ := hm
  obtain ⟨α, β, α', β', h, h1, h2, h3, h4⟩ := cleft_of_share hc hd ha hab hb1 hu huv hv hi hf hsh
  have m : Mid c d α β α' β' a b u v := by
    refine ⟨h1, hab, h2, h3, huv, h4, ?_, ?_, ?_, ?_⟩
    · rw [← N15_1.trace_part c le_rfl ha.le (hab.trans hb1.le), hi,
        N15_1.trace_part d le_rfl hu.le (huv.trans hv.le)]
    · rw [← N15_1.trace_part c (ha.le.trans hab) hb1.le le_rfl, hf,
        N15_1.trace_part d (hu.le.trans huv) hv.le le_rfl]
    · rw [← N1_1J.part_finish c 0 a, hi, N1_1J.part_finish]
    · rw [← N1_1J.part_start c b 1, hf, N1_1J.part_start]
  obtain ⟨p, hp, hs, hpf, hpl⟩ := between_contacts hc h.cα h.cβ h.lt h.gap
  obtain ⟨q, hq, hqs, hqf, hql⟩ := between_contacts hd h.dα h.dβ h.lt' h.gap'
  -- the special disks
  obtain ⟨V, hVl, hV⟩ := pocket_word hp hw hb
  obtain ⟨V', hVl', hV'⟩ := pocket_word hq hw hb
  obtain ⟨ν, hνP, hν1, hν2⟩ := exists_common hk hL hC h m hp hs hpf hpl hq hqs hqf hql hb hV hVl hV'
  rw [← armLaw_eq hk.1 hw hb hc hp hs hV] at hν1
  rw [← armLaw_eq hk.1 hw hb hd hq hqs hV'] at hν2
  -- the common disks
  set S := {i : Disks σ c // i ≠ diskOf hp hs} with hS
  choose f hfv using exists_other h hp hs hpf hpl hq hqs hqf hql
  have hfb : Function.Bijective f := by
    constructor
    · intro x y hxy
      refine Subtype.ext (Subtype.ext ?_)
      rw [← hfv x, ← hfv y, hxy]
    · intro y
      obtain ⟨x, hx⟩ := exists_other h.symm hq hqs hqf hql hp hs hpf hpl y
      exact ⟨x, Subtype.ext (Subtype.ext ((hfv x).trans hx))⟩
  set e : S ≃ {j : Disks σ d // j ≠ diskOf hq hqs} := Equiv.ofBijective f hfb with he
  have hprc : ∀ i : Disks σ c, IsProbabilityMeasure (armLaw k w b₀ i) := prob_arm hk.1 hw hb
  have hprd : ∀ i : Disks σ d, IsProbabilityMeasure (armLaw k w b₀ i) := prob_arm hk.1 hw hb
  set Rest : Measure (S → Curve) := Measure.infinitePi fun s : S => armLaw k w b₀ s.1 with hR
  have hR' : Rest = Measure.infinitePi fun s : S => armLaw k w b₀ (e s).1 := by
    rw [hR]
    congr 1
    funext s
    exact armLaw_other hk.1 hw hb h hp hs hpf hpl s.2 (hfv s)
  have hRP : IsProbabilityMeasure Rest := by rw [hR]; infer_instance
  set Ψc := joinE (Y := Curve) (diskOf hp hs) (Equiv.refl S) with hΨc
  set Ψd := joinE (Y := Curve) (diskOf hq hqs) e with hΨd
  have mc : Measurable Ψc := measurable_joinE
  have md : Measurable Ψd := measurable_joinE
  have jc : ((armLaw k w b₀ (diskOf hp hs)).prod Rest).map Ψc = armProd k w b₀ σ c :=
    join_pi (i₀ := diskOf hp hs) (e := Equiv.refl S) (armLaw k w b₀)
  have jd : ((armLaw k w b₀ (diskOf hq hqs)).prod Rest).map Ψd = armProd k w b₀ σ d := by
    rw [hR']
    exact join_pi (i₀ := diskOf hq hqs) (e := e) (armLaw k w b₀)
  have ac : (ν.prod Rest).map Ψc ≪ armProd k w b₀ σ c := by
    rw [← jc]
    exact (hν1.prod Measure.AbsolutelyContinuous.rfl).map mc
  have ad : (ν.prod Rest).map Ψd ≪ armProd k w b₀ σ d := by
    rw [← jd]
    exact (hν2.prod Measure.AbsolutelyContinuous.rfl).map md
  have gc := measurable_glue (σ := σ) hc
  have gd := measurable_glue (σ := σ) hd
  have hsame : ((ν.prod Rest).map Ψc).map (glue hc) = ((ν.prod Rest).map Ψd).map (glue hd) := by
    rw [Measure.map_map gc mc, Measure.map_map gd md]
    refine Measure.map_congr ?_
    filter_upwards [ae_of_ae_map mc.aemeasurable (ac.ae_le (ae_pieces hk' hc hw hb)),
      ae_of_ae_map md.aemeasurable (ad.ae_le (ae_pieces hk' hd hw hb))] with x hx hx'
    refine glue_same hc hd hn hx hx' fun i => ?_
    by_cases hi : i = diskOf hp hs
    · subst hi
      exact ⟨diskOf hq hqs, (joinE_self x).trans (joinE_self x).symm⟩
    · refine ⟨(e ⟨i, hi⟩).1, ?_⟩
      rw [hΨd, joinE_other]
      exact joinE_other (i₀ := diskOf hp hs) (e := Equiv.refl S) x ⟨i, hi⟩
  have hPP : IsProbabilityMeasure (ν.prod Rest) := inferInstance
  refine ⟨((ν.prod Rest).map Ψc).map (glue hc), ?_, ac.map gc, ?_⟩
  · have := (Measure.isProbabilityMeasure_map_iff mc.aemeasurable).2 hPP
    exact (Measure.isProbabilityMeasure_map_iff gc.aemeasurable).2 this
  · rw [hsame]
    exact ad.map gd

end IGBlueprint.Lib.N6_4Fin
