import IGBlueprint.Lib.N62_4Overshoot
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N2_6
import IGBlueprint.Lib.N1_1RestartJoin

/-! A probe strictly overshot before the terminal access is a Borel
property of its directed path and the probe coordinate. This lets the
zero-weight augmentation be removed before applying a held law. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N62_4

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

def Overshot (c : Curve) (x : ℝ) : Prop :=
  realPt x∉c.trace ∧ ∃ y : ℝ,x<y ∧ realPt y∈c.trace

theorem measurableSet_real_interval_hit (q r : ℚ) :
    MeasurableSet {c : Curve | ∃ y∈Icc (q:ℝ) (r:ℝ),realPt y∈c.trace} := by
  let K : Set (ℝ × ℝ) := unitInterval ×ˢ ({0}:Set ℝ)
  let C : Set (Sph × Sph) := (realPt '' Icc (q:ℝ) (r:ℝ)) ×ˢ univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hC : IsClosed C := ((isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed).prod isClosed_univ
  have he : {c : Curve | ∃ y∈Icc (q:ℝ) (r:ℝ),realPt y∈c.trace} =
      {c : Curve | ∃ z∈K,(c.run z.1,c.run z.2)∈C} := by
    ext c
    constructor
    · rintro ⟨y,hy,t,ht,he⟩
      exact ⟨(t,0),⟨ht,rfl⟩,⟨⟨y,hy,he.symm⟩,mem_univ _⟩⟩
    · rintro ⟨z,hz,⟨y,hy,he⟩,-⟩
      exact ⟨y,hy,z.1,hz.1,he.symm⟩
  rw [he]
  exact N4_5I.meas_exists hK hC

/-- Measurability holds jointly for every randomly specified probe. -/
theorem measurableSet_overshot : MeasurableSet {p : Curve × ℝ | Overshot p.1 p.2} := by
  have he : {p : Curve × ℝ | ∃ y : ℝ,p.2<y ∧ realPt y∈p.1.trace} = ⋃ q : ℚ, ⋃ r : ℚ,
      {p : Curve × ℝ | p.2<(q:ℝ) ∧ ∃ y∈Icc (q:ℝ) (r:ℝ),realPt y∈p.1.trace} := by
    ext p
    simp only [mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨y,hy,ht⟩
      obtain ⟨q,hq,hqy⟩ := exists_rat_btwn hy
      obtain ⟨r,hr⟩ := exists_rat_gt y
      exact ⟨q,r,hq,y,⟨hqy.le,hr.le⟩,ht⟩
    · rintro ⟨q,r,hq,y,hy,ht⟩
      exact ⟨y,hq.trans_le hy.1,ht⟩
  have hfar : MeasurableSet {p : Curve × ℝ | ∃ y : ℝ,p.2<y ∧ realPt y∈p.1.trace} := by
    rw [he]
    exact MeasurableSet.iUnion fun q=>MeasurableSet.iUnion fun r=>
      (measurableSet_lt measurable_snd measurable_const).inter (measurable_fst (measurableSet_real_interval_hit q r))
  have hm : Measurable realPt := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).measurable
  have hhit : MeasurableSet {p : Curve × ℝ | realPt p.2∈p.1.trace} :=
    (measurable_snd.prodMk measurable_fst) (N15_3.measurableSet_mem_trace hm)
  exact hhit.compl.inter hfar

/-- A finite point of the actual continuous trace belongs to the directed
quotient from the same stage, on every generated infinite-life sample. -/
theorem trace_time_mem {a : Stage} (hg : a.generated) (hl : a.life=⊤) (t : ℝ≥0) :
    pt (a.η t)∈a.path.trace := by
  rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg),N15_3G1Cut.trace_ofRaw]
  let u : ℝ := (t:ℝ)/(1+(t:ℝ))
  have hd : 0 < 1+(t:ℝ) := by positivity
  have hu : u∈unitInterval := ⟨div_nonneg t.coe_nonneg hd.le,(div_le_iff₀ hd).2 (by linarith)⟩
  have hu' : u<1 := (div_lt_iff₀ hd).2 (by linarith)
  have hratio : u/(1-u)=(t:ℝ) := by
    dsimp [u]
    field_simp
    <;> ring
  refine ⟨⟨u,hu⟩,?_⟩
  rw [PathMeasurable.raw_apply,if_pos (PathMeasurable.good_of_generated hg)]
  simp [Stage.fromTime,hu',hratio]

theorem finish_eq_endpoint {a : Stage} (hg : a.generated) : a.path.finish=a.endPoint := by
  rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg),N4_3Rep.finish_ofRaw,
    PathMeasurable.raw_apply,if_pos (PathMeasurable.good_of_generated hg)]
  simp [Stage.fromTime]

/-- The strict probe-overshoot property is transferred back to the
unaugmented chordal law by the actual passive-label identity. -/
theorem ae_chord_overshot {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready)
    {x : ℝ} (hxp : 0<x) (hfar : ∀ q∈w.right,q.1≤x) (hc : crit k<w.cum .right |x|)
    (hR : w.total .right<avoid k) (hL : -2<w.total .left) :
    ∀ᵐ c ∂chordal k w,c.finish=pole → Overshot c x := by
  let v := addRight w x
  have hv := addRight_ready hw hxp hfar
  have he := N14_1.chordal_eq_of_cum hk.1 hv.1 hw.1 (fun s r _=>addRight_cum w x s r)
  rw [←he]
  have hsw := ae_right_overshoot hk hv (addRight_extreme hfar) hxp
    (by simpa [v,addRight_total] using hR) (by simpa [v,addRight_total] using hL)
    (by simpa [v,addRight_cum] using hc)
  obtain ⟨e,X,hRun,hLaw⟩ := N2_6.isStageLaw_stageLaw hk.1 hv.1
  have hp : AEMeasurable Stage.path (stageLaw k v) := PathMeasurable.aemeasurable_path hk.1 hv.1
  have hXm := hRun.1
  have hmap : chordal k v=e.law.map (Stage.path ∘ X) := by
    unfold chordal
    rw [←hLaw.2]
    exact AEMeasurable.map_map_of_aemeasurable (hLaw.2.symm ▸ hp) hXm.aemeasurable
  have hm : AEMeasurable (Stage.path ∘ X) e.law := by
    rw [←hLaw.2] at hp
    exact hp.comp_measurable hXm
  have hE : MeasurableSet {c : Curve | c.finish=pole → Overshot c x} := by
    rw [show {c : Curve | c.finish=pole → Overshot c x} =
      {c : Curve | c.finish=pole}ᶜ ∪ {c : Curve | Overshot c x} by
        ext c; simp only [mem_setOf_eq,mem_union,mem_compl_iff,imp_iff_not_or]]
    exact N15_3.measurableSet_finish_pole.compl.union ((measurable_id.prodMk measurable_const) measurableSet_overshot)
  rw [hmap]
  apply (ae_map_iff hm hE).2
  have hsw' : ∀ᵐ ω ∂e.law, (X ω).life=⊤ → ∃ t : ℝ≥0,
      (X ω).toDrive.swallows x t ∧ NewRecord (X ω) .right t ∧ x<((X ω).η t).re := by
    rw [←hLaw.2] at hsw
    exact ae_of_ae_map hXm.aemeasurable hsw
  have hno : ∀ᵐ a ∂stageLaw k v,∀ t,a.toDrive.swallows x t → a.η t≠(x:ℂ) :=
    n4_4 k v .right x ⟨hk.1,hk.2.le⟩ hv (addRight_extreme hfar).1
      (by simpa [Side.ray,Side.sign] using hxp) (by simpa [v,addRight_cum] using hc)
  rw [←hLaw.2] at hno
  have hno' := ae_of_ae_map hXm.aemeasurable hno
  obtain ⟨F,B,hE⟩ := hRun.2.1
  filter_upwards [hsw',hRun.2.2,hno',hE.2.2.2.2.2] with ω hsw hgen hno hp hfin
  have hg := hgen.2
  have hl : (X ω).life=⊤ := by
    by_contra hne
    rw [Function.comp_apply,finish_eq_endpoint hg,Stage.endPoint,if_neg hne] at hfin
    exact OnePoint.coe_ne_infty _ hfin
  obtain ⟨t,ht,hrec,hgt⟩ := hsw hl
  refine ⟨?_,⟨((X ω).η t).re,hgt,?_⟩⟩
  · intro hvis
    change realPt x ∈ (X ω).path.trace at hvis
    rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg),N15_3G1Cut.trace_ofRaw] at hvis
    obtain ⟨u,hu⟩ := hvis
    rw [PathMeasurable.raw_apply,if_pos (PathMeasurable.good_of_generated hg)] at hu
    obtain ⟨t',ht'⟩ : ∃ t' : ℝ≥0,(X ω).η t'=(x:ℂ) := by
      unfold Stage.fromTime at hu
      split_ifs at hu with h1
      · exact ⟨_,OnePoint.coe_injective hu⟩
      · simp [Stage.endPoint,hl,pole,realPt,pt] at hu
    obtain ⟨t₀,-,ht₀,-,hsw₀⟩ := N15_3.first_visit_swallows hgen.1.1 hp.1 hg hl hxp ht'
    exact hno t₀ hsw₀ ht₀
  ·
    have hreal : (↑((X ω).η t).re : ℂ) = (X ω).η t := Complex.ext (by simp) (by simpa using hrec.1.symm)
    change pt (↑((X ω).η t).re : ℂ)∈(X ω).path.trace
    rw [hreal]
    exact trace_time_mem hg hl t

end IGBlueprint.Lib.N62_4

#print axioms IGBlueprint.Lib.N62_4.measurableSet_overshot
#print axioms IGBlueprint.Lib.N62_4.trace_time_mem
#print axioms IGBlueprint.Lib.N62_4.ae_chord_overshot
