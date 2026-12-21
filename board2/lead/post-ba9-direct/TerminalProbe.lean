import IGBlueprint.S04Path
import IGBlueprint.Lib.N15_1Early
import IGBlueprint.S02Path
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N5_2PocketTotals
import IGBlueprint.Lib.N15_3Ins
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N2_6
import IGBlueprint.Lib.N1_1RestartJoin


/-! A terminal genuine probe outside all earlier force vertices is
strictly overshot on an infinite flowing stage, with no legality
assumption on earlier separated cumulatives. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N62_4

/-- The inserted extreme passive probe keeps all cumulative readings. -/
abbrev addRight (w : Word) (x : ℝ) : Word := N15_3.insR w w.right.length x

theorem addRight_cum (w : Word) (x : ℝ) (s : Side) (r : ℝ) :
    (addRight w x).cum s r=w.cum s r := N15_3.cum_insR w le_rfl x s r

theorem addRight_ordered {w : Word} (hw : w.ordered) {x : ℝ} (hx : 0<x)
    (hfar : ∀ q∈w.right,q.1≤x) : (addRight w x).ordered := by
  apply N15_3.ordered_insR hw le_rfl hx.le
  · intro i _
    exact hfar _ (List.get_mem _ i)
  · intro i hi
    exact (not_le_of_gt i.2 hi).elim

theorem addRight_ready {w : Word} (hw : w.ready) {x : ℝ} (hx : 0<x)
    (hfar : ∀ q∈w.right,q.1≤x) : (addRight w x).ready := by
  have ho := addRight_ordered hw.1 hx hfar
  refine ⟨ho,fun h=>hw.2 ?_⟩
  rwa [N15_1.threshold_iff_cum,addRight_cum,addRight_cum] at h ⊢

theorem addRight_extreme {w : Word} {x : ℝ} (hfar : ∀ q∈w.right,q.1≤x) :
    IsGreatest ((addRight w x).sites .right) x := by
  refine ⟨⟨0,?_⟩,?_⟩
  · change (x,0)∈w.right.insertIdx w.right.length (x,0)
    rw [List.mem_insertIdx le_rfl]
    exact Or.inl rfl
  · rintro y ⟨b,hb⟩
    change (y,b)∈w.right.insertIdx w.right.length (x,0) at hb
    rcases List.eq_or_mem_of_mem_insertIdx hb with he|h
    · exact le_of_eq (congrArg Prod.fst he)
    · exact hfar _ h

theorem addRight_total (w : Word) (x : ℝ) (s : Side) :
    (addRight w x).total s=w.total s := by
  obtain ⟨r,h₁,h₂⟩ := ((N5_2.eventually_cum_total (addRight w x) s).and
    (N5_2.eventually_cum_total w s)).exists
  exact h₁.symm.trans ((addRight_cum w x s r).trans h₂)

/-- At a marked extreme even a nonlegal ready word has an actual new
record beyond the probe on the infinite-life event. -/
theorem ae_right_overshoot {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready)
    {x : ℝ} (hx : IsGreatest (w.sites .right) x) (hxp : 0<x)
    (hR : w.total .right<avoid k) (hL : -2<w.total .left)
    (hc : crit k<w.cum .right |x|) :
    ∀ᵐ a ∂stageLaw k w,a.life=⊤ → ∃ t : ℝ≥0,
        a.toDrive.swallows x t ∧ NewRecord a .right t ∧ x<(a.η t).re := by
  have ho : ordinary k := ⟨hk.1,hk.2.le⟩
  have hxray : x∈Side.right.ray := by simpa [Side.ray,Side.sign] using hxp
  filter_upwards [n2_6 k w hk.1 hw hR hL x hx,n2_8 k w ho hw,
    n4_4 k w .right x ho hw hx.1 hxray hc] with a hsw hs hpol htop
  rcases hsw with hzero|⟨t,ht⟩|hfin
  · exact (hxp.ne' hzero).elim
  · obtain ⟨hrec,habs⟩ := hs.2.2 .right x hxray t ht
    have hpos : 0<(a.η t).re := by simpa [Side.ray,Side.sign] using hrec.2.1
    have hle : x≤(a.η t).re := by simpa [abs_of_pos hxp,abs_of_pos hpos] using habs
    refine ⟨t,ht,hrec,lt_of_le_of_ne hle ?_⟩
    intro he
    exact hpol t ht (Complex.ext (by simpa using he.symm) (by simpa using hrec.1))
  · exact (hfin.1.ne htop).elim

end IGBlueprint.Lib.N62_4

#print axioms IGBlueprint.Lib.N62_4.addRight_cum
#print axioms IGBlueprint.Lib.N62_4.addRight_ready
#print axioms IGBlueprint.Lib.N62_4.addRight_extreme
#print axioms IGBlueprint.Lib.N62_4.addRight_total
#print axioms IGBlueprint.Lib.N62_4.ae_right_overshoot



/-! A probe strictly overshot before the terminal access is a Borel
property of its directed path and the probe coordinate. This lets the
zero-weight augmentation be removed before applying a held law. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N62_4

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

def Overshot (c : Curve) (x : ℝ) : Prop := ∃ y : ℝ,x<y ∧ realPt y∈c.trace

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
  have he : {p : Curve × ℝ | Overshot p.1 p.2} = ⋃ q : ℚ, ⋃ r : ℚ,
      {p : Curve × ℝ | p.2<(q:ℝ) ∧ ∃ y∈Icc (q:ℝ) (r:ℝ),realPt y∈p.1.trace} := by
    ext p
    simp only [mem_setOf_eq,mem_iUnion,Overshot]
    constructor
    · rintro ⟨y,hy,ht⟩
      obtain ⟨q,hq,hqy⟩ := exists_rat_btwn hy
      obtain ⟨r,hr⟩ := exists_rat_gt y
      exact ⟨q,r,hq,y,⟨hqy.le,hr.le⟩,ht⟩
    · rintro ⟨q,r,hq,y,hy,ht⟩
      exact ⟨y,hq.trans_le hy.1,ht⟩
  rw [he]
  exact MeasurableSet.iUnion fun q=>MeasurableSet.iUnion fun r=>
    (measurableSet_lt measurable_snd measurable_const).inter (measurable_fst (measurableSet_real_interval_hit q r))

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
  filter_upwards [hsw',hRun.2.2] with ω hsw hgen hfin
  have hg := hgen.2
  have hl : (X ω).life=⊤ := by
    by_contra hne
    rw [Function.comp_apply,finish_eq_endpoint hg,Stage.endPoint,if_neg hne] at hfin
    exact OnePoint.coe_ne_infty _ hfin
  obtain ⟨t,ht,hrec,hgt⟩ := hsw hl
  refine ⟨((X ω).η t).re,hgt,?_⟩
  have hreal : (↑((X ω).η t).re : ℂ) = (X ω).η t := Complex.ext (by simp) (by simpa using hrec.1.symm)
  change pt (↑((X ω).η t).re : ℂ)∈(X ω).path.trace
  rw [hreal]
  exact trace_time_mem hg hl t

end IGBlueprint.Lib.N62_4

#print axioms IGBlueprint.Lib.N62_4.measurableSet_overshot
#print axioms IGBlueprint.Lib.N62_4.trace_time_mem
#print axioms IGBlueprint.Lib.N62_4.ae_chord_overshot
