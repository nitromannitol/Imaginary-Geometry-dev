import IGBlueprint.Lib.N5_2MeasuredPocket
import IGBlueprint.Lib.N5_2BaseReady

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N5_3
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- For a fixed physical real point, membership in the open base of
a continuous bank chart is a measurable test. -/
theorem measurableSet_bank_mem (s : Side) (x : ℝ) :
    MeasurableSet {f : BankMap | realPt x∈bank (fillChart f) s} := by
  letI : LocallyCompactSpace s.ray := (ray_open s).locallyCompactSpace
  have he : {f : BankMap | realPt x∈bank (fillChart f) s}=
      {f : BankMap | ∀ t : s.ray,f (wallPt t)≠realPt x}ᶜ := by
    ext f
    simp only [mem_setOf_eq,mem_compl_iff,not_forall,not_ne_iff]
    constructor
    · rintro ⟨_,⟨t,ht,rfl⟩,he⟩
      exact ⟨⟨t,ht⟩,(fill_at _ (N9_8.realPt_mem_closure_half t)).symm.trans he⟩
    · rintro ⟨t,he⟩
      exact ⟨realPt t,⟨t,t.2,rfl⟩,(fill_at _ (N9_8.realPt_mem_closure_half t)).trans he⟩
  rw [he]
  have hcont : Continuous (fun z : BankMap × s.ray=>z.1 (wallPt z.2)) :=
    continuous_eval.comp (continuous_fst.prodMk ((continuous_wallPt.comp continuous_subtype_val).comp continuous_snd))
  have hOpen : IsOpen {z : BankMap × s.ray | z.1 (wallPt z.2)≠realPt x} :=
    isOpen_ne_fun hcont (show Continuous (fun _ : BankMap × s.ray=>realPt x) from continuous_const)
  exact (all_open hOpen).compl

/-- Legality on an open real base can be tested at its rational
points, by the one-sided constancy of finite cumulative readings. -/
theorem strict_base_of_rational {p : Pocket} {c : Curve} (hp : p.ofChord c) {y : ℝ} {w : Word}
    (h : ∀ q : ℚ,∀ s : Side,(q:ℝ)∈s.ray → realPt ((q:ℝ)+y)∈p.base → -2<w.cum s |(q:ℝ)|) :
    ∀ s : Side,∀ z∈s.ray,realPt (z+y)∈p.base → -2<w.cum s |z| := by
  intro s z hz hzy
  have hbase := N6_6.base_nhds hp hzy
  have hnear : ∀ᶠ q in 𝓝 z,realPt (q+y)∈p.base := by
    exact ((continuous_id.add continuous_const).continuousAt (x := z)).tendsto hbase
  cases s with
  | right =>
    have hz' : 0<z := by simpa [Side.ray,Side.sign] using hz
    have hE : ∀ᶠ r in 𝓝[>] z,w.cum .right r=w.cum .right z ∧ 0<r ∧ realPt (r+y)∈p.base := by
      filter_upwards [eventually_cum w .right z,nhdsWithin_le_nhds (Ioi_mem_nhds hz'),nhdsWithin_le_nhds hnear] with r hr hp hq
      exact ⟨hr,hp,hq⟩
    obtain ⟨ε,hε,hE'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hE
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show z<ε from hε)
    obtain ⟨he,hp,hqB⟩ := hE' ⟨hq,hq'⟩
    have hh := h q .right (by simpa [Side.ray,Side.sign] using hp) hqB
    rw [abs_of_pos hp,he] at hh
    simpa [abs_of_pos hz'] using hh
  | left =>
    have hz' : z<0 := by simpa [Side.ray,Side.sign] using hz
    have hn : ∀ᶠ r in 𝓝 (-z),realPt (-r+y)∈p.base := by
      have ht := (continuous_neg.continuousAt (x := -z)).tendsto
      rw [neg_neg] at ht
      exact ht hnear
    have hE : ∀ᶠ r in 𝓝[>] (-z),w.cum .left r=w.cum .left (-z) ∧ 0<r ∧ realPt (-r+y)∈p.base := by
      filter_upwards [eventually_cum w .left (-z),nhdsWithin_le_nhds (Ioi_mem_nhds (neg_pos.mpr hz')),nhdsWithin_le_nhds hn] with r hr hp hq
      exact ⟨hr,hp,hq⟩
    obtain ⟨ε,hε,hE'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hE
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show -z<ε from hε)
    obtain ⟨he,hp,hqB⟩ := hE' ⟨hq,hq'⟩
    have hh := h (-q) .left (by simp [Side.ray,Side.sign,hp]) (by simpa using hqB)
    rw [Rat.cast_neg,abs_neg,abs_of_pos hp,he] at hh
    simpa [abs_of_neg hz'] using hh

/-- The measured chart's genuine base satisfies the strict readings
on a Borel event, tested simultaneously at all rational sites. -/
def measuredBaseLegal (s : Side) (y : ℝ) (w : Word) (c : Curve) : Prop :=
  ∀ q : ℚ,∀ r : Side,(q:ℝ)∈r.ray → realPt ((q:ℝ)+y)∈bank (fillChart (wallChartAt s y c)) s → -2<w.cum r |(q:ℝ)|

theorem measurable_measuredBaseLegal (s : Side) (y : ℝ) (w : Word) :
    MeasurableSet {c : Curve | measuredBaseLegal s y w c} := by
  haveI : Countable Side := Function.Injective.countable (f := fun s : Side=>match s with | .left=>false | .right=>true) (by intro a b h; cases a <;> cases b <;> simp_all)
  unfold measuredBaseLegal
  simp only [setOf_forall]
  refine MeasurableSet.iInter fun q=>MeasurableSet.iInter fun r=>?_
  by_cases hq : (q:ℝ)∈r.ray
  · by_cases hw : -2<w.cum r |(q:ℝ)|
    · simp [hq,hw]
    · simp only [hq,hw,true_implies,imp_false]
      apply MeasurableSet.iInter
      intro _
      change MeasurableSet ((wallChartAt s y) ⁻¹' {f : BankMap | realPt ((q:ℝ)+y)∈bank (fillChart f) s})ᶜ
      exact ((measurableSet_bank_mem s ((q:ℝ)+y)).preimage (measurable_wallChartAt s y)).compl
  · simp [hq]

end IGBlueprint.Lib.N5_2
