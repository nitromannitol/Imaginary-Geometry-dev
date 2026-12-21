import IGBlueprint.Lib.N76_1CircleIndex
import IGBlueprint.Lib.N76_1ReadBasics
import IGBlueprint.Lib.N2_3Patch

/-! The continuous extension on an analytic class has a canonical
zero-width reading from literal smooth test pairings. On overlapping
classes the same sequence gives the same value. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter MeasureTheory Topology QuantumZipper LQGMetric
open scoped Classical

namespace IGBlueprint.Lib.N76_1ZeroWidth

open N76_1CircleIndex N76_1TargetSmooth N76_1ReadBasics

abbrev CurveIndex := BoundedContinuousFunction UnitCircle ℂ

/-- A literal target smooth reading. Only its positive-width guarded
uses are needed. -/
def smoothRead {U : Window} (g : Fld U) (c : CurveIndex) (s : ℝ) : ℝ :=
  g (asTest U (targetKernel s ((circleUnif 0 1).map (circleEval (c,s)))))

/-- A canonical zero-width value, read via positive widths tending to
zero, independent of any chosen extension of the process. -/
def rawRead {U : Window} (g : Fld U) (c : CurveIndex) : ℝ :=
  limUnder atTop (fun l : ℕ=>smoothRead g c ((l:ℝ)+1)⁻¹)

theorem measurable_rawRead {U : Window} (c : CurveIndex) : Measurable (fun g : Fld U=>rawRead g c) := by
  unfold rawRead smoothRead
  exact (StronglyMeasurable.limUnder fun n : ℕ=>(measurable_distOn_apply _).stronglyMeasurable).measurable

/-- Substituting a positive width inside the class preserves every
analytic and geometric requirement on the curve. -/
theorem good_rescale {U : Window} {R B a m : ℝ} {n : ℕ} {c : CurveIndex} {s t : ℝ}
    (h : (c,s)∈good U R B a m n) (ht : 0<t) (hta : t≤a) : (c,t)∈good U R B a m n :=
  ⟨⟨ht,hta⟩,h.2⟩

theorem smoothRead_eq {U : Window} {R B a m : ℝ} {n : ℕ} (ha : 0<a) (g : Fld U)
    {c : CurveIndex} {s : ℝ} (h : (c,s)∈good U R B a m n) :
    smoothRead g c s=g (test ha ⟨(c,s),h⟩) := by
  unfold smoothRead
  have he : targetKernel s ((circleUnif 0 1).map (circleEval (c,s)))=(test ha ⟨(c,s),h⟩:ℂ→ℝ) := rfl
  rw [he,N2_3.asTest_self]

/-- Every curve present at one positive width has its zero-width index
in the closure of the same genuine class. -/
theorem zero_mem_closure {U : Window} {R B a m : ℝ} {n : ℕ} (ha : 0<a) {c : CurveIndex} {s : ℝ}
    (h : (c,s)∈good U R B a m n) : (c,0)∈closure (good U R B a m n) := by
  let w (l : ℕ) := min a ((l:ℝ)+1)⁻¹
  have ht : Tendsto w atTop (𝓝 0) := by
    have hh : Tendsto (fun l : ℕ=>((l:ℝ)+1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
    simpa [w,min_eq_right ha.le] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>a) atTop (𝓝 a)).min hh
  have ht' : Tendsto (fun l=>(c,w l)) atTop (𝓝 (c,0)) := tendsto_const_nhds.prodMk_nhds ht
  exact mem_closure_of_tendsto ht' (Eventually.of_forall fun l=>good_rescale h (lt_min ha (by positivity)) (min_le_left _ _))

/-- Every positive-width class extension agrees with the canonical
pointwise limit on its zero-width slice. -/
theorem rawRead_eq_extension {U : Window} {R B a m : ℝ} {n : ℕ} (ha : 0<a) (g : Fld U)
    (G : closure (good U R B a m n)→ℝ) (hG : Continuous G)
    (he : ∀ x : good U R B a m n,G ⟨x.val,subset_closure x.property⟩=g (test ha x))
    {c : CurveIndex} {s : ℝ} (h : (c,s)∈good U R B a m n) :
    rawRead g c=G ⟨(c,0),zero_mem_closure ha h⟩ := by
  let w (l : ℕ) := min a ((l:ℝ)+1)⁻¹
  have hw (l : ℕ) : (c,w l)∈good U R B a m n := good_rescale h (lt_min ha (by positivity)) (min_le_left _ _)
  let x (l : ℕ) : closure (good U R B a m n) := ⟨(c,w l),subset_closure (hw l)⟩
  have hh : Tendsto (fun l : ℕ=>((l:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  have ht : Tendsto w atTop (𝓝 0) := by simpa [w,min_eq_right ha.le] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>a) atTop (𝓝 a)).min hh
  have hlim : Tendsto x atTop (𝓝 ⟨(c,0),zero_mem_closure ha h⟩) := by
    apply tendsto_subtype_rng.2
    exact tendsto_const_nhds.prodMk_nhds ht
  have hGlim := (hG.tendsto _).comp hlim
  have hev : (fun l=>G (x l))=ᶠ[atTop] (fun l=>smoothRead g c ((l:ℝ)+1)⁻¹) := by
    filter_upwards [hh.eventually (Iio_mem_nhds ha)] with l hl
    rw [←show w l=((l:ℝ)+1)⁻¹ from min_eq_right hl.le]
    exact (he ⟨(c,w l),hw l⟩).trans (smoothRead_eq ha g (hw l)).symm
  exact (hGlim.congr' hev).limUnder_eq

/-- Positive-width literal readings approach the zero-width reading
uniformly over every curve in the class. -/
theorem uniform_reading_limit {U : Window} {R B a m : ℝ} {n : ℕ} (ha : 0<a) (g : Fld U)
    (G : closure (good U R B a m n)→ℝ) (hG : UniformContinuous G)
    (he : ∀ x : good U R B a m n,G ⟨x.val,subset_closure x.property⟩=g (test ha x)) :
    ∀ ε : ℝ,0<ε→∃ δ : ℝ,0<δ ∧ ∀ c s, (c,s)∈good U R B a m n→s<δ→
      dist (smoothRead g c s) (rawRead g c)<ε := by
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.1 hG ε hε
  refine ⟨δ,hδ,fun c s hs hsd=>?_⟩
  rw [smoothRead_eq ha g hs,←he ⟨(c,s),hs⟩,rawRead_eq_extension ha g G hG.continuous he hs]
  apply hu
  change dist (c,s) (c,0)<δ
  rw [Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,abs_of_pos hs.1.1,max_eq_right hs.1.1.le]
  exact hsd

end IGBlueprint.Lib.N76_1ZeroWidth

#print axioms IGBlueprint.Lib.N76_1ZeroWidth.CurveIndex
#print axioms IGBlueprint.Lib.N76_1ZeroWidth.smoothRead
#print axioms IGBlueprint.Lib.N76_1ZeroWidth.rawRead
#print axioms IGBlueprint.Lib.N76_1ZeroWidth.measurable_rawRead
#print axioms IGBlueprint.Lib.N76_1ZeroWidth.good_rescale
#print axioms IGBlueprint.Lib.N76_1ZeroWidth.smoothRead_eq
#print axioms IGBlueprint.Lib.N76_1ZeroWidth.zero_mem_closure
#print axioms IGBlueprint.Lib.N76_1ZeroWidth.rawRead_eq_extension
#print axioms IGBlueprint.Lib.N76_1ZeroWidth.uniform_reading_limit
