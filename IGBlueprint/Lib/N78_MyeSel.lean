import IGBlueprint.Lib.N78_MyeBad
import IGBlueprint.Lib.N78_MhsCut

/-!
# Node 78.1, the means: the lowest bad point is measurable

Taken over from the other group (team/w3, commit 627cb14e, `Lib/N78_1MeansFlow.lean`), text and names unchanged, in the name space of this prefix. (l. 1252 to 1414).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mye

open IGBlueprint IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)

/-- The map from the strip of a marked cut has a version which is measurable in the cut and the point (from `cutPoint_measurable`). -/
theorem logPoint_version (τ : Measure AnnularCut) [SFinite τ] :
    ∃ m : AnnularCut × ℂ → ℂ, Measurable m ∧
      ∀ᵐ I ∂τ, I.marked → ∀ z ∈ I.openStrip, m (I, z) = value (I.logPoint z) := by
  obtain ⟨Pt, hP, h⟩ := cutPoint_measurable
  exact ⟨fun x => value (Pt x), IGBlueprint.Piece.GACross.measurable_value.comp hP, ae_of_all _ fun I hI z hz => congrArg value (h I hI z hz)⟩


/-- The failure of integrability is measurable in the cut and the held crossing, and so is the lowest bad point as
long as the bad points stay away from the outer edge (whether a compact box meets them is then a countable test). -/
theorem bad_measurable (hp : p.good) (second : Bool) (τ : Measure (AnnularCut × Curve)) [SFinite τ] :
    ∃ s : AnnularCut × Curve → ℂ, Measurable s ∧ ∃ b : Set (AnnularCut × Curve), MeasurableSet b ∧
      ∀ᵐ w ∂τ, w.1.marked → HeldPath w.1 w.2 second →
        (w ∈ b ↔ ¬ LocallyIntegrable (heldValue p w.1 w.2 second)) ∧
          ((∃ η > 0, ∀ z ∈ badStrip w.1 (heldValue p w.1 w.2 second), z.re ≤ w.1.modulus - η) →
            s w = lowest (badStrip w.1 (heldValue p w.1 w.2 second))) := by
  obtain ⟨g, hg, hgae⟩ := held_version p hp second τ
  obtain ⟨m, hm, hmae⟩ := logPoint_version (τ.map Prod.fst)
  replace hmae : ∀ᵐ w ∂τ, w.1.marked → ∀ z ∈ w.1.openStrip, m (w.1, z) = value (w.1.logPoint z) :=
    ae_of_ae_map measurable_fst.aemeasurable hmae
  set G : AnnularCut × Curve → Prop := fun w => w.1.marked ∧ HeldPath w.1 w.2 second with hG
  set f : AnnularCut × Curve → ℂ → ℂ := fun w z => value (w.1.logPoint z) with hf
  set Λ : AnnularCut × Curve → Set ℂ → ℝ≥0∞ := fun w V =>
    ∫⁻ x in f w '' (w.1.openStrip ∩ V), ‖g (w, x)‖ₑ with hΛ
  set M : AnnularCut × Curve → ℝ := fun w => w.1.modulus with hMdef
  have hM : Measurable M := measurable_cut_modulus.comp measurable_fst
  have hopen : ∀ I : AnnularCut, IsOpen I.openStrip := fun I => isOpen_Ioo.preimage Complex.continuous_re
  have hΛm : ∀ V, IsOpen V → ∃ l : AnnularCut × Curve → ℝ≥0∞, Measurable l ∧ ∀ᵐ w ∂τ, G w → Λ w V = l w := by
    intro V hV
    set d : ℕ → ℂ := TopologicalSpace.denseSeq ℂ with hd
    set E : Set ((AnnularCut × Curve) × ℂ) := ⋃ (i : ℕ) (r : ℚ), {q | 0 < (r : ℝ) ∧
      Metric.closedBall (d i) r ⊆ V ∧ (r : ℝ) < (d i).re ∧ (d i).re + r < M q.1 ∧
      ∀ k : ℕ, ∃ n : ℕ, d n ∈ Metric.closedBall (d i) r ∧ dist (m (q.1.1, d n)) q.2 < 1 / ((k : ℝ) + 1)} with hE
    have hEm : MeasurableSet E := by
      refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun r => measurableSet_setOf.2 ?_
      refine measurable_const.and (measurable_const.and (measurable_const.and (Measurable.and ?_ ?_)))
      · exact measurableSet_setOf.1 (measurableSet_lt measurable_const (hM.comp measurable_fst))
      · refine Measurable.forall fun k => Measurable.exists fun n => measurable_const.and ?_
        exact measurableSet_setOf.1 (measurableSet_lt
          ((hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_const)).dist measurable_snd)
          measurable_const)
    refine ⟨fun w => ∫⁻ x, E.indicator (fun q => ‖g q‖ₑ) (w, x), (hg.enorm.indicator hEm).lintegral_prod_right', ?_⟩
    filter_upwards [hmae] with w hw hGw
    have hfm : ∀ z ∈ w.1.openStrip, m (w.1, z) = f w z := hw hGw.1
    have hst : w.1.stub.trace ⊆ w.1.fill := fun y hy h => connectedComponentIn_subset _ _ h hy
    have hcont : ∀ z ∈ w.1.openStrip, ContinuousAt (f w) z := by
      intro z hz
      have h1 : ContinuousAt w.1.logPoint z :=
        (continuousOn_logPoint w.1 hGw.1).continuousAt
          (mem_of_superset ((hopen w.1).mem_nhds hz) subset_closure)
      obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1
        (logPoint_ne_pole_of w.1 hGw.1 hst ⟨hz.1.le, hz.2⟩)
      have h2 : ContinuousAt value (w.1.logPoint z) := by
        rw [← hy]
        exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).continuousAt_iff.1
          (show ContinuousAt (fun u : ℂ => value (pt u)) y from continuousAt_id)
      exact h2.comp h1
    have himg : f w '' (w.1.openStrip ∩ V) = Prod.mk w ⁻¹' E := by
      ext x
      simp only [mem_preimage, hE, mem_iUnion, mem_setOf_eq]
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 ((hopen w.1).inter hV) z hz
        obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 4 by positivity)
        obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z hr0
        rw [← hd] at hi
        have hb : Metric.closedBall (d i) r ⊆ w.1.openStrip ∩ V := fun y hy => hsub (by
          rw [Metric.mem_closedBall] at hy
          have h1 := dist_triangle_right y z (d i)
          rw [Metric.mem_ball]; linarith)
        have h1 := (hb (show d i - ((r : ℝ) : ℂ) ∈ Metric.closedBall (d i) r by
          simp [abs_of_pos hr0])).1.1
        have h2 := (hb (show d i + ((r : ℝ) : ℂ) ∈ Metric.closedBall (d i) r by
          simp [abs_of_pos hr0])).1.2
        rw [Complex.sub_re, Complex.ofReal_re] at h1
        rw [Complex.add_re, Complex.ofReal_re] at h2
        refine ⟨i, r, hr0, hb.trans inter_subset_right, by linarith, h2, fun k => ?_⟩
        obtain ⟨ε, hε, h⟩ := Metric.continuousAt_iff.1 (hcont z hz.1) (1 / ((k : ℝ) + 1)) (by positivity)
        obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z
          (lt_min hε (sub_pos.2 hi))
        rw [← hd] at hn
        have hnb : d n ∈ Metric.closedBall (d i) r := by
          rw [Metric.mem_closedBall]
          have h3 := dist_triangle_left (d n) (d i) z
          have h4 := hn.trans_le (min_le_right _ _)
          linarith
        refine ⟨n, hnb, ?_⟩
        rw [hfm _ (hb hnb).1]
        exact h (by rw [dist_comm]; exact hn.trans_le (min_le_left _ _))
      · rintro ⟨i, r, hr0, hrV, h1, h2, h⟩
        have hb : Metric.closedBall (d i) r ⊆ w.1.openStrip ∩ V := fun y hy => by
          refine ⟨?_, hrV hy⟩
          have h3 := (Complex.abs_re_le_norm (y - d i)).trans (mem_closedBall_iff_norm.1 hy)
          rw [Complex.sub_re, abs_le] at h3
          exact ⟨by linarith [h3.1], by change y.re < M w; linarith [h3.2]⟩
        choose n hn hdist using h
        obtain ⟨z, hz, φ, hφ, hlim⟩ := (isCompact_closedBall (d i) (r : ℝ)).tendsto_subseq hn
        refine ⟨z, hb hz, ?_⟩
        have h3 : Tendsto (fun k => f w (d (n (φ k)))) atTop (𝓝 (f w z)) :=
          (hcont z (hb hz).1).tendsto.comp hlim
        have h4 : Tendsto (fun k => f w (d (n (φ k)))) atTop (𝓝 x) := by
          rw [tendsto_iff_dist_tendsto_zero]
          refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
          rw [← hfm _ (hb (hn _)).1]
          exact (hdist (φ k)).le
        exact tendsto_nhds_unique h3 h4
    change ∫⁻ x in f w '' (w.1.openStrip ∩ V), ‖g (w, x)‖ₑ = _
    rw [himg, ← lintegral_indicator (measurable_prodMk_left hEm)]
    rfl
  obtain ⟨s, hs, hsae⟩ := exists_lowest_bad τ G Λ (fun w => by simp [hΛ])
    (fun w U V h => lintegral_mono_set (image_mono (inter_subset_inter_right _ h)))
    (fun w U V => by
      simp only [hΛ, inter_union_distrib_left, image_union]
      exact lintegral_union_le _ _ _) hΛm M hM
  set b : Set (AnnularCut × Curve) := {w | ∃ n : ℕ, ∫⁻ x in Metric.closedBall (0 : ℂ) n, ‖g (w, x)‖ₑ = ∞} with hb
  have hbm : MeasurableSet b := by
    rw [hb, setOf_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_eq_fun
      (Measurable.lintegral_prod_right' (ν := volume.restrict (Metric.closedBall (0 : ℂ) n)) hg.enorm)
      measurable_const
  refine ⟨s, hs, b, hbm, ?_⟩
  filter_upwards [hgae, hsae] with w hgw hsw hmk hHP
  have hae := hgw hmk hHP
  set H := heldValue p w.1 w.2 second with hH
  have hint : ∀ S, IntegrableOn H S ↔ ∫⁻ x in S, ‖g (w, x)‖ₑ < ∞ := fun S => by
    have h : IntegrableOn H S ↔ IntegrableOn (fun x => g (w, x)) S :=
      integrable_congr (ae_restrict_of_ae (hae.mono fun x h => h.symm))
    rw [h]
    exact ⟨fun h => h.2, fun h => ⟨(hg.comp measurable_prodMk_left).aestronglyMeasurable, h⟩⟩
  have htop : ∀ S, ∫⁻ x in S, ‖g (w, x)‖ₑ = ∞ ↔ ¬ IntegrableOn H S := fun S => by
    rw [hint, lt_top_iff_ne_top, not_not]
  refine ⟨?_, fun ⟨η, hη, hηr⟩ => ?_⟩
  · change (∃ n : ℕ, ∫⁻ x in Metric.closedBall (0 : ℂ) n, ‖g (w, x)‖ₑ = ∞) ↔ ¬ LocallyIntegrable H
    simp only [htop]
    rw [← not_forall, not_iff_not]
    constructor
    · intro h x
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      exact ⟨Metric.closedBall 0 n, mem_of_superset (Metric.isOpen_ball.mem_nhds (by simpa using hn))
        Metric.ball_subset_closedBall, h n⟩
    · intro h n
      exact h.integrableOn_isCompact (isCompact_closedBall _ _)
  · have hb' : ∀ z ε, Λ w (Metric.ball z ε) = ∞ ↔ ¬ IntegrableOn H (nearImage w.1 z ε) := fun z ε => htop _
    have hK : ∀ z : ℂ, (∀ ε > 0, Λ w (Metric.ball z ε) = ∞) → z.re ∈ Icc 0 w.1.modulus := by
      intro z hz
      by_contra hn
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1
        (isClosed_Icc.preimage Complex.continuous_re).isOpen_compl z hn
      have e : w.1.openStrip ∩ Metric.ball z ε = ∅ :=
        eq_empty_of_forall_notMem fun y hy => hsub hy.2 (Ioo_subset_Icc_self hy.1)
      have := hz ε hε
      simp [hΛ, e] at this
    have hst : w.1.stub.trace ⊆ w.1.fill := fun y hy h => connectedComponentIn_subset _ _ h hy
    have heq : badStrip w.1 H = {z | (∀ ε > 0, Λ w (Metric.ball z ε) = ∞) ∧ z.re < M w} := by
      ext z
      constructor
      · intro hz
        refine ⟨fun ε hε => (hb' z ε).2 (hz.2.2 ε hε), ?_⟩
        have := hηr z hz
        change z.re < w.1.modulus
        linarith
      · rintro ⟨hz, hlt⟩
        have h := hK z hz
        exact ⟨h, logPoint_ne_pole_of w.1 hmk hst ⟨h.1, hlt⟩, fun ε hε => (hb' z ε).1 (hz ε hε)⟩
    rw [heq]
    refine hsw ⟨hmk, hHP⟩ η hη fun z hz => ⟨(hK z hz).1, fun hlt => ?_⟩
    exact hηr z (heq ▸ ⟨hz, hlt⟩)

end IGBlueprint.Lib.N78_Mye
