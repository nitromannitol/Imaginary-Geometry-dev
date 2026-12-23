import IGBlueprint.Lib.N7_4FinC
import IGBlueprint.Lib.N5_2FiniteSimple
import IGBlueprint.Lib.N5_2EntryAvoid
import IGBlueprint.Lib.N6_3FinKer
import IGBlueprint.Lib.N27_4LocalRecMeas
import InteractingSLE.Spec.Supplement.ThresholdVisit
import InteractingSLE.Spec.Supplement.RLCGJump

/-! # Node 79.1: a chordal word line passes through a fixed real point only if it ends there

`chordal_end`, for chordal words, with no condition on the weights: above the
critical value the line avoids the point (Lemma G12), and otherwise the cumulative weight is at most `-2`, so a visit
before the lifetime would be a continuation threshold. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1LineEnd.RLC

open InteractingSLE InteractingSLE.RLC
open MeasureTheory Filter Set Topology Finset GB7a
open scoped NNReal ENNReal
open QuantumZipper (H)

section Path

variable {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {ζ : ℝ≥0∞} {η : ℝ≥0 → ℂ}

/-- A positive point with weight `≤ −2` up to and including it is not visited before the lifetime. -/
theorem not_visit_point_right (h : Sec2.IsForcePath xL xR ρL ρR w vL vR ζ)
    (hord : IsOrderedForceWord xL xR) (hη : IsGeneratingTrace w ζ η)
    (hinj : InjOn η {t | (t : ℝ≥0∞) ≤ ζ}) {y : ℝ} (hy : 0 < y)
    (hS : ∑ i ∈ univ.filter (fun i => xR i ≤ y), ρR i ≤ -2) :
    ¬ ∃ t : ℝ≥0, (t : ℝ≥0∞) < ζ ∧ η t = y := by
  have hne : (univ.filter (fun i => xR i ≤ y)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro e
    rw [e, Finset.sum_empty] at hS
    linarith
  set k := (univ.filter (fun i => xR i ≤ y)).max' hne with hk
  have hky : xR k ≤ y := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
  have hkmax : ∀ j, xR j ≤ y → j ≤ k := fun j hj => Finset.le_max' _ j (Finset.mem_filter.2 ⟨mem_univ _, hj⟩)
  have efil : univ.filter (fun i => xR i ≤ xR k) = univ.filter (fun i => xR i ≤ y) := by
    refine Finset.filter_congr fun i _ => ⟨fun hi => hi.trans hky, fun hi => ?_⟩
    exact hord.2.2.1 (hkmax i hi)
  have hne' : (insert (y+1) ((univ.filter (fun i => y < xR i)).image xR)).Nonempty := insert_nonempty _ _
  obtain ⟨a', hya, ha'⟩ : ∃ a' : ℝ, y < a' ∧ ∀ j, y < xR j → a' ≤ xR j := by
    refine ⟨(insert (y+1) ((univ.filter (fun i => y < xR i)).image xR)).min' hne', ?_, fun j hj => ?_⟩
    · rw [Finset.lt_min'_iff]
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · linarith
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
        exact (Finset.mem_filter.1 hi).2
    · exact Finset.min'_le _ (xR j) (Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩, rfl⟩))
  have hnext : ∀ j, xR k < xR j → a' ≤ xR j := by
    intro j hj
    rcases le_or_gt (xR j) y with h1 | h1
    · exact absurd (hord.2.2.1 (hkmax j h1)) (not_le.2 hj)
    · exact ha' j h1
  have hS' : ∑ i ∈ univ.filter (fun i => xR i ≤ xR k), ρR i ≤ -2 := by rw [efil]; exact hS
  rcases hky.lt_or_eq with hlt | heq
  · rintro ⟨t, ht, he⟩
    exact not_visit_right h hord hη hinj hnext hS' ⟨t, ht, y, ⟨hlt, hya⟩, he⟩
  · have := not_visit_mark_right h hord hη hinj (heq ▸ hy) (heq ▸ hya) hnext hS'
    rwa [heq] at this

/-- The same on the left. -/
theorem not_visit_point_left (h : Sec2.IsForcePath xL xR ρL ρR w vL vR ζ)
    (hord : IsOrderedForceWord xL xR) (hη : IsGeneratingTrace w ζ η)
    (hinj : InjOn η {t | (t : ℝ≥0∞) ≤ ζ}) {y : ℝ} (hy : 0 < y)
    (hS : ∑ i ∈ univ.filter (fun i => -y ≤ xL i), ρL i ≤ -2) :
    ¬ ∃ t : ℝ≥0, (t : ℝ≥0∞) < ζ ∧ η t = ((-y : ℝ) : ℂ) := by
  rintro ⟨t, ht, he⟩
  have hinj' : InjOn (fun t => LP.reflectC (η t)) {t | (t : ℝ≥0∞) ≤ ζ} := fun s hs t ht hst => by
    have := congrArg LP.reflectC hst
    simp only [LP.reflectC_reflectC] at this
    exact hinj hs ht this
  have e : univ.filter (fun i => (-xL) i ≤ y) = univ.filter (fun i => -y ≤ xL i) :=
    Finset.filter_congr fun i _ => by
      simp only [Pi.neg_apply]
      constructor <;> intro hh <;> linarith
  refine not_visit_point_right h.reflect (isOrderedForceWord_reflect hord) (LP.isGeneratingTrace_reflect hη) hinj'
    hy (by rw [e]; exact hS) ⟨t, ht, ?_⟩
  rw [he]
  simp [LP.reflectC]

end Path

end IGBlueprint.Lib.N79_1LineEnd.RLC

namespace IGBlueprint.Lib.N79_1LineEnd

open IGBlueprint IGBlueprint.Lib
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open QuantumZipper InteractingSLE IGBlueprint.Lib.N79_1LineEnd.RLC
open scoped NNReal ENNReal Real Classical

local instance : BorelSpace Sph := ⟨rfl⟩

/-- A chordal word line avoids a real point beyond which the word is still above the critical value. -/
theorem word_avoid' {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ordered) (s : Side) {R : ℝ} (hR : 0 < R)
    (hc : crit k < w.cum s R) : ∀ᵐ c ∂chordal k w, realPt (s.sign*R) ∉ c.trace := by
  have hw' := N6_3.ordered_more hw
  have hc' : crit k < (N6_3.seeded w).cum s R := by rwa [N6_3.cum_more]
  rw [← N6_3.chordal_more hk.1 hw]
  cases s
  · have := N5_2.ae_chordal_avoid_left_mark hk hw' hR ⟨⟨0, by simp [N6_3.seeded]⟩, by
      simpa [N6_3.seeded, Word.xL] using hR⟩ hc'
    simpa [Side.sign] using this
  · have := N5_2.ae_chordal_avoid_right_mark hk hw' hR ⟨⟨0, by simp [N6_3.seeded]⟩, by
      simpa [N6_3.seeded, Word.xR] using hR⟩ hc'
    simpa [Side.sign] using this

/-- A chordal word line passes through a fixed real point only if it ends there. -/
theorem chordal_end {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) (s : Side) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ c ∂chordal k w, c.Simple ∧ (realPt (s.sign*R) ∈ c.trace → c.finish = realPt (s.sign*R)) := by
  refine (N5_2.ae_chordal_simple_ready hk hw).and ?_
  by_cases hc : crit k < w.cum s R
  · filter_upwards [word_avoid' hk hw.1 s hR hc] with c h1 h2
    exact absurd h2 h1
  have hcum : w.cum s R ≤ -2 := by
    have : crit k < -2 := by
      unfold crit
      linarith [hk.2]
    linarith [not_lt.1 hc]
  obtain ⟨e,X,hRun,hLaw⟩ := N2_6.isStageLaw_stageLaw hk.1 hw.1
  have hXm := hRun.1
  have hInj := N2_8.ae_inj_of_runs hk.1 hk.2 hw.1 hRun
  have hX : AEMeasurable (Stage.path ∘ X) e.law := by
    have hm := PathMeasurable.aemeasurable_path hk.1 hw.1
    rw [←hLaw.2] at hm
    exact hm.comp_measurable hXm
  have he : chordal k w=e.law.map (Stage.path ∘ X) := by
    unfold chordal
    rw [←hLaw.2]
    exact AEMeasurable.map_map_of_aemeasurable (by rw [hLaw.2]; exact PathMeasurable.aemeasurable_path hk.1 hw.1) hXm.aemeasurable
  rw [he]
  have hfm : Measurable fun c : Curve => c.finish :=
    IGBlueprint.Lib.N27_4.measurable_curve_run_uncurry.comp (measurable_const.prodMk measurable_id (f := fun _ => (1:ℝ)))
  have hms : MeasurableSet {c : Curve | realPt (s.sign*R) ∈ c.trace → c.finish = realPt (s.sign*R)} := by
    have : {c : Curve | realPt (s.sign*R) ∈ c.trace → c.finish = realPt (s.sign*R)}
        = {c : Curve | realPt (s.sign*R) ∈ c.trace}ᶜ ∪ (fun c : Curve => c.finish) ⁻¹' {realPt (s.sign*R)} := by
      ext c
      simp [imp_iff_not_or]
    rw [this]
    exact (N15_3.measurableSet_mem_trace' _).compl.union (hfm (measurableSet_singleton _))
  apply (ae_map_iff hX hms).2
  obtain ⟨-,⟨F,B,hP,hE⟩,hgen⟩ := hRun
  have hord := hw.1
  filter_upwards [hInj,hgen,hE.2.2.2.2] with ω hi hg hp hmem
  obtain ⟨t,ht,he'⟩ := N5_2.finite_point_of_stage_trace hg.2 hmem
  have hnot : ¬ (t:ℝ≥0∞) < (X ω).life := by
    intro hlt
    cases s
    · have hS : ∑ i ∈ Finset.univ.filter (fun i => -R ≤ w.xL i), w.ρL i ≤ -2 := by
        change (∑ i : Fin w.left.length, if |w.xL i| ≤ R then w.ρL i else 0) ≤ -2 at hcum
        rw [Finset.sum_filter]
        refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) hcum
        have : -R ≤ w.xL i ↔ |w.xL i| ≤ R := by
          rw [abs_of_nonpos (hord.2.1 i)]
          constructor <;> intro hh <;> linarith
        simp only [this]
      refine RLC.not_visit_point_left hp.isForcePath hord hg.2.1 hi hR hS ⟨t, hlt, ?_⟩
      simpa [Side.sign] using he'
    · have hS : ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ R), w.ρR i ≤ -2 := by
        change (∑ i : Fin w.right.length, if |w.xR i| ≤ R then w.ρR i else 0) ≤ -2 at hcum
        simp_rw [abs_of_nonneg (hord.2.2.2 _)] at hcum
        rw [Finset.sum_filter]
        exact hcum
      refine RLC.not_visit_point_right hp.isForcePath hord hg.2.1 hi hR hS ⟨t, hlt, ?_⟩
      simpa [Side.sign] using he'
  have htl : (t:ℝ≥0∞) = (X ω).life := le_antisymm ht (not_lt.1 hnot)
  have hlife : (X ω).life ≠ ⊤ := by rw [← htl]; exact ENNReal.coe_ne_top
  have htn : (X ω).life.toNNReal = t := by rw [← htl, ENNReal.toNNReal_coe]
  show (X ω).path.finish = _
  rw [N6_3Fin.path_finish_eq hg.2]
  unfold Stage.endPoint
  rw [if_neg hlife, htn, he']
  rfl

end IGBlueprint.Lib.N79_1LineEnd
