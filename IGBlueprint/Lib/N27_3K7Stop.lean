import IGBlueprint.Lib.N27_3K7Def

/-!
# Node 27.3, piece K7: the first exit from a disc after a rational time is a stop

`cut_stop`: `cutT` is an exit stop if the disc lies in the window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K7

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N22_1Fin

/-- The points off the disc, seen from `z`. -/
def offD (z : ℂ) (b : ℚ × ℚ × ℚ) : Set ℂ := {w | w + z ∉ rb b}

theorem isClosed_offD (z : ℂ) (b : ℚ × ℚ × ℚ) : IsClosed (offD z b) := by
  have : IsOpen {w : ℂ | w + z ∈ rb b} := isOpen_ball.preimage (continuous_id.add continuous_const)
  exact this.isClosed_compl

/-- The times after `q` off the disc. -/
def offT (z : ℂ) (b : ℚ × ℚ × ℚ) (q : ℚ) (e : PlaneRay) : Set ℝ := {t | (q : ℝ) ≤ t ∧ e.η t + z ∉ rb b}

theorem offT_iff {z : ℂ} {b : ℚ × ℚ × ℚ} {q : ℚ} {e : PlaneRay} (hc : Continuous e.η) (hne : (offT z b q e).Nonempty)
    (s : ℝ) : sInf (offT z b q e) ≤ s ↔ e ∈ hits (offD z b) q s := by
  have hcl : IsClosed (offT z b q e) := isClosed_Ici.inter ((isClosed_offD z b).preimage hc)
  have hbd : BddBelow (offT z b q e) := ⟨q, fun t ht => ht.1⟩
  constructor
  · intro h
    have h1 := hcl.csInf_mem hne hbd
    exact ⟨_, ⟨h1.1, h⟩, h1.2⟩
  · rintro ⟨t, ht, ht'⟩
    exact (csInf_le hbd ⟨ht.1, ht'⟩).trans ht.2

variable {U V : Window} {p : Seed} {z : ℂ} {b : ℚ × ℚ × ℚ}

theorem offT_ne (hb : ∀ w, w + z ∈ rb b → w ∈ points V) {e : PlaneRay} (h : Adm p V e) (q : ℚ) :
    (offT z b q e).Nonempty := by
  refine ⟨max q (e.exitTime V), le_max_left _ _, fun h1 => h.leaves.1 ?_⟩
  have h2 := (h.eq_min (max q (e.exitTime V))).2.2
  rw [min_eq_left (le_max_right _ _)] at h2
  rw [← h2]; exact hb _ h1

theorem meas_offT (z : ℂ) (b : ℚ × ℚ × ℚ) (q : ℚ) : ∃ f : PlaneRay → ℝ, Measurable f ∧
    ∀ e ∈ Good, (offT z b q e).Nonempty → f e = sInf (offT z b q e) := by
  classical
  set G : Set PlaneRay := ⋃ n : ℕ, Good ∩ hits (offD z b) q n with hG
  have hGm : MeasurableSet G := .iUnion fun n => measurableSet_good_hits (isClosed_offD z b) _ _
  have hGi : ∀ e, e ∈ G ↔ e ∈ Good ∧ (offT z b q e).Nonempty := fun e => by
    simp only [hG, mem_iUnion, mem_inter_iff, exists_and_left]
    refine and_congr_right fun _ => ⟨fun ⟨n, t, ht, ht'⟩ => ⟨t, ht.1, ht'⟩, fun ⟨t, ht, ht'⟩ => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact ⟨n, t, ⟨ht, hn⟩, ht'⟩
  refine ⟨fun e => if e ∈ G then sInf (offT z b q e) else 0, measurable_of_Iic fun s => ?_, fun e h1 h2 =>
    ite_eq_left ((hGi e).2 ⟨h1, h2⟩)⟩
  have e1 : (fun e => if e ∈ G then sInf (offT z b q e) else 0) ⁻¹' Iic s =
      (G ∩ (Good ∩ hits (offD z b) q s)) ∪ (Gᶜ ∩ {_e | (0 : ℝ) ≤ s}) := by
    ext e
    by_cases he : e ∈ G
    · obtain ⟨h1, h2⟩ := (hGi e).1 he
      simp only [mem_preimage, he, ite_true, mem_Iic, mem_union, mem_inter_iff, h1, true_and, mem_compl_iff,
        not_true, false_and, or_false]
      exact offT_iff h1.2.1 h2 s
    · simp [he]
  rw [e1]
  exact (hGm.inter (measurableSet_good_hits (isClosed_offD z b) _ _)).union (hGm.compl.inter (MeasurableSet.const _))

/-- **The cut is a stop.** -/
theorem cut_stop {J : Measure (ExitPair U)} [IsFiniteMeasure J] (hJ : ∀ᵐ x ∂J, Adm p V x.1)
    (hb : ∀ w, w + z ∈ rb b → w ∈ points V) (q : ℚ) : exitStop V J (cutT V z b q) := by
  have hg := N24_3Fin.ae_good hJ
  refine ⟨⟨?_, fun s => known_iff.2 ?_⟩, Eventually.of_forall fun x => min_le_right _ _⟩
  · obtain ⟨f, hf, hfe⟩ := meas_offT z b q
    refine ⟨fun e => min (f e) (onGood (fun e => e.exitTime V) e),
      hf.min (measurable_onGood (measurable_exitTime V)), ?_⟩
    refine ae_map_fst hg (p := fun e => cutT V z b q e = min (f e) (onGood (fun e => e.exitTime V) e)) ?_
    filter_upwards [hJ] with x hx
    rw [onGood_eq hx.good, hfe _ hx.good (offT_ne hb hx q)]; rfl
  · refine ⟨N24_3Fin.leftSet V ∪ (Good ∩ hits (offD z b) q s), (N24_3Fin.leftSet_meas V).union
      (measurableSet_good_hits (isClosed_offD z b) _ _), ae_map_fst hg (p := fun e =>
        e ∈ {e : PlaneRay | cutT V z b q e ≤ s} ↔ e.absolute s ∈ N24_3Fin.leftSet V ∪ (Good ∩ hits (offD z b) q s)) ?_⟩
    filter_upwards [hJ] with x hx
    show min (sInf (offT z b q x.1)) (x.1.exitTime V) ≤ s ↔ _
    rw [min_le_iff, or_comm]
    refine or_congr ?_ ?_
    · rw [N24_3Fin.left_known hx.leaves s]
      exact ⟨fun h => ⟨good_absolute hx.good _, h⟩, fun h => h.2⟩
    · rw [offT_iff hx.continuous_η (offT_ne hb hx q) s]
      constructor
      · rintro ⟨t, ht, ht'⟩
        refine ⟨good_absolute hx.good _, t, ht, ?_⟩
        show x.1.η (min s t) ∈ _
        rwa [min_eq_right ht.2]
      · rintro ⟨-, t, ht, ht'⟩
        refine ⟨t, ht, ?_⟩
        have h1 : x.1.η (min s t) ∈ offD z b := ht'
        rwa [min_eq_right ht.2] at h1

end IGBlueprint.Lib.N27_3K7
