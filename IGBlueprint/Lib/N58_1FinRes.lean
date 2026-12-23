import IGBlueprint.Lib.N35_4FinRad
import IGBlueprint.Lib.N58_1FinIni

/-!
# Node 58.1, the step `MissStep`: the restart at a fixed time

The rest of a radial path after a fixed time is a radial path of the word of the cut. The set of the records at which the mark `m` is the
last one near the driver (`Low`), or the first one on the other side (`Hgh`), is measurable, and so is the place of the mark.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N58_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N35_4FinRes (Soft measurable_soft soft_of_clean miss_of_soft)
open IGBlueprint.Lib.RMk (Rec)

/-- The gaps of the marks read from a record. -/
def rgap (a : CircleWord) (s : ℝ≥0) (z : Rec) (i : a.Idx) : ℝ := z.2.1.2.1 i.val s + a.offset i - z.2.1.1 s

theorem measurable_rV (s : ℝ≥0) (n : ℕ) : Measurable fun z : Rec => z.2.1.2.1 n s :=
  (measurable_pi_apply s).comp ((measurable_pi_apply n).comp (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))))

theorem measurable_rgap (a : CircleWord) (s : ℝ≥0) (i : a.Idx) : Measurable fun z => rgap a s z i :=
  ((measurable_rV s i.val).add_const _).sub ((measurable_pi_apply s).comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))

theorem rgap_record (a : CircleWord) (s : ℝ≥0) (r : Radial) (i : a.Idx) : rgap a s (r.record a s) i = r.gap a i s := by
  show r.V i.val (min s s) + a.offset i - r.W (min s s) = _
  rw [min_self]; rfl

/-- The conditions of `Last` and `Front` on a family of gaps. -/
def Good2 (K : ℝ) {N : ℕ} (ρ G : Fin N → ℝ) (m : Fin N) : Prop :=
  (0 < G m ∧ G m ≤ 3 * π / 4 ∧ (∃ i, G i < G m) ∧ -2 < (∑ i, if G i < G m then ρ i else 0) ∧
    K / 2 - 4 < ∑ i, if G i ≤ G m then ρ i else 0) ∨
  (G m < 2 * π ∧ 5 * π / 4 ≤ G m ∧ (∃ i, G m < G i) ∧ -2 < (∑ i, if G m < G i then ρ i else 0) ∧
    K / 2 - 4 < ∑ i, if G m ≤ G i then ρ i else 0)

theorem measurable_good2 {Ω : Type} [MeasurableSpace Ω] (K : ℝ) {N : ℕ} (ρ : Fin N → ℝ) {G : Ω → Fin N → ℝ}
    (hG : ∀ i, Measurable fun x => G x i) (m : Fin N) : MeasurableSet {x | Good2 K ρ (G x) m} := by
  have hs : ∀ (p : ℝ → ℝ → Prop) (_ : ∀ i, MeasurableSet {x | p (G x i) (G x m)}), Measurable fun x => ∑ i, if p (G x i) (G x m) then ρ i else 0 :=
    fun p hp => Finset.measurable_sum _ fun i _ => Measurable.ite (hp i) measurable_const measurable_const
  have l1 : ∀ i, MeasurableSet {x | G x i < G x m} := fun i => measurableSet_lt (hG i) (hG m)
  have l2 : ∀ i, MeasurableSet {x | G x i ≤ G x m} := fun i => measurableSet_le (hG i) (hG m)
  have l3 : ∀ i, MeasurableSet {x | G x m < G x i} := fun i => measurableSet_lt (hG m) (hG i)
  have l4 : ∀ i, MeasurableSet {x | G x m ≤ G x i} := fun i => measurableSet_le (hG m) (hG i)
  refine MeasurableSet.union ?_ ?_
  · refine (measurableSet_lt measurable_const (hG m)).inter ((measurableSet_le (hG m) measurable_const).inter
      (MeasurableSet.inter ?_ ((measurableSet_lt measurable_const (hs (fun a b => a < b) l1)).inter
        (measurableSet_lt measurable_const (hs (fun a b => a ≤ b) l2)))))
    have : {x | ∃ i, G x i < G x m} = ⋃ i, {x | G x i < G x m} := by ext x; simp
    show MeasurableSet {x | ∃ i, G x i < G x m}
    rw [this]; exact MeasurableSet.iUnion l1
  · refine (measurableSet_lt (hG m) measurable_const).inter ((measurableSet_le measurable_const (hG m)).inter
      (MeasurableSet.inter ?_ ((measurableSet_lt measurable_const (hs (fun a b => b < a) l3)).inter
        (measurableSet_lt measurable_const (hs (fun a b => b ≤ a) l4)))))
    have : {x | ∃ i, G x m < G x i} = ⋃ i, {x | G x m < G x i} := by ext x; simp
    show MeasurableSet {x | ∃ i, G x m < G x i}
    rw [this]; exact MeasurableSet.iUnion l3

theorem good2_iff (K : ℝ) (b : CircleWord) (m : b.Idx) : Good2 K b.ρ b.gap m ↔ Last K b m ∨ Front K b m :=
  or_congr ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩, fun h => ⟨h.pos, h.near, h.cov, h.low, h.tot⟩⟩
    ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩, fun h => ⟨h.pos, h.near, h.cov, h.low, h.tot⟩⟩

/-- The conditions at a cut are read from the gaps of the path. -/
theorem good2_cut (K : ℝ) (r : Radial) (a : CircleWord) (s : ℝ≥0) (m : a.Idx) :
    Good2 K a.ρ (fun i => r.gap a i s) m ↔ Good2 K (r.atCut a s).ρ (r.atCut a s).gap (cutLabel r a s m) := by
  unfold Good2
  simp only [← Equiv.sum_comp (cutLabel r a s), (cutLabel r a s).surjective.exists, cutLabel_gap, cutLabel_ρ]

theorem ae_soft {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered) {m : a.Idx} (hm : Last q a m ∨ Front q a m)
    {T : ℝ≥0} (hT0 : 0 < T) (hTπ : (T : ℝ) ≤ π / 16) : ∀ᵐ r ∂radial q μ a, Soft T (cis (a.v m)) r := by
  by_cases hk : a.killed
  · filter_upwards [(radial_clauses_killed (μ := μ) hq ha hk).2.2.2] with r hr
    intro h
    rw [hr.2.2 hk] at h
    exact absurd h not_lt_zero
  filter_upwards [ae_start (μ := μ) hq ha hm hT0 hTπ, ae_radial_live_cuts (μ := μ) hq ha hk,
    ae_radial_valid_all (μ := μ) hq ha] with r h1 h2 h3
  exact soft_of_clean h2.1.1 h3.1 h1

/-- The circle point of the mark, read from a record. -/
def rspot (s : ℝ≥0) (n : ℕ) (z : Rec) : ℂ := cis (z.2.1.2.1 n s)

theorem measurable_rspot (s : ℝ≥0) (n : ℕ) : Measurable (rspot s n) :=
  (show Continuous cis by unfold cis; fun_prop).measurable.comp (measurable_rV s n)

theorem rspot_record (a : CircleWord) (s : ℝ≥0) (r : Radial) (n : ℕ) : rspot s n (r.record a s) = cis (r.V n s) := by
  show cis (r.V n (min s s)) = _
  rw [min_self]

/-- **Restart at a fixed time.** The rest of the path misses the circle point of the outermost mark. -/
theorem ae_rest {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered)
    (hk : ¬ a.killed) (m : a.Idx) (s : ℝ≥0) {T : ℝ≥0} (hT0 : 0 < T) (hTπ : (T : ℝ) ≤ π / 16) :
    ∀ᵐ r ∂radial q μ a, (s : ℝ≥0∞) < r.life →
      Good2 q a.ρ (fun i => r.gap a i s) m → Soft T (cis (r.V m.val s)) (r.rest s) := by
  have hτ : RecordStop (radial q μ a) Radial.past (fun _ => s) :=
    ⟨aemeasurable_const, fun u => ⟨{r | s ≤ u}, MeasurableSet.const _, ae_of_all _ fun _ => Iff.rfl⟩⟩
  have hlive := ae_radial_live_cuts (μ := μ) hq ha hk
  have hgiv := radialMarkov_given_all (μ := μ) hq ha _ hτ
  have hS : MeasurableSet {r : Radial | (s : ℝ≥0∞) < r.life} :=
    measurableSet_lt measurable_const IGBlueprint.Lib.OneUnique.measurable_life
  obtain ⟨P, hP, F, X, hX, -, hL⟩ := exists_radialCode_experiment (μ := μ) hq ha hk
  have hprob : IsProbabilityMeasure (radial q μ a) := by
    rw [← hL]
    exact (Measure.isProbabilityMeasure_map_iff hX.2.1.aemeasurable).2 hP
  have hnon : Nonempty Radial := ⟨default⟩
  have h2 := N8_1Fin.ae_of_given hgiv (E := {p : Rec × Radial | Good2 q a.ρ (rgap a s p.1) m →
      Soft T (rspot s m.val p.1) p.2}) (by
    refine measurableSet_setOfPred.2 (Measurable.imp ?_ ?_)
    · exact measurableSet_setOfPred.1
        ((measurable_good2 q a.ρ (fun i => measurable_rgap a s i) m).preimage measurable_fst)
    · exact (measurable_soft T).comp
        (((measurable_rspot s m.val).comp measurable_fst).prodMk measurable_snd)) (by
    filter_upwards [ae_restrict_of_ae hlive, ae_restrict_mem hS] with r hr hrs
    by_cases hG : Good2 q a.ρ (fun i => r.gap a i s) m
    · have hG' := (good2_iff q _ _).1 ((good2_cut q r a s m).1 hG)
      filter_upwards [ae_soft (μ := μ) hq (hr.2.2 s (le_of_lt hrs)) hG' hT0 hTπ] with r' h _
      rw [cutLabel_v] at h
      show Soft T (rspot s m.val (r.record a s)) r'
      rw [rspot_record]
      exact h
    · refine Eventually.of_forall fun _ h => absurd ?_ hG
      have h' : Good2 q a.ρ (rgap a s (r.record a s)) m := h
      rwa [show rgap a s (r.record a s) = fun i => r.gap a i s from funext fun i => rgap_record a s r i] at h')
  have h2' := ae_imp_of_ae_restrict h2
  filter_upwards [h2'] with r hsoft hs hG
  have h3 : Good2 q a.ρ (rgap a s (r.record a s)) m → Soft T (rspot s m.val (r.record a s)) (r.rest s) := hsoft hs
  rw [rspot_record, show rgap a s (r.record a s) = fun i => r.gap a i s from funext fun i => rgap_record a s r i] at h3
  exact h3 hG

/-- The rest of a path after a fixed time is valid. -/
theorem ae_rest_valid {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered) (hk : ¬ a.killed) (s : ℝ≥0) :
    ∀ᵐ r ∂radial q μ a, (s : ℝ≥0∞) < r.life → (r.rest s).valid := by
  have hτ : RecordStop (radial q μ a) Radial.past (fun _ => s) :=
    ⟨aemeasurable_const, fun u => ⟨{r | s ≤ u}, MeasurableSet.const _, ae_of_all _ fun _ => Iff.rfl⟩⟩
  have h1 := ae_imp_of_ae_restrict (ae_event_at_recordStop (μ := μ) hq ha hk hτ
    (measurable_radialValidityEvent _) fun b hb => ae_radialValidityEvent hq hb)
  filter_upwards [ae_radial_live_cuts (μ := μ) hq ha hk, h1] with r hr hval hs
  exact radialValidityEvent_valid ⟨hr.1.1.comp (continuous_const.add continuous_id),
    fun i => (hr.1.2 i).comp (continuous_const.add continuous_id)⟩ (hval hs)

/-- **The path does not come to the outermost mark.** -/
theorem missStep : MissStep := by
  intro K a hK ha hc m s T hT0 hTπ
  have hk := N35_4FinRad.not_killed hK ha hc
  filter_upwards [N35_4FinRad.ae_fine (μ := 0) hK ha hc, ae_rest (μ := 0) hK ha.1 hk m s hT0 hTπ,
    ae_rest_valid (μ := 0) hK ha.1 hk s] with r hr h hv m' hm' hG hcl v hvT
  have hlife : (T : ℝ≥0∞) < (r.rest s).life := by
    change (T : ℝ≥0∞) < r.life - s
    rw [hr.life, ENNReal.top_sub_coe]; exact ENNReal.coe_lt_top
  have e : m' = cutLabel r a s m := Fin.ext (hm'.trans (cutLabel_val r a s m).symm)
  subst e
  have hc' : Continuous (r.rest s).W := hr.cont.comp (continuous_const.add continuous_id)
  have hcl' : ∀ u ≤ T, |(r.rest s).W u - (r.rest s).W 0| ≤ π / 16 := fun u hu => by
    show |r.W (s + u) - r.W (s + 0)| ≤ π / 16
    rw [add_zero]; exact hcl u hu
  exact miss_of_soft hc' (hv (hr.lt s)) (h (hr.lt s) ((good2_cut K r a s m).2 ((good2_iff K _ _).2 hG))) hlife hcl' v hvT

end IGBlueprint.Lib.N58_1Fin
