import IGBlueprint.Lib.N10_6FinHit
import IGBlueprint.Lib.N4_6Lifted
import IGBlueprint.Lib.StrongMarkovLive
import IGBlueprint.Lib.N6_3Germ

/-!
# Node 10.6, part D: the restart at an alive cut

For a valid prefix stop with positive alive cuts the restarted path at the cut has, given the cut,
the chordal law of the reworded word (`joint_ES`); for a complete stage it is the lifted future
(`lifted_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_6Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.StageMarkov
  IGBlueprint.Lib.N4_6PrefixStop IGBlueprint.Lib.N4_6PrefixGeom

/-- The stop with cuts restricted to a set. -/
def cutIn (S : PrefixStop) (A : Set Curve) : PrefixStop := ⟨S.hits ∩ S.cut ⁻¹' A, S.cut⟩

theorem cutIn_valid {S : PrefixStop} (hS : S.Valid) {A : Set Curve} (hA : MeasurableSet A) :
    (cutIn S A).Valid := by
  refine ⟨hS.1.inter (hS.2.1 hA), hS.2.1, fun c hc => ⟨(hS.2.2 c hc.1).1, fun d hd => ?_⟩⟩
  obtain ⟨h1, h2⟩ := (hS.2.2 c hc.1).2 d hd
  exact ⟨⟨h1, by show S.cut d ∈ A; rw [h2]; exact hc.2⟩, h2⟩

/-- The stages with an alive cut. -/
def ES (S : PrefixStop) : Set Stage := Gd ∩ {a | aliveHitE S a < a.life}

/-- The time of the alive cut. -/
def Tm (S : PrefixStop) (a : Stage) : ℝ≥0 := (aliveHitE S a).toNNReal

variable {S : PrefixStop}

theorem measurableSet_ES (hS : S.Valid) : MeasurableSet (ES S) := measurableSet_Gd.inter
  (measurableSet_lt (measurable_aliveHitE hS) PathMeasurable.measurable_life)

theorem measurable_Tm (hS : S.Valid) : Measurable (Tm S) :=
  (measurable_aliveHitE hS).ennreal_toNNReal

theorem cutM_eq {a : Stage} (ha : a ∈ Gd) : cutM S a = S.cut a.path := by
  rw [Gd.path ha]; rfl

theorem ES_spec (hS : S.Valid) {a : Stage} (ha : a ∈ ES S) :
    (Tm S a : ℝ≥0∞) < a.life ∧ a.path ∈ S.hits ∧ a.segment (Tm S a) = S.cut a.path ∧
      aliveHitE S a = Tm S a := by
  obtain ⟨t, h1, h2, h3, h4⟩ := attained hS (Gd.gst ha.1) ha.2
  have : Tm S a = t := by unfold Tm; rw [h4, ENNReal.toNNReal_coe]
  rw [this]
  exact ⟨h1, h2, h3, h4⟩

/-- Later alive segments are hit with the same cut. -/
theorem later_hit (hS : S.Valid) {a : Stage} (ha : a ∈ ES S) {u : ℝ≥0} (hu : Tm S a ≤ u) :
    a.segment u ∈ S.hits ∧ S.cut (a.segment u) = S.cut a.path := by
  obtain ⟨h1, h2, h3, -⟩ := ES_spec hS ha
  have hg := Gd.gst ha.1
  refine (hS.2.2 _ h2).2 _ ?_
  rw [← h3]
  exact segment_prefix_mono hg.1 (Lpos hg (zero_le.trans_lt h1)) hu

/-- An alive hit has an earlier alive cut. -/
theorem of_hit (hS : S.Valid) {a : Stage} (ha : a ∈ Gd) {u : ℝ≥0} (hu : (u : ℝ≥0∞) < a.life)
    (hh : a.segment u ∈ S.hits) :
    a ∈ ES S ∧ S.cut (a.segment u) = S.cut a.path ∧ aliveHitE S a ≤ u := by
  have hg := Gd.gst ha
  have hl : 0 < a.life := zero_le.trans_lt hu
  obtain ⟨hpre, hext⟩ := hS.2.2 _ hh
  obtain ⟨hp, hcut⟩ := hext _ (prefix_trans hpre (segment_prefix_path_alive hg.1 (Lpos hg hl) u))
  obtain ⟨v, hv, hve⟩ := hpre
  rw [seg_part hg hl, N1_1.part_part _ (cl_mem a u) hv, ← seg_part hg hl] at hve
  obtain ⟨s, hs, hse⟩ := exists_cl hg hl (mul_nonneg (cl_mem a u).1 hv.1)
    (mul_le_of_le_one_right (cl_mem a u).1 hv.2)
  have hsl : (s : ℝ≥0∞) < a.life := (ENNReal.coe_le_coe.2 hs).trans_lt hu
  have hseg : a.segment s = S.cut a.path := by rw [seg_part hg hl, hse, hve, hcut]
  have hT := aliveHitE_eq_of_cut hS hg.1 hg.2.1 hg.2.2 hsl hp hseg
  refine ⟨⟨ha, ?_⟩, hcut.symm, by rw [hT]; exact ENNReal.coe_le_coe.2 hs⟩
  show aliveHitE S a < a.life
  rw [hT]; exact hsl

theorem ES_of_lt_top {a : Stage} (ha : a ∈ Gd) (h : aliveHitE S a < ⊤) : a ∈ ES S := by
  refine ⟨ha, ?_⟩
  obtain ⟨q, hq⟩ := iInf_lt_iff.1 h
  split_ifs at hq with hqa
  swap
  · exact absurd hq (lt_irrefl _)
  have h1 : aliveHitE S a ≤ ((q : ℝ).toNNReal : ℝ≥0∞) := by
    have hle := iInf_le (fun q : {q : ℚ // 0 < q} => if a ∈ aliveHit S (q : ℝ).toNNReal then
      ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤) q
    rwa [ite_eq_left hqa] at hle
  exact h1.trans_lt hqa.1

/-- The event of an alive cut in `A` no later than `s`, in terms of alive hits up to `s`. -/
def Dset (S : PrefixStop) (A : Set Curve) (s : ℝ≥0) : Set Stage :=
  aliveHit (cutIn S A) s ∪
    ⋃ q : {q : ℚ // (q : ℝ).toNNReal < s}, aliveHit (cutIn S A) (q : ℝ).toNNReal

theorem past_alive (hS : S.Valid) (w : Word) {s t : ℝ≥0} (hst : s ≤ t) :
    PastMeasurable w t (aliveHit S s) := by
  have h : MeasurableSet[N6_3.pastσ w t] {a : Stage | (s : ℝ≥0∞) < a.life} := by
    have hh : MeasurableSet[N6_3.pastσ w t] {a : Stage | (s : ℝ≥0∞) < a.life ∧
        (a.W s, fun i => a.toDrive.left w i s, fun j => a.toDrive.right w j s) ∈
          (univ : Set (ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ)))} := by
      unfold N6_3.pastσ InteractingSLE.killedDrivingSigma
      exact MeasurableSpace.measurableSet_generateFrom ⟨s, hst, univ, MeasurableSet.univ, rfl⟩
    simpa using hh
  exact h.inter (past_hitEv hS w hst)

theorem past_Dset (hS : S.Valid) (w : Word) {A : Set Curve} (hA : MeasurableSet A) {s t : ℝ≥0}
    (hst : s ≤ t) : PastMeasurable w t (Dset S A s) := by
  refine MeasurableSet.union (past_alive (cutIn_valid hS hA) w hst) ?_
  exact MeasurableSet.iUnion fun q => past_alive (cutIn_valid hS hA) w (q.2.le.trans hst)

theorem mem_Dset (hS : S.Valid) {A : Set Curve} {s : ℝ≥0} {a : Stage} (ha : a ∈ Gd) :
    a ∈ Dset S A s ↔ a ∈ ES S ∧ cutM S a ∈ A ∧ aliveHitE S a ≤ s := by
  have hg := Gd.gst ha
  have hmem : ∀ u : ℝ≥0, a ∈ aliveHit (cutIn S A) u ↔
      (u : ℝ≥0∞) < a.life ∧ a.segment u ∈ S.hits ∧ S.cut (a.segment u) ∈ A := fun u =>
    mem_aliveHit hg.1 hg.2.1 hg.2.2 u
  have key : ∀ u : ℝ≥0, u ≤ s → a ∈ aliveHit (cutIn S A) u →
      a ∈ ES S ∧ cutM S a ∈ A ∧ aliveHitE S a ≤ s := by
    intro u hu h
    obtain ⟨h1, h2, h3⟩ := (hmem u).1 h
    obtain ⟨h4, h5, h6⟩ := of_hit hS ha h1 h2
    exact ⟨h4, by rw [cutM_eq ha, ← h5]; exact h3, h6.trans (ENNReal.coe_le_coe.2 hu)⟩
  constructor
  · rintro (h | h)
    · exact key s le_rfl h
    · obtain ⟨q, hq⟩ := mem_iUnion.1 h
      exact key _ q.2.le hq
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨h4, -, -, h7⟩ := ES_spec hS h1
    rw [h7] at h3
    have hle : Tm S a ≤ s := ENNReal.coe_le_coe.1 h3
    have hall : ∀ u : ℝ≥0, Tm S a ≤ u → (u : ℝ≥0∞) < a.life → a ∈ aliveHit (cutIn S A) u := by
      intro u hu hul
      obtain ⟨h8, h9⟩ := later_hit hS h1 hu
      exact (hmem u).2 ⟨hul, h8, by rw [h9, ← cutM_eq ha]; exact h2⟩
    rcases hle.eq_or_lt with h | h
    · refine Or.inl (hall s hle ?_)
      rw [← h]; exact h4
    · refine Or.inr ?_
      obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1
        (show (Tm S a : ℝ≥0∞) < min a.life s from lt_min h4 (ENNReal.coe_lt_coe.2 h))
      exact mem_iUnion.2 ⟨⟨q, ENNReal.coe_lt_coe.1 (hq2.trans_le (min_le_right _ _))⟩,
        hall _ (ENNReal.coe_le_coe.1 hq1.le) (hq2.trans_le (min_le_left _ _))⟩

/-- **The joint law of the cut and the restarted path.** -/
theorem joint_ES {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) (hS : S.Valid)
    (hpos : ∀ a ∈ ES S, 0 < Tm S a) {D : Set (Curve × Curve)} (hD : MeasurableSet D) :
    stageLaw k w {a | a ∈ ES S ∧ (cutM S a, rpathAt w (Tm S) a) ∈ D} =
      ∫⁻ a in ES S, rker k w (Tm S) a (Prod.mk (cutM S a) ⁻¹' D) ∂stageLaw k w := by
  set μ := stageLaw k w with hμ
  have hGd := ae_Gd hk hw
  set B : ℕ → Set Stage := fun n => ES S ∩ {a | aliveHitE S a ≤ ((n : ℝ≥0) : ℝ≥0∞)} with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n =>
    (measurableSet_ES hS).inter (measurableSet_le (measurable_aliveHitE hS) measurable_const)
  have hTB : ∀ n, ∀ a ∈ B n, aliveHitN S n a = Tm S a := fun n a ha => by
    unfold aliveHitN; rw [min_eq_left ha.2]; rfl
  have hBT : ∀ n, ∀ a ∈ B n, 0 < aliveHitN S n a ∧ (aliveHitN S n a : ℝ≥0∞) < a.life :=
    fun n a ha => by
      rw [hTB n a ha]; exact ⟨hpos a ha.1, (ES_spec hS ha.1).1⟩
  have hT : ∀ n : ℕ, ∀ t : ℝ≥0, ∃ D, PastMeasurable w t D ∧
      ∀ᵐ a ∂μ, (aliveHitN S n a ≤ t ↔ a ∈ D) := by
    intro n t
    by_cases hnt : (n : ℝ≥0) ≤ t
    · refine ⟨univ, MeasurableSet.univ, Eventually.of_forall fun a => iff_of_true ?_ trivial⟩
      refine le_trans ?_ hnt
      rw [← ENNReal.coe_le_coe, coe_aliveHitN]
      exact min_le_right _ _
    · refine ⟨Dset S univ t, past_Dset hS w MeasurableSet.univ le_rfl, ?_⟩
      filter_upwards [hGd] with a ha
      rw [mem_Dset hS ha, ← ENNReal.coe_le_coe, coe_aliveHitN, min_le_iff]
      constructor
      · rintro (h | h)
        · exact ⟨ES_of_lt_top ha (h.trans_lt ENNReal.coe_lt_top), trivial, h⟩
        · exact absurd (ENNReal.coe_le_coe.1 h) hnt
      · exact fun h => Or.inl h.2.2
  have hY : ∀ n : ℕ, ∀ A₂ : Set Curve, MeasurableSet A₂ → ∀ t : ℝ≥0, ∃ D, PastMeasurable w t D ∧
      ∀ᵐ a ∂μ, (a ∈ B n ∧ cutM S a ∈ A₂ ∧ aliveHitN S n a ≤ t ↔ a ∈ D) := by
    intro n A₂ hA₂ t
    refine ⟨Dset S A₂ (min t n), past_Dset hS w hA₂ (min_le_left _ _), ?_⟩
    filter_upwards [hGd] with a ha
    rw [mem_Dset hS ha]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1.1, h2, ?_⟩
      rw [hTB n a h1] at h3
      rw [ENNReal.coe_min]
      refine le_min ?_ h1.2
      rw [(ES_spec hS h1.1).2.2.2]; exact ENNReal.coe_le_coe.2 h3
    · rintro ⟨h1, h2, h3⟩
      rw [ENNReal.coe_min] at h3
      have h4 : a ∈ B n := ⟨h1, h3.trans (min_le_right _ _)⟩
      refine ⟨h4, h2, ?_⟩
      rw [hTB n a h4, ← ENNReal.coe_le_coe, ← (ES_spec hS h1).2.2.2]
      exact h3.trans (min_le_left _ _)
  have hjoint : ∀ n, μ {a | a ∈ B n ∧ (cutM S a, rpathAt w (Tm S) a) ∈ D} =
      ∫⁻ a in B n, rker k w (Tm S) a (Prod.mk (cutM S a) ⁻¹' D) ∂μ := by
    intro n
    have hj := stage_strong_markov_joint hk hw (measurable_aliveHitN hS n) (hT n) (hBm n) (hBT n)
      (measurable_cutM hS) (hY n) hD
    have e1 : {a | a ∈ B n ∧ (cutM S a, rpathAt w (Tm S) a) ∈ D} =
        {a | a ∈ B n ∧ (cutM S a, rpathAt w (aliveHitN S n) a) ∈ D} := by
      ext a
      simp only [mem_ofPred_eq]
      refine and_congr_right fun ha => ?_
      rw [rpathAt_congr w (T' := Tm S) (hTB n a ha)]
    rw [e1, hj]
    refine setLIntegral_congr_fun_ae (hBm n) ?_
    filter_upwards [ae_reword hk hw (measurable_aliveHitN hS n) (hBm n) (hBT n)] with a h ha
    rw [h ha, rker_congr k w (T' := Tm S) (hTB n a ha)]
  have hBmono : Monotone B := fun n m hnm a ha =>
    ⟨ha.1, le_trans ha.2 (ENNReal.coe_le_coe.2 (Nat.cast_le.2 hnm))⟩
  have hBU : ⋃ n, B n = ES S := by
    refine Subset.antisymm (iUnion_subset fun n => inter_subset_left) fun a ha => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (Tm S a)
    refine mem_iUnion.2 ⟨n, ha, ?_⟩
    show aliveHitE S a ≤ _
    rw [(ES_spec hS ha).2.2.2]
    exact ENNReal.coe_le_coe.2 hn
  have e2 : {a | a ∈ ES S ∧ (cutM S a, rpathAt w (Tm S) a) ∈ D} =
      ⋃ n, {a | a ∈ B n ∧ (cutM S a, rpathAt w (Tm S) a) ∈ D} := by
    rw [← hBU]
    ext a
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨⟨n, hn⟩, h⟩ => ⟨n, hn, h⟩, fun ⟨n, hn, h⟩ => ⟨⟨n, hn⟩, h⟩⟩
  have hmono2 : Monotone fun n => {a | a ∈ B n ∧ (cutM S a, rpathAt w (Tm S) a) ∈ D} :=
    fun n m hnm a ha => ⟨hBmono hnm ha.1, ha.2⟩
  rw [e2, hmono2.measure_iUnion, ← hBU, setLIntegral_iUnion_of_directed _ hBmono.directed_le]
  exact iSup_congr hjoint

/-- **The lifted future of a complete stage is the restarted path.** -/
theorem lifted_eq (w : Word) {a : Stage} (ha : a ∈ Gd) (hl : a.life = ⊤) {T : Stage → ℝ≥0}
    (hT : 0 < T a) : a.liftedFuture (T a) = rpathAt w T a := by
  have hg := Gd.gst ha
  have hc := Gd.cont ha
  obtain ⟨h1, h2, -⟩ := N6_3.rstage (w := w) (t := T a) hc.1 hc.2 hg.2.2 hg.1 hl
  have hW := N15_3.psi_W (w := w) (t := T a) hl hc.1 hc.2
  have hcW : Continuous (fun s => a.W (T a + s) - a.W (T a)) :=
    (hc.1.comp (continuous_const.add continuous_id)).sub continuous_const
  have hW' : (N61_1.mkStage (N2_1.Ψ w (stSh w (T a) a))).W =
      fun s => a.W (T a + s) - a.W (T a) := hW
  rw [N4_6Lifted.liftedFuture_eq (b := N61_1.mkStage (N2_1.Ψ w (stSh w (T a) a))) hg.1 h1 hc.1
    (by rw [hW']; exact hcW) hg.2.2 (by rw [hW']; simp) hT (by rw [hl]; exact ENNReal.coe_lt_top)
    (by rw [h2, hl]; rfl) (fun s _ => by rw [hW']),
    rpathAt_congr w (T' := fun _ => T a) rfl, rpathAt_eq_rpath w (T a) hc]
  exact PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h1)

end IGBlueprint.Lib.N10_6Fin
