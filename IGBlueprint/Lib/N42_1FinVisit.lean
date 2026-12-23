import IGBlueprint.Lib.N42_1FinZero
import IGBlueprint.Lib.N7_2FinLife
import IGBlueprint.Lib.N2_8Transfer
import IGBlueprint.Lib.N15_2
import IGBlueprint.Lib.N4_4
import IGBlueprint.Lib.N5_1Full
import IGBlueprint.Lib.N9_2Path

/-!
# Node 42.1: the real points of a strand

`StrandOK k v a`: the stage `a` of the word `v` is regular, has a positive lifetime, and up to and
including its lifetime it only meets real points that are no marks and where `v` reads less than
`avoid k`. `ae_strand`: this holds for almost every stage of a ready word whose readings exceed
`crit k` (from 2.8, 4.4 and 5.1).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N6_4Fin

/-- Regular, and no forbidden real point. -/
structure StrandOK (k : ℝ) (v : Word) (a : Stage) : Prop where
  reg : Reg v a
  pos : 0 < a.life
  visit : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) ≤ a.life → ∀ s : Side, ∀ x ∈ s.ray, a.η t = (x : ℂ) →
    x ∉ v.sites s ∧ v.cum s |x| < avoid k

theorem mem_segment {v : Word} {a : Stage} (h : Reg v a) (t : ℝ≥0) {r : ℝ≥0} (hr : r ≤ t) :
    pt (a.η r) ∈ (a.segment t).trace := by
  obtain ⟨R, hR, hRu⟩ := h.segment_eq t
  rw [hR, N19_2.trace_ofRaw]
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t) with h0 | h0
  · have h1 : r = 0 := le_antisymm (hr.trans h0.symm.le) bot_le
    exact ⟨0, by rw [hRu, h1]; simp⟩
  · have ht : (0 : ℝ) < t := h0
    refine ⟨⟨r / t, div_nonneg r.2 t.2, (div_le_one ht).2 hr⟩, ?_⟩
    rw [hRu]
    congr 2
    show ((t : ℝ) * (r / t)).toNNReal = r
    rw [mul_div_cancel₀ _ ht.ne', Real.toNNReal_coe]

theorem mem_path {a : Stage} (hg : a.generated) (t : ℝ≥0) : pt (a.η t) ∈ a.path.trace := by
  rw [N9_2Path.trace_path hg]
  have h1 : (0 : ℝ) < 1 + t := by positivity
  have h2 : (t : ℝ) / (1 + t) < 1 := (div_lt_one h1).2 (by linarith)
  refine ⟨t / (1 + t), ⟨by positivity, h2.le⟩, ?_⟩
  unfold Stage.fromTime
  rw [ite_eq_left h2]
  congr 2
  have h3 : (t : ℝ) / (1 + t) / (1 - t / (1 + t)) = t := by
    field_simp
    ring
  rw [h3, Real.toNNReal_coe]

/-- A real point met by a regular stage is swallowed at that time. -/
theorem Reg.swallow {v : Word} {a : Stage} (h : Reg v a) {t : ℝ≥0} (ht0 : 0 < t)
    (ht : (t : ℝ≥0∞) ≤ a.life) {s : Side} {x : ℝ} (hx : x ∈ s.ray) (he : a.η t = (x : ℂ)) :
    a.toDrive.swallows x t := by
  obtain ⟨W, rfl, -, -, h2, -⟩ := h.alive ht0 ht
  have hdead : ¬ a.toDrive.exposed x t := fun h1 => h2 x h1 (by
    have h3 := mem_segment h t le_rfl
    rw [he] at h3
    exact h3)
  have hW : Continuous a.W := h.fr.1
  obtain ⟨r, hr⟩ : ∃ r, a.toDrive.swallows x r := by
    have hx' : 0 < s.sign * x := hx
    cases s
    · have h3 : 0 < -x := by simpa [Side.sign] using hx'
      obtain ⟨r, h4, h5, h6, h7⟩ := N2_6.exists_swallows_of_not_exposed (N15_2.negDrive a.toDrive)
        hW.neg (x := -x) (by show -a.W 0 < -x; rw [h.zero, neg_zero]; exact h3) (T := t)
        (fun h4 => hdead ((N15_2.exposed_negDrive _ _ _).1 h4)) ht
      exact ⟨r, h4, h5, fun h8 => h6 ((N15_2.exposed_negDrive _ _ _).2 h8),
        fun q hq => (N15_2.exposed_negDrive _ _ _).1 (h7 q hq)⟩
    · have h3 : 0 < x := by simpa [Side.sign] using hx'
      exact N2_6.exists_swallows_of_not_exposed a.toDrive hW (by rw [h.zero]; exact h3) hdead ht
  have hrt : r ≤ t := by
    by_contra h4
    exact hdead (hr.2.2.2 t (not_le.1 h4))
  rcases hrt.eq_or_lt with h4 | h4
  · rwa [h4] at hr
  · exfalso
    have h5 := N2_8.swallow_record h.gen.1 hW h.zero h.inj hx hr
    have him : (a.η t).im = 0 := by rw [he, Complex.ofReal_im]
    obtain ⟨s', h6⟩ := N2_8.exists_record h.gen.1 hW h.zero h.inj ht0 ht him
    have h7 := h6.2.1
    rw [he, Complex.ofReal_re] at h7
    obtain rfl := side_unique hx h7
    have h8 := h6.2.2 r h4 h5.1.1
    rw [he, Complex.ofReal_re, ← abs_ray hx, ← abs_ray h5.1.2.1] at h8
    exact absurd h5.2 (not_le.2 h8)

/-- Injectivity up to the lifetime on almost every stage. -/
theorem ae_inj {k : ℝ} {w : Word} (hk : flowing k) (hw : w.ready) :
    ∀ᵐ a ∂stageLaw k w, InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life} := by
  obtain ⟨e, X, hR, hXa, hlaw⟩ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw.1)
  have hinj := N2_8.ae_inj_of_runs hk.1 hk.2 hw.1 hR
  have hXm : Measurable X := hR.1
  obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hR
  have hgood : ∀ᵐ ω ∂e.law, X ω ∈ N2_8Transfer.G8 := by
    filter_upwards [hae, hinj, hE.2.2.2.2] with ω hω hi hp
    exact N2_8Transfer.mem_G8 hω.1 hω.2 hp.1 hi
  have hmap : ∀ᵐ a ∂e.law.map X, a ∈ N2_8Transfer.G8 :=
    (ae_map_iff hXm.aemeasurable N2_8Transfer.measurableSet_G8).2 hgood
  rw [← hlaw]
  filter_upwards [hmap] with a ha
  exact N2_8Transfer.injOn_of_injCond (of_decide_eq_true ha.2.2.1) ha.2.2.2.2.2.2

/-- The lifetime of almost every stage of a ready word is positive. -/
theorem ae_life {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ready) :
    ∀ᵐ a ∂stageLaw k w, 0 < a.life := by
  obtain ⟨e, X, hR, hXa, hlaw⟩ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw.1)
  have hXm : Measurable X := hR.1
  obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hR
  rw [← hlaw]
  refine (ae_map_iff hXm.aemeasurable (measurableSet_lt measurable_const PathMeasurable.measurable_life)).2 ?_
  filter_upwards [hE.2.2.2.2] with ω hp
  exact N6_2Runs.life_pos hp hw.2

theorem strand_of {k : ℝ} {v : Word} (hv : v.ordered) {a : Stage} (h : Reg v a) (hl : 0 < a.life)
    (h1 : ∀ s : Side, ∀ m ∈ v.atSide s, m.1 ∈ s.ray → ∀ t, a.toDrive.swallows m.1 t → a.η t ≠ (m.1 : ℂ))
    (h2 : ∀ (s : Side) (p q : ℚ), (∃ r, OpenReading v s (Ioo (p : ℝ) q) r ∧ avoid k ≤ r) →
      Disjoint a.path.realTrace (Ioo (p : ℝ) q)) : StrandOK k v a := by
  refine ⟨h, hl, fun t ht0 ht s x hx he => ?_⟩
  have hns : x ∉ v.sites s := by
    rintro ⟨b, hb⟩
    exact h1 s (x, b) hb hx t (h.swallow ht0 ht hx he) he
  refine ⟨hns, not_le.1 fun hr => ?_⟩
  have hm : x ∉ v.marks := fun hm => by
    obtain ⟨m, h3, h4⟩ := mark_side hv hx hm
    exact hns ⟨m.2, by rw [← h4]; exact h3⟩
  have h3 : ∀ᶠ z in 𝓝 x, z ∈ s.ray ∧ z ∉ v.marks ∧ v.cum s |z| = v.cum s |x| := by
    have h4 : ∀ᶠ z in 𝓝 x, z ∈ s.ray :=
      (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hx
    have h5 : ∀ᶠ z in 𝓝 x, z ∉ v.marks :=
      (N7_1H.finite_marks v).isClosed.isOpen_compl.mem_nhds hm
    filter_upwards [h4, h5, heights_near 1 v hm] with z h6 h7 h8
    exact ⟨h6, h7, by rw [cum_heights one_pos hv h6 h7, cum_heights one_pos hv hx hm, h8]⟩
  obtain ⟨l, u, ⟨hl', hu'⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 h3
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hl'
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hu'
  have hsub : Ioo (p : ℝ) q ⊆ Ioo l u := Ioo_subset_Ioo hp1.le hq2.le
  have h4 := h2 s p q ⟨v.cum s |x|, ⟨isOpen_Ioo, isConnected_Ioo (hp2.trans hq1),
    fun z hz => (hlu (hsub hz)).1, fun z hz => (hlu (hsub hz)).2.2⟩, hr⟩
  have h5 : x ∈ a.path.realTrace := by
    show pt ((x : ℝ) : ℂ) ∈ a.path.trace
    rw [← he]
    exact mem_path h.gen t
  exact disjoint_left.1 h4 h5 ⟨hp2, hq1⟩

/-- **Almost every stage of a word with readings above `crit k`.** -/
theorem ae_strand {k : ℝ} (hk : flowing k) {v : Word} (hw : v.ready)
    (hc : ∀ s : Side, ∀ x ∈ s.ray, crit k < v.cum s |x|) : ∀ᵐ a ∂stageLaw k v, StrandOK k v a := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have h1 : ∀ᵐ a ∂stageLaw k v, ∀ s : Side, ∀ m ∈ v.atSide s, m.1 ∈ s.ray →
      ∀ t, a.toDrive.swallows m.1 t → a.η t ≠ (m.1 : ℂ) := by
    have key : ∀ s : Side, ∀ᵐ a ∂stageLaw k v, ∀ m ∈ v.atSide s, m.1 ∈ s.ray →
        ∀ t, a.toDrive.swallows m.1 t → a.η t ≠ (m.1 : ℂ) := by
      intro s
      have h2 : ∀ m : {m // m ∈ v.atSide s}, ∀ᵐ a ∂stageLaw k v, m.1.1 ∈ s.ray →
          ∀ t, a.toDrive.swallows m.1.1 t → a.η t ≠ (m.1.1 : ℂ) := by
        rintro ⟨m, hm⟩
        by_cases h : m.1 ∈ s.ray
        · filter_upwards [N4_4.n4_4 k v s m.1 hk' hw ⟨m.2, hm⟩ h (hc s _ h)] with a ha _
          exact ha
        · exact .of_forall fun a h' => absurd h' h
      have : Countable {m // m ∈ v.atSide s} := (List.finite_toSet (v.atSide s)).to_subtype.to_countable
      filter_upwards [ae_all_iff.2 h2] with a ha m hm
      exact ha ⟨m, hm⟩
    filter_upwards [key .left, key .right] with a h2 h3 s
    cases s
    · exact h2
    · exact h3
  have h2 : ∀ᵐ a ∂stageLaw k v, ∀ (s : Side) (p q : ℚ),
      (∃ r, OpenReading v s (Ioo (p : ℝ) q) r ∧ avoid k ≤ r) →
        Disjoint a.path.realTrace (Ioo (p : ℝ) q) := by
    have key : ∀ (s : Side) (p q : ℚ), ∀ᵐ a ∂stageLaw k v,
      (∃ r, OpenReading v s (Ioo (p : ℝ) q) r ∧ avoid k ≤ r) →
        Disjoint a.path.realTrace (Ioo (p : ℝ) q) := by
      intro s p q
      by_cases h : ∃ r, OpenReading v s (Ioo (p : ℝ) q) r ∧ avoid k ≤ r
      · obtain ⟨r, hr, hr'⟩ := h
        have h3 := N5_1Full.n5_1_full k v s _ r hk' hw hr hr'
        have hp : AEMeasurable Stage.path (stageLaw k v) := PathMeasurable.aemeasurable_path hk.1 hw.1
        filter_upwards [ae_of_ae_map hp h3] with a ha _
        exact ha
      · exact .of_forall fun a h' => absurd h' h
    have h3 : ∀ s : Side, ∀ᵐ a ∂stageLaw k v, ∀ (p q : ℚ),
      (∃ r, OpenReading v s (Ioo (p : ℝ) q) r ∧ avoid k ≤ r) →
        Disjoint a.path.realTrace (Ioo (p : ℝ) q) := fun s =>
      ae_all_iff.2 fun p => ae_all_iff.2 fun q => key s p q
    filter_upwards [h3 .left, h3 .right] with a h4 h5 s
    cases s
    · exact h4
    · exact h5
  filter_upwards [N7_2Fin.ae_facts hk' hw, ae_inj hk hw, ae_life hk.1 hw, h1, h2] with a h3 h4 h5 h6 h7
  exact strand_of hw.1 ⟨h3.1, h3.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h4⟩ h5 h6 h7

end IGBlueprint.Lib.N42_1Fin
