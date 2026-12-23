import IGBlueprint.S04Path
import IGBlueprint.Lib.N5_2FinR
import IGBlueprint.Lib.N9_2Path
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N7_3FinEnd
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N6_3FinKer
import IGBlueprint.Lib.N4_5StageFacts

/-!
# Node 8.1: a separated mark is only visited at the end

`only_finish`: almost every chord of a ready word that visits a mark different from `0` ends there.
Before the lifetime a visit is a boundary record, the cumulative there exceeds `-2`
(`legal_record`), and node 4.4 forbids the visit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint

theorem crit_le {k : ℝ} (hk : ordinary k) : crit k ≤ -2 := by
  unfold crit; linarith [hk.2]

theorem mem_ray_unique {s s' : Side} {x : ℝ} (h : x ∈ s.ray) (h' : x ∈ s'.ray) : s = s' := by
  cases s <;> cases s' <;> simp_all [Side.ray, Side.sign] <;> linarith

theorem abs_of_ray {s : Side} {x : ℝ} (h : x ∈ s.ray) : |x| = s.sign * x := by
  cases s
  · have : x < 0 := by simpa [Side.ray, Side.sign] using h
    simp [Side.sign, abs_of_neg this]
  · have : 0 < x := by simpa [Side.ray, Side.sign] using h
    simp [Side.sign, abs_of_pos this]

theorem countable_side : Countable Side :=
  Function.Injective.countable (f := fun s : Side => decide (s = .left)) fun a b h => by
    cases a <;> cases b <;> simp_all

/-- One stage: a mark `x ≠ 0` is not visited before the lifetime. -/
theorem ne_before {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ordered) {a : Stage} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun i t => a.toDrive.left w i t) (fun j t => a.toDrive.right w j t) b a.life)
    (hF : N7_3Fin.Facts w a) {s : Side} {x : ℝ} (hs : x ∈ s.ray)
    (h4 : crit k < w.cum s |x| → ∀ t, a.toDrive.swallows x t → a.η t ≠ (x : ℂ))
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) : a.η t ≠ (x : ℂ) := by
  intro he
  have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hs
  have ht0 : 0 < t := by
    refine pos_iff_ne_zero.2 fun h => hx0 ?_
    have h0 := hF.gen.1.1
    rw [h] at he
    exact_mod_cast he.symm.trans h0
  obtain ⟨s', hr⟩ := hF.simple.2.1 t ht0 ht (by rw [he]; simp)
  have hss : s' = s := mem_ray_unique (by simpa [he] using hr.2.1) hs
  subst hss
  have hcum : -2 < w.cum s' |x| := by
    have := N5_2Fin.legal_record hw hF.gen hp ht hr
    simpa [he] using this
  have hn : ¬ a.toDrive.exposed x t := fun hx =>
    N2_9.eta_ne_of_exposed hF.gen hF.frozen.1 hF.zero ht hx he
  obtain ⟨t', htt, hsw⟩ := N5_2Fin.swallow_before hF.frozen.1 hF.zero hs ht.le hn
  rcases htt.lt_or_eq with hlt | rfl
  · obtain ⟨hr', hle⟩ := hF.simple.2.2 s' x hs t' hsw
    have h1 := hr.2.2 t' hlt hr'.1
    rw [he, Complex.ofReal_re, ← abs_of_ray hs, ← abs_of_ray hr'.2.1] at h1
    linarith
  · exact h4 (lt_of_le_of_lt (crit_le hk) hcum) t' hsw he

/-- **The stage as a function of its path.** -/
theorem reader {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) :
    ∃ G : Curve → Stage, Measurable G ∧ (chordal k w).map G = stageLaw k w ∧
      ∀ᵐ c ∂chordal k w, (G c).path = c ∧ N7_3Fin.Facts w (G c) := by
  obtain ⟨G, K, hG, -, hmap, hae⟩ := N7_3Fin.region_law hk hw
  have h2 : (paired k w).map Prod.fst = chordal k w := N15_6.paired_fst hk.1 hw.1
  have h1 : (coupled k w).map Prod.fst = stageLaw k w := N15_6.coupled_fst hk.1 hw.1
  refine ⟨G, hG, ?_, ?_⟩
  · have hm : Measurable fun p : Curve × HField => (G p.1, p.2) :=
      (hG.comp measurable_fst).prodMk measurable_snd
    rw [← h1, ← hmap, ← h2, Measure.map_map hG measurable_fst, Measure.map_map measurable_fst hm]
    rfl
  · rw [← h2]
    filter_upwards [hae] with c hc using ⟨hc.1, hc.2.1⟩

theorem mem_trace_path {a : Stage} (hg : a.generated) {p : Sph} (h : p ∈ a.path.trace)
    (hne : a.path.finish ≠ p) : ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ pt (a.η t) = p := by
  rw [N9_2Path.trace_path hg] at h
  rw [N6_3Fin.path_finish_eq hg] at hne
  obtain ⟨u, hu, rfl⟩ := h
  unfold Stage.fromTime at hne ⊢
  split_ifs at hne ⊢ with h1
  · set t := (u / (1 - u)).toNNReal
    rcases lt_or_ge (t : ℝ≥0∞) a.life with hlt | hge
    · exact ⟨t, hlt, rfl⟩
    · refine absurd ?_ hne
      unfold Stage.endPoint
      rw [ite_eq_right (hge.trans_lt ENNReal.coe_lt_top).ne, hg.2.2.1 t hge]
  · exact absurd rfl hne

/-- **A separated mark is only visited at the end.** -/
theorem only_finish {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) :
    ∀ᵐ c ∂chordal k w, ∀ s, ∀ x ∈ w.sites s, x ∈ s.ray → realPt x ∈ c.trace →
      c.finish = realPt x := by
  have h4 : ∀ᵐ a ∂stageLaw k w, ∀ s, ∀ i : Fin (w.atSide s).length,
      ((w.atSide s).get i).1 ∈ s.ray → crit k < w.cum s |((w.atSide s).get i).1| →
      ∀ t, a.toDrive.swallows ((w.atSide s).get i).1 t →
        a.η t ≠ (((w.atSide s).get i).1 : ℂ) := by
    have := countable_side
    rw [ae_all_iff]; intro s
    rw [ae_all_iff]; intro i
    by_cases h1 : ((w.atSide s).get i).1 ∈ s.ray
    · by_cases h2 : crit k < w.cum s |((w.atSide s).get i).1|
      · filter_upwards [n4_4 k w s _ hk hw ⟨_, List.mem_iff_get.2 ⟨i, rfl⟩⟩ h1 h2] with a ha _ _
          using ha
      · exact ae_of_all _ fun a _ h => absurd h h2
    · exact ae_of_all _ fun a h => absurd h h1
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, -, -⟩ : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (n2_3.1 k hk.1 w hw.1).1.exists
  have hR : Runs k w e.law X := ⟨hXm, ⟨F, B, hSC.1, hSC.2.1.1⟩, hfg⟩
  have hlaw : e.law.map X = stageLaw k w :=
    (N2_3.isStageLaw_unique hk.1 hw.1 (N2_6.isStageLaw_stageLaw hk.1 hw.1)
      ⟨e, X, hR, hXm.aemeasurable, rfl⟩).symm
  have hF := N4_5StageFacts.ae_stageFacts hk hw hSC hXm hfg
  rw [← hlaw] at hF h4
  have hp := N61_1.aemeasurable_path_of (N2_6.isStageLaw_stageLaw hk.1 hw.1)
  have hp' : AEMeasurable Stage.path (e.law.map X) := hlaw ▸ hp
  rw [chordal, ← hlaw, AEMeasurable.map_map_of_aemeasurable hp' hXm.aemeasurable,
    ae_map_iff (hp'.comp_measurable hXm)]
  · filter_upwards [ae_of_ae_map hXm.aemeasurable hF, ae_of_ae_map hXm.aemeasurable h4,
      hSC.2.1.1.2.2.2.2] with ω h1 h2 hp s x hx hs hm
    by_contra hne
    obtain ⟨t, ht, he⟩ := mem_trace_path h1.2.1 hm hne
    obtain ⟨b, hb⟩ := hx
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hb
    have hi1 : ((w.atSide s).get i).1 = x := by rw [hi]
    refine ne_before hk hw.1 hp ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1⟩ hs ?_ ht
      (N9_2Path.pt_injective he)
    have := h2 s i
    rw [hi1] at this
    exact this hs
  · have hside := countable_side
    have hset : {c : Curve | ∀ s, ∀ x ∈ w.sites s, x ∈ s.ray → realPt x ∈ c.trace →
        c.finish = realPt x} = ⋂ s, ⋂ i : Fin (w.atSide s).length,
          {c : Curve | ((w.atSide s).get i).1 ∈ s.ray → realPt ((w.atSide s).get i).1 ∈ c.trace →
            c.finish = realPt ((w.atSide s).get i).1} := by
      ext c
      simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun h s i => h s _ ⟨_, List.mem_iff_get.2 ⟨i, rfl⟩⟩, fun h s x hx => ?_⟩
      obtain ⟨b, hb⟩ := hx
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 hb
      have hi1 : ((w.atSide s).get i).1 = x := by rw [hi]
      have h3 := h s i
      rwa [hi1] at h3
    show MeasurableSet {c : Curve | _}
    rw [hset]
    refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun i => ?_
    refine (MeasurableSet.const _).imp ((N17_2Ends.isClosed_mem_trace _).measurableSet.imp ?_)
    exact (isClosed_singleton.preimage N17_2Ends.continuous_finish).measurableSet

end IGBlueprint.Lib.N8_1Fin
