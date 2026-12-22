import IGBlueprint.Lib.N8_4FinTail
import IGBlueprint.Lib.N8_1FinAct
import IGBlueprint.Lib.N8_1FinKey

/-!
# Node 8.4: coupling with a word that has a remote last change

`Cp k w T ν E`: couplings of the chords of `w` with the laws `ν n`, realized off bad sets of small
probability: a chord that lands in finite time is followed by its dilations along the motion `T` of the
marks, and a chord `c` that reaches infinity is the limit of chords `c'` with `E n c c'`. `far_left` is
node 8.3 in this form.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N8_3Fin (pair_coupling ready_lw beyond_pos mem_marks_left Reads lw ready_more cut
  survive commonCut_of_ok ok_congr same_of_path cont_of Ok dilated_miss eq_of_cut)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

def Cp (k : ℝ) (w : Word) (T : ℕ → ℝ ≃o ℝ) (ν : ℕ → Measure Curve) (E : ℕ → Curve → Curve → Prop) :
    Prop :=
  ∃ (J : ℕ → Measure (Curve × Curve)) (B : ℕ → ℕ → Set (Curve × Curve)) (g : ℕ → Curve → Prop),
    (∀ n, (J n).map Prod.fst = chordal k w ∧ (J n).map Prod.snd = ν n) ∧
    (∀ m, Tendsto (fun n => J n (B m n)) atTop (𝓝 0)) ∧ (∀ n, ∀ᵐ c ∂ν n, g n c) ∧
    ∀ᵐ c ∂chordal k w, ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∀ c' : ℕ → Curve,
      (∀ i, g (ns i) (c' i)) → (∀ m, ∀ᶠ i in atTop, (c, c' i) ∉ B m (ns i)) →
      (c.finish ≠ pole → ∃ d : ℕ → ℝ≥0, (∀ i, 0 < d i) ∧ Tendsto (fun i => (d i : ℝ)) atTop (𝓝 1) ∧
        (∀ᶠ i in atTop, c' i = c.map (dilation (d i))) ∧
        ∀ x ∈ w.breaks, c.finish = realPt x → ∀ᶠ i in atTop, T (ns i) x = d i * x) ∧
      (c.finish = pole → Tendsto c' atTop (𝓝 c) ∧ ∀ᶠ i in atTop, E (ns i) c (c' i))

theorem bounded_stage {a : Stage} (hg : a.generated) (hl : a.life ≠ ⊤) : ∃ N : ℝ, ∀ r, ‖a.η r‖ ≤ N := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := a.life.toNNReal)).exists_bound_of_continuousOn
    (N2_5.continuous_eta_of_generated hg).continuousOn
  refine ⟨C, fun r => ?_⟩
  rcases le_total r a.life.toNNReal with h1 | h1
  · exact hC _ ⟨bot_le, h1⟩
  · rw [hg.2.2.1 _ (by rw [← ENNReal.coe_toNNReal hl]; exact ENNReal.coe_le_coe.2 h1)]
    exact hC _ ⟨bot_le, le_rfl⟩

/-- A break of a word is zero or a mark. -/
theorem breaks_spot {w : Word} {x : ℝ} (h : x ∈ w.breaks) :
    x = 0 ∨ ∃ σ, x ∈ N7_3Fin.spots w σ := by
  unfold Word.breaks at h
  rcases Finset.mem_insert.1 h with h | h
  · exact .inl h
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
    rcases List.mem_append.1 hm with hm | hm
    · exact .inr ⟨.left, List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, rfl⟩)⟩
    · exact .inr ⟨.right, List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, rfl⟩)⟩

theorem fac_break {T : ℝ ≃o ℝ} (h0 : T 0 = 0) {w : Word} (hw : w.ordered) {x : ℝ} (h : x ∈ w.breaks) :
    T x = fac w (mvW T w) (realPt x) * x := by
  rcases breaks_spot h with rfl | ⟨σ, h⟩
  · rw [h0, mul_zero]
  · rcases eq_or_ne x 0 with rfl | hx
    · rw [h0, mul_zero]
    · exact (fac_mv h0 hw h hx).symm

/-- **Node 8.3 on curves**, for a last change on the left. -/
theorem far_left {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) {T : ℕ → ℝ ≃o ℝ}
    (hT : ∀ y, Tendsto (T · y) atTop (𝓝 y)) (h0 : ∀ j, T j 0 = 0) (ht : ∀ s, -2 < w.total s)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hb : ∀ n, Beyond (mvW (T n) w) (L n)) :
    Cp k w T (fun n => chordal k ((mvW (T n) w).lastLeft (L n)))
      fun n _ c' => c'.finish = pole ∨ ∃ x : ℝ, x ≤ -L n ∧ c'.finish = realPt x := by
  set v : ℕ → Word := fun n => mvW (T n) w with hv
  obtain ⟨hM, -⟩ := moving_mv (k := k) hw hT h0
  have hd : ∀ x, ¬ SplitAt w v x := by
    rintro x ⟨-, s, i, j, h1, h2, n, h3⟩
    simp only [hv] at h3
    rw [mvW_position (h0 n), mvW_position (h0 n), h1, h2] at h3
    exact h3 rfl
  obtain ⟨ρ, J, hρ, hJ, hcut⟩ := pair_coupling hk hM hd hL hb
  have hr : ∀ n, ((v n).lastLeft (L n)).ready ∧ (lw (v n) (L n)).ready := fun n =>
    ready_lw (hM.2.1 n) (beyond_pos (hb n)) fun m hm => hb n _ (mem_marks_left hm)
  obtain ⟨ε, hε, hεb⟩ := fac_bound hM
  obtain ⟨H, hH, hH1, hH2⟩ := reader hk hw
  choose Hn hHn hHn1 hHn2 using fun n => reader hk (hr n).1
  obtain ⟨G, hG⟩ : ∃ G, Reads k (N6_3.seeded w) G := reader hk (ready_more hw)
  choose Gn hGn using fun n => (reader hk (hr n).2 : ∃ G, Reads k (lw (v n) (L n)) G)
  have hf1 : ∀ n, ∀ᵐ p ∂J n, (H p.1).path = p.1 ∧ N7_3Fin.Facts w (H p.1) := fun n => by
    have := hH2
    rw [← (hJ n).1] at this
    exact ae_of_ae_map measurable_fst.aemeasurable this
  have hf2 : ∀ n, ∀ᵐ p ∂J n, (Hn n p.2).path = p.2 ∧
      N7_3Fin.Facts ((v n).lastLeft (L n)) (Hn n p.2) := fun n => by
    have := hHn2 n
    rw [← (hJ n).2] at this
    exact ae_of_ae_map measurable_snd.aemeasurable this
  -- a radius beyond the marks
  obtain ⟨M, hMb⟩ : ∃ M : ℕ, ∀ m : ℕ, Beyond w ((m + M : ℕ) : ℝ) := by
    have hfin : w.marks.Finite := by
      unfold Word.marks InteractingSLE.forceJumpSet
      exact ((finite_range _).union (finite_range _)).insert 0
    obtain ⟨C, hC⟩ := (hfin.image fun x => |x|).bddAbove
    obtain ⟨M, hM⟩ := exists_nat_gt C
    refine ⟨M, fun m x hx => (hC ⟨x, hx, rfl⟩).trans_lt (hM.trans_le ?_)⟩
    exact_mod_cast Nat.le_add_left _ _
  refine ⟨J, fun i n => match i with
    | 0 => {p | cut (ρ n) (shiftC w (v n) p.1) ≠ cut (ρ n) p.2}
    | m + 1 => {p | ¬ ((H p.1).life = ⊤ → CommonCut ((m + M : ℕ) : ℝ) (L n) (H p.1) (Hn n p.2))},
    fun n c => (Hn n c).path = c ∧ N7_3Fin.Facts ((v n).lastLeft (L n)) (Hn n c), hJ, ?_, hHn2, ?_⟩
  · rintro (_ | m)
    · exact hcut
    refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
    obtain ⟨t, ht0, hev⟩ := survive hk hM ht hL hρ hJ hcut hG (Eventually.of_forall hGn) (hMb m) hδ
    filter_upwards [hev] with n hn
    refine le_trans (measure_mono_ae ?_) hn
    have hg1 : ∀ᵐ p ∂J n, (G p.1).path = p.1 ∧ N7_3Fin.Facts (N6_3.seeded w) (G p.1) := by
      have := hG.2.2
      rw [N6_3.chordal_more hk.1 hw.1, ← (hJ n).1] at this
      exact ae_of_ae_map measurable_fst.aemeasurable this
    have hg2 : ∀ᵐ p ∂J n, (Gn n p.2).path = p.2 ∧
        N7_3Fin.Facts (lw (v n) (L n)) (Gn n p.2) := by
      have := (hGn n).2.2
      rw [lw, N6_3.chordal_more hk.1 (hr n).1.1, ← (hJ n).2] at this
      exact ae_of_ae_map measurable_snd.aemeasurable this
    filter_upwards [hf1 n, hf2 n, hg1, hg2] with p h1 h2 h3 h4 hp hok
    refine hp fun hl => commonCut_of_ok (p := (H p.1, Hn n p.2)) ht0 (lt_add_one _) ?_ hl
    exact ok_congr (same_of_path h1.2 h3.2 (h1.1.trans h3.1.symm))
      (same_of_path h2.2 h4.2 (h2.1.trans h4.1.symm)) (cont_of h1.2) (cont_of h2.2) hok
  · filter_upwards [hH2] with c hc ns hns c' hg hB
    have hpos : ∀ n p, 0 < fac w (v n) p := fun n =>
      fac_pos hw.1 (hM.2.1 n).1 (hM.2.2.2.1 n)
    constructor
    · intro hfin
      have hl : (H c).life ≠ ⊤ := fun h => hfin (by
        rw [← hc.1]; exact StrongMarkov.path_finish' hc.2.gen h)
      obtain ⟨N, hN⟩ := bounded_stage hc.2.gen hl
      refine ⟨fun i => ⟨fac w (v (ns i)) c.finish, (hpos _ _).le⟩, fun i => hpos _ _,
        (fac_tendsto hM.2.2.2.2 c.finish).comp hns, ?_, fun x hx he => .of_forall fun i => ?_⟩
      · filter_upwards [hB 0, (hρ.comp hns).eventually_gt_atTop (2 * |N|),
          (hε.comp hns).eventually (gt_mem_nhds one_pos)] with i h1 h2 h3
        have h4 : cut (ρ (ns i)) (shiftC w (v (ns i)) c) = cut (ρ (ns i)) (c' i) := not_not.1 h1
        have h5 : fac w (v (ns i)) c.finish * |N| < ρ (ns i) := by
          have h6 := (abs_le.1 (hεb (ns i) c.finish)).2
          have h7 : ε (ns i) < 1 := h3
          have h8 : fac w (v (ns i)) c.finish ≤ 2 := by linarith
          exact (mul_le_mul_of_nonneg_right h8 (abs_nonneg N)).trans_lt h2
        have hmiss := dilated_miss hc.2.gen hl (hpos (ns i) c.finish)
          (fun r => (hN r).trans (le_abs_self N)) h5
        rw [hc.1] at hmiss
        exact eq_of_cut hmiss h4
      · show T (ns i) x = fac w (v (ns i)) c.finish * x
        rw [he]
        exact fac_break (h0 _) hw.1 hx
    · intro hfin
      have hl : (H c).life = ⊤ := by
        by_contra hl
        have h1 := N4_3Rep.finish_ofRaw (N1_1.rawOf (N4_3Start.fromTime_continuousOn hc.2.gen))
        rw [← N1_1.ofFun_eq_rawOf] at h1
        have h2 : (H c).path.finish = (H c).fromTime 1 := h1
        rw [hc.1, hfin] at h2
        unfold Stage.fromTime Stage.endPoint at h2
        rw [ite_eq_right (lt_irrefl _), ite_eq_right hl] at h2
        exact OnePoint.coe_ne_infty _ h2.symm
      have h1 : ∀ m : ℕ, ∀ᶠ i in atTop, CommonCut ((m + M : ℕ) : ℝ) (L (ns i)) (H c)
          (Hn (ns i) (c' i)) := fun m => (hB (m + 1)).mono fun i hi => not_not.1 hi hl
      refine ⟨?_, ?_⟩
      · have h2 := tendsto_of_cut hc.2.gen hl (fun i => (hg i).2.gen) h1
        rw [hc.1] at h2
        exact h2.congr fun i => (hg i).1
      · filter_upwards [h1 0] with i hi
        obtain ⟨t, -, -, -, -, h3⟩ := hi
        by_cases h4 : (Hn (ns i) (c' i)).life = ⊤
        · left
          rw [← (hg i).1]
          exact StrongMarkov.path_finish' (hg i).2.gen h4
        · right
          obtain ⟨x, hx, he⟩ := h3 (lt_top_iff_ne_top.2 h4)
          refine ⟨x, hx, ?_⟩
          rw [← (hg i).1, ← he]
          have h5 := N4_3Rep.finish_ofRaw (N1_1.rawOf (N4_3Start.fromTime_continuousOn (hg i).2.gen))
          rw [← N1_1.ofFun_eq_rawOf] at h5
          refine h5.trans ?_
          exact ite_eq_right (lt_irrefl _)

end IGBlueprint.Lib.N8_4Fin
