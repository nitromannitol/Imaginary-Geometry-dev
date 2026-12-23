import IGBlueprint.Lib.N38_2FinDefs
import IGBlueprint.Lib.N61_1After

/-!
# Node 38.2: the arc does not land in a given null set

`exists_boxes_ready`, `ae_before_ready`: `N61_1.exists_boxes_radius` and `N61_1.ae_before_radius` for a word which is legal
only at the start (the word of the arc reaches the threshold on the far ray). `arc_marks`: the arc misses its marks.
`landStep`: the landing of the arc is a skip landing, so it misses a null set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N38_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N61_1 IGBlueprint.Lib.N2_9
open IGBlueprint.Lib.N19_1Cor (arcW arc_reads dual_flow frame_ae)
open IGBlueprint.Lib.N19_1Rep (arm farS)
open IGBlueprint.Lib.N17_1Fin (land_of)

attribute [-instance] curveTopology

/-- **Boxes of every small radius** about the nonzero marks of a word with a legal start. -/
theorem exists_boxes_ready {w : Word} (ho : w.ordered) (h2 : ∀ s, -2 < w.cum s 0) :
    ∃ d > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ d → ∃ (L : Boxes) (ε : ℝ), L.union = nearMarks w ρ ∧
      0 < ε ∧ ∀ k : ℝ, |k - 1| < ε → ∃ δ, L.comparison w (wdil k w) δ := by
  obtain ⟨d, hd, hsep⟩ := exists_sep (markSet w)
  obtain ⟨M, hM, hbd⟩ := exists_bound (markSet w)
  refine ⟨d / 3, by positivity, fun ρ hρ hρd => ?_⟩
  set l : List ℝ := ((markSet w).erase 0).toList with hl
  have hc : ∀ i : Fin l.length, l.get i ∈ markSet w ∧ l.get i ≠ 0 := fun i => by
    have := Finset.mem_toList.1 (List.mem_iff_get.2 ⟨i, rfl⟩)
    exact ⟨Finset.mem_of_mem_erase this, Finset.ne_of_mem_erase this⟩
  have hinj : ∀ i j : Fin l.length, i ≠ j → l.get i ≠ l.get j := fun i j h e =>
    h ((Finset.nodup_toList _).get_inj_iff.1 e)
  have h0 : (0 : ℝ) ∈ markSet w := Finset.mem_insert_self _ _
  have hcd : ∀ i : Fin l.length, d ≤ |l.get i| := fun i => by
    have := hsep _ (hc i).1 0 h0 (hc i).2
    rwa [sub_zero] at this
  refine ⟨⟨l.length, fun i => l.get i, fun _ => ρ⟩, min (1 / 2) (ρ / (4 * M)), ?_,
    lt_min (by norm_num) (by positivity), fun k hk => ⟨1 / 4, ?_⟩⟩
  · ext p
    constructor
    · rintro ⟨hp, hpp, i, hi⟩
      exact ⟨hp, hpp, l.get i, mem_markSet.1 (hc i).1, (hc i).2, hi⟩
    · rintro ⟨hp, hpp, m, hm, hm0, hmp⟩
      have hmem : m ∈ l := Finset.mem_toList.2 (Finset.mem_erase.2 ⟨hm0, mem_markSet.2 hm⟩)
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 hmem
      refine ⟨hp, hpp, i, ?_⟩
      show ‖value p - ((l.get i : ℝ) : ℂ)‖ ≤ ρ
      rw [hi]
      exact hmp
  have hk1 : |k - 1| ≤ ρ / (4 * M) := hk.le.trans (min_le_right _ _)
  have hk0 : 0 < k := by
    have := hk.trans_le (min_le_left _ _)
    rw [abs_lt] at this
    linarith [this.1]
  have hsmall : ∀ m ∈ w.marks, |k - 1| * |m| ≤ ρ / 4 := fun m hm => by
    calc |k - 1| * |m| ≤ ρ / (4 * M) * M :=
          mul_le_mul hk1 (hbd m (mem_markSet.2 hm)) (abs_nonneg _) (by positivity)
      _ = ρ / 4 := by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hM.ne']
  have hready : w.ready := ready_of ho h2
  have hready' : (wdil k w).ready := ready_of (ordered_wdil hk0 ho) fun s => by
    rw [cum_wdil_zero hk0]
    exact h2 s
  refine ⟨⟨fun i => ⟨hρ, show ρ < |l.get i| by linarith [hcd i]⟩,
    fun i j hij => ?_⟩, by norm_num,
    by norm_num, hready, hready', ?_, ?_, fun s => (cum_wdil_zero hk0 w s).symm, ?_⟩
  · show ρ + ρ < |l.get i - l.get j|
    have := hsep _ (hc i).1 _ (hc j).1 (hinj i j hij)
    linarith
  · intro x hx i hxi
    change |x - l.get i| ≤ ρ at hxi
    change |x - l.get i| ≤ 1 / 4 * ρ
    by_cases hxe : x = l.get i
    · rw [hxe, sub_self, abs_zero]
      linarith
    · have := hsep _ (mem_markSet.2 hx) _ (hc i).1 hxe
      linarith
  · intro x hx i hxi
    change |x - l.get i| ≤ ρ at hxi
    change |x - l.get i| ≤ 1 / 4 * ρ
    obtain ⟨m, hm, rfl⟩ := mem_marks_wdil hx
    have hkm := abs_dil_sub k m
    have hs := hsmall m hm
    by_cases hme : m = l.get i
    · rw [← hme]
      linarith
    · have h1 := hsep _ (mem_markSet.2 hm) _ (hc i).1 hme
      have h2 := abs_sub_le m (k * m) (l.get i)
      rw [abs_sub_comm m (k * m)] at h2
      linarith
  · intro s x hx hxU
    rw [cum_eq, cum_wdil]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨hpm, hps⟩ := entry_props ho hp
    by_cases hiff : (|p.1| ≤ |x| ↔ |k * p.1| ≤ |x|)
    · exact if_congr hiff rfl rfl
    · exfalso
      have hp0 : p.1 ≠ 0 := by
        intro h0
        apply hiff
        rw [h0, mul_zero]
      have hb := abs_sub_le_of_not_iff hk0 hiff
      have hs := hsmall _ hpm
      have hxp := abs_sub_of_sign (show 0 < s.sign * x from hx).le hps
      have hmem : p.1 ∈ l := Finset.mem_toList.2
        (Finset.mem_erase.2 ⟨hp0, mem_markSet.2 hpm⟩)
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 hmem
      refine hxU (realPt_mem_union (L := ⟨l.length, fun i => l.get i, fun _ => ρ⟩) i ?_)
      change |x - l.get i| ≤ ρ
      rw [hi, hxp]
      linarith

/-- **Landings before the half-balls of a small radius** miss a given null set. -/
theorem ae_before_ready {q : ℝ} {w : Word} (hq : 0 < q) (ho : w.ordered) (h2 : ∀ s, -2 < w.cum s 0) :
    ∃ d > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ d → ∀ N : Set ℝ, volume N = 0 →
      ∀ᵐ A ∂chordal q w, ∀ s t x, skips A s t x →
        t ≤ A.firstTime (nearMarks w ρ) → x ∉ N := by
  obtain ⟨d, hd, hB⟩ := exists_boxes_ready ho h2
  refine ⟨d, hd, fun ρ hρ hρd N hN => ?_⟩
  obtain ⟨L, ε, hU, hε, hL⟩ := hB ρ hρ hρd
  have h0 : ∀ᵐ A ∂((chordal q w).map fun c => c.through L.union),
      ∀ s t x, skips A s t x → x ∉ N := stopped_jumpNull hq ho L hε hL hN
  have h1 := ae_of_ae_map (measurable_through (isClosed_union L)).aemeasurable h0
  filter_upwards [h1] with A hA s t x hs ht hx
  rw [← hU] at ht
  obtain ⟨t', ht'⟩ := skips_through_of_skips hs ht
  exact hA s t' x ht' hx

/-- **The chord of the arc misses its own marks.** -/
theorem arc_marks {K : ℝ} {w : Word} {x : ℝ} (hK : 4 < K) (hw : w.filling K) (hx : 0 < x) :
    ∀ᵐ c ∂chordal (dual K) (arcW K w x), ∀ m ∈ (arcW K w x).marks, m ≠ 0 → realPt m ∉ c.trace := by
  have hk := dual_flow hK
  obtain ⟨r1, r2, r3, -⟩ := arc_reads hK hw hx
  have ho : (arcW K w x).ordered := N5_2.word_ordered _ _ _ _
  have hck : crit (dual K) < -2 := by have := hk.2; unfold crit; linarith
  have key : ∀ᵐ a ∂stageLaw (dual K) (arcW K w x), N42_1Fin.StrandOK (dual K) (arcW K w x) a := by
    refine N42_1Fin.ae_strand hk (N5_2Fin.ready_of_cum ho fun s => ?_) fun s y hy => ?_
    · cases s
      · exact r2
      · exact r1 0 le_rfl
    · cases s
      · exact r3 _ (abs_nonneg _)
      · exact hck.trans (r1 _ (abs_nonneg _))
  have hvis : ∀ {v : Word} {a : Stage}, N42_1Fin.StrandOK (dual K) v a → ∀ {y : ℝ}, y ≠ 0 → realPt y ∈ a.path.trace →
      ∃ s : Side, y ∈ s.ray ∧ y ∉ v.sites s ∧ v.cum s |y| < avoid (dual K) := by
    intro v a ha y hy hm
    rw [N9_2Path.trace_path ha.reg.gen] at hm
    obtain ⟨u, hu, he⟩ := hm
    have h1 : ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life ∧ a.η t = (y : ℂ) := by
      have h2 : ∀ t : ℝ≥0, a.η t = (y : ℂ) → ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life ∧ a.η t = (y : ℂ) := by
        intro t ht
        rcases le_total (t : ℝ≥0∞) a.life with h3 | h3
        · exact ⟨t, h3, ht⟩
        · have h4 : a.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h3
          exact ⟨a.life.toNNReal, (ENNReal.coe_toNNReal h4).le, by rw [← ha.reg.gen.2.2.1 t h3]; exact ht⟩
      unfold Stage.fromTime Stage.endPoint at he
      split_ifs at he with h1 h2'
      · exact h2 _ (OnePoint.coe_injective he)
      · exact absurd he.symm (OnePoint.coe_ne_infty _)
      · exact h2 _ (OnePoint.coe_injective he)
    obtain ⟨t, ht, hty⟩ := h1
    have h0 : 0 < t := by
      refine pos_iff_ne_zero.2 fun h0 => hy ?_
      rw [h0, show a.η 0 = 0 by simpa [ha.reg.zero] using ha.reg.gen.1.1] at hty
      exact_mod_cast hty.symm
    rcases lt_or_gt_of_ne hy with h | h
    · have hr : y ∈ Side.left.ray := by show 0 < -1 * y; linarith
      exact ⟨.left, hr, ha.visit t h0 ht .left y hr hty⟩
    · have hr : y ∈ Side.right.ray := by show 0 < 1 * y; linarith
      exact ⟨.right, hr, ha.visit t h0 ht .right y hr hty⟩
  have tr : ∀ v : Word, v.ordered → ∀ {p : Curve → Prop}, (∀ᵐ a ∂stageLaw (dual K) v, p a.path) →
      ∀ᵐ c ∂chordal (dual K) v, p c := fun v hv p h => by
    have hp : AEMeasurable Stage.path (stageLaw (dual K) v) := PathMeasurable.aemeasurable_path hk.1 hv
    obtain ⟨e, X, hstd, hR, hlaw⟩ := ExtMillerWu.exists_std_run hk.1 hv
    have hP : IsProbabilityMeasure e.law := by obtain ⟨F, B, hE⟩ := hR.2.1; exact hE.1
    have hXa : AEMeasurable X e.law := hR.1.aemeasurable
    rw [← hlaw] at hp h
    have h1 : chordal (dual K) v = e.law.map (fun ω => (X ω).path) := by
      show (stageLaw (dual K) v).map Stage.path = _
      rw [← hlaw, AEMeasurable.map_map_of_aemeasurable hp hXa]; rfl
    rw [h1]
    exact frame_ae (hp.comp_aemeasurable hXa) (ae_of_ae_map hXa h)
  refine tr _ ho ?_
  filter_upwards [key] with a ha m hm hm0 hmt
  obtain ⟨s, h1, h2, -⟩ := hvis ha hm0 hmt
  obtain ⟨p, h3, h4⟩ := N42_1Fin.mark_side ho h1 hm
  exact h2 ⟨p.2, by rw [← h4]; exact h3⟩

/-- A curve that misses the marks misses small half-balls about them. -/
theorem miss_near {w : Word} {c : Curve} (h : ∀ m ∈ w.marks, m ≠ 0 → realPt m ∉ c.trace) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Disjoint c.trace (nearMarks w ρ) := by
  have hcl : IsClosed (pt ⁻¹' c.trace) :=
    (N9_8.isClosed_trace c).preimage OnePoint.continuous_coe
  have h1 : ∀ m ∈ markSet w, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), m ≠ 0 → Disjoint (Metric.closedBall (m : ℂ) ρ) (pt ⁻¹' c.trace) := by
    intro m hm
    by_cases hm0 : m = 0
    · exact Eventually.of_forall fun _ h => absurd hm0 h
    have h2 : (pt ⁻¹' c.trace)ᶜ ∈ 𝓝 (m : ℂ) := hcl.isOpen_compl.mem_nhds (h m (mem_markSet.1 hm) hm0)
    obtain ⟨r, hr, h3⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h2
    filter_upwards [Ioc_mem_nhdsGT hr] with ρ hρ _
    exact disjoint_left.2 fun z hz hz' => h3 (Metric.closedBall_subset_closedBall hρ.2 hz) hz'
  filter_upwards [(Finset.eventually_all (markSet w)).2 h1] with ρ hρ
  refine disjoint_left.2 ?_
  rintro p hp ⟨-, hpp, m, hm, hm0, hle⟩
  have e : pt (value p) = p := N4_5.pt_value' hpp
  exact disjoint_left.1 (hρ m (mem_markSet.2 hm) hm0) (mem_closedBall_iff_norm.2 hle)
    (show pt (value p) ∈ c.trace by rw [e]; exact hp)

theorem before_all {q : ℝ} {v : Word} (hq : 0 < q) (ho : v.ordered) (h2 : ∀ s, -2 < v.cum s 0) {N : Set ℝ}
    (hN : volume N = 0) : ∃ d > 0, ∀ᵐ c ∂chordal q v, ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ d → ∀ s t x, skips c s t x →
      t ≤ c.firstTime (nearMarks v (1 / ((n : ℝ) + 1))) → x ∉ N := by
  obtain ⟨d, hd, hB⟩ := ae_before_ready hq ho h2
  refine ⟨d, hd, ae_all_iff.2 fun n => ?_⟩
  by_cases hn : 1 / ((n : ℝ) + 1) ≤ d
  · filter_upwards [hB _ (by positivity) hn N hN] with c hc _
    exact hc
  · exact Eventually.of_forall fun c h => absurd h hn

/-- A landing of the arm is a skip landing before the small half-balls. -/
theorem land_miss {v : Word} {c : Curve} {N : Set ℝ} {d : ℝ} (hd : 0 < d)
    (h2 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ d → ∀ s t x, skips c s t x →
      t ≤ c.firstTime (nearMarks v (1 / ((n : ℝ) + 1))) → x ∉ N)
    (h3 : ∀ m ∈ v.marks, m ≠ 0 → realPt m ∉ c.trace) (h4 : landed (arm c)) (y : ℝ) (hy : y ∈ N)
    (he : (arm c).finish = realPt y) : False := by
  obtain ⟨y', hy', hf, hL⟩ := land_of h4
  obtain rfl := N9_8.realPt_injective (he.symm.trans hf)
  have h5 : skips (arm c) .left 1 y := by
    refine ⟨⟨one_pos, le_rfl⟩, hf, ?_, 0, ?_, fun z hz => ?_⟩
    · show 0 < -1 * y; linarith
    · show 0 < -1 * y; linarith
    · rcases hL.range hz with h | ⟨x, hx, h⟩
      · exact absurd h (N7_3Fin.realPt_not_half z)
      · obtain rfl := N9_8.realPt_injective h
        have : 0 ≤ x := hx
        show -1 * x ≤ 0; linarith
  obtain ⟨t, ht⟩ := exists_skips_of_through ⟨1, h5⟩
  have h6 := (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
    Eventually.of_forall fun n : ℕ => show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity⟩).eventually
      ((miss_near h3).and (Ioc_mem_nhdsGT hd))
  obtain ⟨n, hn, hn'⟩ := h6.exists
  have h7 : t ≤ c.firstTime (nearMarks v (1 / ((n : ℝ) + 1))) :=
    le_firstTime_of ht.1.2 fun u hu _ hm => disjoint_left.1 hn ⟨u, hu, rfl⟩ hm
  exact h2 n hn'.2 _ t y ht h7 hy

/-- **The arc does not land in a given null set.** -/
theorem landStep : LandStep := by
  intro K hK w hw hl N hN
  have hK4 : 4 < K := by linarith
  have hk := dual_flow hK4
  obtain ⟨r1, r2, -, -⟩ := arc_reads hK4 hw one_pos
  have ho : (arcW K w 1).ordered := N5_2.word_ordered _ _ _ _
  have := StageLaw.isProbabilityMeasure_chordal hk.1 ho
  obtain ⟨d, hd, h1⟩ := before_all hk.1 ho (fun s => by
    cases s
    · exact r2
    · exact r1 0 le_rfl) hN
  unfold N19_3Fin.arcLaw
  refine frame_ae N19_1Rep.measurable_arm.aemeasurable ?_
  filter_upwards [h1, arc_marks hK4 hw one_pos, N19_3Fin.arcW_ok hK4 hw] with c h2 h3 h4 y hy he
  exact land_miss hd h2 h3 h4.land y hy he

end IGBlueprint.Lib.N38_2Fin
