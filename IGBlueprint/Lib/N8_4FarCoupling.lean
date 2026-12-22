import IGBlueprint.Lib.N8_4FarPieces
import IGBlueprint.Lib.N8_1_FireLaw
import IGBlueprint.Lib.N8_1_TravelSub
import IGBlueprint.Lib.N8_1_PassCases
import IGBlueprint.Lib.N8_2PassPrem

/-!
# Node 8.4: the coupling of one far firing

The three-walk coupling of node 8.3, mirrored to the right side and read on the events that the
far pass needs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_4

open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric N7_3Base N7_3Geometry N8_2PassPrem
open IGBlueprint.Lib.N8_1StageAlign N8_2Up
open IGBlueprint.Lib.N1_1 (reflStage reflDrive)

theorem mem_marks_iff {w : Word} {x : ℝ} :
    x ∈ w.marks ↔ x = 0 ∨ (∃ p ∈ w.left, p.1 = x) ∨ ∃ p ∈ w.right, p.1 = x := by
  have h : ∀ l : List (ℝ × ℝ), (∃ i : Fin l.length, (l.get i).1 = x) ↔ ∃ p ∈ l, p.1 = x := by
    intro l
    refine ⟨fun ⟨i, hi⟩ => ⟨l.get i, List.get_mem _ _, hi⟩, fun ⟨p, hp, hx⟩ => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hp
    exact ⟨i, hx⟩
  rw [← h w.left, ← h w.right]
  unfold Word.marks InteractingSLE.forceJumpSet
  simp only [mem_insert_iff, mem_union, mem_range]
  rfl

theorem beyond_swap {w : Word} {B : ℝ} (h : Beyond w B) : Beyond w.swap B := by
  intro x hx
  have hn : -x ∈ w.marks := by
    rw [mem_marks_iff] at hx ⊢
    rcases hx with rfl | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact Or.inl neg_zero
    · simp only [Word.swap, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact Or.inr (Or.inr ⟨q, hq, (neg_neg _).symm⟩)
    · simp only [Word.swap, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact Or.inr (Or.inl ⟨q, hq, (neg_neg _).symm⟩)
  have := h (-x) hn
  rwa [abs_neg] at this

theorem beyond_mono {w : Word} {B B' : ℝ} (h : Beyond w B) (hb : B ≤ B') : Beyond w B' :=
  fun x hx => (h x hx).trans_le hb

theorem exists_beyond (w : Word) : ∃ B : ℝ, Beyond w B := by
  have hfin : (w.marks).Finite := N7_1H.finite_marks w
  obtain ⟨M, hM⟩ := (hfin.image fun x => |x|).bddAbove
  exact ⟨M + 1, fun x hx => (hM (mem_image_of_mem _ hx)).trans_lt (lt_add_one M)⟩

theorem beyond_pos {w : Word} {B : ℝ} (h : Beyond w B) : 0 < B := by
  have := h 0 (mem_marks_iff.2 (Or.inl rfl))
  rwa [abs_zero] at this

theorem beyond_right {w : Word} {B : ℝ} (h : Beyond w B) : ∀ q ∈ w.right, q.1 < B :=
  fun q hq => (le_abs_self _).trans_lt (h _ (mem_marks_iff.2 (Or.inr (Or.inr ⟨q, hq, rfl⟩))))

/-- A diagonal choice along which a family of vanishing sequences still vanishes. -/
theorem diag_vanish {P : ℕ → ℕ → ℝ≥0∞} (h : ∀ m, Tendsto (P m) atTop (𝓝 0)) :
    ∃ μ : ℕ → ℕ, Tendsto μ atTop atTop ∧ Tendsto (fun n => P (μ n) n) atTop (𝓝 0) := by
  have hN : ∀ m : ℕ, ∃ N, ∀ n ≥ N, P m n ≤ ((m : ℝ≥0∞))⁻¹ := by
    intro m
    have h1 := (h m).eventually_le_const (u := ((m : ℝ≥0∞))⁻¹)
      (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top m))
    exact eventually_atTop.1 h1
  choose N hN using hN
  let N' : ℕ → ℕ := fun m => if m = 0 then 0 else N m
  let μ : ℕ → ℕ := fun n => Nat.findGreatest (fun m => N' m ≤ n) n
  have h0 : ∀ n, N' (μ n) ≤ n := fun n =>
    Nat.findGreatest_spec (P := fun m => N' m ≤ n) (m := 0) (Nat.zero_le n) (by simp [N'])
  have hμ : Tendsto μ atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [eventually_ge_atTop (N' M), eventually_ge_atTop M] with n h1 h2
    exact Nat.le_findGreatest h2 h1
  refine ⟨μ, hμ, ?_⟩
  have hinv : Tendsto (fun n => ((μ n : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp hμ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Eventually.of_forall fun n => bot_le) ?_
  filter_upwards [hμ.eventually_ge_atTop 1] with n hn
  have h1 := h0 n
  have h2 : μ n ≠ 0 := by omega
  simp only [N', h2, if_false] at h1
  exact hN _ n h1

theorem no_split_swap {w : Word} {v : ℕ → Word} (h : PassMoving w v) :
    ∀ x, ¬ SplitAt w.swap (fun n => (v n).swap) x := by
  rintro x ⟨hx0, s, i, j, hi, hj, n, hne⟩
  have hi' : -N8_1StageAlign.position w s.opp i = x := by rw [← position_swap]; exact hi
  have hj' : -N8_1StageAlign.position w s.opp j = x := by rw [← position_swap]; exact hj
  have h1 : pos w s.opp i ≠ 0 := by
    intro h0
    have h0' : N8_1StageAlign.position w s.opp i = 0 := h0
    exact hx0 (by rw [← hi', h0', neg_zero])
  have h2 : pos w s.opp i = pos w s.opp j :=
    show N8_1StageAlign.position w s.opp i = N8_1StageAlign.position w s.opp j from
      neg_injective (hi'.trans hj'.symm)
  have h3 : N8_1StageAlign.position (v n) s.opp i = N8_1StageAlign.position (v n) s.opp j :=
    h.2.2.2 s.opp i j h1 h2 n
  refine hne ?_
  show N8_1StageAlign.position (v n).swap s i = N8_1StageAlign.position (v n).swap s j
  rw [position_swap, position_swap, h3]

/-- The three marginals of the coupling, and the events that hold off a vanishing set. -/
theorem far_coupling {k : ℝ} (hk : ordinary k) {p : CodedCursor} {q : ℕ → CodedCursor}
    {L : ℕ → ℝ} (h : Travels k .right p q) (ht : -2 < p.2.1.total .right)
    (hr : p.2.1.ready) (hL : Tendsto L atTop atTop) (hb : ∀ n, Beyond (q n).2.1 (L n)) :
    ∃ (J : ℕ → Measure (Stage × Stage × Stage)) (ε B : ℕ → ℝ),
      Tendsto ε atTop (𝓝 0) ∧ Tendsto B atTop atTop ∧
      (∀ n, (J n).map (fun x => x.1) = stageLaw k p.2.1 ∧
        (J n).map (fun x => x.2.1) = stageLaw k (q n).2.1 ∧
        (J n).map (fun x => x.2.2) = stageLaw k (farRight (q n).2.1 (L n) (farWeight (q n).2.1))) ∧
      Tendsto (fun n => J n {x | ¬(AlignAt p.2.1 (q n).2.1 (ε n) x.1 x.2.1 ∧
        AgreeWithin (q n).2.1 (2 * Real.sqrt (L n)) x.2.1 x.2.2 ∧
        (x.1.life = ⊤ → CutR (B n) (L n) x.1 x.2.2))}) atTop (𝓝 0) := by
  set w := p.2.1 with hwdef
  set v : ℕ → Word := fun n => (q n).2.1 with hvdef
  obtain ⟨hready, -, hmove⟩ := pass_cases (k := k) h.good h.goods h.moving
  have hM : N8_1StageAlign.Moving w v := (hmove hr).1
  have hMs := moving_swap hM
  have hav : avoid k ≤ w.total .left := by
    have hbig : ∀ r : ℝ, (∀ p ∈ w.atSide .left, |p.1| ≤ r) → 0 ≤ r → avoid k ≤ w.total .left := by
      intro r hr' h0
      have := h.good.2 r h0
      rwa [show Side.right.opp = Side.left from rfl, N8_2Totals.cum_eq_total hr'] at this
    obtain ⟨M, hM'⟩ := exists_beyond w
    refine hbig M (fun p' hp' => (hM' p'.1 ?_).le) (beyond_pos hM').le
    exact mem_marks_iff.2 (Or.inr (Or.inl ⟨p', hp', rfl⟩))
  have htot : ∀ s, -2 < w.swap.total s := by
    intro s
    have h0 : (-2 : ℝ) < avoid k := by unfold avoid; linarith [hk.1]
    rw [N8_2Mirror.total_swap]
    cases s <;> first | exact ht | exact h0.trans_le hav
  have hbs : ∀ n, Beyond (v n).swap (L n) := fun n => beyond_swap (hb n)
  obtain ⟨T, ε, hmarg, hε, hbad1, hbad2⟩ := N8_3.Root.farTriple k hk w.swap
    (fun n => (v n).swap) L hMs (no_split_swap h.moving) htot hL hbs
  obtain ⟨M0, hM0⟩ := exists_beyond w.swap
  obtain ⟨μ, hμ, hdiag⟩ := diag_vanish (P := fun m n => T n {x | ¬(x.1.life = ⊤ →
      CommonCut (m + M0) (L n) x.1 x.2.2)}) (fun m =>
    hbad2 _ (beyond_mono hM0 (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])))
  let B : ℕ → ℝ := fun n => (μ n : ℝ) + M0
  have hB : Tendsto B atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hμ)
  let r : Stage ≃ᵐ Stage :=
    { toFun := reflStage
      invFun := reflStage
      left_inv := N1_1.reflStage_reflStage
      right_inv := N1_1.reflStage_reflStage
      measurable_toFun := N1_1.measurable_reflStage
      measurable_invFun := N1_1.measurable_reflStage }
  let e : (Stage × Stage × Stage) ≃ᵐ (Stage × Stage × Stage) := r.prodCongr (r.prodCongr r)
  have hrr : ∀ (ν : Measure Stage), (ν.map reflStage).map reflStage = ν := by
    intro ν
    rw [Measure.map_map N1_1.measurable_reflStage N1_1.measurable_reflStage]
    have : reflStage ∘ reflStage = id := funext N1_1.reflStage_reflStage
    rw [this, Measure.map_id]
  have hsw : ∀ {u : Word}, u.ordered → (stageLaw k u.swap).map reflStage = stageLaw k u := by
    intro u hu
    rw [N8_2Mirror.stageLaw_swap hk.1 hu, hrr]
  have hfar : ∀ n, (farRight (v n) (L n) (farWeight (v n))).ordered := fun n =>
    ordered_farRight (h.goods n).1 (fun q' hq' => (beyond_right (hb n) q' hq').le)
      (beyond_pos (hb n))
  refine ⟨fun n => (T n).map e, ε, B, hε, hB, fun n => ?_, ?_⟩
  · have hc : ∀ (f g : (Stage × Stage × Stage) → Stage), Measurable f → Measurable g →
        (∀ x, f (e x) = reflStage (g x)) → ((T n).map e).map f = ((T n).map g).map reflStage := by
      intro f g hf hg hfg
      rw [Measure.map_map hf e.measurable, Measure.map_map N1_1.measurable_reflStage hg]
      exact Measure.map_congr (Eventually.of_forall hfg)
    refine ⟨?_, ?_, ?_⟩
    · rw [hc (fun x => x.1) (fun x => x.1) measurable_fst measurable_fst (fun _ => rfl),
        (hmarg n).1, hsw h.good.1]
    · rw [hc (fun x => x.2.1) (fun x => x.2.1) measurable_snd.fst measurable_snd.fst
        (fun _ => rfl), (hmarg n).2.1, hsw (h.goods n).1]
    · rw [hc (fun x => x.2.2) (fun x => x.2.2) measurable_snd.snd measurable_snd.snd
        (fun _ => rfl), (hmarg n).2.2]
      have hs : (farRight (v n) (L n) (farWeight (v n))).swap = (v n).swap.lastLeft (L n) := by
        rw [← swap_lastLeft_swap, N6_4.swap_swap']
      rw [← hs, hsw (hfar n)]
  · have hgen : ∀ n, ∀ᵐ x ∂(T n), (reflStage x.1).generated := by
      intro n
      have hg : ∀ᵐ a ∂stageLaw k w, a.generated :=
        ((FireLaw hk h.good hr).2).mono fun a ha => ha.1
      rw [← hsw h.good.1, ← (hmarg n).1,
        Measure.map_map N1_1.measurable_reflStage measurable_fst] at hg
      exact ae_of_ae_map (N1_1.measurable_reflStage.comp measurable_fst).aemeasurable hg
    have hsum := hbad1.add hdiag
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun n => bot_le) (fun n => ?_)
    rw [MeasurableEquiv.map_apply]
    refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
    filter_upwards [hgen n] with x hg hx
    by_contra hcon
    rw [mem_union, not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    simp only [mem_setOf_eq, not_not] at h1 h2
    obtain ⟨⟨hal, -⟩, hag⟩ := h1
    have hg' : x.1.generated := by
      simpa only [N1_1.reflStage_reflStage] using N1_1.generated_refl hg
    exact hx ⟨align_refl hg' hal, agree_refl hag, fun htop => cut_refl (h2 htop)⟩

end IGBlueprint.Lib.N8_4
