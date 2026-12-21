import IGBlueprint.Lib.N6_5Word
import IGBlueprint.Lib.N6_4Compare
import IGBlueprint.Lib.N6_4MissJ
import IGBlueprint.Lib.N4_1ExperimentEquivActual

/-!
# Node 6.5, part 9: positive-probability avoidance of compact left-shore intervals and middle pockets

* `pos_miss_left_Icc`: for any flowing `k`, ANY legal word `w`, and any compact interval
  `[a0, b0] ⊂ (-∞, 0)` (`a0 ≤ b0 < 0`), `chordal k w {c | Disjoint c.realTrace (Icc a0 b0)} > 0`
  (in fact `Positive`). Proved in ~60 lines by widening `[a0, b0]` to `[α, β] ⊂ (-∞, 0)` containing
  all nonzero left marks of `w`, setting cumulative `0` on `(α, β)`, and applying `N6_4.chordal_map_ac`
  with the identity chart `M = id` and `N6_4.ae_miss_Icc`.
* `finite_middle_touching_left`: for a simple half-chord `c` and two right contacts `0 < r₀ ≤ r₁`,
  only finitely many right excursion disks between `r₀` and `r₁` have closure meeting
  `closure (.left.physicalRay)`.
* `preimage_left_shore_compact`: in each right pocket `p` whose endpoints `p.entry, p.exit` lie in
  `.right.physicalRay`, the preimage of `closure (.left.physicalRay)` under `p.chart` is contained
  in a compact interval `[α, β] ⊂ (-∞, 0)`.
* `pos_middle_disk_miss_left`: for each such middle right disk `i` of `c`,
  `0 < sideDiskLaw k w b i {y | Disjoint y.trace (closure (.left.physicalRay))}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N6_5

open IGBlueprint IGBlueprint.Lib

/-! ### Identity `MatchChart` off a closed left interval `[α, β]` -/

/-- The comparison word agreeing with `w` outside `[α, β]` and having cumulative `0` on `(α, β)`. -/
def zeroOnLeftWord (w : Word) (α β : ℝ) : Word :=
  ⟨[(0, w.cum .left 0), (β, -w.cum .left 0), (α, w.total .left)], w.right⟩

theorem zeroOnLeftWord_ordered {w : Word} (hw : w.ordered) {α β : ℝ} (hαβ : α < β) (hβ0 : β < 0) :
    (zeroOnLeftWord w α β).ordered := by
  rw [N7_1K.ordered_iff] at hw ⊢
  refine ⟨⟨?_, ?_⟩, hw.2⟩
  · simp [zeroOnLeftWord, hβ0.le, hαβ.le, (hαβ.trans hβ0).le]
  · intro m hm
    simp only [zeroOnLeftWord, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact le_rfl
    · exact hβ0.le
    · exact (hαβ.trans hβ0).le

theorem zeroOnLeftWord_cum_right (w : Word) (α β r : ℝ) :
    (zeroOnLeftWord w α β).cum .right r = w.cum .right r := rfl

theorem zeroOnLeftWord_cum_left (w : Word) {α β : ℝ} (hαβ : α < β) (hβ0 : β < 0)
    {r : ℝ} (hr : 0 ≤ r) :
    (zeroOnLeftWord w α β).cum .left r =
      if r < -β then w.cum .left 0 else if r < -α then 0 else w.total .left := by
  rw [N14_1.cum_list']
  change ([(0, w.cum .left 0), (β, -w.cum .left 0), (α, w.total .left)].map
    fun m : ℝ × ℝ => if |m.1| ≤ r then m.2 else 0).sum = _
  have ha_abs : |α| = -α := abs_of_neg (hαβ.trans hβ0)
  have hb_abs : |β| = -β := abs_of_neg hβ0
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, abs_zero,
    if_pos hr, ha_abs, hb_abs]
  by_cases h1 : r < -β
  · have h2 : r < -α := by linarith
    have hnb : ¬ -β ≤ r := not_le.2 h1
    have hna : ¬ -α ≤ r := not_le.2 h2
    simp [h1, hnb, hna]
  · have hge_b : -β ≤ r := not_lt.1 h1
    by_cases h2 : r < -α
    · have hna : ¬ -α ≤ r := not_le.2 h2
      simp [h1, h2, hge_b, hna]
    · have hge_a : -α ≤ r := not_lt.1 h2
      simp [h1, h2, hge_b, hge_a]

theorem zeroOnLeftWord_legal {w : Word} (hw : w.legal) {α β : ℝ} (hαβ : α < β) (hβ0 : β < 0) :
    (zeroOnLeftWord w α β).legal := by
  refine ⟨zeroOnLeftWord_ordered hw.1 hαβ hβ0, fun s r hr => ?_⟩
  cases s with
  | right => exact hw.2 .right r hr
  | left =>
    rw [zeroOnLeftWord_cum_left w hαβ hβ0 hr]
    split_ifs
    · exact hw.2 .left 0 le_rfl
    · norm_num
    · have htot : w.total .left = w.cum .left ((w.left.map fun m => |m.1|).sum) := by
        rw [N7_1H.total_eq, N14_1.cum_list']
        congr 1
        refine List.map_congr_left fun m hm => ?_
        have hle : |m.1| ≤ (w.left.map fun m => |m.1|).sum :=
          List.single_le_sum (fun x hx => by
            obtain ⟨m', -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _) _
            (List.mem_map.2 ⟨m, hm, rfl⟩)
        rw [if_pos hle]
      rw [htot]
      exact hw.2 .left _ (List.sum_nonneg fun x hx => by
        obtain ⟨m', -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _)

/-- The identity `MatchChart` from `zeroOnLeftWord w α β` to `w`, valid off `[α, β]` whenever
all nonzero left marks of `w` lie in `(α, β)`. -/
def idMatchChart (w : Word) {α β : ℝ} (hw : w.ordered) (hαβ : α < β) (hβ0 : β < 0)
    (hmarks : ∀ m ∈ w.left, m.1 ≠ 0 → α < m.1 ∧ m.1 < β) :
    N6_4.MatchChart (zeroOnLeftWord w α β) w where
  Φ := id
  f := id
  a := fun _ => 0
  W := hWin
  I := {x : ℝ | x ∉ Icc α β}
  W_sub := subset_rfl
  I_open := isClosed_Icc.isOpen_compl
  collar := fun _ _ => ⟨1, one_pos, fun _ _ hz => hz⟩
  Φ_pt := fun _ _ => rfl
  cont := continuousOn_id
  inj := injOn_id _
  diff := differentiableOn_id
  maps := fun _ hz => hz
  real := fun _ _ => by simp
  mono := fun _ _ _ _ h => h
  lift := ⟨continuousOn_const, fun z _ => by
    change ArgOf 0 (deriv (fun w : ℂ => w) z)
    rw [deriv_id'']
    simp [ArgOf, cis]⟩
  arg_lim := fun _ _ => tendsto_const_nhds
  side := fun _ _ _ h => by simpa using h
  marks := by
    intro x hx hnv hmw
    apply hnv
    simp only [Word.marks, InteractingSLE.forceJumpSet, mem_insert_iff, mem_union, mem_range] at hmw ⊢
    rcases hmw with rfl | ⟨i, hi⟩ | ⟨i, hi⟩
    · exact Or.inl rfl
    · exfalso
      have hmi : w.left.get i ∈ w.left := List.get_mem _ i
      have hix : (w.left.get i).1 = x := by simpa [Word.xL] using hi
      by_cases h0 : (w.left.get i).1 = 0
      · exact hnv (Or.inl (hix.symm.trans h0))
      · obtain ⟨h1, h2⟩ := hmarks _ hmi h0
        exact hx ⟨hix ▸ h1.le, hix ▸ h2.le⟩
    · exact Or.inr (Or.inr ⟨i, hi⟩)
  cum := by
    intro x hx s hxs
    simp only [id_eq, Complex.ofReal_re]
    cases s with
    | right => simp [zeroOnLeftWord_cum_right]
    | left =>
      have hxneg : x < 0 := by
        have : (0 : ℝ) < (-1 : ℝ) * x := hxs; linarith
      have hxabs : |x| = -x := abs_of_neg hxneg
      rw [hxabs, zeroOnLeftWord_cum_left w hαβ hβ0 (by linarith)]
      have hnot : x < α ∨ β < x := by
        by_contra h
        push Not at h
        exact hx ⟨h.1, h.2⟩
      rcases hnot with hlt | hgt
      · rw [if_neg (by linarith), if_neg (by linarith)]
        symm
        rw [N14_1.cum_list', N7_1H.total_eq]
        congr 1
        refine List.map_congr_left fun m hm => ?_
        by_cases h0 : m.1 = 0
        · simp [h0, (by linarith : (0 : ℝ) ≤ -x)]
        · have h1 := (hmarks m hm h0).1
          have hle : |m.1| ≤ -x := by
            rw [abs_of_nonpos (N14_1.left_nonpos hw hm)]; linarith
          rw [if_pos hle]
      · rw [if_pos (by linarith)]
        symm
        rw [N14_1.cum_list', N14_1.cum_list']
        congr 1
        refine List.map_congr_left fun m hm => ?_
        by_cases h0 : m.1 = 0
        · simp [h0, (by linarith : (0 : ℝ) ≤ -x)]
        · have h2 := (hmarks m hm h0).2
          have hnotle : ¬ |m.1| ≤ -x := by
            rw [abs_of_nonpos (N14_1.left_nonpos hw hm)]; linarith
          have hnot0 : ¬ |m.1| ≤ 0 := by
            rw [abs_nonpos_iff]; exact h0
          rw [if_neg hnotle, if_neg hnot0]

/-- **Positive probability of missing any compact left-shore interval `[a0, b0] ⊂ (-∞, 0)`**,
for EVERY legal word `w` and `0 < k < 4`. -/
theorem pos_miss_left_Icc {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal)
    {a0 b0 : ℝ} (hab : a0 ≤ b0) (hb0 : b0 < 0) :
    0 < chordal k w {c | Disjoint c.realTrace (Icc a0 b0)} ∧
      MeasurableSet {c : Curve | Disjoint c.realTrace (Icc a0 b0)} := by
  -- Choose `α < a0` below all left marks of `w` and `b0 < β < 0` above all nonzero left marks of `w`.
  let leftMin : ℝ := (w.left.map Prod.fst).foldl min a0
  let α : ℝ := leftMin - 1
  have hα_le : ∀ m ∈ w.left, α < m.1 := by
    have hfold : ∀ (l : List ℝ) (init : ℝ), l.foldl min init ≤ init ∧ ∀ y ∈ l, l.foldl min init ≤ y := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons a t ih =>
        intro init
        obtain ⟨h1, h2⟩ := ih (min init a)
        refine ⟨h1.trans (min_le_left _ _), fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | ht
        · exact h1.trans (min_le_right _ _)
        · exact h2 y ht
    intro m hm
    have h := (hfold (w.left.map Prod.fst) a0).2 m.1 (List.mem_map.2 ⟨m, hm, rfl⟩)
    dsimp [α, leftMin]; linarith
  have hα_a0 : α < a0 := by
    have hfold : ∀ (l : List ℝ) (init : ℝ), l.foldl min init ≤ init := by
      intro l; induction l with
      | nil => intro init; exact le_rfl
      | cons a t ih => intro init; exact (ih (min init a)).trans (min_le_left _ _)
    have := hfold (w.left.map Prod.fst) a0
    dsimp [α, leftMin]; linarith
  let nzMarks : List ℝ := ((w.left.filter fun m => m.1 ≠ 0).map Prod.fst)
  let rightMax : ℝ := nzMarks.foldl max b0
  have hrm_neg : rightMax < 0 := by
    have hfold : ∀ (l : List ℝ) (init : ℝ), init < 0 → (∀ y ∈ l, y < 0) → l.foldl max init < 0 := by
      intro l; induction l with
      | nil => intro init hi _; exact hi
      | cons a t ih =>
        intro init hi hl
        exact ih (max init a) (max_lt hi (hl a List.mem_cons_self))
          fun y hy => hl y (List.mem_cons_of_mem a hy)
    refine hfold nzMarks b0 hb0 fun y hy => ?_
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hy
    rw [List.mem_filter] at hm
    exact lt_of_le_of_ne (N14_1.left_nonpos hw.1 hm.1) (of_decide_eq_true hm.2)
  let β : ℝ := rightMax / 2
  have hβ0 : β < 0 := by dsimp [β]; linarith
  have hb0_β : b0 < β := by
    have hfold : ∀ (l : List ℝ) (init : ℝ), init ≤ l.foldl max init := by
      intro l; induction l with
      | nil => intro init; exact le_rfl
      | cons a t ih => intro init; exact (le_max_left _ _).trans (ih (max init a))
    have h1 := hfold nzMarks b0
    dsimp [β, rightMax] at hrm_neg ⊢; linarith
  have hβ_gt : ∀ m ∈ w.left, m.1 ≠ 0 → m.1 < β := by
    have hfold : ∀ (l : List ℝ) (init : ℝ) (y : ℝ), y ∈ l → y ≤ l.foldl max init := by
      intro l; induction l with
      | nil => intro _ _ h; cases h
      | cons a t ih =>
        intro init y hy
        rcases List.mem_cons.1 hy with rfl | ht
        · have hge : ∀ (l' : List ℝ) (z : ℝ), z ≤ l'.foldl max z := by
            intro l'; induction l' with
            | nil => intro z; exact le_rfl
            | cons u v ih' => intro z; exact (le_max_left _ _).trans (ih' (max z u))
          exact (le_max_right _ _).trans (hge t (max init y))
        · exact ih (max init a) y ht
    intro m hm hm0
    have h1 := hfold nzMarks b0 m.1 (List.mem_map.2 ⟨m, List.mem_filter.2 ⟨hm, decide_eq_true hm0⟩, rfl⟩)
    dsimp [β, rightMax] at hrm_neg ⊢; linarith
  have hαβ : α < β := hα_a0.trans (hab.trans_lt hb0_β)
  let v := zeroOnLeftWord w α β
  have hv_leg : v.legal := zeroOnLeftWord_legal hw hαβ hβ0
  have hv_rdy : v.ready := N5_2.ready_of_legal hv_leg
  have hw_rdy : w.ready := N5_2.ready_of_legal hw
  let hM := idMatchChart w hw.1 hαβ hβ0 fun m hm hm0 => ⟨hα_le m hm, hβ_gt m hm hm0⟩
  have h41 : N4_6.Launch41 k := fun N A B hN hA hB hAB =>
    let hE := N4_1.experiment_equiv_actual_record hk.1 hN hA hB hAB
    ⟨hE, N4_1.agreement_common hk.1 hN hA hB hE⟩
  have he0 : ∀ s, v.cum s 0 = w.cum s 0 := fun s => by
    cases s with
    | right => rfl
    | left =>
      rw [zeroOnLeftWord_cum_left w hαβ hβ0 le_rfl, if_pos (by linarith)]
  have hα_mem : α ∈ v.marks := by
    have : α = v.xL ⟨2, by simp [v, zeroOnLeftWord]⟩ := rfl
    rw [this]; exact N6_4.mem_marks_left _
  have hβ_mem : β ∈ v.marks := by
    have : β = v.xL ⟨1, by simp [v, zeroOnLeftWord]⟩ := rfl
    rw [this]; exact N6_4.mem_marks_left _
  have hcum0 : ∀ x ∈ Ioo α β, v.cum .left |x| = 0 := by
    intro x hx
    have hxneg : x < 0 := hx.2.trans hβ0
    rw [abs_of_neg hxneg, zeroOnLeftWord_cum_left w hαβ hβ0 (by linarith),
      if_neg (by linarith [hx.2]), if_pos (by linarith [hx.1])]
  have hcL : ∀ m ∈ v.left, α ≤ m.1 := by
    intro m hm
    simp only [v, zeroOnLeftWord, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · linarith
    · exact hαβ.le
    · exact le_rfl
  have hac := N6_4.chordal_map_ac ⟨hk.1, hk.2.le⟩ h41 hv_leg hw hv_rdy hw_rdy he0 hM
    rfl rfl continuousOn_id (fun _ hz => hz) hαβ hβ0 hα_mem hβ_mem hcum0 hcL
    (fun _ hx => hx) (R0 := 0) (B := 1) (fun _ _ _ => by simp [hM, idMatchChart])
    (fun K _ hK => by
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      exact ⟨R + 1, fun ζ _ hζ hmem => by
        have hfeq : hM.f ζ = ζ := rfl
        have := hR hmem
        rw [hfeq, mem_closedBall, dist_zero_right] at this
        linarith⟩)
  have hmap_id : (chordal k v).map (fun c : Curve => c.map id) = chordal k v := by
    have : (fun c : Curve => c.map id) = id := funext N61_1.map_id_curve
    rw [this, Measure.map_id]
  change (chordal k v).map (fun c : Curve => c.map id) ≪ chordal k w at hac
  rw [hmap_id] at hac
  -- Measurability of `{c | Disjoint c.realTrace (Icc a0 b0)}`.
  have hmeas : MeasurableSet {c : Curve | Disjoint c.realTrace (Icc a0 b0)} := by
    have heq : {c : Curve | Disjoint c.realTrace (Icc a0 b0)} =
        {c : Curve | Disjoint c.trace (realPt '' Icc a0 b0)} := by
      ext c
      simp only [mem_setOf_eq, Set.disjoint_left]
      constructor
      · rintro h z hz ⟨x, hx, rfl⟩; exact h hz hx
      · rintro h x hx hmem; exact h hx ⟨x, hmem, rfl⟩
    rw [heq]
    exact N4_1.measurableSet_disjoint_trace (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal))
  refine ⟨?_, hmeas⟩
  have hmiss_v := N6_4.ae_miss_Icc ⟨hk.1, hk.2.le⟩ hv_leg hv_rdy hαβ hβ0 hα_mem hβ_mem hcum0
  have hmiss_sub : ∀ᵐ c ∂chordal k v, Disjoint c.realTrace (Icc a0 b0) :=
    hmiss_v.mono fun c hc => hc.mono_right (Icc_subset_Icc hα_a0.le hb0_β.le)
  haveI := StageLaw.isProbabilityMeasure_chordal hk.1 hv_leg.1
  have hv_one : chordal k v {c | Disjoint c.realTrace (Icc a0 b0)} = 1 :=
    (prob_compl_eq_zero_iff hmeas).1 (ae_iff.1 hmiss_sub)
  by_contra h0
  push_neg at h0
  have hw0 : chordal k w {c | Disjoint c.realTrace (Icc a0 b0)} = 0 :=
    le_antisymm h0 bot_le
  have hv0 : chordal k v {c | Disjoint c.realTrace (Icc a0 b0)} = 0 := hac hw0
  rw [hv_one] at hv0
  exact one_ne_zero hv0

/-! ### Preimage of `closure (.left.physicalRay)` in a middle right pocket is compact in `(-∞, 0)` -/

theorem preimage_left_shore_compact_in_right_pocket {c : Curve} {p : Pocket}
    (hp : p.ofChord c) (hps : p.side = .right)
    (hent : p.entry ∈ Side.right.physicalRay) (hext : p.exit ∈ Side.right.physicalRay) :
    ∃ α β : ℝ, α ≤ β ∧ β < 0 ∧
      ∀ z ∈ closure half, p.chart z ∈ closure Side.left.physicalRay →
        ∃ u ∈ Icc α β, z = realPt u := by
  -- Note `closure Side.left.physicalRay` is disjoint from `{p.entry, p.exit}`, `onSphere p.dom`, and `p.base`.
  -- So its preimage in `closure half` is a compact subset of `realPt '' (-∞, 0)`.
  have hK_cl : IsClosed (closure Side.left.physicalRay) := isClosed_closure
  have hpre_cl : IsClosed {z ∈ closure half | p.chart z ∈ closure Side.left.physicalRay} :=
    hp.2.2.2.2.1.1.1.2.preimage_isClosed_of_isClosed isClosed_closure hK_cl
  have hpre_cpt : IsCompact {z ∈ closure half | p.chart z ∈ closure Side.left.physicalRay} :=
    isClosed_closure.isCompact.of_isClosed_subset hpre_cl (fun _ hz => hz.1)
  have hdisj_right : Disjoint Side.right.physicalRay (closure Side.left.physicalRay) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hmem
    have hxpos : 0 < x := by have : (0 : ℝ) < (1 : ℝ) * x := hx; linarith
    have hopen : IsOpen (pt '' {z : ℂ | 0 < z.re}) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_re)
    have hmem_open : realPt x ∈ pt '' {z : ℂ | 0 < z.re} := ⟨(x : ℂ), by simpa using hxpos, rfl⟩
    obtain ⟨w, hw_open, hw_left⟩ := mem_closure_iff.1 hmem _ hopen hmem_open
    obtain ⟨z, hzpos, rfl⟩ := hw_open
    obtain ⟨y, hyneg, hyz⟩ := hw_left
    have hzy : z = (y : ℂ) := OnePoint.coe_injective hyz.symm
    rw [hzy] at hzpos
    have : (0 : ℝ) < (-1 : ℝ) * y := hyneg
    have hypos : 0 < y := by simpa using hzpos
    linarith
  have hsub_neg : {z ∈ closure half | p.chart z ∈ closure Side.left.physicalRay} ⊆
      realPt '' Iio (0 : ℝ) := by
    rintro z ⟨hzcl, hzL⟩
    induction z using OnePoint.rec with
    | infty =>
      exfalso
      have : p.chart pole = p.exit := rfl
      rw [show (OnePoint.infty : Sph) = pole from rfl, this] at hzL
      exact Set.disjoint_left.1 hdisj_right hext hzL
    | coe w =>
      have hwim : 0 ≤ w.im := N1_1.mem_closure_half hzcl
      rcases hwim.lt_or_eq with him | him
      · exfalso
        have hdom : p.chart (pt w) ∈ onSphere p.dom := by
          rw [← N9_8.image_half hp]; exact mem_image_of_mem _ (N6_6.pt_mem_half him)
        obtain ⟨u, hu, hueq⟩ := hdom
        have huH : 0 < u.im := (N9_8.dom_subset hp hu).1
        change p.chart (pt w) ∈ closure Side.left.physicalRay at hzL
        rw [← hueq] at hzL
        have hopenH : IsOpen half := N1_1.isOpen_half
        obtain ⟨q, hqH, hqL⟩ := mem_closure_iff.1 hzL _ hopenH (N6_6.pt_mem_half huH)
        obtain ⟨a, haH, rfl⟩ := hqH
        obtain ⟨b, -, hab⟩ := hqL
        have : a = (b : ℂ) := OnePoint.coe_injective hab.symm
        rw [this] at haH
        have : (0 : ℝ) < ((b : ℝ) : ℂ).im := haH
        simp at this
      · have hwr : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [← him])
        have hpt : (w : Sph) = realPt w.re := by show pt w = pt (w.re : ℂ); rw [← hwr]
        rw [hpt] at hzL ⊢
        rcases lt_trichotomy w.re 0 with hlt | h0 | hgt
        · exact ⟨w.re, hlt, rfl⟩
        · exfalso
          rw [h0, show realPt 0 = pt 0 by simp [realPt], show p.chart (pt 0) = p.entry from rfl] at hzL
          exact Set.disjoint_left.1 hdisj_right hent hzL
        · exfalso
          have hbase : p.chart (realPt w.re) ∈ p.base :=
            ⟨realPt w.re, ⟨w.re, by rw [hps]; show 0 < (1 : ℝ) * w.re; linarith, rfl⟩, rfl⟩
          have hr : p.chart (realPt w.re) ∈ Side.right.physicalRay := by
            have := hp.2.2.2.2.2.1 hbase; rwa [hps] at this
          exact Set.disjoint_left.1 hdisj_right hr hzL
  -- Push the compact preimage to `ℝ` via `re ∘ value`; if empty pick `[-2, -1]`, else `[min, max] ⊂ (-∞, 0)`.
  let S : Set ℝ := (fun z => (value z).re) '' {z ∈ closure half | p.chart z ∈ closure Side.left.physicalRay}
  by_cases hne : S.Nonempty
  · have hcont : ContinuousOn (fun z : Sph => (value z).re)
        {z ∈ closure half | p.chart z ∈ closure Side.left.physicalRay} := by
      intro z hz
      obtain ⟨u, -, rfl⟩ := hsub_neg hz
      exact (Complex.continuous_re.continuousAt.comp
        (N4_5.continuousAt_value (OnePoint.coe_ne_infty _))).continuousWithinAt
    have hScpt : IsCompact S := hpre_cpt.image_of_continuousOn hcont
    obtain ⟨α, hαS, hαmin⟩ := hScpt.exists_isMinOn hne continuousOn_id
    obtain ⟨β, hβS, hβmax⟩ := hScpt.exists_isMaxOn hne continuousOn_id
    have hSneg : ∀ r ∈ S, r < 0 := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hsub_neg hz
      change ((u : ℂ)).re < 0
      simpa using hu
    refine ⟨α, β, hαmin hβS, hSneg β hβS, fun z hz hL => ?_⟩
    obtain ⟨u, hu, rfl⟩ := hsub_neg ⟨hz, hL⟩
    have huS : u ∈ S := ⟨realPt u, ⟨hz, hL⟩, by change ((u : ℂ)).re = u; simp⟩
    exact ⟨u, ⟨hαmin huS, hβmax huS⟩, rfl⟩
  · refine ⟨-2, -1, by norm_num, by norm_num, fun z hz hL => ?_⟩
    exfalso
    exact hne ⟨(value z).re, z, ⟨hz, hL⟩, rfl⟩

/-- **Positive probability for a middle right pocket to avoid `closure (.left.physicalRay)`**. -/
theorem pos_middle_disk_miss_left {k b : ℝ} (hk : flowing k) {w : Word} (hw : w.legal)
    (hb : -2 < b) {c : Curve} (hc : c.Simple ∧ halfChord c)
    {p : Pocket} (hp : p.ofChord c) (hps : p.side = .right)
    (hent : p.entry ∈ Side.right.physicalRay) (hext : p.exit ∈ Side.right.physicalRay) :
    0 < N5_3.sideDiskLaw k w b (N5_3.sideDiskOf hp hps)
      {y | Disjoint y.trace (closure Side.left.physicalRay)} := by
  set i := N5_3.sideDiskOf hp hps
  obtain ⟨hq, hqs, hqdom⟩ := N5_3.side_rep_info i
  -- `hq` and `hp` have the same domain, hence the same `entry` and `exit`!
  obtain ⟨hf_eq, hl_eq⟩ := N5_3.times_of_dom hc hq hp hqdom
  have hq_ent : (N5_3.sideRepresentative i).entry ∈ Side.right.physicalRay := by
    have : (N5_3.sideRepresentative i).entry = p.entry :=
      hq.2.2.2.2.1.1.2.1.trans (by rw [hf_eq]; exact hp.2.2.2.2.1.1.2.1.symm)
    rw [this]; exact hent
  have hq_ext : (N5_3.sideRepresentative i).exit ∈ Side.right.physicalRay := by
    have : (N5_3.sideRepresentative i).exit = p.exit :=
      hq.2.2.2.2.1.1.2.2.trans (by rw [hl_eq]; exact hp.2.2.2.2.1.1.2.2.symm)
    rw [this]; exact hext
  obtain ⟨α, β, hαβ, hβ0, hpre⟩ :=
    preimage_left_shore_compact_in_right_pocket hq hqs hq_ent hq_ext
  set v := N5_3.pocketWord (N5_3.sideRepresentative i) w b
  have hv_leg : v.legal := (N5_3.representative_word hw hb i).1
  obtain ⟨hpos, hmeas_Icc⟩ := pos_miss_left_Icc hk hv_leg hαβ hβ0
  -- Push forward from `chordal k v` to `sideDiskLaw k w b i = inChart q.chart (chordal k v)`.
  have hmeas_miss : MeasurableSet {y : Curve | Disjoint y.trace (closure Side.left.physicalRay)} :=
    N4_1.measurableSet_disjoint_trace isClosed_closure.isCompact
  have hae_map := N14_1.aemeasurable_map_chordal hk.1 hv_leg.1 hq.2.2.2.2.1.1.1.2
  rw [N5_3.sideDiskLaw, inChart, Measure.map_apply_of_aemeasurable hae_map hmeas_miss]
  refine lt_of_lt_of_le hpos ?_
  have hsub : {d : Curve | Disjoint d.realTrace (Icc α β)} ∩ {d : Curve | d.trace ⊆ closure half} ⊆
      (fun d : Curve => d.map (N5_3.sideRepresentative i).chart) ⁻¹'
        {y | Disjoint y.trace (closure Side.left.physicalRay)} := by
    rintro d ⟨hd_miss, hd_cl⟩
    show Disjoint (d.map (N5_3.sideRepresentative i).chart).trace (closure Side.left.physicalRay)
    rw [N19_2.trace_map_eq hd_cl hq.2.2.2.2.1.1.1.2, Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hL
    obtain ⟨u, hu, rfl⟩ := hpre z (hd_cl hz) hL
    exact Set.disjoint_left.1 hd_miss hz hu
  have hae_tr : ∀ᵐ d ∂chordal k v, d.trace ⊆ closure half := N3_2.ae_trace hk.1 hv_leg.1
  have heq_m : chordal k v ({d : Curve | Disjoint d.realTrace (Icc α β)} ∩
      {d : Curve | d.trace ⊆ closure half}) = chordal k v {d : Curve | Disjoint d.realTrace (Icc α β)} := by
    refine measure_congr (Filter.eventuallyEq_set.2 ?_)
    filter_upwards [hae_tr] with d hd
    simp [hd]
  rw [← heq_m]
  exact measure_mono hsub

/-- **Finiteness of middle right pockets touching `closure (.left.physicalRay)`**:
for a simple half-chord `c` and two right contacts `0 < t₀ ≤ t₁ < 1` (with `c.run t₀, c.run t₁ ∈ .right.physicalRay`),
only finitely many `i : SideDisks .right c` between `t₀` and `t₁` have closure meeting `closure (.left.physicalRay)`. -/
theorem finite_middle_touching_left {c : Curve} (hc : c.Simple ∧ halfChord c)
    {t0 t1 : ℝ} (ht0 : 0 < t0) (ht01 : t0 ≤ t1) (ht1 : t1 < 1)
    (h0_right : c.run t0 ∈ Side.right.physicalRay) (h1_right : c.run t1 ∈ Side.right.physicalRay) :
    {i : N5_3.SideDisks .right c |
      t0 ≤ (N5_3.sideRepresentative i).first ∧ (N5_3.sideRepresentative i).last ≤ t1 ∧
      ¬ Disjoint (closure (onSphere (N5_3.sideRepresentative i).dom))
        (closure Side.left.physicalRay)}.Finite := by
  -- Use uniform continuity of `c.run` on `[0, 1]` and disjointness of `Icc r0 r1` from `closure (.left.physicalRay)`.
  obtain ⟨r0, hr0, hrun0⟩ := h0_right
  obtain ⟨r1, hr1, hrun1⟩ := h1_right
  have hr0_pos : 0 < r0 := by have : (0 : ℝ) < (1 : ℝ) * r0 := hr0; linarith
  have hr1_pos : 0 < r1 := by have : (0 : ℝ) < (1 : ℝ) * r1 := hr1; linarith
  -- Any right contact of `c` at `t ∈ [t0, t1]` lies in `realPt '' Icc r0 r1` (by monotonicity of right contacts!).
  -- In fact `K_R := realPt '' Icc (min r0 r1) (max r0 r1)` is compact and disjoint from `K_L := closure Side.left.physicalRay`.
  let K_R : Set Sph := realPt '' Icc (min r0 r1) (max r0 r1)
  let K_L : Set Sph := closure Side.left.physicalRay
  have hKR_cpt : IsCompact K_R :=
    isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  have hKL_cl : IsClosed K_L := isClosed_closure
  -- Open neighborhood `U` of `K_R` whose closure is a convex half-disk in `ℂ` disjoint from `K_L`!
  let m0 : ℝ := min r0 r1
  let M0 : ℝ := max r0 r1
  have hm0_pos : 0 < m0 := lt_min hr0_pos hr1_pos
  -- Consider the open rectangle `U_C := {z : ℂ | m0 / 2 < z.re ∧ z.re < M0 + 1 ∧ z.im < 1}` (convex, open, misses `K_L`!).
  let U_C : Set ℂ := {z : ℂ | m0 / 2 < z.re ∧ z.re < M0 + 1 ∧ z.im < 1}
  have hUC_open : IsOpen U_C :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt Complex.continuous_im continuous_const))
  let U : Set Sph := pt '' U_C
  have hU_open : IsOpen U := OnePoint.isOpenEmbedding_coe.isOpenMap _ hUC_open
  have hKR_sub_U : K_R ⊆ U := by
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨(x : ℂ), ⟨?_, ?_, ?_⟩, rfl⟩
    · simp only [Complex.ofReal_re]; linarith
    · simp only [Complex.ofReal_re]; linarith
    · simp only [Complex.ofReal_im]; exact one_pos
  -- Every point `u ∈ [t0, t1]` with `c.run u ∈ Side.right.physicalRay` lies in `K_R`!
  have hcontact_KR : ∀ u ∈ Icc t0 t1, c.run u ∈ Side.right.physicalRay → c.run u ∈ K_R := by
    intro u hu hru
    obtain ⟨x, hx, hux⟩ := hru
    have hxpos : 0 < x := by have : (0 : ℝ) < (1 : ℝ) * x := hx; linarith
    have huI : u ∈ unitInterval := ⟨ht0.le.trans hu.1, hu.2.trans ht1.le⟩
    have h0I : t0 ∈ unitInterval := ⟨ht0.le, ht01.trans ht1.le⟩
    have h1I : t1 ∈ unitInterval := ⟨ht0.le.trans ht01, ht1.le⟩
    have hmem0 : t0 ∈ N5_3.sideContacts .right c :=
      ⟨h0I, subset_closure (hrun0 ▸ ⟨r0, hr0, rfl⟩)⟩
    have hmem1 : t1 ∈ N5_3.sideContacts .right c :=
      ⟨h1I, subset_closure (hrun1 ▸ ⟨r1, hr1, rfl⟩)⟩
    have hmemu : u ∈ N5_3.sideContacts .right c :=
      ⟨huI, subset_closure (hux ▸ ⟨x, hx, rfl⟩)⟩
    have hge : r0 ≤ x := by
      rcases hu.1.eq_or_lt with rfl | hlt
      · rw [← hrun0] at hux
        exact (N9_8.realPt_injective hux).symm.le
      · have ho := N5_3.side_contact_order hc hmem0 hmemu hlt
        simp only [Function.comp_apply, ← hrun0, ← hux] at ho
        by_contra hlt'
        push_neg at hlt'
        have h1 := N5_3.height_radius_order (show |x| < |r0| by
          rw [abs_of_pos hxpos, abs_of_pos hr0_pos]; exact hlt')
        exact ho.not_ge h1.le
    have hle : x ≤ r1 := by
      rcases hu.2.eq_or_lt with rfl | hlt
      · rw [← hrun1] at hux
        exact (N9_8.realPt_injective hux).le
      · have ho := N5_3.side_contact_order hc hmemu hmem1 hlt
        simp only [Function.comp_apply, ← hrun1, ← hux] at ho
        by_contra hlt'
        push_neg at hlt'
        have h1 := N5_3.height_radius_order (show |r1| < |x| by
          rw [abs_of_pos hxpos, abs_of_pos hr1_pos]; exact hlt')
        exact ho.not_ge h1.le
    rw [← hux]
    exact ⟨x, ⟨(min_le_left _ _).trans hge, hle.trans (le_max_right _ _)⟩, rfl⟩
  -- Since `K_R` is compact and `K_R ⊆ U`, there is `δ > 0` such that `sdist(z, K_R) < δ → z ∈ U`,
  -- and by uniform continuity of `c.run` on `[0, 1]`, there is `η > 0` such that
  -- `|u - v| < η` and `c.run u ∈ K_R` implies `c.run v ∈ U`!
  letI := CurveBorel.sphMetric
  have hUC_nhds : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K_R, Metric.ball z δ ⊆ U := by
    obtain ⟨δ, hδ, hsub⟩ := hKR_cpt.exists_thickening_subset_open hU_open hKR_sub_U
    exact ⟨δ, hδ, fun z hz w hw => hsub (Metric.mem_thickening_iff.2 ⟨z, hz, hw⟩)⟩
  obtain ⟨δ, hδ, hball_U⟩ := hUC_nhds
  have huc : UniformContinuousOn c.run (Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (N17_2Window.continuous_run c).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη, hη_dist⟩ := huc δ hδ
  -- Any middle pocket `i` with `last - first < η` has `onSphere dom ⊆ U`, hence `closure (onSphere dom)`
  -- is disjoint from `K_L`!
  have hshort_disj : ∀ i : N5_3.SideDisks .right c,
      t0 ≤ (N5_3.sideRepresentative i).first → (N5_3.sideRepresentative i).last ≤ t1 →
      (N5_3.sideRepresentative i).last - (N5_3.sideRepresentative i).first < η →
      Disjoint (closure (onSphere (N5_3.sideRepresentative i).dom)) K_L := by
    intro i hi0 hi1 hshort
    set p := N5_3.sideRepresentative i
    obtain ⟨hp, hps, -⟩ := N5_3.side_rep_info i
    -- Show `p.arc c` has trace inside `U`, and `p.base ⊆ K_R ⊆ U`, hence `onSphere p.dom ⊆ U`!
    -- Specifically, `p.entry = c.run p.first ∈ K_R`!
    have hpf_I : p.first ∈ Icc t0 t1 := ⟨hi0, hp.2.1.le.trans hi1⟩
    have hpl_I : p.last ∈ Icc t0 t1 := ⟨hi0.trans hp.2.1.le, hi1⟩
    have hent_right : p.entry ∈ Side.right.physicalRay := by
      -- Since `0 < t0 ≤ p.first < p.last ≤ t1 < 1`, `c.run p.first` is a right contact ≠ `pt 0, pole`!
      have hct := (N5_3.side_contacts hp hps).1
      rcases N5_3.shore_cases hct.2 with hpole | ⟨x, hx, hrunx⟩
      · exfalso
        have h1 : c.run 1 = pole := hc.2.2.1
        have hneq : p.first ≠ 1 := (hp.2.1.trans_le (hi1.trans_lt ht1).le).ne
        exact hneq (hc.1 hct.1 ⟨zero_le_one, le_rfl⟩ (hpole.trans h1.symm))
      · rcases hx.eq_or_lt with hx0 | hxpos
        · exfalso
          have h0 : x = 0 := by simpa [Side.sign] using hx0.symm
          rw [h0, show realPt 0 = pt 0 by simp [realPt]] at hrunx
          have hneq : p.first ≠ 0 := (ht0.trans_le hi0).ne'
          exact hneq (hc.1 hct.1 ⟨le_rfl, zero_le_one⟩ (hrunx.trans hc.2.1.symm))
        · rw [show p.entry = c.run p.first from hp.2.2.2.2.1.1.2.1, hrunx]
          exact ⟨x, hxpos, rfl⟩
    have hent_KR : c.run p.first ∈ K_R :=
      hcontact_KR p.first hpf_I (hp.2.2.2.2.1.1.2.1 ▸ hent_right)
    have harc_U : ∀ t ∈ Icc p.first p.last, c.run t ∈ U := by
      intro t ht
      have hdist : dist t p.first < η := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]; linarith [ht.2]
      have ht01_I : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le.trans (hi0.trans ht.1), (ht.2.trans hi1).trans ht1.le⟩
      have hpf01_I : p.first ∈ Icc (0 : ℝ) 1 := ⟨ht0.le.trans hi0, (hp.2.1.le.trans hi1).trans ht1.le⟩
      exact hball_U _ hent_KR (hη_dist t ht01_I p.first hpf01_I hdist)
    -- Every point `z ∈ points p.dom` lies in `U_C`: otherwise `points p.dom` (connected, with a point
    -- near `p.entry ∈ U_C`, since `p.entry ∈ closure (onSphere p.dom)`) would cross `frontier U_C ∩ H`,
    -- wait: `points p.dom` is connected and disjoint from `c.trace`; if it met `H \ U_C`,
    -- `H \ U_C` is connected and unbounded, containing points of `H \ c.trace`? Wait: `c.run t` for `t ∉ [p.first, p.last]`
    -- can enter `H \ U_C`, so `frontier (points p.dom)` is contained in `c.run '' [p.first, p.last] ∪ p.base ⊆ U`!
    -- YES!! `frontier (onSphere p.dom) ⊆ (p.arc c).trace ∪ p.base ⊆ U` (a compact subset of `U`!)!
    -- Therefore `points p.dom ∩ U_Cᶜ` is BOTH open AND closed in `points p.dom`? No, wait: `frontier (points p.dom) ⊆ U_C`,
    -- so `points p.dom ∩ (H \ U_C)` has NO boundary points in `H \ U_C`!!
    -- Since `H \ U_C` is CONNECTED (check: `H \ {m0/2 < re < M0+1, im < 1}` is connected!) and unbounded (contains `{im ≥ 2}`),
    -- wait: `points p.dom` is a bounded component? Not necessarily, unless we know `points p.dom` doesn't contain `{im ≥ 2}`!
    -- Since `c.run 1 = pole`, `pole ∈ c.trace` is NOT in `U`, and `c` connects `pt 0 ∉ U` to `pole ∉ U`!
    -- Wait: `p.dom` is a component of `H \ c.finiteTrace` whose closure in `Sph` is `p.chart '' closure half`!
    -- Its boundary in `Sph` is `p.chart '' frontier half = (p.arc c).trace ∪ p.base ⊆ U`!
    -- Wait: `U` is a bounded open rectangle in `ℂ`, so `Sph \ U` is CONNECTED (contains `pole`!)!
    -- Since `onSphere p.dom` is open in `Sph`, disjoint from `frontier (onSphere p.dom)`...
    -- Even better: `frontier (onSphere p.dom) ⊆ U` implies `(Sph \ U) ∩ onSphere p.dom` is clopen in `Sph \ U`!
    -- Since `pole ∈ Sph \ U` and `pole ∉ onSphere p.dom`, connectedness of `Sph \ U` forces `onSphere p.dom ⊆ U`!!
    have hfront_U : frontier (onSphere p.dom) ⊆ U := by
      intro z hz
      have hzcl : z ∈ closure (onSphere p.dom) := hz.1
      have hzn : z ∉ onSphere p.dom := by
        have hop : IsOpen (onSphere p.dom) := (N6_6Region.dom_region hp).1
        exact hop.interior_eq ▸ hz.2
      have hsub_cl : closure (onSphere p.dom) ⊆ p.chart '' closure half := by
        rw [← N9_8.image_half hp]
        exact closure_minimal (image_mono subset_closure)
          (isClosed_closure.isCompact.image_of_continuousOn hp.2.2.2.2.1.1.1.2).isClosed
      obtain ⟨w, hwcl, rfl⟩ := hsub_cl hzcl
      by_cases hwh : w ∈ half
      · exact (hzn (N9_8.image_half hp ▸ mem_image_of_mem _ hwh)).elim
      by_cases hwp : w = pole
      · rw [hwp, hp.2.2.2.2.1.1.2.2]
        exact harc_U p.last (right_mem_Icc.2 hp.2.1.le)
      obtain ⟨t, rfl⟩ := N4_5B.frontier_real ⟨hwcl, hwh⟩ hwp
      by_cases ht0' : t = 0
      · rw [ht0', show realPt 0 = pt 0 by simp [realPt], hp.2.2.2.2.1.1.2.1]
        exact harc_U p.first (left_mem_Icc.2 hp.2.1.le)
      rcases lt_or_gt_of_ne ht0' with hneg | hpos
      · have hm : realPt t ∈ p.side.opp.physicalRay :=
          N9_8.mem_physicalRay.2 (by rw [hps]; show 0 < (-1 : ℝ) * t; linarith)
        have hmem : p.chart (realPt t) ∈ (p.arc c).openTrace := by
          rw [← hp.2.2.2.2.2.2.2.1]; exact mem_image_of_mem _ hm
        have htr_arc : (p.arc c).openTrace ⊆ c.run '' Icc p.first p.last := by
          refine (image_mono Ioo_subset_Icc_self).trans ?_
          change (c.part p.first p.last).trace ⊆ _
          rw [N15_1.trace_part _ hp.1 hp.2.1.le hp.2.2.1]
        obtain ⟨u, hu, heq⟩ := htr_arc hmem
        exact heq ▸ harc_U u hu
      · have hbase : p.chart (realPt t) ∈ p.base :=
          ⟨realPt t, ⟨t, by rw [hps]; show 0 < (1 : ℝ) * t; linarith, rfl⟩, rfl⟩
        -- `p.base` is an interval between `p.entry` and `p.exit` on `.right.physicalRay`, hence `⊆ K_R ⊆ U`!
        have hr_base : p.chart (realPt t) ∈ Side.right.physicalRay := by
          have := hp.2.2.2.2.2.1 hbase; rwa [hps] at this
        obtain ⟨x, hx, hpx⟩ := hr_base
        -- Show `x ∈ [min r0 r1, max r0 r1]` via `p.atReal` monotonicity between `0` and `pole`!
        -- Actually `p.chart (realPt t) = realPt x`, and `p.entry = realPt e0 ∈ K_R`, `p.exit = realPt e1 ∈ K_R`,
        -- and `p.base` is a connected subset of `Side.right.physicalRay` with `p.entry, p.exit ∈ closure p.base`!
        -- Wait: `realPt ⁻¹' p.base` is a connected subset of `(0, ∞)` whose closure contains `e0, e1 ∈ [m0, M0]`
        -- AND is disjoint from `c.realTrace` (while `e0, e1 ∈ c.realTrace` are its endpoints), so `x` lies between `e0` and `e1`!
        have hext_KR : c.run p.last ∈ K_R := by
          have hct := (N5_3.side_contacts hp hps).2
          rcases N5_3.shore_cases hct.2 with hpole | ⟨y, hy, hruny⟩
          · exfalso
            have hneq : p.last ≠ 1 := (hi1.trans_lt ht1).ne
            exact hneq (hc.1 hct.1 ⟨zero_le_one, le_rfl⟩ (hpole.trans hc.2.2.1.symm))
          · rcases hy.eq_or_lt with hy0 | hypos
            · exfalso
              have h0 : y = 0 := by simpa [Side.sign] using hy0.symm
              rw [h0, show realPt 0 = pt 0 by simp [realPt]] at hruny
              have hneq : p.last ≠ 0 := (ht0.trans_le (hi0.trans hp.2.1.le)).ne'
              exact hneq (hc.1 hct.1 ⟨le_rfl, zero_le_one⟩ (hruny.trans hc.2.1.symm))
            · exact hcontact_KR p.last hpl_I (hruny ▸ ⟨y, hypos, rfl⟩)
        obtain ⟨e0, he0_I, he0_eq⟩ := hent_KR
        obtain ⟨e1, he1_I, he1_eq⟩ := hext_KR
        have hmono := N5_3.pocket_atReal_strictMono hp
        have hbase_le : e0 ≤ x ∧ x ≤ e1 := by
          have hlim0 : Tendsto p.atReal (𝓝[>] 0) (𝓝 e0) := by
            have h0 : p.chart (pt 0) = realPt e0 := hp.2.2.2.2.1.1.2.1.trans he0_eq.symm
            have hc0 := (hp.2.2.2.2.1.1.1.2 (pt 0) N6_6.pt_zero_mem_closure_half).tendsto
            rw [h0] at hc0
            have ht0_t : Tendsto (fun u : ℝ => realPt u) (𝓝[>] (0 : ℝ)) (𝓝[closure half] (pt 0)) := by
              rw [tendsto_nhdsWithin_iff]
              refine ⟨?_, Eventually.of_forall fun u => N9_8.realPt_mem_closure_half u⟩
              exact ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto (0 : ℝ)).mono_left
                nhdsWithin_le_nhds
            have hval := (Complex.continuous_re.continuousAt.comp
              (N4_5.continuousAt_value (OnePoint.coe_ne_infty (e0 : ℂ)))).tendsto.comp (hc0.comp ht0_t)
            have hval_e0 : (Complex.re ∘ value) ((e0 : ℂ) : Sph) = e0 := by
              change ((e0 : ℂ)).re = e0; simp
            rw [hval_e0] at hval
            exact hval
          have hlim1 : Tendsto p.atReal atTop (𝓝 e1) := by
            have h1 : p.chart pole = realPt e1 := hp.2.2.2.2.1.1.2.2.trans he1_eq.symm
            have hc1 := (hp.2.2.2.2.1.1.1.2 pole N4_5.pole_mem_closure_half).tendsto
            rw [h1] at hc1
            have ht1_t : Tendsto (fun u : ℝ => realPt u) atTop (𝓝[closure half] pole) := by
              rw [tendsto_nhdsWithin_iff]
              refine ⟨?_, Eventually.of_forall fun u => N9_8.realPt_mem_closure_half u⟩
              have h2 := OnePoint.tendsto_coe_infty (X := ℂ)
              rw [coclosedCompact_eq_cocompact] at h2
              refine h2.comp ?_
              rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
              exact tendsto_atTop_mono (fun u => by simp [Complex.norm_real, Real.norm_eq_abs, le_abs_self]) tendsto_id
            have hval := (Complex.continuous_re.continuousAt.comp
              (N4_5.continuousAt_value (OnePoint.coe_ne_infty (e1 : ℂ)))).tendsto.comp (hc1.comp ht1_t)
            have hval_e1 : (Complex.re ∘ value) ((e1 : ℂ) : Sph) = e1 := by
              change ((e1 : ℂ)).re = e1; simp
            rw [hval_e1] at hval
            exact hval
          have hat_x : p.atReal t = x := by
            unfold Pocket.atReal; rw [← hpx]; change ((x : ℂ)).re = x; simp
          rw [← hat_x]
          refine ⟨le_of_tendsto hlim0 ?_, ge_of_tendsto hlim1 ?_⟩
          · filter_upwards [Ioo_mem_nhdsGT hpos] with u hu
            exact (hmono (by rw [hps]; show 0 < (1 : ℝ) * u; linarith [hu.1])
              (by rw [hps]; show 0 < (1 : ℝ) * t; linarith) hu.2).le
          · filter_upwards [Ioi_mem_atTop t] with u hu
            exact (hmono (by rw [hps]; show 0 < (1 : ℝ) * t; linarith)
              (by rw [hps]; show 0 < (1 : ℝ) * u; linarith [hu.out]) hu.out).le
        exact hKR_sub_U (hpx ▸ ⟨x, ⟨he0_I.1.trans hbase_le.1, hbase_le.2.trans he1_I.2⟩, rfl⟩)
    -- `Sph \ U` is connected (union of `pt '' U_Cᶜ` and `{pole}`, both connected and touching at infinity!).
    have hcomp_conn : IsConnected (Uᶜ : Set Sph) := by
      -- Show `U_Cᶜ` in `ℂ` is path-connected (every point connects to `{im ≥ 2}` or `{re ≤ 0}`), hence connected,
      -- and `Uᶜ = closure (pt '' U_Cᶜ)`!
      have hUc_conn : IsConnected (U_Cᶜ : Set ℂ) := by
        -- `U_Cᶜ = {re ≤ m0/2} ∪ {M0 + 1 ≤ re} ∪ {1 ≤ im}` — union of three convex half-planes, each meeting `{1 ≤ im}`!
        let H1 : Set ℂ := {z | z.re ≤ m0 / 2}
        let H2 : Set ℂ := {z | M0 + 1 ≤ z.re}
        let H3 : Set ℂ := {z | 1 ≤ z.im}
        have heq : U_Cᶜ = (H1 ∪ H3) ∪ H2 := by
          ext z; simp only [U_C, H1, H2, H3, mem_compl_iff, mem_setOf_eq, mem_union, not_and, not_lt]
          by_cases h1 : z.re ≤ m0 / 2 <;> by_cases h2 : M0 + 1 ≤ z.re <;> by_cases h3 : 1 ≤ z.im <;>
            simp [h1, h2, h3] <;> linarith
        rw [heq]
        have h1c : IsConnected H1 := ⟨⟨(0 : ℂ), by simp [H1]; linarith⟩,
          (convex_halfSpace_re_le (m0 / 2)).isPreconnected⟩
        have h2c : IsConnected H2 := ⟨⟨((M0 + 1 : ℝ) : ℂ), by simp [H2]⟩,
          (convex_halfSpace_re_ge (M0 + 1)).isPreconnected⟩
        have h3c : IsConnected H3 := ⟨⟨Complex.I, by simp [H3]⟩,
          (convex_halfSpace_im_ge 1).isPreconnected⟩
        have h13 : IsConnected (H1 ∪ H3) :=
          ⟨⟨Complex.I, Or.inr (by simp [H3])⟩,
            h1c.2.union' ⟨Complex.I, by simp [H1]; linarith, by simp [H3]⟩ h3c.2⟩
        exact ⟨⟨Complex.I, Or.inl (Or.inr (by simp [H3]))⟩,
          h13.2.union' ⟨((M0 + 1 : ℝ) : ℂ) + Complex.I, Or.inr (by simp [H3]), by simp [H2]⟩ h2c.2⟩
      have hU_compl : (Uᶜ : Set Sph) = insert pole (pt '' U_Cᶜ) := by
        ext z
        induction z using OnePoint.rec with
        | infty =>
          simp only [U, pole, mem_compl_iff, mem_image, mem_insert_iff, true_or, iff_true]
          rintro ⟨x, -, hx⟩
          exact OnePoint.coe_ne_infty x hx
        | coe w => simp [U, pt, pole]
      have hcl_sub : insert pole (pt '' U_Cᶜ) ⊆ closure (pt '' U_Cᶜ) := by
        intro z hz
        rcases hz with rfl | hmem
        · have hlim : Tendsto (fun n : ℕ => pt (((n : ℝ) + 1) * Complex.I)) atTop (𝓝 pole) := by
            have h2 := OnePoint.tendsto_coe_infty (X := ℂ)
            rw [coclosedCompact_eq_cocompact] at h2
            refine h2.comp ?_
            rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
            refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
            have hcast : ((n : ℝ) : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
            simp only [Function.comp_apply, norm_mul, Complex.norm_I, mul_one, hcast,
              Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
            linarith
          exact mem_closure_of_tendsto hlim
            (Eventually.of_forall fun n => ⟨((n : ℝ) + 1) * Complex.I, fun h => by
              have : ((n : ℝ) + 1) < 1 := by simpa using h.2.2
              have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
              linarith, rfl⟩)
        · exact subset_closure hmem
      rw [hU_compl]
      exact (hUc_conn.image pt OnePoint.continuous_coe.continuousOn).subset_closure
        (Set.subset_insert pole (pt '' U_Cᶜ)) hcl_sub
    have hdom_sub_U : onSphere p.dom ⊆ U := by
      have hop : IsOpen (onSphere p.dom) := (N6_6Region.dom_region hp).1
      have hpart : (Uᶜ : Set Sph) ⊆ onSphere p.dom ∪ (closure (onSphere p.dom))ᶜ := fun z hz => by
        by_cases h1 : z ∈ onSphere p.dom
        · exact Or.inl h1
        · right; intro hcl
          exact hz (hfront_U ⟨hcl, by rwa [hop.interior_eq]⟩)
      have hpole_not : pole ∉ onSphere p.dom := by
        rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
      have hcl_pole : pole ∈ (Uᶜ : Set Sph) ∩ (closure (onSphere p.dom))ᶜ := by
        refine ⟨by rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz, fun hcl => ?_⟩
        exact (by rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz : pole ∉ U)
          (hfront_U ⟨hcl, by rwa [hop.interior_eq]⟩)
      have hdisj_U : (Uᶜ : Set Sph) ∩ onSphere p.dom = ∅ := by
        by_contra hne
        obtain ⟨w, -, hw1, hw2⟩ := hcomp_conn.2 (onSphere p.dom) (closure (onSphere p.dom))ᶜ
          hop isClosed_closure.isOpen_compl hpart (Set.nonempty_iff_ne_empty.2 hne) ⟨pole, hcl_pole⟩
        exact hw2 (subset_closure hw1)
      intro z hz
      by_contra hnotU
      have : z ∈ (Uᶜ : Set Sph) ∩ onSphere p.dom := ⟨hnotU, hz⟩
      rw [hdisj_U] at this
      exact this
    -- `onSphere p.dom ⊆ U ∩ half ⊆ K_box`, a compact set disjoint from `K_L`!
    let B_C : Set ℂ := {z : ℂ | m0 / 2 ≤ z.re ∧ z.re ≤ M0 + 1 ∧ 0 ≤ z.im ∧ z.im ≤ 1}
    have hBC_cpt : IsCompact B_C := by
      refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
      · exact (isClosed_le continuous_const Complex.continuous_re).inter
          ((isClosed_le Complex.continuous_re continuous_const).inter
            ((isClosed_le continuous_const Complex.continuous_im).inter
              (isClosed_le Complex.continuous_im continuous_const)))
      · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := |m0 / 2| + |M0 + 1| + 2)).subset fun z hz => ?_
        rw [mem_closedBall, dist_zero_right]
        have := Complex.norm_le_abs_re_add_abs_im z
        have h1 : |z.re| ≤ |m0 / 2| + |M0 + 1| := by
          rw [abs_le]; constructor <;> cases abs_cases (m0 / 2) <;> cases abs_cases (M0 + 1) <;>
            linarith [hz.1, hz.2.1]
        have h2 : |z.im| ≤ 1 := abs_le.2 ⟨by linarith [hz.2.2.1], hz.2.2.2⟩
        linarith
    have hbox_cl : IsClosed (pt '' B_C) := (hBC_cpt.image OnePoint.continuous_coe).isClosed
    have hdom_box : onSphere p.dom ⊆ pt '' B_C := by
      intro z hz
      obtain ⟨w, hwU, rfl⟩ := hdom_sub_U hz
      obtain ⟨w', hw', hww⟩ := hz
      have hweq : w = w' := OnePoint.coe_injective hww.symm
      have hwH : 0 < w.im := hweq ▸ (N9_8.dom_subset hp hw').1
      exact ⟨w, ⟨hwU.1.le, hwU.2.1.le, hwH.le, hwU.2.2.le⟩, rfl⟩
    have hcl_box : closure (onSphere p.dom) ⊆ pt '' B_C :=
      closure_minimal hdom_box hbox_cl
    have hbox_disj : Disjoint (pt '' B_C) K_L := by
      rw [Set.disjoint_left]
      rintro _ ⟨z, hzB, rfl⟩ hzL
      have hopen : IsOpen (pt '' {w : ℂ | 0 < w.re}) :=
        OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_re)
      have hz_open : pt z ∈ pt '' {w : ℂ | 0 < w.re} :=
        ⟨z, show 0 < z.re by linarith [hm0_pos, hzB.1], rfl⟩
      obtain ⟨q, hq_open, hq_left⟩ := mem_closure_iff.1 hzL _ hopen hz_open
      obtain ⟨a, ha_pos, rfl⟩ := hq_open
      obtain ⟨y, hy_neg, hay⟩ := hq_left
      have ha_eq : a = (y : ℂ) := OnePoint.coe_injective hay.symm
      rw [ha_eq] at ha_pos
      have : (0 : ℝ) < (-1 : ℝ) * y := hy_neg
      have hypos : 0 < y := by simpa using ha_pos
      linarith
    exact hbox_disj.mono_left hcl_box
  -- Now inject `{i | t0 ≤ first ∧ last ≤ t1 ∧ last - first ≥ η}` into `Fin (Nat.ceil (2 / η) + 2)`!
  set S_bad := {i : N5_3.SideDisks .right c |
    t0 ≤ (N5_3.sideRepresentative i).first ∧ (N5_3.sideRepresentative i).last ≤ t1 ∧
    ¬ Disjoint (closure (onSphere (N5_3.sideRepresentative i).dom)) K_L}
  have hS_long : ∀ i ∈ S_bad, η ≤ (N5_3.sideRepresentative i).last - (N5_3.sideRepresentative i).first := by
    intro i hi
    by_contra hlt
    exact hi.2.2 (hshort_disj i hi.1 hi.2.1 (not_le.1 hlt))
  let hstep : ℝ := η / 2
  have hhstep : 0 < hstep := half_pos hη
  let idx : N5_3.SideDisks .right c → ℕ := fun i =>
    Nat.floor ((N5_3.sideRepresentative i).first / hstep) + 1
  have hidx_mem : ∀ i ∈ S_bad,
      (idx i : ℝ) * hstep ∈ Ioo (N5_3.sideRepresentative i).first (N5_3.sideRepresentative i).last := by
    intro i hi
    have hlong := hS_long i hi
    have hfl_ge : 0 ≤ (N5_3.sideRepresentative i).first / hstep :=
      div_nonneg (N5_3.side_rep_info i).1.1 hhstep.le
    have h1 := Nat.lt_floor_add_one ((N5_3.sideRepresentative i).first / hstep)
    have h2 := Nat.floor_le hfl_ge
    refine ⟨?_, ?_⟩
    · have := (div_lt_iff₀ hhstep).1 h1
      simpa [idx, Nat.cast_add, Nat.cast_one] using this
    · have hle : (Nat.floor ((N5_3.sideRepresentative i).first / hstep) : ℝ) * hstep ≤
          (N5_3.sideRepresentative i).first := (le_div_iff₀ hhstep).1 h2
      dsimp [idx, hstep] at hle ⊢
      push_cast
      linarith
  have hidx_lt : ∀ i ∈ S_bad, idx i < Nat.ceil (1 / hstep) + 1 := by
    intro i hi
    have hm := (hidx_mem i hi).2
    have hl1 : (N5_3.sideRepresentative i).last ≤ 1 := (N5_3.side_rep_info i).1.2.2.1
    have hlt1 : (idx i : ℝ) * hstep < 1 := hm.trans_le hl1
    have hlt2 : (idx i : ℝ) < 1 / hstep := (lt_div_iff₀ hhstep).2 (by simpa [one_mul] using hlt1)
    have hle3 : (1 / hstep) ≤ (Nat.ceil (1 / hstep) : ℝ) := Nat.le_ceil _
    have hlt4 : (idx i : ℝ) < (Nat.ceil (1 / hstep) + 1 : ℕ) := by push_cast; linarith
    exact_mod_cast hlt4
  have hidx_inj : Set.InjOn idx S_bad := by
    intro i hi j hj hij
    by_contra hne
    have hmi := hidx_mem i hi
    have hmj := hidx_mem j hj
    rw [← hij] at hmj
    -- Two distinct `SideDisks` have disjoint open intervals `(first, last)`!
    -- Indeed `t := (idx i : ℝ) * hstep` lies in `Ioo p_i.first p_i.last`, so `t ∉ sideContacts .right c`,
    -- and the unique pocket containing `t` in `(first, last)` has domain `p_i.dom = p_j.dom`, contradicting `i ≠ j`!
    obtain ⟨hpi, hsi, hdi⟩ := N5_3.side_rep_info i
    obtain ⟨hpj, hsj, hdj⟩ := N5_3.side_rep_info j
    have hdisj_int : Disjoint (Ioo (N5_3.sideRepresentative i).first (N5_3.sideRepresentative i).last)
        (Ioo (N5_3.sideRepresentative j).first (N5_3.sideRepresentative j).last) := by
      rw [Set.disjoint_left]
      intro t hti htj
      -- If `t ∈ Ioo p_i.first p_i.last ∩ Ioo p_j.first p_j.last`, then `c.run t` lies in BOTH
      -- `bank p_i.chart .left` and `bank p_j.chart .left`, wait: `(p_i.arc c).openTrace ⊆ frontier p_i.dom`
      -- and by `N3_2` `side_rep_disjoint`: check endpoints `p_i.first, p_i.last ∈ sideContacts .right c`
      -- whereas `Ioo p_j.first p_j.last` is DISJOINT from `sideContacts .right c`!
      have hno_i : ∀ u ∈ Ioo (N5_3.sideRepresentative i).first (N5_3.sideRepresentative i).last,
          u ∉ N5_3.sideContacts .right c := fun u hu => Set.disjoint_left.1 (N5_3.gap_side hc hpi hsi) hu
      have hno_j : ∀ u ∈ Ioo (N5_3.sideRepresentative j).first (N5_3.sideRepresentative j).last,
          u ∉ N5_3.sideContacts .right c := fun u hu => Set.disjoint_left.1 (N5_3.gap_side hc hpj hsj) hu
      have hci := N5_3.side_contacts hpi hsi
      have hcj := N5_3.side_contacts hpj hsj
      have hfi : (N5_3.sideRepresentative i).first = (N5_3.sideRepresentative j).first := by
        rcases lt_trichotomy (N5_3.sideRepresentative i).first (N5_3.sideRepresentative j).first
          with hlt | heq | hgt
        · exact (hno_i _ ⟨hlt, htj.1.trans hti.2⟩ hcj.1).elim
        · exact heq
        · exact (hno_j _ ⟨hgt, hti.1.trans htj.2⟩ hci.1).elim
      have hli : (N5_3.sideRepresentative i).last = (N5_3.sideRepresentative j).last := by
        rcases lt_trichotomy (N5_3.sideRepresentative i).last (N5_3.sideRepresentative j).last
          with hlt | heq | hgt
        · exact (hno_j _ ⟨htj.1.trans hti.2, hlt⟩ hci.2).elim
        · exact heq
        · exact (hno_i _ ⟨hti.1.trans htj.2, hgt⟩ hcj.2).elim
      -- Equal endpoints `first, last` on the same side force equal pocket domains `p_i.dom = p_j.dom`!
      have hdom_eq : (N5_3.sideRepresentative i).dom = (N5_3.sideRepresentative j).dom :=
        N5_3.dom_of_times hc hpi hsi hpj hsj hfi hli
      apply hne
      exact Subtype.ext (hdi.symm.trans (hdom_eq.trans hdj))
    exact Set.disjoint_left.1 hdisj_int hmi hmj
  exact (Set.finite_lt_nat (Nat.ceil (1 / hstep) + 1)).subset
    (fun n hn => by obtain ⟨i, hi, rfl⟩ := hn; exact hidx_lt i hi) |>.of_finite_image hidx_inj

end IGBlueprint.Lib.N6_5
