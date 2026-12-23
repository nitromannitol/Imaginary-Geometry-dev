import IGBlueprint.Lib.N77_3FinFirstGap
import IGBlueprint.Lib.N77_3FinBack
import IGBlueprint.Lib.N77_3FinBare
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N59_2MapSimple
import IGBlueprint.Lib.N13_1FinRat

/-!
# Node 77.3: weights which the path does not see

`strip`: two legal words with the same left marks, whose right partial sums vanish at `0` and at `∞`, have the same null
events of paths in the open half-plane. `zero_iff`: a legal word whose partial sums vanish at `0` and at `∞` has the null
events of the chord without weights.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib.N13_2Fin
open IGBlueprint.Lib.N6_4Fin (Incl rl trace_map_on cpt_half fl sw fl_fl fl_cont fl_closed fl_half chordal_sw sw_legal lens lensQ lens_incl lens_gap lens_cover lens_real)
open IGBlueprint.Lib.N8_1Fin (mvM)
open IGBlueprint.Lib.N7_3Fin (Emb realPt_inj realPt_mem realPt_not_half closed_cases sign_sq)
open IGBlueprint.Lib.N9_3Fin (trace_split)
open IGBlueprint.Lib.N5_3Fin (Good)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k a b : ℝ} {F : SphereMap} {T : ℝ ≃o ℝ} {v : Word}

/-- The word with the left marks of `v`, read through the boundary map, and no right marks. -/
def lefts (T : ℝ ≃o ℝ) (v : Word) : Word := ⟨mvM T.symm v.left, []⟩

theorem cum_nil {w : Word} {e : Side} (h : w.atSide e = []) (r : ℝ) : w.cum e r = 0 := by
  rw [N14_1.cum_list', h]; rfl

theorem lefts_legal (h0 : T 0 = 0) (hv : v.legal) : (lefts T v).legal := by
  have hord : (lefts T v).ordered := by
    refine ordered_of (fun e m hm => ?_) fun e => ?_
    · cases e
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 (show m ∈ mvM T.symm v.left from hm)
        exact side_symm h0 (side_nonneg hv.1 (e := .left) hn)
      · exact absurd (show m ∈ ([] : Marks) from hm) (by simp)
    · cases e
      · exact List.pairwise_map.2 ((pairwise_of hv.1 .left).imp fun h => symm_le (e := .left) h)
      · exact List.Pairwise.nil
  refine ⟨hord, fun e r hr => ?_⟩
  cases e
  · have h1 : 0 ≤ Side.left.sign * (Side.left.sign * r) := by rw [← mul_assoc, sign_sq, one_mul]; exact hr
    have h2 : |Side.left.sign * r| = r := by rw [abs_side h1, ← mul_assoc, sign_sq, one_mul]
    rw [← h2, cum_symm (w := lefts T v) h0 hv.1 (e := .left) rfl h1]
    exact hv.2 _ _ (abs_nonneg _)
  · rw [cum_nil rfl]; norm_num

/-- Off the gap the marks and the partial sums agree. -/
theorem lefts_info (hF : Inc .left F T a b) (hv : v.legal) (h0 : v.cum .right 0 = 0) (ht : v.total .right = 0)
    (hm : ∀ m ∈ v.right, m.1 ≠ 0 → realPt m.1 ∉ F '' closure half) :
    ∀ y ∉ Gap .left a b, y ≠ 0 → (y ∈ (lefts T v).marks ↔ T y ∈ v.marks) ∧ ∀ e : Side, y ∈ e.ray →
      (lefts T v).cum e |y| = v.cum e |T y| := by
  have ha := hF.incl.apos
  have hgap : ∀ m ∈ v.right, m.1 ≠ 0 → T.symm m.1 ∈ Gap .left a b := fun m hm1 hm0 => by
    by_contra hn
    refine hm m hm1 hm0 ⟨_, realPt_mem (T.symm m.1), ?_⟩
    rw [hF.real _ hn, T.apply_symm_apply]
  have hG : ∀ {y : ℝ}, y ∈ Gap .left a b ↔ y ∈ Icc a b := fun {y} => by
    show Side.left.opp.sign * y ∈ Icc a b ↔ _
    simp [Side.opp, Side.sign]
  intro y hy hy0
  have hTy : T y ≠ 0 := fun h => hy0 (T.injective (h.trans hF.zero.symm))
  refine ⟨?_, fun e he => ?_⟩
  · rw [N7_1H.mem_marks, N7_1H.mem_marks]
    constructor
    · rintro (h | ⟨m, hm1, h⟩ | ⟨m, hm1, h⟩)
      · exact absurd h hy0
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 (show m ∈ mvM T.symm v.left from hm1)
        exact .inr (.inl ⟨n, hn, by rw [← h]; exact (T.apply_symm_apply _).symm⟩)
      · exact absurd (show m ∈ ([] : Marks) from hm1) (by simp)
    · rintro (h | ⟨m, hm1, h⟩ | ⟨m, hm1, h⟩)
      · exact absurd h hTy
      · refine .inr (.inl ⟨_, List.mem_map.2 ⟨m, hm1, rfl⟩, ?_⟩)
        simp only
        rw [h, T.symm_apply_apply]
      · exfalso
        have := hgap m hm1 (by rw [h]; exact hTy)
        rw [h, T.symm_apply_apply] at this
        exact hy this
  · cases e
    · exact cum_symm (w := lefts T v) hF.zero hv.1 (e := .left) rfl (le_of_lt he)
    · have hy2 : 0 < Side.right.sign * y := he
      rw [cum_nil rfl]
      have hy3 : 0 < y := by simpa [Side.sign] using hy2
      have hle : ∀ m ∈ v.right, (|m.1| ≤ |T y| ↔ |T.symm m.1| ≤ |y|) := fun m hm1 =>
        (abs_le_iff hF.zero (side_nonneg hv.1 (e := .right) hm1) hy2.le).symm
      have hpos : ∀ m ∈ v.right, 0 ≤ T.symm m.1 := fun m hm1 => by
        have := side_symm hF.zero (e := .right) (side_nonneg hv.1 (e := .right) hm1)
        simpa [Side.sign] using this
      rw [N14_1.cum_list']
      by_cases h : a ≤ y
      · have h1 : b < y := not_le.1 fun h' => hy (hG.2 ⟨h, h'⟩)
        rw [← ht, total_list]
        refine congrArg List.sum (List.map_congr_left fun m hm1 => ?_)
        have hm1' : m ∈ v.right := hm1
        have : |m.1| ≤ |T y| := by
          rw [hle m hm1']
          by_cases hm0 : m.1 = 0
          · rw [hm0, symm_zero hF.zero, abs_zero]; exact abs_nonneg _
          · rw [abs_of_nonneg (hpos m hm1'), abs_of_pos hy3]
            exact (hG.1 (hgap m hm1' hm0)).2.trans h1.le
        rw [ite_eq_left this]
      · refine h0.symm.trans ?_
        rw [N14_1.cum_list']
        refine congrArg List.sum (List.map_congr_left fun m hm1 => ?_)
        have hm1' : m ∈ v.right := hm1
        refine if_congr ?_ rfl rfl
        by_cases hm0 : m.1 = 0
        · rw [hm0]; simp
        · refine ⟨fun h' => absurd (abs_nonpos_iff.1 h') hm0, fun h' => ?_⟩
          rw [hle m hm1', abs_of_nonneg (hpos m hm1'), abs_of_pos hy3] at h'
          exact absurd ((hG.1 (hgap m hm1' hm0)).1.trans h') h

/-- The domination through a gap on the right. -/
theorem lefts_fwd (hk : ordinary k) (hF : Inc .left F T a b) (hv : v.legal) (h0 : v.cum .right 0 = 0)
    (ht : v.total .right = 0) (hm : ∀ m ∈ v.right, m.1 ≠ 0 → realPt m.1 ∉ F '' closure half) {P : Curve → Prop}
    (hP : ∀ᵐ c ∂chordal k v, P c) : ∀ᵐ c ∂chordal k (lefts T v), P (c.map F) := by
  have hw := lefts_legal hF.zero hv
  refine ae_of_ae_map (N14_1.aemeasurable_map_chordal hk.1 hw.1 hF.emb.cont)
    ((side_low hk hF hw hv (lefts_info hF hv h0 ht hm) (miss_ray hk hw hF.incl.apos fun r _ => cum_nil rfl r)).ae_le hP)

/-- The converse. -/
theorem lefts_back (hk : ordinary k) (hF : Inc .left F T a b) (hv : v.legal) (h0 : v.cum .right 0 = 0)
    (ht : v.total .right = 0) (hm : ∀ m ∈ v.right, m.1 ≠ 0 → realPt m.1 ∉ F '' closure half) {P : Curve → Prop}
    (hP : ∀ᵐ c ∂chordal k (lefts T v), P (c.map F)) :
    ∀ᵐ c ∂chordal k v, c.trace ⊆ F '' (closure half \ realPt '' Ici a) → P c := by
  have hw := lefts_legal hF.zero hv
  have hinfo := lefts_info hF hv h0 ht hm
  refine stage_back hk hF.incl hw hv (fun x hx => ?_) hP
  have hyG : x ∉ Gap .left a b := by
    show Side.left.opp.sign * x ∉ Icc a b
    simpa [Side.opp, Side.sign] using hx
  have e1 : rl F x = T x := by unfold rl; rw [hF.real x hyG]; rfl
  show (x ∈ (lefts T v).marks ↔ rl F x ∈ v.marks) ∧ (x ∉ (lefts T v).marks → v.heights k (rl F x) = (lefts T v).heights k x)
  rw [e1]
  by_cases hy0 : x = 0
  · have h2 : (0 : ℝ) ∈ (lefts T v).marks := (N7_1H.mem_marks _ 0).2 (.inl rfl)
    have h3 : (0 : ℝ) ∈ v.marks := (N7_1H.mem_marks v 0).2 (.inl rfl)
    rw [hy0, hF.zero]
    exact ⟨⟨fun _ => h3, fun _ => h2⟩, fun h4 => (h4 h2).elim⟩
  · obtain ⟨h1, h2⟩ := hinfo x hyG hy0
    refine ⟨h1, fun h3 => ?_⟩
    have h6 : T x ∉ v.marks := fun h => h3 (h1.2 h)
    rcases lt_or_gt_of_ne hy0 with h4 | h4
    · have he : x ∈ Side.left.ray := by show 0 < Side.left.sign * x; simpa [Side.sign] using h4
      have he' : T x ∈ Side.left.ray := by
        have := T.strictMono h4; rw [hF.zero] at this
        show 0 < Side.left.sign * T x; simpa [Side.sign] using this
      rw [heights_cum hv.1 he' h6, heights_cum hw.1 he h3, h2 _ he]
    · have he : x ∈ Side.right.ray := by show 0 < Side.right.sign * x; simpa [Side.sign] using h4
      have he' : T x ∈ Side.right.ray := by
        have := T.strictMono h4; rw [hF.zero] at this
        show 0 < Side.right.sign * T x; simpa [Side.sign] using this
      rw [heights_cum hv.1 he' h6, heights_cum hw.1 he h3, h2 _ he]

/-- **Weights on the right which the path does not see.** -/
theorem strip (hk : ordinary k) {v v' : Word} (hv : v.legal) (hv' : v'.legal) (hl : v.left = v'.left)
    (h0 : v.cum .right 0 = 0) (ht : v.total .right = 0) (h0' : v'.cum .right 0 = 0) (ht' : v'.total .right = 0)
    {P : Curve → Prop} (hP : ∀ᵐ c ∂chordal k v, c.openTrace ⊆ half → P c) :
    ∀ᵐ c ∂chordal k v', c.openTrace ⊆ half → P c := by
  -- an interval around all right marks
  obtain ⟨p, q, hp, hpq, hpm⟩ : ∃ p q : ℝ, 0 < p ∧ p < q ∧ ∀ m ∈ v.right ++ v'.right, m.1 ≠ 0 → m.1 ∈ Ioo p q := by
    have hpos : ∀ m ∈ v.right ++ v'.right, 0 ≤ m.1 := fun m hm => by
      rcases List.mem_append.1 hm with h | h
      · simpa [Side.sign] using side_nonneg hv.1 (e := .right) h
      · simpa [Side.sign] using side_nonneg hv'.1 (e := .right) h
    generalize v.right ++ v'.right = l at hpos
    induction l with
    | nil => exact ⟨1, 2, one_pos, one_lt_two, by simp⟩
    | cons n l ih =>
      obtain ⟨p, q, h1, h2, h3⟩ := ih fun m hm => hpos m (List.mem_cons_of_mem _ hm)
      by_cases hn : n.1 = 0
      · refine ⟨p, q, h1, h2, fun m hm hm0 => ?_⟩
        rcases List.mem_cons.1 hm with rfl | h
        · exact absurd hn hm0
        · exact h3 m h hm0
      · have hn' : 0 < n.1 := lt_of_le_of_ne (hpos n List.mem_cons_self) (Ne.symm hn)
        refine ⟨min p (n.1 / 2), max q (2 * n.1), lt_min h1 (by linarith),
          (min_le_left _ _).trans_lt (h2.trans_le (le_max_left _ _)), fun m hm hm0 => ?_⟩
        rcases List.mem_cons.1 hm with rfl | h
        · exact ⟨(min_le_right _ _).trans_lt (by linarith), lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
        · exact ⟨(min_le_left _ _).trans_lt (h3 m h hm0).1, (h3 m h hm0).2.trans_le (le_max_left _ _)⟩
  have key : ∀ᵐ c ∂chordal k v', ∀ s : ℚ, (0 : ℝ) < s → (s : ℝ) < 1 →
      c.trace ⊆ lens p q s '' (closure half \ realPt '' Ici p) → c.openTrace ⊆ half → P c := by
    refine ae_all_iff.2 fun s => ?_
    by_cases hs : (0 : ℝ) < s
    swap
    · exact .of_forall fun c h => absurd h hs
    by_cases hs1 : (s : ℝ) < 1
    swap
    · exact .of_forall fun c _ h => absurd h hs1
    obtain ⟨T, hT⟩ := Inc.ofIncl (s := .left) (F := lens p q s) (lens_incl hp hpq hs hs1)
    have hg : ∀ j ∈ Ioo p q, realPt j ∉ lens p q s '' closure half := fun j hj => lens_gap hpq hs hs1 hp hj
    have h1 := lefts_fwd hk hT hv h0 ht (fun m hm hm0 => hg _ (hpm m (List.mem_append_left _ hm) hm0)) hP
    have h2 : lefts T v = lefts T v' := by unfold lefts; rw [hl]
    rw [h2] at h1
    have h3 := lefts_back hk hT hv' h0' ht' (fun m hm hm0 => hg _ (hpm m (List.mem_append_right _ hm) hm0))
      (P := fun c => c.openTrace ⊆ half → P c) h1
    filter_upwards [h3] with c h4 _ _ h5 h6
    exact h4 h5 h6
  filter_upwards [key, N5_3Fin.legal_good hk hv'] with c h1 h2 h3
  have hcl : ∀ y ∈ c.trace, y ∈ half ∨ y = pt 0 ∨ y = pole := fun y hy => by
    rcases trace_split c hy with h | h | h
    · exact .inl (h3 h)
    · exact .inr (.inl (h.trans h2.2.1))
    · exact .inr (.inr (h.trans h2.2.2.1))
  have hnr : ∀ x : ℝ, x ≠ 0 → realPt x ∉ c.trace := fun x hx hm => by
    rcases hcl _ hm with h | h | h
    · exact realPt_not_half x h
    · exact hx (realPt_inj (h.trans N7_3Fin.realPt_zero.symm))
    · exact OnePoint.coe_ne_infty _ h
  obtain ⟨s₀, hs₀, hcov⟩ := lens_cover hp hpq (N4_1.isCompact_trace c) h2.2.2.2 (disjoint_left.2 (by
    rintro _ hy ⟨x, hx, rfl⟩
    exact hnr x (hp.trans_le hx.1).ne' hy))
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt hs₀ zero_lt_one)
  have hr0 : (0 : ℝ) < r := (le_max_right _ _).trans_lt hr1
  refine h1 r hr0 hr2 (fun y hy => ?_) h3
  obtain ⟨x, hx, hn, e⟩ := hcov r ⟨(le_max_left _ _).trans_lt hr1, hr2⟩ hr0 y hy
  refine ⟨x, ⟨hx, ?_⟩, e⟩
  rintro ⟨t, ht, rfl⟩
  have hI := lens_incl hp hpq hr0 hr2
  obtain ⟨y', -, hy'⟩ := lens_real hp hpq hr0 fun h => hn ⟨t, h, rfl⟩
  rw [hy'] at e
  have h5 : y' = 0 := by
    by_contra h6
    exact hnr y' h6 (e ▸ hy)
  rw [h5, N7_3Fin.realPt_zero, ← hI.zero] at hy'
  have := realPt_inj ((hI.inj (realPt_mem t) N17_2Chart.pt_zero_mem hy').trans N7_3Fin.realPt_zero.symm)
  have hpt : p ≤ t := ht
  linarith

theorem sw_sw (s : Side) (v : Word) : sw s (sw s v) = v := by
  cases s
  · rfl
  · show v.swap.swap = v
    cases v; simp [Word.swap, Function.comp_def]

theorem open_fl {c : Curve} (hc : Good c) (s : Side) : (c.map (fl s)).openTrace ⊆ half ↔ c.openTrace ⊆ half := by
  have key : ∀ {d : Curve}, Good d → d.openTrace ⊆ half → (d.map (fl s)).openTrace ⊆ half := by
    intro d hd h
    rw [N59_2.map_openTrace hd.1 (fl_cont s) (N6_4Fin.fl_inj s)]
    rintro _ ⟨p, hp, rfl⟩
    exact fl_half s (h hp)
  refine ⟨fun h => ?_, key hc⟩
  have h1 : (c.map (fl s)).openTrace = fl s '' c.openTrace :=
    N59_2.map_openTrace hc.1 (fl_cont s) (N6_4Fin.fl_inj s)
  intro p hp
  rw [← fl_fl s p]
  exact fl_half s (h (h1.ge ⟨p, hp, rfl⟩))

/-- Reflection of the null events. -/
theorem ae_sw (hk : ordinary k) {v : Word} (hv : v.legal) (s : Side) {P : Curve → Prop}
    (h : ∀ᵐ c ∂chordal k v, c.openTrace ⊆ half → P c) :
    ∀ᵐ c ∂chordal k (sw s v), c.openTrace ⊆ half → P (c.map (fl s)) := by
  have hsw : chordal k v = (chordal k (sw s v)).map fun c => c.map (fl s) := by
    rw [← chordal_sw hk.1 (sw_legal hv s).1 s, sw_sw]
  rw [hsw] at h
  filter_upwards [ae_of_ae_map (N17_2Chart.continuous_mapCurve (fl_cont s)).measurable.aemeasurable h,
    N5_3Fin.legal_good hk (sw_legal hv s)] with c h1 h2 h3
  exact h1 ((open_fl h2 s).2 h3)

/-- **Weights which the path does not see.** -/
theorem zero_iff (hk : ordinary k) {v : Word} (hv : v.legal) (h0 : ∀ s, v.cum s 0 = 0) (ht : ∀ s, v.total s = 0)
    {P : Curve → Prop} :
    (∀ᵐ c ∂chordal k v, c.openTrace ⊆ half → P c) ↔ ∀ᵐ c ∂chordal k .bare, P c := by
  -- the word with the left marks only, and its reflection
  have l1 : (⟨v.left, []⟩ : Word).legal := by
    refine ⟨ordered_of (fun e m hm => ?_) fun e => ?_, fun e r hr => ?_⟩
    · cases e
      · exact side_nonneg hv.1 (e := .left) hm
      · exact absurd (show m ∈ ([] : Marks) from hm) (by simp)
    · cases e
      · exact pairwise_of hv.1 .left
      · exact List.Pairwise.nil
    · cases e
      · have h1 := hv.2 .left r hr
        rw [N14_1.cum_list'] at h1 ⊢
        exact h1
      · rw [cum_nil rfl]; norm_num
  set u : Word := ⟨v.left, []⟩ with hu
  have u0 : u.cum .right 0 = 0 := cum_nil rfl 0
  have ut : u.total .right = 0 := by rw [total_list]; rfl
  set u' : Word := sw .right u with hu'
  have l2 : u'.legal := sw_legal l1 .right
  have cl : ∀ r, u.cum .left r = v.cum .left r := fun r => by rw [N14_1.cum_list', N14_1.cum_list']; rfl
  have tl : u.total .left = v.total .left := by rw [total_list, total_list]; rfl
  have a0 : u'.cum .right 0 = 0 := by rw [hu', cum_sw]; exact (cl 0).trans (h0 _)
  have at' : u'.total .right = 0 := by
    have h1 : u'.right = u.left.map fun p => (-p.1, p.2) := rfl
    rw [total_list]
    show (u'.right.map Prod.snd).sum = 0
    rw [h1, List.map_map]
    refine Eq.trans ?_ (tl.trans (ht _))
    rw [total_list]; rfl
  have hl : u'.left = Word.bare.left := rfl
  have b0 : Word.bare.cum .right 0 = 0 := cum_bare _ _
  have bt : Word.bare.total .right = 0 := by rw [total_list]; rfl
  have hmid := N13_1Fin.bare_mid hk
  constructor
  · intro h
    have h1 := strip hk hv l1 rfl (h0 _) (ht _) u0 ut h
    have h2 := ae_sw hk l1 .right h1
    have h3 := strip hk l2 bare_ok hl a0 at' b0 bt h2
    have h4 := ae_sw hk bare_ok .right h3
    rw [bare_sw] at h4
    filter_upwards [h4, hmid] with c h5 h6
    have h7 := h5 h6.2.2
    rwa [map_fl_fl h6.1.2.2] at h7
  · intro h
    have h1 := ae_sw hk bare_ok .right (P := P) (h.mono fun c hc _ => hc)
    rw [bare_sw] at h1
    have h2 := strip hk bare_ok l2 hl.symm b0 bt a0 at' h1
    have h3 := ae_sw hk l2 .right h2
    rw [hu', sw_sw] at h3
    have h4 := strip hk l1 hv rfl u0 ut (h0 _) (ht _) h3
    filter_upwards [h4, N5_3Fin.legal_good hk hv] with c h5 h6 h7
    have h8 := h5 h7
    rwa [map_fl_fl h6.2.2.2] at h8

end IGBlueprint.Lib.N77_3Fin.Sup
