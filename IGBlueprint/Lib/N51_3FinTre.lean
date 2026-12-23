import IGBlueprint.Lib.N51_3FinSep
import IGBlueprint.Lib.N51_3FinTwg
import IGBlueprint.Lib.N51_1FinTreBdy

/-!
# Node 51.3: the branches as a tree

`BTree S B`: what is used of the branches `B v` to a set `S` of boundary points. `bg c ℓ` is the beginning of `c` of the length `ℓ`.
`Two`: the facts on the common beginning of two branches. The two branches separate at the first visit of the interval between
their targets (`BTree.fork`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (Lc Lc_part Lc_nonneg part_part part_zero_one)
open IGBlueprint.Lib.N36_2Fin (Past isClosed_past past_mono Ends)
open IGBlueprint.Lib.N49_3Fin (trace_part trace_prefix compact_trace isOpen_off)
open IGBlueprint.Lib.StrongMarkov (prefix_trans prefix_part prefix_self_part)
open IGBlueprint.Lib.N51_1Fin.Tre (Av av_time av_open closed_trace trace_past)

local notation "I" => unitInterval

/-! ### Beginnings of a given length -/

/-- The beginning of the length `ℓ`. -/
def bg (c : Curve) (ℓ : ℝ) : Curve := c.part 0 (ℓ / Lc c)

section
variable {c d A : Curve} {ℓ ℓ' : ℝ}

theorem frac_mem (hc : 0 < Lc c) (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ Lc c) : ℓ / Lc c ∈ I := ⟨div_nonneg h0 hc.le, (div_le_one hc).2 h1⟩

theorem bg_len (hc : 0 < Lc c) (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ Lc c) : Lc (bg c ℓ) = ℓ := by
  unfold bg; rw [Lc_part c (frac_mem hc h0 h1), div_mul_cancel₀ _ hc.ne']

theorem bg_prefix (hc : 0 < Lc c) (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ Lc c) : (bg c ℓ).Prefix c := prefix_self_part (frac_mem hc h0 h1)

theorem bg_mono (hc : 0 < Lc c) (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ ℓ') (h2 : ℓ' ≤ Lc c) : (bg c ℓ).Prefix (bg c ℓ') :=
  prefix_part (frac_mem hc h0 (h1.trans h2)) (frac_mem hc (h0.trans h1) h2) (div_le_div_of_nonneg_right h1 hc.le)

theorem bg_all (hc : 0 < Lc c) : bg c (Lc c) = c := by unfold bg; rw [div_self hc.ne', part_zero_one]

theorem len_le (h : A.Prefix c) : Lc A ≤ Lc c := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [Lc_part c ht]; exact mul_le_of_le_one_left (Lc_nonneg c) ht.2

theorem eq_bg (hc : 0 < Lc c) (h : A.Prefix c) : A = bg c (Lc A) := by
  obtain ⟨t, ht, rfl⟩ := h
  unfold bg
  rw [Lc_part c ht, mul_div_cancel_right₀ _ hc.ne']

theorem prefix_iff (hc : 0 < Lc c) : A.Prefix c ↔ Lc A ≤ Lc c ∧ A = bg c (Lc A) :=
  ⟨fun h => ⟨len_le h, eq_bg hc h⟩, fun h => by rw [h.2]; exact bg_prefix hc (Lc_nonneg A) h.1⟩

theorem bg_common (hc : 0 < Lc c) (hd : 0 < Lc d) (h1 : A.Prefix c) (h2 : A.Prefix d) (h0 : 0 ≤ ℓ) (hℓ : ℓ ≤ Lc A) : bg c ℓ = bg d ℓ := by
  have h3 := bg_mono hc h0 hℓ (len_le h1)
  rw [← eq_bg hc h1] at h3
  have h4 := eq_bg hd (prefix_trans h3 h2)
  rwa [bg_len hc h0 (hℓ.trans (len_le h1))] at h4

theorem bg_trace (hc : 0 < Lc c) (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ Lc c) : (bg c ℓ).trace = Past c (ℓ / Lc c) := trace_past c (frac_mem hc h0 h1)

theorem bg_finish (hc : 0 < Lc c) (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ Lc c) : (bg c ℓ).finish = c.run (ℓ / Lc c) := by
  have := N1_1.part_run c (frac_mem hc h0 h1) (s := 1) ⟨zero_le_one, le_rfl⟩
  rw [mul_one] at this; exact this

end

/-! ### Two targets -/

theorem av_symm {u v : Sph} {B : Curve} (h : Av u v B) : Av v u B := by
  obtain ⟨h1, h2, A, h3, h4, h5⟩ := h; exact ⟨h2, h1, A, h3, h5, h4⟩

theorem toSplit_symm (c : Curve) (u v : Sph) : c.toSplit half u v = c.toSplit half v u := by
  have : ∀ t, availableTogether half u v c t ↔ availableTogether half v u c t := fun t => ⟨av_symm, av_symm⟩
  unfold Curve.toSplit
  simp only [this]

/-- A connected set off `B` with two unvisited points in its closure. -/
theorem av_of_conn {u v : Sph} {B : Curve} {W : Set Sph} (hu : u ∉ B.trace) (hv : v ∉ B.trace) (hW : W ⊆ half \ B.trace) (hp : IsPreconnected W)
    (hn : W.Nonempty) (huW : u ∈ closure W) (hvW : v ∈ closure W) : Av u v B := by
  obtain ⟨x, hx⟩ := hn
  have h := hp.subset_connectedComponentIn hx hW
  exact ⟨hu, hv, _, ⟨x, hW hx, rfl⟩, closure_mono h huW, closure_mono h hvW⟩

theorem av_conn {u v : Sph} {B : Curve} (h : Av u v B) :
    ∃ W ⊆ half \ B.trace, IsPreconnected W ∧ W.Nonempty ∧ u ∈ closure W ∧ v ∈ closure W := by
  obtain ⟨-, -, A, ⟨x, hx, rfl⟩, h4, h5⟩ := h
  exact ⟨_, connectedComponentIn_subset _ _, isPreconnected_connectedComponentIn, ⟨x, mem_connectedComponentIn hx⟩, h4, h5⟩

theorem av_mono {u v : Sph} {B B' : Curve} (h : B'.trace ⊆ B.trace) (ha : Av u v B) : Av u v B' := by
  obtain ⟨W, h1, h2, h3, h4, h5⟩ := av_conn ha
  exact av_of_conn (fun h' => ha.1 (h h')) (fun h' => ha.2.1 (h h')) (h1.trans (diff_subset_diff_right h)) h2 h3 h4 h5

/-- An interior point may be put between. -/
theorem av_mid {u v : Sph} {B : Curve} (h : Av u v B) : ∃ q ∈ H, Av u (pt q) B ∧ Av v (pt q) B := by
  obtain ⟨W, h1, h2, ⟨x, hx⟩, h4, h5⟩ := av_conn h
  have hx' := h1 hx
  obtain ⟨q, hq, rfl⟩ := hx'.1
  exact ⟨q, hq, av_of_conn h.1 hx'.2 h1 h2 ⟨_, hx⟩ h4 (subset_closure hx), av_of_conn h.2.1 hx'.2 h1 h2 ⟨_, hx⟩ h5 (subset_closure hx)⟩

theorem av_trans {u v : Sph} {q : ℂ} (hq : q ∈ H) {B : Curve} (h : Av u (pt q) B) (h' : Av v (pt q) B) : Av u v B := by
  have hs : ∀ {w : Sph}, Av w (pt q) B → w ∈ closure (connectedComponentIn (half \ B.trace) (pt q)) := by
    rintro w ⟨h1, h2, A, h3, h4, h5⟩
    obtain ⟨x, hx, rfl⟩ := h3
    have hx' : pt q ∈ connectedComponentIn (half \ B.trace) x := by
      have ho := (isOpen_off B).connectedComponentIn (x := pt q)
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 h5 _ ho (mem_connectedComponentIn ⟨N6_6.pt_mem_half hq, h2⟩)
      rw [connectedComponentIn_eq hy', ← connectedComponentIn_eq hy]
      exact mem_connectedComponentIn ⟨N6_6.pt_mem_half hq, h2⟩
    rwa [← connectedComponentIn_eq hx']
  have hm : pt q ∈ half \ B.trace := ⟨N6_6.pt_mem_half hq, h.2.1⟩
  exact av_of_conn h.1 h'.1 (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn ⟨_, mem_connectedComponentIn hm⟩ (hs h) (hs h')

/-- Availability of two boundary targets persists for a short time. -/
theorem av_open2 {c : Curve} {u v : Sph} (hu : u ∈ closure half) (hv : v ∈ closure half) {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1)
    (h : Av u v (c.part 0 s)) : ∃ t ∈ Ioc s 1, Av u v (c.part 0 t) := by
  obtain ⟨q, hq, h1, h2⟩ := av_mid h
  obtain ⟨t1, ht1, a1⟩ := av_open hu hq hs h1
  obtain ⟨t2, ht2, a2⟩ := av_open hv hq hs h2
  have hm : min t1 t2 ∈ Ioc s 1 := ⟨lt_min ht1.1 ht2.1, (min_le_left _ _).trans ht1.2⟩
  have hmI : min t1 t2 ∈ I := ⟨hs.1.trans hm.1.le, hm.2⟩
  have t1I : t1 ∈ I := ⟨hs.1.trans ht1.1.le, ht1.2⟩
  have t2I : t2 ∈ I := ⟨hs.1.trans ht2.1.le, ht2.2⟩
  refine ⟨_, hm, av_trans hq (av_mono ?_ a1) (av_mono ?_ a2)⟩
  · rw [trace_past c hmI, trace_past c t1I]; exact past_mono _ (min_le_left _ _)
  · rw [trace_past c hmI, trace_past c t2I]; exact past_mono _ (min_le_right _ _)

/-! ### The tree -/

/-- What is used of the branches to the boundary points in `S`. -/
structure BTree (S : Set Sph) (B : Sph → Curve) : Prop where
  sub : S ⊆ frontier half
  start : ∀ v ∈ S, v ≠ pt 0 → (B v).start = pt 0
  trace : ∀ v ∈ S, v ≠ pt 0 → (B v).trace ⊆ closure half
  runs : ∀ v ∈ S, v ≠ pt 0 → N51_1Fin.Tre.Runs (B v) v
  fresh : ∀ v ∈ S, v ≠ pt 0 → ∀ s t, 0 ≤ s → s < t → t ≤ 1 → ∃ r ∈ Ioo s t, (B v).run r ∈ half \ Past (B v) s
  split : ∀ u ∈ S, ∀ v ∈ S, u ≠ pt 0 → v ≠ pt 0 → u ≠ v → (B u).toSplit half u v = (B v).toSplit half u v
  miss : ∀ u ∈ S, ∀ v ∈ S, u ≠ pt 0 → v ≠ pt 0 → u ≠ v → u ∈ (B v).trace →
    (sg v < 0 → sg u < sg v ∨ 0 < sg u) ∧ (0 < sg v → sg v < sg u ∨ sg u < 0)

/-- Two branches, read at the length `κ` of the separation. -/
structure Two (c d : Curve) (u v : Sph) (κ : ℝ) : Prop where
  pos : 0 < κ
  lc : κ ≤ Lc c
  ld : κ ≤ Lc d
  eq : bg c κ = bg d κ
  max : ∀ ℓ, 0 ≤ ℓ → ℓ ≤ Lc c → ℓ ≤ Lc d → bg c ℓ = bg d ℓ → ℓ ≤ κ
  av : ∀ ℓ, 0 ≤ ℓ → ℓ < κ → Av u v (bg c ℓ)
  not : ¬ Av u v (bg c κ)

variable {S : Set Sph} {B : Sph → Curve}

theorem BTree.len (h : BTree S B) {v : Sph} (hv : v ∈ S) (h0 : v ≠ pt 0) : 0 < Lc (B v) :=
  N1_1.Lc_pos_of_ne (by rw [h.start v hv h0]; exact fun e => h0 (e.trans (h.runs v hv h0).1.1).symm)

theorem BTree.clo (h : BTree S B) {v : Sph} (hv : v ∈ S) : v ∈ closure half := frontier_subset_closure (h.sub hv)

theorem BTree.two (h : BTree S B) {u v : Sph} (hu : u ∈ S) (hv : v ∈ S) (hu0 : u ≠ pt 0) (hv0 : v ≠ pt 0) (huv : u ≠ v) :
    Two (B u) (B v) u v (Lc ((B u).toSplit half u v)) := by
  set c := B u with hcdef
  set d := B v with hddef
  have hc : 0 < Lc c := h.len hu hu0
  have hd : 0 < Lc d := h.len hv hv0
  obtain ⟨h1, h2⟩ := N36_2Fin.split_facts c u v
  obtain ⟨g1, g2⟩ := N36_2Fin.split_facts d u v
  set τ := sSup (insert 0 {t ∈ I | availableTogether half u v c t}) with hτ
  set τ' := sSup (insert 0 {t ∈ I | availableTogether half u v d t}) with hτ'
  have hs : c.part 0 τ = d.part 0 τ' := h.split u hu v hv hu0 hv0 huv
  have eκ : Lc (c.toSplit half u v) = τ * Lc c := Lc_part c h1
  have eκ' : Lc (c.toSplit half u v) = τ' * Lc d := by
    rw [show c.toSplit half u v = d.part 0 τ' from hs, Lc_part d g1]
  set κ := Lc (c.toSplit half u v) with hκ
  have fc : κ / Lc c = τ := by rw [eκ, mul_div_cancel_right₀ _ hc.ne']
  have fd : κ / Lc d = τ' := by rw [eκ', mul_div_cancel_right₀ _ hd.ne']
  have hκc : κ ≤ Lc c := by rw [eκ]; exact mul_le_of_le_one_left hc.le h1.2
  have hκd : κ ≤ Lc d := by rw [eκ']; exact mul_le_of_le_one_left hd.le g1.2
  have hE := (h.runs u hu hu0).1
  have hE' := (h.runs v hv hv0).1
  -- at the start both are available
  have a0 : Av u v (c.part 0 0) := by
    have ht : (c.part 0 0).trace = {pt 0} := by
      rw [trace_past c ⟨le_rfl, zero_le_one⟩]; unfold Past
      rw [Icc_self, image_singleton]; exact congrArg _ (h.start u hu hu0)
    have hh : half ⊆ half \ (c.part 0 0).trace := fun x hx => ⟨hx, by
      rw [ht]; rintro rfl; exact N7_3Fin.realPt_not_half 0 (by rw [N7_3Fin.realPt_zero]; exact hx)⟩
    exact av_of_conn (by rw [ht]; exact hu0) (by rw [ht]; exact hv0) hh N1_2.isRegion_half.2.isPreconnected ⟨pt Complex.I, N6_6.pt_mem_half (by
      show 0 < Complex.I.im; simp)⟩ (h.clo hu) (h.clo hv)
  have hτ0 : 0 < τ := by
    obtain ⟨t, ht, a⟩ := av_open2 (h.clo hu) (h.clo hv) ⟨le_rfl, zero_lt_one⟩ a0
    exact ht.1.trans_le (h2 t ⟨ht.1.le, ht.2⟩ (av_time.2 a))
  have hno : ¬ Av u v (c.part 0 τ) := by
    intro ha
    rcases h1.2.lt_or_eq with h3 | h3
    · obtain ⟨t, ht, a⟩ := av_open2 (h.clo hu) (h.clo hv) ⟨h1.1, h3⟩ ha
      exact absurd (h2 t ⟨h1.1.trans ht.1.le, ht.2⟩ (av_time.2 a)) (not_le.2 ht.1)
    · refine ha.1 ?_
      rw [h3, trace_past c ⟨zero_le_one, le_rfl⟩]
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, hE.1⟩
  refine ⟨by rw [eκ]; exact mul_pos hτ0 hc, hκc, hκd, by unfold bg; rw [fc, fd]; exact hs, ?_, ?_, by unfold bg; rwa [fc]⟩
  · intro ℓ h0 hℓ hℓ' he
    by_contra! hlt
    refine hno ?_
    have hκ0 : 0 ≤ κ := Lc_nonneg _
    have s1 : κ / Lc c < ℓ / Lc c := div_lt_div_of_pos_right hlt hc
    have s2 : κ / Lc d < ℓ / Lc d := div_lt_div_of_pos_right hlt hd
    have m1 := frac_mem hc h0 hℓ
    have m2 := frac_mem hd h0 hℓ'
    rw [fc] at s1
    rw [fd] at s2
    obtain ⟨r, hr, hr1, hr2⟩ := h.fresh u hu hu0 τ (ℓ / Lc c) h1.1 s1 m1.2
    have hP : (c.part 0 τ).trace = Past c τ := trace_past c h1
    have hP' : (c.part 0 τ).trace = Past d τ' := by rw [hs]; exact trace_past d g1
    -- the same point on the other branch
    obtain ⟨r', hr', er⟩ : ∃ r' ∈ Icc τ' 1, d.run r' = c.run r := by
      have h3 : c.run r ∈ (bg d ℓ).trace := by
        rw [← he, bg_trace hc h0 hℓ]; exact ⟨r, ⟨h1.1.trans hr.1.le, hr.2.le⟩, rfl⟩
      rw [bg_trace hd h0 hℓ'] at h3
      obtain ⟨r', hr', er⟩ := h3
      refine ⟨r', ⟨?_, hr'.2.trans m2.2⟩, er⟩
      by_contra! h4
      refine hr2 ?_
      rw [← hP, hP', ← er]; exact ⟨r', ⟨hr'.1, h4.le⟩, rfl⟩
    obtain ⟨W, w1, w2, w3, w4⟩ := (h.runs u hu hu0).2 τ ⟨h1.1, s1.trans_le m1.2⟩
    obtain ⟨W', w1', w2', w3', w4'⟩ := (h.runs v hv hv0).2 τ' ⟨g1.1, s2.trans_le m2.2⟩
    have x1 := w4 r ⟨hr.1.le, hr.2.le.trans m1.2⟩
    have x2 := w4' r' hr'
    rw [er] at x2
    rw [← hP] at w1 hr2
    rw [← hP'] at w1'
    have hO := (isOpen_off (c.part 0 τ)).connectedComponentIn (x := c.run r)
    have hin : ∀ W : Set Sph, W ⊆ half \ (c.part 0 τ).trace → IsPreconnected W → c.run r ∈ closure W →
        W ⊆ connectedComponentIn (half \ (c.part 0 τ).trace) (c.run r) := by
      intro W h3 h4 h5
      obtain ⟨y, hy, hyW⟩ := mem_closure_iff.1 h5 _ hO (mem_connectedComponentIn ⟨hr1, hr2⟩)
      rw [connectedComponentIn_eq hy]
      exact h4.subset_connectedComponentIn hyW h3
    refine av_of_conn (fun h3 => ?_) (fun h3 => ?_) (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn
      ⟨_, mem_connectedComponentIn ⟨hr1, hr2⟩⟩ (closure_mono (hin W w1 w2 x1) w3) (closure_mono (hin W' w1' w2' x2) w3')
    · rw [hP] at h3
      obtain ⟨t, ht, e⟩ := h3
      have := hE.2 t ⟨ht.1, ht.2.trans h1.2⟩ e
      linarith [ht.2, m1.2]
    · rw [hP'] at h3
      obtain ⟨t, ht, e⟩ := h3
      have := hE'.2 t ⟨ht.1, ht.2.trans g1.2⟩ e
      linarith [ht.2, m2.2]
  · intro ℓ h0 hℓ
    have h3 : ℓ / Lc c < τ := by rw [← fc]; exact div_lt_div_of_pos_right hℓ hc
    obtain ⟨t, ht, h4⟩ := exists_lt_of_lt_csSup ⟨0, mem_insert _ _⟩ h3
    have m := frac_mem hc h0 (hℓ.le.trans hκc)
    rcases ht with rfl | ht
    · exact absurd m.1 (not_le.2 h4)
    · refine av_mono ?_ (av_time.1 ht.2)
      show (c.part 0 _).trace ⊆ _
      rw [trace_past c m, trace_past c ht.1]; exact past_mono _ h4.le

end IGBlueprint.Lib.N51_3Fin
