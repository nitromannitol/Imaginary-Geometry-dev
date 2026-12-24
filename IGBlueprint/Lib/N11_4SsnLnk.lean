import IGBlueprint.Lib.N11_4SsnPth
import IGBlueprint.Lib.N11_4SsnMid
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.N8_4FinTail

/-! # Node 11.4, `SeenPart`: ready states and gates

`linked`: the pieces of the path of a ready state. `Seat`: the gate is a connected set beside both banks. `seat_sees`: both banks are in sight. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Ssn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_3Fin (run_cont I0 I1)

variable {A : Scheme} {Φ : Strand A} {z : Pt} {N₀ : ℕ} {B₀ : ℝ}

/-! ### Paths -/

theorem first_mem (c : Curve) (S : Set Sph) : c.firstTime S ∈ unitInterval := by
  unfold Curve.firstTime
  have h : ∀ x ∈ insert 1 {t ∈ unitInterval | c.run t ∈ S}, (0 : ℝ) ≤ x := by
    rintro x (rfl | h); exacts [zero_le_one, h.1.1]
  exact ⟨le_csInf ⟨1, Or.inl rfl⟩ h, csInf_le ⟨0, h⟩ (Or.inl rfl)⟩

theorem thr_prefix (c : Curve) (S : Set Sph) : (c.through S).Prefix c := ⟨_, first_mem c S, rfl⟩

theorem prefix_sub {a c : Curve} (h : a.Prefix c) : a.trace ⊆ c.trace := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [part_run, N11_3Fin.seg_trace (run_cont c) I0 ht, uIcc_of_le ht.1]
  exact image_mono fun s hs => ⟨hs.1, hs.2.trans ht.2⟩

theorem after_start {a b : Curve} (h : a.Prefix b) : (b.after a).start = a.finish := by
  obtain ⟨t, ht, e, e'⟩ := (Classical.epsilon_spec (p := fun c => ∃ t ∈ unitInterval, b.part 0 t = a ∧ b.part t 1 = c)
    (let ⟨t, ht, e⟩ := h; ⟨b.part t 1, t, ht, e, rfl⟩) : ∃ t ∈ unitInterval, b.part 0 t = a ∧ b.part t 1 = b.after a)
  have e'' : b.after a = b.part t 1 := e'.symm
  rw [e'', ← e, part_run, part_run, (N11_3Fin.seg_ends (run_cont b) ht I1).1, (N11_3Fin.seg_ends (run_cont b) I0 ht).2]

theorem rev_ends (c : Curve) : c.rev.start = c.finish ∧ c.rev.finish = c.start := N11_3Fin.seg_ends (run_cont c) I1 I0

theorem rev_tr (c : Curve) : c.rev.trace = c.trace := by
  show (c.part 1 0).trace = _
  rw [part_run, N11_3Fin.seg_trace (run_cont c) I1 I0, uIcc_comm, uIcc_of_le zero_le_one]; rfl

/-- The crossing begins where the part before it ends, and it runs in the path. -/
theorem front_link {c : Curve} {u : Curve × Curve} (h : Φ.front c = u) : u.2.finish = u.1.start ∧ u.1.trace ⊆ c.trace := by
  subst h
  refine ⟨?_, ?_⟩
  · show ((Φ.path c).rev.after ((Φ.path c).rev.through (Φ.V Φ.a))).rev.finish = ((Φ.path c).rev.through (Φ.V Φ.a)).rev.start
    rw [(rev_ends _).2, (rev_ends _).1, after_start (thr_prefix _ _)]
  · show ((Φ.path c).rev.through (Φ.V Φ.a)).rev.trace ⊆ _
    rw [rev_tr]
    refine (prefix_sub (thr_prefix _ _)).trans ?_
    rw [rev_tr]; exact prefix_sub (thr_prefix _ _)

theorem way_links (h : Ready Φ N₀ B₀ z) : z.u.2.finish = z.u.1.start ∧ (z.u.2.join z.u.1).finish = z.m.start := by
  have h1 := (front_link h.way.front).1
  exact ⟨h1, (N1_1.join_finish _ _ h1).trans h.link.symm⟩

theorem way_finish (h : Ready Φ N₀ B₀ z) : (way z.u z.m).finish = z.m.finish := N1_1.join_finish _ _ (way_links h).2

/-- **The pieces of the path of a state which is about to draw.** -/
theorem linked (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) : Linked z := by
  have h1 := way_links h
  have hl : z.m.finish = z.d.launch := by
    cases hz : z.μ with
    | fresh => obtain ⟨-, e1, e2⟩ := h.fresh hz; rw [e2, e1]; exact (N8_4Fin.const_ends _).2
    | launch => exact (h.launch hz).1.symm
    | idle => exact absurd hz hi
  refine ⟨h1.1, h.link.symm, hl, ?_⟩
  have : z.P = (way z.u z.m).through {(way z.u z.m).finish} := by rw [way_finish h, hl]; rfl
  rw [this, thr_finish h.way.simple]

/-- A path along the flank adds nothing off the flank. -/
theorem off_tail {a m c : Curve} {W : Set Sph} (hc : c.Simple) (e : c = a.join m) (h : a.finish = m.start) (hm : m.Simple) (hW : m.trace ⊆ W) {l : Sph}
    (hl : l ∈ m.trace) (h0 : l ≠ c.start) (Z : Set Sph) : OffSame W Z (c.through {l}) c := by
  have hlc : l ∈ c.trace := by rw [e, N7_3Fin.trace_join h]; exact Or.inr hl
  obtain ⟨h1, h2, h3, h4⟩ := thr hc hlc h0
  refine OffSame.of_pre h2 hc (prefix_refl _) h1 (inter_subset_left.trans subset_union_left) (inter_subset_left.trans ?_)
  obtain ⟨β, b1, b2, b3⟩ := N11_4Rmt.join_tail h hm
  rw [← e] at b1 b3
  obtain ⟨t, ht, et⟩ := h1
  have hfin : (c.through {l}).trace = c.run '' Icc 0 t := by
    rw [← et, part_run, N11_3Fin.seg_trace (run_cont c) I0 ht, uIcc_of_le ht.1]
  obtain ⟨v, hv, ev⟩ := hl
  have tv : t = β v := by
    refine hc ht (b1.maps v hv) ?_
    rw [← b1.run v hv, ev, ← h3, ← et]
    exact ((N11_3Fin.seg_ends (run_cont c) I0 ht).2).symm
  rintro _ ⟨τ, hτ, rfl⟩
  by_cases hle : τ ≤ t
  · exact Or.inl (hfin ▸ mem_image_of_mem _ ⟨hτ.1, hle⟩)
  · refine Or.inr (hW ?_)
    have h5 : τ ∈ Icc (β 0) (β 1) := ⟨(b1.mono.monotoneOn I0 hv hv.1).trans (tv ▸ (not_le.1 hle).le), by rw [b2]; exact hτ.2⟩
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc zero_le_one b1.cont h5
    exact ⟨x, hx, b1.run x hx⟩

/-! ### The flanks -/

theorem wal_eq (x y : Curve) : wal Φ y = (flk Φ x y Φ.s).trace := by simp [wal, flk]

theorem flks (x y : Curve) : ⋃ t, (flk Φ x y t).trace = wal Φ y ∪ x.trace := by
  refine Subset.antisymm (iUnion_subset fun t => ?_) (union_subset ?_ ?_)
  · by_cases h : t = Φ.s
    · rw [h, ← wal_eq]; exact subset_union_left
    · rw [show flk Φ x y t = x from ite_eq_right h]; exact subset_union_right
  · rw [wal_eq x]; exact subset_iUnion (fun t => (flk Φ x y t).trace) Φ.s
  · have : flk Φ x y Φ.s.opp = x := ite_eq_right (by cases Φ.s <;> decide)
    exact fun p hp => mem_iUnion.2 ⟨Φ.s.opp, this.symm ▸ hp⟩

theorem open_sub (x : Curve) : x.openTrace ⊆ x.trace := image_mono Ioo_subset_Icc_self

variable {Z : Set Sph}

theorem Posed.apart (h : Posed Φ Z z) : Disjoint (wal Φ z.y) z.x.openTrace := by
  obtain ⟨φ, V, L, -⟩ := h.lane
  rw [wal_eq z.x]; exact L.apart

theorem Posed.off_cut (h : Posed Φ Z z) : z.d.region ⊆ half \ (wal Φ z.y ∪ z.x.trace ∪ z.P.trace) := flks (Φ := Φ) z.x z.y ▸ comp_sub h.region

theorem Posed.mono {Z' : Set Sph} (h : Posed Φ Z z) (hZ : Z' ⊆ Z) : Posed Φ Z' z where
  __ := h
  readings := ⟨fun t v hv h1 => h.readings.mid t v hv (hZ h1), fun t v hv m h1 => h.readings.flank t v hv m (hZ h1),
    fun t v hv h1 => h.readings.path t v hv (hZ h1),
    fun t a b hab h1 => h.readings.both t a b hab fun v hv => ⟨⟨hZ (h1 v hv).1.1, (h1 v hv).1.2⟩, (h1 v hv).2⟩⟩

theorem Posed.goal_end (h : Posed Φ Z z) : z.d.goal = pt 0 ∨ z.d.goal = pole := by
  rw [h.goal]
  rcases Φ.b with _ | _
  · exact Or.inl rfl
  · exact Or.inr N15_7.stripChart_exchange.1.2.1

/-! ### The gates -/

variable {H : ℝ} {j : Fin 3} {g : ℂ → Sph}

theorem center_mem : rCenter ∈ rect := by simp [rect, rCenter]; norm_num

theorem rect_sub : rect ⊆ withRails := fun _ h => ⟨h.1, h.2.1.le, h.2.2.le⟩

theorem rails_cl : withRails ⊆ closure rect := by
  have e : rect = Ioo (-4 : ℝ) 4 ×ℂ Ioo (0 : ℝ) 1 := by
    ext z; show (|z.re| < 4 ∧ _) ↔ (_ ∧ _); rw [abs_lt]; rfl
  rw [e, Complex.closure_reProdIm, closure_Ioo (by norm_num), closure_Ioo (by norm_num)]
  exact fun z hz => ⟨abs_le.1 hz.1.le, hz.2⟩

theorem seat_ne (S : Seat Φ H z j g) (hH : H < Φ.h (gEnd Φ j)) {p : ℂ} (hp : p ∈ withRails) : g p ≠ pt 0 ∧ g p ≠ pole := by
  have key : level (g p) ≠ 0 := fun h => by
    have h1 := S.near p hp
    have h2 : 0 ≤ H := (abs_nonneg _).trans h1
    have h3 : |(gEnd Φ j).sign * Φ.h (gEnd Φ j)| = Φ.h (gEnd Φ j) := by
      rw [abs_mul, abs_of_pos (h2.trans_lt hH)]
      cases gEnd Φ j <;> simp [End.sign]
    rw [h, zero_sub, abs_neg, h3] at h1
    exact absurd h1 (not_le.2 hH)
  refine ⟨fun h => key ?_, fun h => key ?_⟩
  · rw [h]; show Real.log ‖(0 : ℂ)‖ = 0; simp
  · rw [h]; show Real.log ‖(0 : ℂ)‖ = 0; simp

theorem seat_lev (S : Seat Φ H z j g) {p q : ℂ} (hp : p ∈ withRails) (hq : q ∈ withRails) : |level (g p) - level (g q)| ≤ 2 * H := by
  have h1 := abs_le.1 (S.near p hp)
  have h2 := abs_le.1 (S.near q hq)
  exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

theorem seat_cl (S : Seat Φ H z j g) {p : ℂ} (hp : p ∈ withRails) : g p ∈ closure (g '' rect) :=
  ((S.cont p hp).mono rect_sub).mem_closure_image (rails_cl hp)

theorem seat_conn (S : Seat Φ H z j g) : IsPreconnected (g '' rect) := by
  refine IsPreconnected.image ?_ g (S.cont.mono rect_sub)
  have e : rect = Ioo (-4 : ℝ) 4 ×ℂ Ioo (0 : ℝ) 1 := by
    ext z; show (|z.re| < 4 ∧ _) ↔ (_ ∧ _); rw [abs_lt]; rfl
  rw [e]
  exact (((convex_Ioo (-4 : ℝ) 4).linear_preimage Complex.reLm).inter ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.imLm)).isPreconnected

/-- The two banks at the rails. -/
theorem seat_rails (S : Seat Φ H z j g) : ∃ p ∈ withRails, ∃ q ∈ withRails, g p ∈ bk₁ Φ j z ∧ g q ∈ bk₂ Φ j z := by
  have h0 : (0 : ℂ) ∈ withRails := by simp [withRails]
  have h1 : (Complex.I : ℂ) ∈ withRails := by simp [withRails]
  rcases S.rails with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨0, h0, _, h1, a 0 h0 rfl, b _ h1 Complex.I_im⟩
  · exact ⟨_, h1, 0, h0, a _ h1 Complex.I_im, b 0 h0 rfl⟩

/-- **A bank of the gate is in sight.** -/
theorem seat_sees (S : Seat Φ H z j g) (hH : H < Φ.h (gEnd Φ j)) {w : Pt} (hw : Posed Φ Z w) (hs : g '' rect ⊆ w.d.region) {r : ℝ} (hr : 2 * H < r)
    {p : ℂ} (hp : p ∈ withRails) {B : Set Sph} (hB : g p ∈ B) (hU : g p ∉ w.d.region) :
    Sees w.d (seenOf w.d.region (g rCenter) r) (g rCenter) r B := by
  have hc := rect_sub center_mem
  have hO : g '' rect ⊆ seenOf w.d.region (g rCenter) r := by
    refine seen_of (seat_conn S) (mem_image_of_mem g center_mem) hs ?_
    rintro _ ⟨q, hq, rfl⟩
    exact mem_band.2 ⟨(seat_ne S hH (rect_sub hq)).1, (seat_ne S hH (rect_sub hq)).2, (seat_lev S (rect_sub hq) hc).trans hr.le⟩
  refine sees_of hw.chart ((seen_sub _ _ _).trans inter_subset_left) (closure_mono hO (seat_cl S hp)) hU ?_
    (mem_inner (seat_ne S hH hp).1 (seat_ne S hH hp).2 ((seat_lev S hp hc).trans_lt hr)) hB
  rcases hw.goal_end with h | h <;> rw [h]
  exacts [(seat_ne S hH hp).1, (seat_ne S hH hp).2]

end IGBlueprint.Lib.N11_4Ssn
