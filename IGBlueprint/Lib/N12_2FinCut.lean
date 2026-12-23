import IGBlueprint.Lib.N12_2FinDefs
import IGBlueprint.Lib.N12_1FinJ
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N10_7FinVis
import IGBlueprint.Lib.N15_6Q
import IGBlueprint.Lib.N1_1Access
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N7_3Fin

/-!
# Node 12.2: the cuts at the gates, on the clock of the path

* `tip e`: the point at the end `e`; `near_iff`: the neighbourhoods of the ends by the level; `near_zoom`: after a dilation.
* `Lst a Z s`: `s` is the last visit of `Z` by the simple curve `a`; `cut_eq`: the cut there.
* `fits_cut`: a path which fits a label has a last visit of the gate, and the part before it is near the end.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N6_5Fin (Par par_rev par_map share Share)

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

/-! ### Neighbourhoods of the ends -/

/-- The point at an end. -/
def tip (e : End) : Sph := if e = .bottom then pt 0 else pole

theorem level_pt (z : ℂ) : level (pt z) = Real.log ‖z‖ := rfl

theorem near_iff {e : End} {d : ℝ} {z : Sph} : z ∈ e.near d ↔ z = tip e ∨ (z ≠ pt 0 ∧ z ≠ pole ∧ d < e.sign * level z) := by
  cases e
  · show (z = pt 0 ∨ (z ≠ pole ∧ level z < -d)) ↔ z = pt 0 ∨ (z ≠ pt 0 ∧ z ≠ pole ∧ d < -1 * level z)
    by_cases h : z = pt 0
    · simp [h]
    · simp only [h, false_or, not_false_eq_true, ne_eq, true_and]
      exact and_congr_right fun _ => by constructor <;> intro h <;> linarith
  · show (exchange z = pt 0 ∨ (exchange z ≠ pole ∧ level (exchange z) < -d)) ↔ z = pole ∨ (z ≠ pt 0 ∧ z ≠ pole ∧ d < 1 * level z)
    rcases eq_or_ne z pole with rfl | h1
    · simp [N6_3.exchange_pole]
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h1
    change (exchange (pt w) = pt 0 ∨ (exchange (pt w) ≠ pole ∧ level (exchange (pt w)) < -d)) ↔ pt w = pole ∨ (pt w ≠ pt 0 ∧ pt w ≠ pole ∧ d < 1 * level (pt w))
    have hw : pt w ≠ pole := OnePoint.coe_ne_infty w
    rcases eq_or_ne w 0 with rfl | h2
    · have h3 : pole ≠ pt 0 := OnePoint.infty_ne_coe 0
      simp [N6_3.exchange_zero, h3, hw]
    · have h3 : pt w ≠ pt 0 := fun h => h2 (OnePoint.coe_injective h)
      have h4 : pt (-w⁻¹) ≠ pt 0 := fun h => h2 (by simpa using (OnePoint.coe_injective h : -w⁻¹ = 0))
      have h5 : pt (-w⁻¹) ≠ pole := OnePoint.coe_ne_infty _
      rw [N6_3.exchange_pt h2]
      simp only [h3, h4, h5, hw, false_or, not_false_eq_true, ne_eq, true_and, level_pt, norm_neg, norm_inv, Real.log_inv, one_mul]
      exact neg_lt_neg_iff

theorem tip_near (e : End) (d : ℝ) : tip e ∈ e.near d := near_iff.2 (Or.inl rfl)

theorem near_anti {e : End} {d d' : ℝ} (h : d ≤ d') : e.near d' ⊆ e.near d := fun _ hz =>
  near_iff.2 ((near_iff.1 hz).imp_right fun h2 => ⟨h2.1, h2.2.1, h.trans_lt h2.2.2⟩)

theorem near_disj {d d' : ℝ} (h : -d' ≤ d) : Disjoint (End.bottom.near d) (End.top.near d') := by
  rw [disjoint_left]
  intro z h1 h2
  have h0 : pole ≠ pt 0 := OnePoint.infty_ne_coe 0
  rcases near_iff.1 h1 with h3 | ⟨h3, h4, h5⟩ <;> rcases near_iff.1 h2 with h6 | ⟨h6, h7, h8⟩
  · exact h0 (h6.symm.trans h3)
  · exact h6 h3
  · exact h4 h6
  · have h5 : d < -1 * level z := h5
    have h8 : d' < 1 * level z := h8
    linarith

/-- The dilation which moves the height `h` to `0`. -/
def dl (h : ℝ) : SphereMap := dilation (Real.exp (-h))

theorem dl_pt (h : ℝ) (z : ℂ) : dl h (pt z) = pt ((Real.exp (-h) : ℝ) * z) := rfl

theorem dl_pole (h : ℝ) : dl h pole = pole := rfl

theorem dl_zero (h : ℝ) : dl h (pt 0) = pt 0 := by rw [dl_pt, mul_zero]

theorem dl_cont (h : ℝ) : Continuous (dl h) := N61_1.continuous_dilation (Real.exp_pos _).ne'

theorem dl_inj (h : ℝ) : Function.Injective (dl h) := N61_1.dilation_injective (Real.exp_pos _).ne'

theorem dl_dl (h : ℝ) (z : Sph) : dl (-h) (dl h z) = z := by
  rcases eq_or_ne z pole with rfl | h1
  · rfl
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h1
  change dl (-h) (dl h (pt w)) = pt w
  rw [dl_pt, dl_pt, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  simp

theorem dl_level {h : ℝ} {z : Sph} (h0 : z ≠ pt 0) (h1 : z ≠ pole) : level (dl h z) = level z - h := by
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h1
  have hw : w ≠ 0 := fun h => h0 (h ▸ rfl)
  change level (dl h (pt w)) = level (pt w) - h
  rw [dl_pt, level_pt, level_pt, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 hw), Real.log_exp]
  ring

theorem sign_sq (e : End) : e.sign * e.sign = 1 := by cases e <;> norm_num [End.sign]

/-- The neighbourhoods of an end after a zoom at this end. -/
theorem near_zoom {e : End} {d r : ℝ} {z : Sph} : dl (e.sign * d) z ∈ e.near r ↔ z ∈ e.near (d + r) := by
  rw [near_iff, near_iff]
  have h2 : ∀ x, (x = pt 0 ∨ x = pole) → (dl (e.sign * d) z = x ↔ z = x) := fun x hx => by
    have : dl (e.sign * d) x = x := by rcases hx with rfl | rfl; exacts [dl_zero _, dl_pole _]
    constructor
    · intro h; rw [← this] at h; exact dl_inj _ h
    · rintro rfl; exact this
  have ht : tip e = pt 0 ∨ tip e = pole := by cases e; exacts [Or.inl rfl, Or.inr rfl]
  rw [h2 _ ht, ne_eq, ne_eq, h2 _ (Or.inl rfl), h2 _ (Or.inr rfl)]
  refine or_congr_right (and_congr_right fun h0 => and_congr_right fun h1 => ?_)
  rw [dl_level h0 h1, mul_sub, ← mul_assoc, sign_sq, one_mul]
  constructor <;> intro h <;> linarith

/-! ### Last visits -/

/-- The last visit of a set. -/
structure Lst (a : Curve) (Z : Set Sph) (s : ℝ) : Prop where
  mem : s ∈ I
  hit : a.run s ∈ Z
  last : ∀ u ∈ I, s < u → a.run u ∉ Z

theorem Lst.unique {a : Curve} {Z : Set Sph} {s t : ℝ} (h : Lst a Z s) (h' : Lst a Z t) : s = t := by
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact absurd h'.hit (h.last t h'.mem h1)
  · exact h1
  · exact absurd h.hit (h'.last s h.mem h1)

/-- The clock of the reversed curve at the last visit. -/
theorem Lst.rev_first {a : Curve} (ha : a.Simple) {Z : Set Sph} {s : ℝ} (h : Lst a Z s) :
    ∃ φ, Par a.rev (fun t => a.run (1 - t)) φ ∧ a.rev.firstTime Z = φ (1 - s) := by
  obtain ⟨φ, hφ⟩ := par_rev ha
  refine ⟨φ, hφ, hφ.first ⟨by linarith [h.mem.2], by linarith [h.mem.1]⟩ (by simpa using h.hit) fun u hu => ?_⟩
  exact h.last _ ⟨by linarith [hu.2, h.mem.1], by linarith [hu.1]⟩ (by linarith [hu.2])

/-- Two parts of a reversed curve. -/
theorem rev_parts' {a : Curve} (ha : a.Simple) {φ : ℝ → ℝ} (hφ : Par a.rev (fun t => a.run (1 - t)) φ) {s : ℝ} (h0 : 0 < s)
    (h1 : s < 1) : a.rev.part 0 (φ (1 - s)) = (a.part s 1).rev ∧ a.rev.part (φ (1 - s)) 1 = (a.part 0 s).rev := by
  obtain ⟨θ, hθ, e1, e2⟩ := N10_7Fin.rev_parts ha h0 h1
  have h2 : a.rev.run θ = a.run s := by
    have := congrArg Curve.finish e1
    rwa [N1_1J.part_finish, N31_6.finish_rev, N1_1J.part_start] at this
  have hs : 1 - s ∈ I := ⟨by linarith, by linarith⟩
  have h3 := hφ.run _ hs
  simp only [sub_sub_cancel] at h3
  have h4 : θ = φ (1 - s) := N14_1.simple_rev ha hθ (hφ.mem _ hs) (h2.trans h3.symm)
  rw [← h4]; exact ⟨e1, e2⟩

/-- **The cut at the last visit.** -/
theorem cut_last {a : Curve} (ha : a.Simple) {Z : Set Sph} {s : ℝ} (h : Lst a Z s) (h0 : 0 < s) (h1 : s < 1) :
    (a.rev.after (a.rev.through Z)).rev = a.part 0 s ∧ (a.rev.through Z).rev = a.part s 1 := by
  obtain ⟨φ, hφ, e⟩ := h.rev_first ha
  obtain ⟨e1, e2⟩ := rev_parts' ha hφ h0 h1
  rw [N14_1.after_through_simple (N14_1.simple_rev ha), Curve.through, e, e1, e2, N14_1.rev_rev_curve, N14_1.rev_rev_curve]
  exact ⟨rfl, rfl⟩

theorem out_simple {e : End} {c : Curve} (hc : c.Simple) : (e.outward c).Simple := by
  cases e; exacts [hc, N14_1.simple_rev hc]

theorem out_trace (e : End) (c : Curve) : (e.outward c).trace = c.trace := by
  cases e; exacts [rfl, N14_1.trace_rev_eq c]

theorem out_start {e : End} {c : Curve} (hc : halfChord c) : (e.outward c).start = tip e := by
  cases e
  · exact hc.1
  · exact (N31_6.start_rev c).trans hc.2.1

theorem out_finish {e : End} {c : Curve} (hc : halfChord c) :
    (e.outward c).finish = tip (if e = .bottom then .top else .bottom) := by
  cases e
  · exact hc.2.1
  · exact (N31_6.finish_rev c).trans hc.1

theorem cut_eq {e : End} {c : Curve} (hc : c.Simple) {Z : Region} {s : ℝ} (h : Lst (e.outward c) Z s) (h0 : 0 < s) (h1 : s < 1) :
    c.cutTo e Z = (e.outward c).part 0 s := (cut_last (out_simple hc) h h0 h1).1

/-- The rest after a prefix of a simple curve. -/
theorem after_part {c : Curve} (hc : c.Simple) {s : ℝ} (hs : s ∈ I) : c.after (c.part 0 s) = c.part s 1 := by
  obtain ⟨t, ht, hpre, hsuf⟩ := Classical.epsilon_spec (show ∃ d, ∃ t ∈ unitInterval, c.part 0 t = c.part 0 s ∧ c.part t 1 = d from
    ⟨c.part s 1, s, hs, rfl, rfl⟩)
  have h1 := congrArg Curve.finish hpre
  rw [N1_1J.part_finish, N1_1J.part_finish] at h1
  have h2 := hc ht hs h1
  subst h2
  exact hsuf.symm

/-! ### The box of a label -/

theorem zero_nmem : pt 0 ∉ half := fun h => by
  obtain ⟨w, hw, he⟩ := h
  have : w = 0 := OnePoint.coe_injective he
  subst this
  exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hw)

theorem half_ne {z : Sph} (hz : z ∈ half) : z ≠ pt 0 ∧ z ≠ pole := by
  constructor <;> rintro rfl
  · exact zero_nmem hz
  · exact N1_1.pole_not_mem_half hz

theorem v_half {B : EndBox} (hB : B.valid) : B.v ⊆ half ∧ B.w ⊆ half :=
  ⟨(image_mono (sep_subset _ _)).trans hB.2.2, (image_mono (sep_subset _ _)).trans hB.2.2⟩

/-- A path which passes a box, read on its clock. -/
theorem passes_cut {B : EndBox} (hB : B.valid) {a : Curve} (ha : a.Simple) (h0 : a.start ∉ half) (h1 : a.finish ∉ half)
    (hp : B.passes a) : ∃ s, 0 < s ∧ s < 1 ∧ Lst a B.v s ∧ B.toV a = a.part 0 s ∧ B.fromV a = a.part s 1 := by
  obtain ⟨-, ⟨-, c2, c3, -, -⟩, ⟨c4, -⟩, c5⟩ := hp
  obtain ⟨vH, wH⟩ := v_half hB
  set T := a.firstTime B.w with hT
  have hTI : T ∈ I := N15_4Fin.ft_mem _ _
  have hfrom : B.fromW a = a.part T 1 := N14_1.after_through_simple ha B.w
  have hTw : a.run T ∈ B.w := by
    rw [hfrom, N1_1J.part_start] at c4; exact c4
  have hT0 : 0 < T := lt_of_le_of_ne hTI.1 fun h => h0 (by rw [← h] at hTw; exact wH hTw)
  have hT1 : T < 1 := lt_of_le_of_ne hTI.2 fun h => h1 (by rw [h] at hTw; exact wH hTw)
  set b := B.toW a with hb
  have hb' : b = a.part 0 T := rfl
  have hbs : b.Simple := N4_5B.simple_part ha le_rfl hT0 hT1.le
  -- the last visit of `v` by `b`
  have h2 : b.rev.run (b.rev.firstTime B.v) ∈ B.v := by
    have : (B.crossing a).start = b.rev.run (b.rev.firstTime B.v) := by
      show ((b.rev.through B.v).rev).start = _
      rw [N31_6.start_rev, Curve.through, N1_1J.part_finish]
    rwa [this] at c2
  obtain ⟨φ, hφ⟩ := par_rev hbs
  have hfI : b.rev.firstTime B.v ∈ I := N15_4Fin.ft_mem _ _
  obtain ⟨q, hq, hqe⟩ := hφ.surj _ hfI
  set r := 1 - q with hr
  have hrI : r ∈ I := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have h3 : b.run r ∈ B.v := by
    have := hφ.run q hq
    rw [hqe] at this; rw [this] at h2; exact h2
  have hL : Lst b B.v r := ⟨hrI, h3, fun u hu hru hv => by
    have h4 : 1 - u ∈ I := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h5 := N6_5Fin.first_le (K := B.v) (hφ.mem _ h4) (by rw [hφ.run _ h4]; simpa using hv)
    rw [← hqe, hφ.mono.le_iff_le hq h4] at h5
    linarith⟩
  have br : ∀ u ∈ I, b.run u = a.run (T * u) := fun u hu => N1_1.part_run a hTI hu
  have hr0 : 0 < r := lt_of_le_of_ne hrI.1 fun h => h0 (by
    rw [← h, br 0 ⟨le_rfl, zero_le_one⟩, mul_zero] at h3; exact vH h3)
  have dvw : Disjoint B.v B.w := by
    rw [disjoint_left]
    rintro _ ⟨z, ⟨hz, hz0⟩, rfl⟩ ⟨z', ⟨hz', hz2⟩, he⟩
    have := hB.2.1 hz' hz he
    subst this; linarith
  have hr1 : r < 1 := lt_of_le_of_ne hrI.2 fun h => disjoint_left.1 dvw h3 (by
    rw [h, br 1 ⟨zero_le_one, le_rfl⟩, mul_one]; exact hTw)
  obtain ⟨e1, e2⟩ := cut_last hbs hL hr0 hr1
  have e3 : B.toV a = b.part 0 r := by
    show (b.rev.after ((b.rev.through B.v).rev).rev).rev = _
    rw [N14_1.rev_rev_curve]; exact e1
  have e4 : B.toV a = a.part 0 (T * r) := by rw [e3, hb', N1_1.part_part a hTI hrI]
  have hTr : T * r ∈ I := unitInterval.mul_mem hTI hrI
  have hTr1 : T * r < T := by nlinarith
  refine ⟨T * r, mul_pos hT0 hr0, hTr1.trans hT1, ⟨hTr, by rw [← br r hrI]; exact h3, fun u hu hsu => ?_⟩, e4, ?_⟩
  · rcases le_total u T with h6 | h6
    · have h7 : u / T ∈ I := ⟨div_nonneg hu.1 hTI.1, (div_le_one hT0).2 h6⟩
      have h8 := hL.last (u / T) h7 (by rw [lt_div_iff₀ hT0]; linarith)
      rwa [br _ h7, mul_div_cancel₀ _ hT0.ne'] at h8
    · rw [hfrom, N15_1.trace_part a hTI.1 hTI.2 le_rfl] at c5
      exact disjoint_left.1 c5 (mem_image_of_mem _ ⟨h6, hu.2⟩)
  · show a.after (B.toV a) = _
    rw [e4]; exact after_part ha hTr

/-! ### Labels -/

theorem dl_half (h : ℝ) {z : Sph} (hz : z ∈ closure half) : dl h z ∈ closure half :=
  N15_6P.dil_closure (Real.exp_pos _) hz

theorem half_move {c : Curve} (h : ℝ) (hc : halfChord c) : halfChord (moveHeight h c) := by
  obtain ⟨h1, h2, h3⟩ := N7_3Fin.map_facts (c := c) (f := dl h) hc.2.2 (dl_cont h).continuousOn
  refine ⟨h1.trans (by rw [hc.1, dl_zero]), h2.trans (by rw [hc.2.1, dl_pole]), ?_⟩
  show (c.map (dl h)).trace ⊆ _
  rw [h3]
  rintro _ ⟨p, hp, rfl⟩
  exact dl_half h (hc.2.2 hp)

/-- A curve after a zoom. -/
theorem zoom_par {e : End} {d : ℝ} {c : Curve} (hc : c.Simple) (h : c.trace ⊆ closure half) :
    ∃ φ, Par (e.outward (zoomEnd e d c)) (fun t => dl (e.sign * d) ((e.outward c).run t)) φ := by
  have hk : IsCompact (closure half) := isClosed_closure.isCompact
  have e1 : e.outward (zoomEnd e d c) = (e.outward c).map (dl (e.sign * d)) := by
    cases e
    · rfl
    · exact N3_2.rev_map hk h (dl_cont _).continuousOn
  rw [e1]
  exact par_map (out_simple hc) (by rw [out_trace]; exact h) (dl_cont _).continuousOn (dl_inj _).injOn

theorem mem_gate {A : ArcLabel} {e : End} {d : ℝ} {z : Sph} : z ∈ A.gate e d ↔ dl (e.sign * d) z ∈ A.B.v := by
  have h1 : dilation (Real.exp (e.sign * d)) = dl (-(e.sign * d)) := by rw [dl, neg_neg]
  rw [ArcLabel.gate, h1]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have := dl_dl (-(e.sign * d)) x
    rw [neg_neg] at this
    rwa [this]
  · exact fun h => ⟨_, h, dl_dl _ _⟩

/-- **The cut of a path which fits a label.** -/
theorem fits_cut {A : ArcLabel} {e : End} {L n d : ℝ} {mid extra : Bool} (hA : A.valid e L n mid) (hx : extra = true → mid = true)
    {c : Curve} (hc : halfChord c) (hs : c.Simple) (hf : A.fits e d extra c) :
    ∃ s, 0 < s ∧ s < 1 ∧ Lst (e.outward c) (A.gate e d) s ∧ (e.outward c).run '' Icc 0 s ⊆ e.near (d - L) ∧
      Disjoint ((e.outward c).run '' Icc s 1) (e.near (d + (if extra = true then 16 else n) * L)) := by
  obtain ⟨hB, -, -, -, -, hm, hm'⟩ := hA
  obtain ⟨φ, hφ⟩ := zoom_par (e := e) (d := d) hs hc.2.2
  set a := e.outward c
  set z := zoomEnd e d c with hz
  set a' := e.outward z with ha'
  have hzh : halfChord z := half_move _ hc
  have hzs : z.Simple := by
    have h1 := hφ.simple
    cases e
    · exact h1
    · have := N14_1.simple_rev h1
      rwa [show (End.top.outward z).rev = z from N14_1.rev_rev_curve z] at this
  have hmar : ∃ m : ℝ, m = (if extra = true then 16 else n) ∧ A.margins e L m extra := by
    by_cases h : extra = true
    · subst h; exact ⟨16, by simp, (hm' (hx rfl)).2.2.1⟩
    · have : extra = false := by simpa using h
      subst this; exact ⟨n, by simp, hm⟩
  obtain ⟨m, hme, hmar⟩ := hmar
  obtain ⟨m1, m2, -⟩ := hmar z hzh hzs hf
  have t0 : ∀ e', tip e' ∉ half := fun e' h => by
    cases e'
    exacts [(half_ne h).1 rfl, (half_ne h).2 rfl]
  obtain ⟨s', s0, s1, hL, e1, e2⟩ := passes_cut hB hφ.simple (by rw [out_start hzh]; exact t0 _) (by rw [out_finish hzh]; exact t0 _) hf.1
  obtain ⟨s, hsI, hse⟩ := hφ.surj s' hL.mem
  have hs0 : 0 < s := lt_of_le_of_ne hsI.1 fun h => s0.ne' (by rw [← hse, ← h, hφ.zero])
  have hs1 : s < 1 := lt_of_le_of_ne hsI.2 fun h => s1.ne (by rw [← hse, h, hφ.one])
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  refine ⟨s, hs0, hs1, ⟨hsI, ?_, fun u hu hsu => ?_⟩, ?_, ?_⟩
  · rw [mem_gate, ← hφ.run s hsI, hse]; exact hL.hit
  · rw [mem_gate, ← hφ.run u hu]
    exact hL.last _ (hφ.mem u hu) (by rw [← hse]; exact hφ.mono hsI hu hsu)
  · rintro _ ⟨u, hu, rfl⟩
    have hu' : u ∈ I := ⟨hu.1, hu.2.trans hs1.le⟩
    have h3 : dl (e.sign * d) (a.run u) ∈ e.near (-L) := by
      rw [← hφ.run u hu']
      refine m1 ?_
      rw [← ha', e1, N15_1.trace_part a' le_rfl s0.le s1.le]
      exact mem_image_of_mem _ ⟨(hφ.mem u hu').1, by rw [← hse]; exact hφ.mono.monotoneOn hu' hsI hu.2⟩
    have := near_zoom.1 h3
    rwa [← sub_eq_add_neg] at this
  · rw [disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ h3
    have hu' : u ∈ I := ⟨hsI.1.trans hu.1, hu.2⟩
    have h4 := near_zoom.2 h3
    rw [← hφ.run u hu', ← hme] at h4
    refine disjoint_left.1 m2 ?_ h4
    rw [← ha', e2, N15_1.trace_part a' s0.le s1.le le_rfl]
    exact mem_image_of_mem _ ⟨by rw [← hse]; exact hφ.mono.monotoneOn hsI hu' hu.1, (hφ.mem u hu').2⟩

end IGBlueprint.Lib.N12_2Fin
