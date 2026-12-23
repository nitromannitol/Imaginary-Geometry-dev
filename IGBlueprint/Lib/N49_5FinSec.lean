import IGBlueprint.Lib.N49_5FinFd
import IGBlueprint.Lib.N49_5FinDd
import IGBlueprint.Lib.N27_6FinChd
import IGBlueprint.Lib.N27_4FinClock

/-!
# Node 49.5: the lifted secants of the late walks

`secs`: the normalized secants of a late walk are those of the limit walk plus the argument of the divided difference of `mv`. The two sides are
lifts of one argument on a connected set of pairs; near the start both walks are short, so the two lifts differ there by less than a full turn.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin

local notation "I" => unitInterval

/-- A simple curve in the closed half-plane from `0` to infinity. -/
structure Arm (c : Curve) : Prop where
  simple : c.Simple
  start : c.start = pt 0
  finish : c.finish = pole
  sub : ∀ t ∈ Icc (0 : ℝ) 1, c.run t ∈ closure half

namespace Arm

variable {c : Curve} (h : Arm c)
include h

theorem ne {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : c.run t ≠ pole := fun e =>
  ht.2.ne (h.simple ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans h.finish.symm))

theorem pt_value {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : pt (value (c.run t)) = c.run t := by
  obtain ⟨z, e⟩ := OnePoint.ne_infty_iff_exists.1 (h.ne ht)
  rw [← e]; exact congrArg pt (N59_2Fin.value_pt z)

theorem cont : ContinuousOn (value ∘ c.run) (Ico 0 1) := fun t ht => by
  refine ContinuousAt.comp_continuousWithinAt ?_ (N17_2Window.continuous_run c).continuousWithinAt
  rw [← h.pt_value ht]; exact N59_2Fin.continuousAt_value

theorem inj : InjOn (value ∘ c.run) (Ico 0 1) := fun t ht s hs e =>
  h.simple ⟨ht.1, ht.2.le⟩ ⟨hs.1, hs.2.le⟩ (by rw [← h.pt_value ht, ← h.pt_value hs]; exact congrArg pt e)

theorem zero : value (c.run 0) = 0 := by rw [show c.run 0 = pt 0 from h.start]; exact N59_2Fin.value_pt 0

theorem im {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : 0 ≤ (value (c.run t)).im := by
  have := h.sub t ⟨ht.1, ht.2.le⟩
  rw [← h.pt_value ht] at this; exact N9_4Fin.mem_shut.1 this

theorem sub_ne {t s : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (hs : s ∈ Ico (0 : ℝ) 1) (hts : t < s) : value (c.run s) - value (c.run t) ≠ 0 := fun e =>
  hts.ne' (h.inj hs ht (sub_eq_zero.1 e))

theorem exists_starting : ∃ a, startingSecants c a := by
  obtain ⟨a, h1, h2⟩ := N27_4Fin.exists_secants h.cont h.inj fun t ht => by
    show 0 ≤ (value (c.run t) - value (c.run 0)).im
    rw [h.zero, sub_zero]; exact h.im ht
  refine ⟨a, h1, fun t ht => ?_⟩
  rw [h2 t ht]
  show (value (c.run t) - value (c.run 0)).arg = _
  rw [h.zero, sub_zero]

end Arm

theorem arg_small {w : ℂ} (h : ‖w‖ ≤ 1 / 2) : 1 + w ∈ Complex.slitPlane ∧ |(1 + w).arg| ≤ 3 / 4 := by
  constructor
  · left
    have := (abs_le.1 (Complex.abs_re_le_norm w)).1
    simp only [Complex.add_re, Complex.one_re]; linarith
  · rw [← Complex.log_im]
    have := Complex.norm_log_one_add_half_le_self h
    exact (Complex.abs_im_le_norm _).trans (by linarith)

theorem two_args {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {a b : X → ℝ} {B : X → ℂ} (ha : ContinuousOn a S)
    (hb : ContinuousOn b S) (h1 : ∀ p ∈ S, ArgOf (a p) (B p)) (h2 : ∀ p ∈ S, ArgOf (b p) (B p)) {p : X} (hp : p ∈ S) (h : |a p - b p| < 2 * π) :
    EqOn a b S := by
  obtain ⟨n, hn⟩ := ArcTurn.argOf_sub (h1 p hp) (h2 p hp)
  have hn0 : n = 0 := by
    rw [hn, show fullTurn = 2 * π from rfl, abs_mul, abs_of_pos Real.two_pi_pos] at h
    have h3 : |(n : ℝ)| < 1 := by
      by_contra hc
      exact absurd h (not_lt.2 (le_mul_of_one_le_left Real.two_pi_pos.le (not_lt.1 hc)))
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  have he : a p = b p := by rw [hn0] at hn; simpa [sub_eq_zero] using hn
  exact N27_6Fin.secants_eq hS ha hb h1 h2 (p₀ := fun _ : ℕ => p) (l := atTop) (Eventually.of_forall fun _ => hp) (c := a p)
    tendsto_const_nhds (by rw [he]; exact tendsto_const_nhds)

/-- The secant from a short beginning to a far point. -/
theorem Arm.beg {c : Curve} (h : Arm c) {a : ℝ → ℝ → ℝ} (ha : startingSecants c a) {b e : ℝ} (hb : 0 ≤ b) (hbe : b < e) (he : e < 1)
    (hs : ∀ t ∈ Icc 0 b, ‖value (c.run t)‖ ≤ ‖value (c.run e)‖ / 2) : |a b e - (value (c.run e)).arg| ≤ 3 / 4 := by
  have he' : e ∈ Ico (0 : ℝ) 1 := ⟨hb.trans hbe.le, he⟩
  have hsub : ∀ t ∈ Icc 0 b, t ∈ Ico (0 : ℝ) 1 := fun t ht => ⟨ht.1, (ht.2.trans hbe.le).trans_lt he⟩
  have hz : value (c.run e) ≠ 0 := by
    have := h.sub_ne ⟨le_rfl, zero_lt_one⟩ he' (hb.trans_lt hbe)
    rwa [h.zero, sub_zero] at this
  set w : ℝ → ℂ := fun t => -(value (c.run t) / value (c.run e)) with hw
  have hw1 : ∀ t ∈ Icc 0 b, ‖w t‖ ≤ 1 / 2 := fun t ht => by
    rw [norm_neg, norm_div, div_le_iff₀ (norm_pos_iff.2 hz)]; linarith [hs t ht]
  have hwc : ContinuousOn w (Icc 0 b) := ((h.cont.mono hsub).div_const _).neg
  have h0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb⟩
  have hw0 : w 0 = 0 := by show -(value (c.run 0) / _) = 0; rw [h.zero, zero_div, neg_zero]
  have key := two_args (S := Icc 0 b) isPreconnected_Icc (a := fun t => a t e) (b := fun t => (value (c.run e)).arg + (1 + w t).arg)
    (B := fun t => value (c.run e) - value (c.run t))
    (ha.1.1.comp (f := fun t => (t, e)) (by fun_prop) fun t ht => ⟨hsub t ht, he', ht.2.trans_lt hbe⟩)
    (continuousOn_const.add fun t ht => ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
      (Complex.continuousAt_arg (arg_small (hw1 t ht)).1) ((continuousOn_const.add hwc) t ht))
    (fun t ht => ha.1.2 (t, e) ⟨hsub t ht, he', ht.2.trans_lt hbe⟩)
    (fun t ht => by
      have h1 := N25_6Fin.argOf_mul (N25_6Fin.argOf_arg hz) (N25_6Fin.argOf_arg (Complex.slitPlane_ne_zero (arg_small (hw1 t ht)).1))
      have h2 : value (c.run e) * (1 + w t) = value (c.run e) - value (c.run t) := by
        show _ * (1 + -(_ / _)) = _; field_simp; ring
      rwa [h2] at h1) h0 (by
      have h1 := ha.2 e ⟨hb.trans_lt hbe, he⟩
      simp only [h1, hw0, add_zero, Complex.arg_one, sub_self, abs_zero]; exact Real.two_pi_pos)
  have h1 := key ⟨hb, le_rfl⟩
  simp only at h1
  rw [h1, add_sub_cancel_left]
  exact (arg_small (hw1 b ⟨hb, le_rfl⟩)).2

namespace Seq

variable {u : ℂ} {v : ℕ → ℂ} {Z : BankPair} {X : Curve} {B : ℕ → BankPair} {X' : ℕ → Curve} (h : Seq u v Z X B X')
include h

theorem armZ (s : Side) : Arm (Z s) := ⟨h.simple s, h.start s, h.finish s, fun _ ht => h.mem_z s ht⟩

theorem armB (n : ℕ) (s : Side) : Arm (B n s) :=
  ⟨((h.bd n).ord.1 s).1, ((h.bd n).ord.1 s).2.1.trans (h.bd n).finish, ((h.bd n).ord.1 s).2.2.trans (h.bd n).start, fun _ ht => h.mem_b n s ht⟩

/-- **The secants of the late walks.** -/
theorem secs (s : Side) {l : ℝ} (hl : 0 < l) : ∃ a, startingSecants (Z s) a ∧ ∃ b ∈ Ioo (0 : ℝ) 1, b < l ∧ ∀ᶠ n in atTop, ∃ r : ℝ → ℝ,
    Fol (mv u (v n)) (Z s) (B n s) r b 1 ∧ r 1 = 1 ∧ ∀ a', startingSecants (B n s) a' → ∀ t ∈ Ico b 1, ∀ q ∈ Ioo t 1,
      a' (r t) (r q) = a t q + ddArg (mv u (v n)) ((Z s).run t) ((Z s).run q) := by
  have hZ := h.armZ s
  obtain ⟨a, ha⟩ := hZ.exists_starting
  have hhalf : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  set m := ‖value ((Z s).run (1 / 2))‖ with hm
  have hz0 : value ((Z s).run (1 / 2)) ≠ 0 := by
    have := hZ.sub_ne ⟨le_rfl, zero_lt_one⟩ hhalf (by norm_num)
    rwa [hZ.zero, sub_zero] at this
  have hm0 : 0 < m := norm_pos_iff.2 hz0
  obtain ⟨κ, hκ, hκs⟩ := siz_seed (O := pt '' ball (0 : ℂ) (m / 4))
    ((OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self (by positivity), rfl⟩)
  have hsmall : ∀ x ∈ closure half, siz x ≤ κ → ‖value x‖ ≤ m / 4 := fun x hx h1 => by
    obtain ⟨z, hz, rfl⟩ := hκs x hx h1
    rw [N59_2Fin.value_pt]; exact (mem_ball_zero_iff.1 hz).le
  obtain ⟨a₀, ha₀, e1, e2⟩ := h.early_b s hκ
  set b := min (min a₀ (1 / 2)) l / 2 with hbd
  have hb00 : 0 < min (min a₀ (1 / 2)) l := lt_min (lt_min ha₀.1 (by norm_num)) hl
  have hb0 : 0 < b := half_pos hb00
  have hbl : b < min (min a₀ (1 / 2)) l := half_lt_self hb00
  have hba : b < a₀ := hbl.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hb2 : b < 1 / 2 := hbl.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hb1 : b ∈ Ioo (0 : ℝ) 1 := ⟨hb0, by linarith⟩
  refine ⟨a, ha, b, hb1, hbl.trans_le (min_le_right _ _), ?_⟩
  obtain ⟨η, hη, hη1, hr, hfar⟩ := h.far s b hb1
  filter_upwards [hfar, e2 b ⟨hb0, hba⟩, dd_near h.hu h.hv h.lim hη hη1 (show (0 : ℝ) < 1 / 2 by norm_num)] with n ⟨_, _, r, f, f1, f2⟩ e3 ⟨d1, d2⟩
  refine ⟨r, f, f1, fun a' ha' => ?_⟩
  have hB := h.armB n s
  have mb : b ∈ Icc b 1 := ⟨le_rfl, hb1.2.le⟩
  have m2 : (1 / 2 : ℝ) ∈ Icc b 1 := ⟨hb2.le, by norm_num⟩
  have hI : ∀ t ∈ Ico b 1, t ∈ Ico (0 : ℝ) 1 := fun t ht => ⟨hb0.le.trans ht.1, ht.2⟩
  have hc : ∀ t ∈ Ico b 1, t ∈ Icc b 1 := fun t ht => ⟨ht.1, ht.2.le⟩
  have hrI : ∀ t ∈ Ico b 1, r t ∈ Ico (0 : ℝ) 1 := fun t ht => ⟨(f.maps t (hc t ht)).1, by
    rw [← f1]; exact f.mono (hc t ht) ⟨hb1.2.le, le_rfl⟩ ht.2⟩
  have hval : ∀ t ∈ Ico b 1, value (mv u (v n) ((Z s).run t)) = value ((B n s).run (r t)) := fun t ht => by rw [f.run t (hc t ht)]
  set S : Set (ℝ × ℝ) := {p | b ≤ p.1} ∩ {p | p.1 < p.2} ∩ {p | p.2 < 1} with hS
  have hSc : IsPreconnected S := by
    refine Convex.isPreconnected ?_
    refine (Convex.inter ?_ ?_).inter ?_
    · exact convex_halfSpace_ge (f := fun p : ℝ × ℝ => p.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ b
    · intro x hx y hy α β hα hβ hαβ
      have hx : x.1 < x.2 := hx
      have hy : y.1 < y.2 := hy
      show α * x.1 + β * y.1 < α * x.2 + β * y.2
      rcases hα.eq_or_lt with e | e
      · have : β = 1 := by linarith
        rw [← e, this]; linarith
      · nlinarith
    · exact convex_halfSpace_lt (f := fun p : ℝ × ℝ => p.2) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 1
  have s1 : ∀ p ∈ S, p.1 ∈ Ico b 1 ∧ p.2 ∈ Ico b 1 ∧ p.1 < p.2 := fun p hp =>
    ⟨⟨hp.1.1, (show p.1 < p.2 from hp.1.2).trans hp.2⟩, ⟨(show b ≤ p.1 from hp.1.1).trans (show p.1 < p.2 from hp.1.2).le, hp.2⟩, hp.1.2⟩
  have hdd : ∀ p ∈ S, ‖(value (mv u (v n) ((Z s).run p.2)) - value (mv u (v n) ((Z s).run p.1))) / (value ((Z s).run p.2) - value ((Z s).run p.1)) - 1‖ ≤ 1 / 2 :=
    fun p hp => by
      obtain ⟨p1, p2, p3⟩ := s1 p hp
      exact d2 _ (hr _ (hc _ p1)) _ (hr _ (hc _ p2)) (hZ.ne (hI _ p1)) (hZ.ne (hI _ p2)) fun e =>
        p3.ne (h.simple s ⟨(hI _ p1).1, p1.2.le⟩ ⟨(hI _ p2).1, p2.2.le⟩ e)
  have harg : ∀ p ∈ S, (value (mv u (v n) ((Z s).run p.2)) - value (mv u (v n) ((Z s).run p.1))) / (value ((Z s).run p.2) - value ((Z s).run p.1)) ∈ Complex.slitPlane ∧
      |ddArg (mv u (v n)) ((Z s).run p.1) ((Z s).run p.2)| ≤ 3 / 4 := fun p hp => by
    have := arg_small (hdd p hp)
    rw [add_sub_cancel] at this; exact this
  have czf : ∀ {g : ℝ × ℝ → ℝ}, ContinuousOn g S → (∀ p ∈ S, g p ∈ Ico b 1) → ContinuousOn (fun p => value ((Z s).run (g p))) S := fun hg hm =>
    hZ.cont.comp hg fun p hp => hI _ (hm p hp)
  have cbf : ∀ {g : ℝ × ℝ → ℝ}, ContinuousOn g S → (∀ p ∈ S, g p ∈ Ico b 1) → ContinuousOn (fun p => value (mv u (v n) ((Z s).run (g p)))) S := fun {g} hg hm => by
    have h1 : ContinuousOn (fun p => value ((B n s).run (r (g p)))) S := hB.cont.comp (f.cont.comp hg fun p hp => hc _ (hm p hp)) fun p hp => hrI _ (hm p hp)
    exact h1.congr fun p hp => hval _ (hm p hp)
  have k1 : ∀ p ∈ S, p.1 ∈ Ico b 1 := fun p hp => (s1 p hp).1
  have k2 : ∀ p ∈ S, p.2 ∈ Ico b 1 := fun p hp => (s1 p hp).2.1
  have hp0 : (b, (1 / 2 : ℝ)) ∈ S := ⟨⟨show b ≤ b from le_rfl, show b < 1 / 2 from hb2⟩, by show (1 / 2 : ℝ) < 1; norm_num⟩
  have key := two_args hSc (a := fun p => a' (r p.1) (r p.2)) (b := fun p => a p.1 p.2 + ddArg (mv u (v n)) ((Z s).run p.1) ((Z s).run p.2))
    (B := fun p => value (mv u (v n) ((Z s).run p.2)) - value (mv u (v n) ((Z s).run p.1)))
    (ha'.1.1.comp (f := fun p : ℝ × ℝ => (r p.1, r p.2)) ((f.cont.comp continuousOn_fst fun p hp => hc _ (k1 p hp)).prodMk
        (f.cont.comp continuousOn_snd fun p hp => hc _ (k2 p hp)))
      fun p hp => ⟨hrI _ (k1 p hp), hrI _ (k2 p hp), f.mono (hc _ (k1 p hp)) (hc _ (k2 p hp)) (s1 p hp).2.2⟩)
    (ContinuousOn.add (ha.1.1.mono fun p hp => ⟨hI _ (k1 p hp), hI _ (k2 p hp), (s1 p hp).2.2⟩) fun p hp =>
      ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (Complex.continuousAt_arg (harg p hp).1)
        (((cbf continuousOn_snd k2).sub (cbf continuousOn_fst k1)).div ((czf continuousOn_snd k2).sub (czf continuousOn_fst k1))
          (fun p hp => hZ.sub_ne (hI _ (k1 p hp)) (hI _ (k2 p hp)) (s1 p hp).2.2) p hp))
    (fun p hp => by
      have := ha'.1.2 (r p.1, r p.2) ⟨hrI _ (k1 p hp), hrI _ (k2 p hp), f.mono (hc _ (k1 p hp)) (hc _ (k2 p hp)) (s1 p hp).2.2⟩
      simp only [Function.comp] at this
      rwa [← hval _ (k1 p hp), ← hval _ (k2 p hp)] at this)
    (fun p hp => by
      have g1 := ha.1.2 p ⟨hI _ (k1 p hp), hI _ (k2 p hp), (s1 p hp).2.2⟩
      have g2 := N25_6Fin.argOf_mul g1 (N25_6Fin.argOf_arg (Complex.slitPlane_ne_zero (harg p hp).1))
      have g3 := hZ.sub_ne (hI _ (k1 p hp)) (hI _ (k2 p hp)) (s1 p hp).2.2
      simp only [Function.comp] at g2
      rwa [mul_div_cancel₀ _ g3] at g2) hp0 (by
      have w1 : ∀ t ∈ Icc 0 b, ‖value ((Z s).run t)‖ ≤ m / 4 := fun t ht =>
        hsmall _ (h.mem_z s ⟨ht.1, ht.2.trans hb1.2.le⟩) (e1 t ⟨ht.1, ht.2.trans hba.le⟩)
      have i1 := hZ.beg ha hb0.le hb2 (by norm_num) fun t ht => (w1 t ht).trans (by linarith)
      have w2 : m / 2 ≤ ‖value ((B n s).run (r (1 / 2)))‖ := by
        rw [← hval _ ⟨hb2.le, by norm_num⟩]; exact (d1 _ (hr _ m2) (hZ.ne hhalf)).2
      have mh : (1 / 2 : ℝ) ∈ Ico b 1 := ⟨hb2.le, by norm_num⟩
      have i2 := hB.beg ha' f2.le (f.mono mb m2 hb2) (hrI _ mh).2 fun t ht =>
        (hsmall _ (h.mem_b n s ⟨ht.1, ht.2.trans (f.maps b mb).2⟩) (e3 r f f1 t ht)).trans (by linarith)
      have i3 := (harg _ hp0).2
      have a1 := Complex.arg_nonneg_iff.2 (hZ.im hhalf)
      have a2 := Complex.arg_nonneg_iff.2 (hB.im (hrI _ mh))
      have a3 := Complex.arg_le_pi (value ((Z s).run (1 / 2)))
      have a4 := Complex.arg_le_pi (value ((B n s).run (r (1 / 2))))
      have hpi := Real.pi_gt_three
      simp only at i3 ⊢
      rw [abs_le] at i1 i2 i3
      rw [abs_lt]
      constructor <;> linarith [i1.1, i1.2, i2.1, i2.2, i3.1, i3.2])
  intro t ht q hq
  exact key (x := (t, q)) ⟨⟨ht.1, hq.1⟩, hq.2⟩

end Seq

end IGBlueprint.Lib.N49_5Fin
