import IGBlueprint.Lib.N49_5FinLft
import IGBlueprint.Lib.N57_2FinCov
import IGBlueprint.Lib.N48_3FinClk
import IGBlueprint.Lib.N56_9FinMap

/-!
# Node 49.5: the lifted paths follow each other

`Up u X`: what is known of the full lift `X = fullLift K w u g`. `Up.follow`: on each `[0, t]` with `t < 1` the lift of the path to a late label
runs through the image of `X` under `mv u (v n)`, since the paths below agree up to the split.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (up bb bb_pt bb_pole bb_inj bb_cont bb_norm_lt bb_norm_real bb_seed bb_eq_zero up_ne up_inj up_cont ex_up dual_seed)
open IGBlueprint.Lib.N59_2Fin (ex wc wc_pole continuousAt_wc)
open IGBlueprint.Lib.N49_3Fin (lift_const)

local notation "I" => unitInterval

/-- What is known of the lift of the path to `u`. -/
structure Up (u : ℂ) (X : Curve) : Prop where
  hu : u ∈ H
  start : X.start = pole
  finish : X.finish = pt 0
  last : X.times (pt 0) = {1}
  sub : X.trace ⊆ closure half
  cont : ContinuousOn (coverIn u) X.trace

namespace Up

variable {u : ℂ} {X : Curve} (h : Up u X)
include h

theorem ne {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : X.run t ≠ pt 0 := fun e => by
  have h1 : t ∈ X.times (pt 0) := ⟨⟨ht.1, ht.2.le⟩, e⟩
  rw [h.last] at h1; exact ht.2.ne h1

theorem mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : X.run t ∈ closure half := h.sub ⟨t, ht, rfl⟩

theorem ends : X.start ≠ X.finish := by rw [h.start, h.finish]; exact (OnePoint.coe_ne_infty _).symm

omit h in
theorem out (x : Sph) : coverOut u x = exchange (coverIn u x) := rfl

/-- Only the end lies over the target. -/
theorem overT {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : coverIn u (X.run t) ≠ pt u := fun e => by
  have h1 := ex_bb h.hu (h.ne ht)
  rw [out, e, N59_2Fin.exchange_of_ne (N59_2Fin.ne_zero_of_H h.hu), bb_seed] at h1
  exact ex_ne _ h1

theorem moves {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : ∃ c ∈ Icc a b, coverIn u (X.run c) ≠ coverIn u (X.run a) := by
  by_contra hn
  push Not at hn
  set b' := (a + b) / 2 with hb'
  have h1 : a < b' ∧ b' < b := ⟨by linarith, by linarith⟩
  have hm : ∀ s ∈ Icc 0 (b' - a), a + s ∈ Ico (0 : ℝ) 1 ∧ a + s ∈ Icc a b := fun s hs =>
    ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by linarith [hs.1], by linarith [hs.2]⟩
  have hc : ContinuousOn (fun s => lg (X.run (a + s))) (Icc 0 (b' - a)) := fun s hs =>
    ContinuousAt.comp_continuousWithinAt (g := lg) (lg_at (h.ne (hm s hs).1))
      ((N17_2Window.continuous_run X).comp (by fun_prop)).continuousWithinAt
  have hp : (0 : ℝ) ≤ b' - a := by linarith
  have ha' : a ∈ Ico (0 : ℝ) 1 := ⟨ha, hab.trans_le hb⟩
  have h2 : ∀ s ∈ Icc 0 (b' - a), lg (X.run (a + s)) = lg (X.run a) := fun s hs => by
    have h3 := lift_const (θ := fun s => lg (X.run (a + s))) (θ' := fun _ => lg (X.run a)) hp hc continuousOn_const
      (fun s hs => by
        rw [exp_lg, exp_lg, ex_bb h.hu (h.ne (hm s hs).1), ex_bb h.hu (h.ne ha'), out, out, hn _ (hm s hs).2]) hs
    simp only [add_zero, sub_self] at h3
    exact (sub_eq_zero.1 h3).symm
  obtain ⟨r, hr, hne⟩ := run_moves h.ends ha h1.1 (h1.2.le.trans hb)
  have hr' : r - a ∈ Icc 0 (b' - a) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have h3 := h2 _ hr'
  rw [add_sub_cancel] at h3
  refine hne ?_
  rw [← up_lg (h.ne (t := r) ⟨ha.trans hr.1, by linarith [hr.2]⟩), h3, up_lg (h.ne ha')]

/-- **The clock of the projection.** -/
theorem clock : ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ (∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ Icc (0 : ℝ) 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, (X.map (coverIn u)).run (φ t) = coverIn u (X.run t) := by
  have hF : ContinuousOn (coverIn u ∘ X.run) (Icc 0 1) :=
    h.cont.comp (N17_2Window.continuous_run _).continuousOn fun t ht => ⟨t, ht, rfl⟩
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF
  exact ⟨φ, hφ.strict fun a b ha hab hb => h.moves ha hab hb, hφ.toClk.cont, hφ.toClk.zero, hφ.toClk.one, fun t ht => hφ.maps ht, hφ.run⟩

theorem siz_cont {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : ContinuousAt (fun s => ‖ex (X.run s)‖) t := by
  have h1 : (fun s => ‖ex (X.run s)‖) = fun s => ‖Complex.exp (lg (X.run s))‖ := by simp only [exp_lg]
  rw [h1]
  exact (Complex.continuous_exp.continuousAt.comp (ContinuousAt.comp (g := lg) (lg_at (h.ne ht)) (N17_2Window.continuous_run X).continuousAt)).norm

/-- The beginning of the path stays away from the end. -/
theorem reg {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : ∃ η, 0 < η ∧ η ≤ 1 ∧ ∀ s ∈ Icc 0 t, X.run s ∈ Reg η := by
  have hs : ∀ s ∈ Icc 0 t, s ∈ Ico (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ht.1) (fun s hs' => (h.siz_cont (hs s hs')).continuousWithinAt)
  exact ⟨‖ex (X.run m)‖, norm_pos_iff.2 (ex_ne _), norm_ex_le (h.mem ⟨(hs m hm).1, (hs m hm).2.le⟩) (h.ne (hs m hm)),
    fun s hs' => ⟨h.mem ⟨(hs s hs').1, (hs s hs').2.le⟩, h.ne (hs s hs'), hmin hs'⟩⟩

/-- The path runs into the end. -/
theorem small {κ : ℝ} (hκ : 0 < κ) : ∃ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc t 1, siz (X.run s) ≤ κ := by
  obtain ⟨O, hO, h1⟩ := siz_of_near (ι := ℕ) (l := atTop) (v := fun _ => u) h.hu (fun _ => h.hu) tendsto_const_nhds hκ
  obtain ⟨-, h1⟩ := h1.exists
  have hc : ContinuousOn (fun s => coverOut u (X.run s)) (Icc 0 1) :=
    N17_2Rev.continuous_exchange.comp_continuousOn (h.cont.comp (N17_2Window.continuous_run _).continuousOn fun t ht => ⟨t, ht, rfl⟩)
  have h2 : coverOut u (X.run 1) = pt (-u⁻¹) := by
    rw [show X.run 1 = pt 0 from h.finish]
    have h0 := N62_7Fin.cover_zero (dual_seed h.hu).1
    rwa [(dual_seed h.hu).2] at h0
  have h3 := (hc 1 ⟨zero_le_one, le_rfl⟩).preimage_mem_nhdsWithin (t := O) (by show O ∈ 𝓝 (coverOut u (X.run 1)); rw [h2]; exact hO)
  obtain ⟨δ, hδ, h4⟩ := Metric.mem_nhdsWithin_iff.1 h3
  refine ⟨max (1 - δ / 2) (1 / 2), ⟨lt_max_of_lt_right (by norm_num), max_lt (by linarith) (by norm_num)⟩, fun s hs => ?_⟩
  have h5 := (le_max_left _ _).trans hs.1
  have h6 := (le_max_right (1 - δ / 2) (1 / 2)).trans hs.1
  have h7 : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hs.2⟩
  exact h1 _ (h.mem h7) (h4 ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.2], h7⟩)

end Up

/-- Two curves with a common beginning run together. -/
theorem head_eq {a b : Curve} (ha : a.start ≠ a.finish) {T T' : ℝ} (hT : T ∈ I) (hT' : T' ∈ I) (h0 : 0 < T) (h : a.part 0 T = b.part 0 T') :
    0 < T' ∧ ∀ s ∈ Icc 0 T, b.run (T' / T * s) = a.run s := by
  have h1 : ∀ v ∈ I, a.run (T * v) = b.run (T' * v) := fun v hv => by rw [← N48_3Fin.part_run a hT hv, h, N48_3Fin.part_run b hT' hv]
  have h2 : ∀ s ∈ Icc 0 T, b.run (T' / T * s) = a.run s := fun s hs => by
    have := h1 (s / T) ⟨div_nonneg hs.1 h0.le, (div_le_one h0).2 hs.2⟩
    rw [mul_div_cancel₀ _ h0.ne'] at this
    rw [this]; congr 1; ring
  refine ⟨lt_of_le_of_ne hT'.1 fun e => ?_, h2⟩
  obtain ⟨r, hr, hne⟩ := run_moves ha le_rfl h0 hT.2
  refine hne ?_
  rw [← h2 r hr, ← h2 0 ⟨le_rfl, h0.le⟩, ← e]; simp

/-- The split comes after each time before the end, for close targets. -/
theorem split_late {a : Curve} {u : ℂ} (hu : u ∈ H) {τ : ℝ} (hτ : τ ∈ I) (hm : ∀ t ∈ Icc 0 τ, a.run t ≠ pt u) {v : ℕ → ℂ} (hv : Tendsto v atTop (𝓝 u)) :
    ∀ᶠ n in atTop, (∀ t ∈ Icc 0 τ, a.run t ≠ pt (v n)) ∧
      ∃ T ∈ I, τ ≤ T ∧ a.toSplit half (pt u) (pt (v n)) = a.part 0 T := by
  have hB : (a.part 0 τ).trace = a.run '' Icc 0 τ := N15_1.trace_part a le_rfl hτ.1 hτ.2
  have hBc : IsClosed (a.part 0 τ).trace := (N19_2.isCompact_trace _).isClosed
  have hO : IsOpen (half \ (a.part 0 τ).trace) := N17_2Far.isOpen_half.sdiff hBc
  have huB : pt u ∉ (a.part 0 τ).trace := by rw [hB]; rintro ⟨t, ht, e⟩; exact hm t ht e
  have h1 : pt ⁻¹' (half \ (a.part 0 τ).trace) ∈ 𝓝 u :=
    OnePoint.isOpenEmbedding_coe.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds ⟨⟨u, hu, rfl⟩, huB⟩)
  obtain ⟨ρ, hρ, h2⟩ := Metric.mem_nhds_iff.1 h1
  filter_upwards [hv.eventually (ball_mem_nhds u hρ)] with n hn
  have h3 := h2 hn
  have h4 : availableTogether half (pt u) (pt (v n)) a τ := by
    refine ⟨huB, h3.2, connectedComponentIn (half \ (a.part 0 τ).trace) (pt u), ⟨pt u, h2 (mem_ball_self hρ), rfl⟩,
      subset_closure (mem_connectedComponentIn (h2 (mem_ball_self hρ))), subset_closure ?_⟩
    exact ((convex_ball u ρ).isPreconnected.image pt OnePoint.isOpenEmbedding_coe.continuous.continuousOn).subset_connectedComponentIn
      ⟨u, mem_ball_self hρ, rfl⟩ (image_subset_iff.2 h2) ⟨v n, hn, rfl⟩
  have h5 : BddAbove (insert 0 {t ∈ unitInterval | availableTogether half (pt u) (pt (v n)) a t}) :=
    ⟨1, by rintro _ (rfl | h); exacts [zero_le_one, h.1.2]⟩
  refine ⟨fun t ht e => h3.2 (by rw [hB]; exact ⟨t, ht, e⟩), _, ⟨le_csSup h5 (mem_insert _ _), csSup_le (insert_nonempty _ _) ?_⟩,
    le_csSup h5 (mem_insert_of_mem _ ⟨hτ, h4⟩), rfl⟩
  rintro _ (rfl | h); exacts [zero_le_one, h.1.2]

/-- **The lifts follow each other.** -/
theorem follow {u : ℂ} {v : ℕ → ℂ} {X : Curve} {X' : ℕ → Curve} (h : Up u X) (h' : ∀ n, Up (v n) (X' n)) (hv : Tendsto v atTop (𝓝 u))
    (hs : ∀ n, agreeToSplit half (pt u) (pt (v n)) (X.map (coverIn u)) ((X' n).map (coverIn (v n)))) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ η, 0 < η ∧ η ≤ 1 ∧ (∀ s ∈ Icc 0 t, X.run s ∈ Reg η) ∧ ∀ᶠ n in atTop, Near u (v n) η ∧ Near (v n) u (η / 2) ∧
      ∃ r : ℝ → ℝ, Fol (mv u (v n)) X (X' n) r 0 t ∧ r 0 = 0 ∧ r t < 1 := by
  obtain ⟨η, hη, hη1, hreg⟩ := h.reg ⟨ht.1.le, ht.2⟩
  obtain ⟨φ, f1, f2, f3, f4, f5, f6⟩ := h.clock
  have m0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have htI : t ∈ I := ⟨ht.1.le, ht.2.le⟩
  have hsub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht.2.le
  have hφt : 0 < φ t := by have := f1 m0 htI ht.1; rwa [f3] at this
  have hφm : ∀ s ∈ Icc 0 t, φ s ∈ Icc 0 (φ t) := fun s hs => ⟨(f5 s (hsub hs)).1, f1.monotoneOn (hsub hs) htI hs.2⟩
  have hAu : ∀ y ∈ Icc 0 (φ t), (X.map (coverIn u)).run y ≠ pt u := fun y hy => by
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc ht.1.le (f2.mono hsub) (by rw [f3]; exact hy)
    rw [f6 s (hsub hs)]; exact h.overT ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hAn : (X.map (coverIn u)).start ≠ (X.map (coverIn u)).finish := by
    have e0 := f6 0 m0
    have e1 := f6 1 m1
    rw [f3] at e0; rw [f4] at e1
    show (X.map (coverIn u)).run 0 ≠ (X.map (coverIn u)).run 1
    rw [e0, e1, show X.run 1 = pt 0 from h.finish, show X.run 0 = pole from h.start, N56_9Fin.coverIn_pole h.hu]
    have : coverIn u (pt 0) = pt u := by
      show diskToHalf u (coverDisk u (pt 0)) = _
      rw [show coverDisk u (pt 0) = pt 0 from ite_eq_left rfl]; simp [diskToHalf, pt]
    rw [this]; exact fun e => N59_2Fin.ne_zero_of_H h.hu (OnePoint.coe_injective e).symm
  refine ⟨η, hη, hη1, hreg, ?_⟩
  filter_upwards [split_late h.hu (f5 t htI) hAu hv, near_ev h.hu hv hη hη1, near_ev h.hu hv (half_pos hη) (by linarith)] with n ⟨h1, T, hT, hT1, h2⟩ h3 h4
  refine ⟨h3.1, h4.2, ?_⟩
  have h3 := h3.1
  have hn := h' n
  obtain ⟨T', hT', h5⟩ : ∃ T' ∈ I, ((X' n).map (coverIn (v n))).toSplit half (pt u) (pt (v n)) = ((X' n).map (coverIn (v n))).part 0 T' := by
    refine ⟨_, ⟨le_csSup ?_ (mem_insert _ _), csSup_le (insert_nonempty _ _) ?_⟩, rfl⟩
    · exact ⟨1, by rintro _ (rfl | h); exacts [zero_le_one, h.1.2]⟩
    · rintro _ (rfl | h); exacts [zero_le_one, h.1.2]
  have h6 : (X.map (coverIn u)).part 0 T = ((X' n).map (coverIn (v n))).part 0 T' := by rw [← h2, ← h5]; exact hs n
  have hT0 := hφt.trans_le hT1
  obtain ⟨hT'0, h7⟩ := head_eq hAn hT hT' hT0 h6
  obtain ⟨ψ, p1, p2, p3, p4, p5, p6⟩ := hn.clock
  obtain ⟨ψ', c1, c2, c3, c4⟩ := inv_clock zero_le_one p1 p2
  rw [p3, p4] at c1 c2 c4
  have hk : ∀ s ∈ Icc 0 t, T' / T * φ s ∈ Icc (0 : ℝ) 1 := fun s hs => by
    have := hφm s hs
    refine ⟨mul_nonneg (div_nonneg hT'0.le hT0.le) this.1, ?_⟩
    calc T' / T * φ s ≤ T' / T * T := mul_le_mul_of_nonneg_left (this.2.trans hT1) (div_nonneg hT'0.le hT0.le)
      _ = T' := div_mul_cancel₀ _ hT0.ne'
      _ ≤ 1 := hT'.2
  set r : ℝ → ℝ := fun s => ψ' (T' / T * φ s) with hr
  have hrm : ∀ s ∈ Icc 0 t, r s ∈ Icc (0 : ℝ) 1 := fun s hs => (c4 _ (hk s hs)).1
  have hrc : ∀ s ∈ Icc 0 t, coverIn (v n) ((X' n).run (r s)) = coverIn u (X.run s) := fun s hs => by
    rw [← p6 _ (hrm s hs), (c4 _ (hk s hs)).2, h7 _ ⟨(hφm s hs).1, (hφm s hs).2.trans hT1⟩, f6 s (hsub hs)]
  have hrne : ∀ s ∈ Icc 0 t, (X' n).run (r s) ≠ pt 0 := fun s hs e => by
    have := hrc s hs
    rw [e, ← f6 s (hsub hs)] at this
    refine h1 _ (hφm s hs) (this.symm.trans ?_)
    show diskToHalf (v n) (coverDisk (v n) (pt 0)) = _
    rw [show coverDisk (v n) (pt 0) = pt 0 from ite_eq_left rfl]; simp [diskToHalf, pt]
  have hrC : ContinuousOn r (Icc 0 t) := c2.comp ((continuousOn_const.mul (f2.mono hsub))) hk
  have hr0 : r 0 = 0 := by
    show ψ' (T' / T * φ 0) = 0
    rw [f3, mul_zero]; have := c3 0 m0; rwa [p3] at this
  have hlt : r t < 1 := lt_of_le_of_ne (hrm t ⟨ht.1.le, le_rfl⟩).2 fun e => hrne t ⟨ht.1.le, le_rfl⟩ (by rw [e]; exact hn.finish)
  refine ⟨r, ⟨hsub, fun a ha b hb hab => c1 (hk a ha) (hk b hb) (mul_lt_mul_of_pos_left (f1 (hsub ha) (hsub hb) hab) (div_pos hT'0 hT0)), hrC, hrm, ?_⟩, hr0, hlt⟩
  have hθ : ContinuousOn (fun s => lg ((X' n).run (r s))) (Icc 0 t) := fun s hs =>
    ContinuousAt.comp_continuousWithinAt (g := lg) (lg_at (hrne s hs)) ((N17_2Window.continuous_run (X' n)).continuousAt.comp_continuousWithinAt (hrC s hs))
  have hθ' : ContinuousOn (fun s => lg (mv u (v n) (X.run s))) (Icc 0 t) := fun s hs =>
    ContinuousAt.comp_continuousWithinAt (g := lg) (lg_at (mv_ne (hreg s hs).2.1))
      (ContinuousAt.comp_continuousWithinAt (g := mv u (v n)) (mv_at (hreg s hs).2.1 (slit_at h.hu h3 (hreg s hs)).1)
        (N17_2Window.continuous_run X).continuousWithinAt)
  intro s hs
  have h8 := lift_const ht.1.le hθ hθ' (fun s hs => by
    rw [exp_lg, exp_lg, ex_bb hn.hu (hrne s hs), ex_mv' h.hu hn.hu h3 (hreg s hs), Up.out, Up.out, hrc s hs]) hs
  have h9 : lg (mv u (v n) (X.run 0)) = lg ((X' n).run (r 0)) := by
    rw [hr0, show X.run 0 = pole from h.start, mv_pole h.hu hn.hu h3, show (X' n).run 0 = pole from hn.start]
  have h10 : lg (mv u (v n) (X.run s)) - lg ((X' n).run (r s)) = 0 := by
    refine Eq.trans h8 ?_
    show lg (mv u (v n) (X.run 0)) - lg ((X' n).run (r 0)) = 0
    rw [h9, sub_self]
  rw [← up_lg (hrne s hs), ← sub_eq_zero.1 h10, up_lg (mv_ne (hreg s hs).2.1)]

end IGBlueprint.Lib.N49_5Fin
