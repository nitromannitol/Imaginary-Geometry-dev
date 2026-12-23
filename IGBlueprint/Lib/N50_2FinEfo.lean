import IGBlueprint.Lib.N49_5FinSeq

/-!
# Node 50.2, `TailStep`: the lifted paths follow each other, with explicit constants

`follow_at`: if the lift `X` of the path to `u` stays in `Reg η` up to the time `t`, and `v` is near `u` for the constant `η`, then the lift `X'` of the
path to `v` runs through the image of `X` under `mv u v`. This is `N49_5Fin.follow` for one target; the choice of the target does not depend on the field.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.TailE

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N49_5Fin
open IGBlueprint.Lib.N62_7Fin (up bb bb_pt bb_pole bb_inj bb_cont bb_norm_lt bb_norm_real bb_seed bb_eq_zero up_ne up_inj up_cont ex_up dual_seed)
open IGBlueprint.Lib.N59_2Fin (ex wc wc_pole continuousAt_wc)
open IGBlueprint.Lib.N49_3Fin (lift_const)

local notation "I" => unitInterval

variable {u v : ℂ} {η : ℝ} {X X' : Curve}

theorem near_refl (hu : u ∈ H) (hη : 0 < η) (h1 : η ≤ 1) : Near u u η :=
  ⟨hη, h1, by rw [sub_self, norm_zero]; have := dual_im hu; positivity⟩

/-- The near targets are a connected set. -/
theorem near_conn (u : ℂ) (η : ℝ) : IsPreconnected (pt '' {v | v ∈ H ∧ Near u v η}) := by
  refine IsPreconnected.image ?_ _ OnePoint.continuous_coe.continuousOn
  by_cases hη : 0 < η ∧ η ≤ 1
  swap
  · rw [show {v | v ∈ H ∧ Near u v η} = ∅ from eq_empty_of_forall_notMem fun v hv => hη ⟨hv.2.1, hv.2.2.1⟩]; exact isPreconnected_empty
  have h1 : Convex ℝ (H ∩ closedBall (-u⁻¹) (η * (-u⁻¹).im / 8)) := (convex_halfSpace_im_gt 0).inter (convex_closedBall _ _)
  have h2 := h1.isPreconnected.image (fun w => -w⁻¹) (ContinuousOn.neg (continuousOn_id.inv₀ fun w hw => N59_2Fin.ne_zero_of_H hw.1))
  convert h2 using 1
  ext v
  constructor
  · rintro ⟨hv, -, -, h3⟩
    exact ⟨-v⁻¹, ⟨(dual_seed hv).1, by rw [mem_closedBall, dist_comm, dist_eq_norm]; exact h3⟩, (dual_seed hv).2⟩
  · rintro ⟨w, ⟨hw, h3⟩, rfl⟩
    refine ⟨(dual_seed hw).1, hη.1, hη.2, ?_⟩
    show ‖-u⁻¹ - -(-w⁻¹)⁻¹‖ ≤ _
    rw [(dual_seed hw).2, ← dist_eq_norm, dist_comm]; exact h3

/-- A point of size at least `η` does not lie over a near target. -/
theorem miss_near (hu : u ∈ H) (hv : v ∈ H) (hN : Near u v η) {x : Sph} (hx : x ∈ Reg η) : coverIn u x ≠ pt v := fun e => by
  have h1 := cover_mv hu hv hN hx
  have h2 := ex_bb hv (mv_ne (u := u) (v := v) hx.2.1)
  rw [h1, Up.out, e, N59_2Fin.exchange_of_ne (N59_2Fin.ne_zero_of_H hv), bb_seed] at h2
  exact ex_ne _ h2

/-- The split comes after `τ` if a connected set joins the targets off the path up to `τ`. -/
theorem split_at {a : Curve} {τ : ℝ} (hτ : τ ∈ I) {S : Set ℂ} (hS : IsPreconnected (pt '' S)) (hSH : pt '' S ⊆ half)
    (hm : ∀ t ∈ Icc 0 τ, ∀ v ∈ S, a.run t ≠ pt v) (hu : u ∈ S) (hv : v ∈ S) : (∀ t ∈ Icc 0 τ, a.run t ≠ pt v) ∧
      ∃ T ∈ I, τ ≤ T ∧ a.toSplit half (pt u) (pt v) = a.part 0 T := by
  have hB : (a.part 0 τ).trace = a.run '' Icc 0 τ := N15_1.trace_part a le_rfl hτ.1 hτ.2
  have h2 : pt '' S ⊆ half \ (a.part 0 τ).trace := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨hSH ⟨w, hw, rfl⟩, ?_⟩
    rw [hB]; rintro ⟨t, ht, e⟩; exact hm t ht w hw e
  have hu' := h2 ⟨u, hu, rfl⟩
  have hv' := h2 ⟨v, hv, rfl⟩
  have h4 : availableTogether half (pt u) (pt v) a τ :=
    ⟨hu'.2, hv'.2, connectedComponentIn (half \ (a.part 0 τ).trace) (pt u), ⟨pt u, hu', rfl⟩,
      subset_closure (mem_connectedComponentIn hu'), subset_closure (hS.subset_connectedComponentIn ⟨u, hu, rfl⟩ h2 ⟨v, hv, rfl⟩)⟩
  have h5 : BddAbove (insert 0 {t ∈ unitInterval | availableTogether half (pt u) (pt v) a t}) :=
    ⟨1, by rintro _ (rfl | h); exacts [zero_le_one, h.1.2]⟩
  refine ⟨fun t ht => hm t ht v hv, _, ⟨le_csSup h5 (mem_insert _ _), csSup_le (insert_nonempty _ _) ?_⟩,
    le_csSup h5 (mem_insert_of_mem _ ⟨hτ, h4⟩), rfl⟩
  rintro _ (rfl | h); exacts [zero_le_one, h.1.2]

/-- **The lifts follow each other**, for one near target. -/
theorem follow_at (h : Up u X) (h' : Up v X') (hs : agreeToSplit half (pt u) (pt v) (X.map (coverIn u)) (X'.map (coverIn v)))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hreg : ∀ s ∈ Icc 0 t, X.run s ∈ Reg η) (h3 : Near u v η) :
    ∃ r : ℝ → ℝ, Fol (mv u v) X X' r 0 t ∧ r 0 = 0 ∧ r t < 1 := by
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
  obtain ⟨h1, T, hT, hT1, h2⟩ := split_at (f5 t htI) (near_conn u η) (by rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hw.1, rfl⟩)
    (fun y hy v' hv' e => by
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc ht.1.le (f2.mono hsub) (by rw [f3]; exact hy)
      rw [f6 s (hsub hs)] at e
      exact miss_near h.hu hv'.1 hv'.2 (hreg s hs) e) ⟨h.hu, near_refl h.hu h3.1 h3.2.1⟩ ⟨h'.hu, h3⟩
  have hn := h'
  obtain ⟨T', hT', h5⟩ : ∃ T' ∈ I, (X'.map (coverIn v)).toSplit half (pt u) (pt v) = (X'.map (coverIn v)).part 0 T' := by
    refine ⟨_, ⟨le_csSup ?_ (mem_insert _ _), csSup_le (insert_nonempty _ _) ?_⟩, rfl⟩
    · exact ⟨1, by rintro _ (rfl | h); exacts [zero_le_one, h.1.2]⟩
    · rintro _ (rfl | h); exacts [zero_le_one, h.1.2]
  have h6 : (X.map (coverIn u)).part 0 T = (X'.map (coverIn v)).part 0 T' := by rw [← h2, ← h5]; exact hs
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
  have hrc : ∀ s ∈ Icc 0 t, coverIn v (X'.run (r s)) = coverIn u (X.run s) := fun s hs => by
    rw [← p6 _ (hrm s hs), (c4 _ (hk s hs)).2, h7 _ ⟨(hφm s hs).1, (hφm s hs).2.trans hT1⟩, f6 s (hsub hs)]
  have hrne : ∀ s ∈ Icc 0 t, X'.run (r s) ≠ pt 0 := fun s hs e => by
    have := hrc s hs
    rw [e, ← f6 s (hsub hs)] at this
    refine h1 _ (hφm s hs) (this.symm.trans ?_)
    show diskToHalf v (coverDisk v (pt 0)) = _
    rw [show coverDisk v (pt 0) = pt 0 from ite_eq_left rfl]; simp [diskToHalf, pt]
  have hrC : ContinuousOn r (Icc 0 t) := c2.comp ((continuousOn_const.mul (f2.mono hsub))) hk
  have hr0 : r 0 = 0 := by
    show ψ' (T' / T * φ 0) = 0
    rw [f3, mul_zero]; have := c3 0 m0; rwa [p3] at this
  have hlt : r t < 1 := lt_of_le_of_ne (hrm t ⟨ht.1.le, le_rfl⟩).2 fun e => hrne t ⟨ht.1.le, le_rfl⟩ (by rw [e]; exact hn.finish)
  refine ⟨r, ⟨hsub, fun a ha b hb hab => c1 (hk a ha) (hk b hb) (mul_lt_mul_of_pos_left (f1 (hsub ha) (hsub hb) hab) (div_pos hT'0 hT0)), hrC, hrm, ?_⟩, hr0, hlt⟩
  have hθ : ContinuousOn (fun s => lg (X'.run (r s))) (Icc 0 t) := fun s hs =>
    ContinuousAt.comp_continuousWithinAt (g := lg) (lg_at (hrne s hs)) ((N17_2Window.continuous_run X').continuousAt.comp_continuousWithinAt (hrC s hs))
  have hθ' : ContinuousOn (fun s => lg (mv u v (X.run s))) (Icc 0 t) := fun s hs =>
    ContinuousAt.comp_continuousWithinAt (g := lg) (lg_at (mv_ne (hreg s hs).2.1))
      (ContinuousAt.comp_continuousWithinAt (g := mv u v) (mv_at (hreg s hs).2.1 (slit_at h.hu h3 (hreg s hs)).1)
        (N17_2Window.continuous_run X).continuousWithinAt)
  intro s hs
  have h8 := lift_const ht.1.le hθ hθ' (fun s hs => by
    rw [exp_lg, exp_lg, ex_bb hn.hu (hrne s hs), ex_mv' h.hu hn.hu h3 (hreg s hs), Up.out, Up.out, hrc s hs]) hs
  have h9 : lg (mv u v (X.run 0)) = lg (X'.run (r 0)) := by
    rw [hr0, show X.run 0 = pole from h.start, mv_pole h.hu hn.hu h3, show X'.run 0 = pole from hn.start]
  have h10 : lg (mv u v (X.run s)) - lg (X'.run (r s)) = 0 := by
    refine Eq.trans h8 ?_
    show lg (mv u v (X.run 0)) - lg (X'.run (r 0)) = 0
    rw [h9, sub_self]
  rw [← up_lg (hrne s hs), ← sub_eq_zero.1 h10, up_lg (mv_ne (hreg s hs).2.1)]

end IGBlueprint.Lib.N50_2Fin.TailE
