import IGBlueprint.Lib.N53_1FinHTwp

/-!
# Node 53.1, `HitStep`: the bank marks tell the two angles

**`two_lines`**: if one path runs along two lines of two fields, one bank mark of each late arc gives the difference of the two angles.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N29_7Fin (exists_walls)
open IGBlueprint.Lib.N46_2Fin (Ready slitMap slitLift)

variable {p : Seed} {g g' : PlaneField} {θ θ' : ℝ} {e : Curve} {u : ℝ → ℂ} {t₀ t₁ t₂ y₀ R : ℝ} {a c a' c' : Passage} {σ σ' : ℝ → ℝ}
  {l : Lens} {F G : ℂ → ℂ}

theorem Up.project_inj (Hg : Gl p g θ a c) (hl : l.incident a c) : InjOn l.project H := by
  obtain ⟨hL, -⟩ := exists_walls (l := l) Hg.la.line Hg.lc.line hl.1 hl.2.2
  have hg := N40_4Fin.gap_injOn Hg.la.line Hg.below (by rw [← Hg.pos]; exact N29_5Fin.Below.refl _)
  obtain ⟨w, -, h1⟩ := hl.2.1
  have hs : points l.dom ⊆ a.gapRegion c := h1 ▸ connectedComponentIn_subset _ _
  exact fun z hz z' hz' h => hL.inj (N29_7Fin.H_sub hz) (N29_7Fin.H_sub hz') (hg (hs (hL.maps hz)) (hs (hL.maps hz')) h)

/-- The secant argument of the lens on the wall is the one of the line. -/
theorem Up.turn_eq (H : Gl p g θ a c) (hcal : l.calibrated a c) (U : Up a c F l y₀ G R) {x x' s s' : ℝ} (hx : |x| < R) (hx' : |x'| < R)
    (hs : F x = a.pos s) (hs' : F x' = a.pos s') (hlt : s < s') : l.turn ((y₀ : ℂ) + G x) ((y₀ : ℂ) + G x') = a.arg s s' := by
  have hm : ∀ {x : ℝ}, |x| < R → y₀ + (G x).re ∈ Side.right.ray := fun h => N29_7Fin.mem_ray.1.2 (U.seen.keep.1 U.pos _ h)
  have h1 := hcal.1 s (by rw [H.la.I]; trivial) s' (by rw [H.la.I]; trivial) hlt _ (hm hx) _ (hm hx')
    (by rw [← U.seen.real_eq hx, U.seen.eq _ (hd_real hx), hs]) (by rw [← U.seen.real_eq hx', U.seen.eq _ (hd_real hx'), hs'])
  rw [U.seen.real_eq hx, U.seen.real_eq hx', h1]
  simp [Side.select]

/-- The conditions of a bank mark hold for small radii. -/
theorem ready_small (A : Arc e u t₁ t₂) {k : ℝ → ℝ} (hk : ∀ x : ℝ, k x ∈ Icc t₁ t₂ ∧ e.slitChart (pt x) = pt (u (k x))) {x : ℚ} (hx : 0 < x) (hR : 0 < R)
    (hi : InjOn (slitMap e x) (Hd R)) : ∃ ρ > 0, ∀ r : ℚ, 0 < r → (r : ℝ) < ρ → Ready e x r := by
  obtain ⟨δ, hδ, c1, -, -, c4, -⟩ := sm_near A hk x
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  obtain ⟨η, hη, h1⟩ := Metric.mem_nhdsWithin_iff.1 ((c1 0 ⟨mem_ball_self hδ, by simp⟩) (ball_mem_nhds _ one_pos))
  refine ⟨min (min δ η) (min R x), lt_min (lt_min hδ hη) (lt_min hR hx'), fun r hr hrs => ?_⟩
  obtain ⟨h2, h3⟩ := lt_min_iff.1 hrs
  obtain ⟨h4, h5⟩ := lt_min_iff.1 h2
  obtain ⟨h6, h7⟩ := lt_min_iff.1 h3
  have hcl : ∀ z ∈ closure (halfDisk r), 0 ≤ z.im ∧ ‖z‖ ≤ r := fun z hz => ⟨N46_2Fin.im_nonneg hz, by
    have := closure_mono (inter_subset_right (s := H) (t := ball (0 : ℂ) r)) hz
    exact mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall this)⟩
  have hin : ∀ z ∈ closure (halfDisk r), ∀ {s : ℝ}, (r : ℝ) < s → z ∈ Hd s := fun z hz s hs =>
    ⟨mem_ball_zero_iff.2 ((hcl z hz).2.trans_lt hs), (hcl z hz).1⟩
  have hnear : ∀ z ∈ closure (halfDisk r), ‖slitMap e x z - slitMap e x 0‖ < 1 := fun z hz => by
    have := h1 ⟨(hin z hz h5).1, hin z hz h4⟩
    exact mem_ball_iff_norm.1 this
  refine ⟨A.simple, A.off, hr, by rw [abs_of_pos hx]; exact_mod_cast h7, fun z hz => c4 z (hin z hz h4), fun z hz w hw h => ?_⟩
  refine hi (hin z hz h6) (hin w hw h6) ?_
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (show Complex.exp (slitMap e x z) = Complex.exp (slitMap e x w) from h)
  have h8 : ‖(n : ℂ) * (2 * π * Complex.I)‖ < 2 := by
    have : (n : ℂ) * (2 * π * Complex.I) = (slitMap e x z - slitMap e x 0) - (slitMap e x w - slitMap e x 0) := by rw [hn]; ring
    rw [this]
    linarith [norm_sub_le (slitMap e x z - slitMap e x 0) (slitMap e x w - slitMap e x 0), hnear z hz, hnear w hw]
  have h9 : n = 0 := by
    by_contra h0
    have h10 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos] at h8
    nlinarith [Real.pi_gt_three]
  rw [hn, h9]; simp

/-- **One bank mark gives the difference of the angles of two lines with one tail.** -/
theorem two_lines (H : Gl p g θ a c) (H' : Gl p g' θ' a' c') (A : Arc e u t₁ t₂) (T : Tl u a.pos t₀ σ) (T' : Tl u a'.pos t₀ σ') (ht : t₀ ≤ t₁) :
    ∃ (x r : ℚ) (m : ℝ), e.bankMark p g x r = some m ∧ e.bankMark p g' x r = some (m + (θ - θ') * p.σ) := by
  obtain ⟨k, hkc, hk, h0, h1⟩ := exists_clock A
  obtain ⟨x, hx, δ, hδ, hm, ⟨l, y₀, G, e1, e2, U⟩, l', y₀', G', f1, f2, U'⟩ := exists_place H H' A T T' ht hkc hk h0 h1
  have hv := U.inc.1
  have hv' := U'.inc.1
  obtain ⟨hL, -⟩ := exists_walls (l := l) H.la.line H.lc.line hv U.inc.2.2
  obtain ⟨hL', -⟩ := exists_walls (l := l') H'.la.line H'.lc.line hv' U'.inc.2.2
  obtain ⟨r₁, a1, a2, a3, a4⟩ := read_seen hv (Up.project_inj H U.inc) U.seen U.pos (H.bv l U.inc e1 e2)
  obtain ⟨r₂, b1, b2, b3, b4⟩ := read_seen hv' (Up.project_inj H' U'.inc) U'.seen U'.pos (H'.bv l' U'.inc f1 f2)
  set R := min r₁ r₂ with hR
  have hR0 : 0 < R := lt_min a1 b1
  have hRδ : R ≤ δ := (min_le_left _ _).trans a2
  have hre : ∀ z ∈ ball (0 : ℂ) R, 0 < (deriv G z).re := fun z hz => a3 z (ball_subset_ball (min_le_left _ _) hz)
  have hre' : ∀ z ∈ ball (0 : ℂ) R, 0 < (deriv G' z).re := fun z hz => b3 z (ball_subset_ball (min_le_right _ _) hz)
  have V : Up a c (slitMap e x) l y₀ G R := ⟨U.inc, U.seen.mono hR0 hRδ, U.pos⟩
  have V' : Up a' c' (slitMap e x) l' y₀' G' R := ⟨U'.inc, U'.seen.mono hR0 hRδ, U'.pos⟩
  have hge : ∀ y, t₀ ≤ k y := fun y => ht.trans (hk y).1.1
  have hreal : ∀ y : ℝ, slitMap e x y = u (k (x + y)) := fun y => by
    show value (e.slitChart (pt ((y : ℂ) + (x : ℝ)))) = _
    have : ((y : ℂ) + (x : ℝ)) = (((x : ℝ) + y : ℝ) : ℂ) := by push_cast; ring
    rw [this, (hk _).2]; rfl
  -- the two secant arguments on the wall
  have hlt : k (x + 0) < k (x + R / 2) := hm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have q0 : |(0 : ℝ)| < R := by simpa using hR0
  have q1 : |R / 2| < R := by rw [abs_of_pos (half_pos hR0)]; linarith
  have t1 := V.turn_eq H e1 q0 q1 (by rw [hreal, T.eq _ (hge _)]) (by rw [hreal, T.eq _ (hge _)]) (T.mono (hge _) (hge _) hlt)
  have t2 := V'.turn_eq H' f1 q0 q1 (by rw [hreal, T'.eq _ (hge _)]) (by rw [hreal, T'.eq _ (hge _)]) (T'.mono (hge _) (hge _) hlt)
  have hN := nm_eq hv hv' V.seen V'.seen hre hre' q0 q1 (half_pos hR0) (by rw [t1, t2, tail_arg H.la H'.la T T' (hge _) hlt])
  -- a small radius
  have hinj : InjOn (slitMap e x) (Hd R) := fun z hz w hw h => by
    rw [← V.seen.eq z hz, ← V.seen.eq w hw] at h
    exact V.seen.gm.inj hz.1 hw.1 (add_left_cancel (hL.inj (V.seen.dom z hz) (V.seen.dom w hw) h))
  obtain ⟨ρ, hρ, hrdy⟩ := ready_small A hk hx hR0 hinj
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (show (0 : ℝ) < min ρ (R / 4) from lt_min hρ (by linarith))
  have hr0' : 0 < r := by exact_mod_cast hr0
  have hr4 : 4 * (r : ℝ) ≤ R := by linarith [hr1.trans_le (min_le_right ρ (R / 4))]
  have hrd := hrdy r hr0' (hr1.trans_le (min_le_left _ _))
  have hsub : halfDisk r ⊆ halfDisk R := fun z hz => ⟨hz.1, ball_subset_ball (by linarith) hz.2⟩
  have hl1 := hrd.lift.1
  have hl2 := V.seen.nm_lift hv hL hre
  set z₀ : ℂ := ((r : ℝ) / 2 : ℝ) * Complex.I with hz₀
  have hz0 : z₀ ∈ halfDisk r := hd_mid hr0
  set κ := slitLift e x r z₀ - Nm l y₀ G z₀ with hκ
  have hκz : ∀ z ∈ halfDisk r, slitLift e x r z = Nm l y₀ G z + κ := fun z hz => by
    have h3 : slitLift e x r z - Nm l y₀ G z = slitLift e x r z₀ - Nm l y₀ G z₀ :=
      N29_1.connected_turn_constant (hd_conv r).isPreconnected (hl1.1.sub (hl2.1.mono hsub)) (fun w hw => N27_3Fin.argOf_diff (hl1.2 w hw) (hl2.2 w (hsub hw))) hz hz0
    rw [hκ, ← h3]; ring
  have m1 := a4 r (hr4.trans (min_le_left _ _)) hrd κ hκz
  have m2 := b4 r (hr4.trans (min_le_right _ _)) hrd κ fun z hz => by rw [hκz z hz, hN z (hsub hz)]
  refine ⟨x, r, _, m1, m2.trans (congrArg some ?_)⟩
  ring

end IGBlueprint.Lib.N53_1Fin
