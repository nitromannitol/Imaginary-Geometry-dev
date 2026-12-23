import IGBlueprint.Lib.N11_4RotBad
import IGBlueprint.Lib.S2_N11_4Check

/-!
# Node 11.4, `TrackStep`: the route of the models for one crossing

`route_exists`: a route in the broad tube of the box, up to its last patch but one, for every recorded crossing (the middle: the route in
the longer tube, by `Guarded.lane`; a shield: the route in its broad tube).
`Rt`: the same in the disc coordinate, cut a little after the time at which the last patch but one begins, with all margins.
`rt_exists`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Rot

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Fix IGBlueprint.Lib.N11_4FrW IGBlueprint.R11w.Rom
open IGBlueprint.Lib.N11_3Fin (I0 I1)

variable {J : Junction} {κ : Shape} {x₀ : Curve}

/-- A route in the tube `T` read in a tube `S` whose patches before the last contain those of `T`. -/
theorem route_read {S T : Tube} {e : End} {B : EndBox} {δ : ℝ} {x ρ : Curve} (h : Route T e B δ x ρ) (hn : S.n ≤ T.n)
    (hsub : ∀ k, k + 1 < S.n → T.patch k ⊆ S.patch k) :
    ∃ a : ℕ → ℝ, a 0 = 0 ∧ (∀ i < S.n, a i ∈ Icc (0:ℝ) 1) ∧ (∀ i, i + 1 < S.n → a i ≤ a (i + 1)) ∧
      ∀ i, i + 1 < S.n → ∀ u ∈ Icc (a i) (a (i + 1)), sBall (ρ.run u) δ ∩ closure half ⊆ S.patch i := by
  obtain ⟨a, ha, h1⟩ := h.room
  have h01 := div_mem ha
  refine ⟨a, ha.1, fun i hi => h01 i (hi.le.trans hn), fun i hi => ha.2.2 i (by omega), fun i hi u hu => ?_⟩
  refine (h1 i (by omega) _ ?_).trans (hsub i hi)
  rw [N15_1.trace_part ρ (h01 i (by omega)).1 (ha.2.2 i (by omega)) (h01 (i + 1) (by omega)).2]
  exact mem_image_of_mem _ hu

/-- **A route for every crossing.** -/
theorem route_exists (hs : R11w.Rom.Site J κ) (hx : x₀ ∈ (J.box κ).F.K) :
    ∃ (ρ : Curve) (a : ℕ → ℝ), ρ.start = x₀.start ∧ ρ.finish = J.e.turn (pt 0) ∧ ρ.Simple ∧ ρ.openTrace ⊆ half ∧
      ρ.trace ∩ x₀.trace ⊆ {x₀.start} ∧ Disjoint ρ.trace (zone (J.box κ).F.box) ∧
      a 0 = 0 ∧ (∀ i < (J.box κ).X.broad.n, a i ∈ Icc (0:ℝ) 1) ∧ (∀ i, i + 1 < (J.box κ).X.broad.n → a i ≤ a (i + 1)) ∧
      ∀ i, i + 1 < (J.box κ).X.broad.n → ∀ u ∈ Icc (a i) (a (i + 1)), sBall (ρ.run u) J.δ ∩ closure half ⊆ (J.box κ).X.broad.patch i := by
  have hm := hs.ok.models
  have fin : ∀ (T : Tube) (ρ : Curve), Route T J.e (J.box κ).X.B J.δ x₀ ρ → (J.box κ).X.broad.n ≤ T.n →
      (∀ k, k + 1 < (J.box κ).X.broad.n → T.patch k ⊆ (J.box κ).X.broad.patch k) →
      ∃ (ρ : Curve) (a : ℕ → ℝ), ρ.start = x₀.start ∧ ρ.finish = J.e.turn (pt 0) ∧ ρ.Simple ∧ ρ.openTrace ⊆ half ∧
      ρ.trace ∩ x₀.trace ⊆ {x₀.start} ∧ Disjoint ρ.trace (zone (J.box κ).F.box) ∧
      a 0 = 0 ∧ (∀ i < (J.box κ).X.broad.n, a i ∈ Icc (0:ℝ) 1) ∧ (∀ i, i + 1 < (J.box κ).X.broad.n → a i ≤ a (i + 1)) ∧
      ∀ i, i + 1 < (J.box κ).X.broad.n → ∀ u ∈ Icc (a i) (a (i + 1)), sBall (ρ.run u) J.δ ∩ closure half ⊆ (J.box κ).X.broad.patch i := by
    intro T ρ h hn hsub
    obtain ⟨a, h1, h2, h3, h4⟩ := route_read h hn hsub
    refine ⟨ρ, a, h.start, h.finish, h.simple, h.inside, h.off, ?_, h1, h2, h3, h4⟩
    have h5 := h.out.2
    rw [N14_1.trace_rev_eq] at h5
    rw [(site_box hs).1.box]
    exact h5
  have hex : ∀ s, ∃ y : Curve, J.e.wallValue (J.p.wall s) ≠ 0 → y ∈ (J.edge J.h s).K := fun s => by
    by_cases h : J.e.wallValue (J.p.wall s) ≠ 0
    · obtain ⟨c, h1, h2, h3⟩ := hs.edge s h
      exact ⟨_, fun _ => (hm.edgeBox J.h s h).crossing c h1 h2 h3⟩
    · exact ⟨x₀, fun k => (h k).elim⟩
  choose y hy using hex
  cases κ with
  | redraw =>
    obtain ⟨ρ, q, h1, -⟩ := hm.routed J.i J.h J.j J.a J.b hs.ok.fits x₀ hx y hy
    exact fin _ ρ h1 (hs.guard.lane J.i).1 (hs.guard.lane J.i).2
  | walk s =>
    obtain ⟨c, h1, h2, h3⟩ := hs.mid
    have hz := (hm.midBox J.i).crossing c h1 h2 h3
    obtain ⟨ρ, q, -, h4, -⟩ := hm.routed J.i J.h J.j J.a J.b hs.ok.fits _ hz (Function.update y s x₀) (fun i hi => by
      rcases eq_or_ne i s with rfl | hne
      · rw [Function.update_self]; exact hx
      · rw [Function.update_of_ne hne]; exact hy i hi)
    have h5 := h4 s hs.allows
    rw [Function.update_self] at h5
    exact fin _ (q s) h5 le_rfl fun k _ => Subset.rfl
  | free => exact (hs.shape rfl).elim

/-- The route in the disc coordinate, with its margins `e` (patches) and `m` (bad points). -/
structure Rt (J : Junction) (κ : Shape) (x₀ : Curve) (β : ℝ → ℂ) (u₀ : ℝ) (al : ℕ → ℝ) (e m : ℝ) : Prop where
  path : ContinuousOn β (Icc 0 1)
  inj : InjOn β (Icc 0 1)
  start : β 0 = mob I (x₀.run 0)
  inside : ∀ u ∈ Icc (0:ℝ) 1, ∃ p ∈ half, mob I p = β u
  off : ∀ u ∈ Ioc (0:ℝ) 1, ∀ p ∈ x₀.trace, mob I p ≠ β u
  time : u₀ ∈ Ioo (0:ℝ) 1
  first : al 0 = 0
  last : al ((J.box κ).X.broad.n - 1) = u₀
  nonneg : ∀ i < (J.box κ).X.broad.n, 0 ≤ al i
  mono : ∀ i < (J.box κ).X.broad.n - 1, al i ≤ al (i + 1)
  patches : ∀ i < (J.box κ).X.broad.n - 1, ∀ u ∈ Icc (al i) (al (i + 1)), ∀ z ∈ closure half, ‖mob I z - β u‖ ≤ e →
    z ∈ (J.box κ).X.broad.patch i
  bad : ∀ u ∈ Icc (0:ℝ) 1, ∀ p ∈ closure half, Bad J κ p → m < ‖mob I p - β u‖

/-- The choice of the two times at which the route is cut. -/
theorem times {B : ℝ → ℂ} (hB : ContinuousOn B (Icc 0 1)) {b e : ℝ} (hb : b ∈ Ioc (0:ℝ) 1) (he : 0 < e) (a : ℕ → ℝ) (N : ℕ)
    (ha : ∀ i ≤ N, a i ≤ b) : ∃ T T' : ℝ, 0 < T ∧ T ≤ b ∧ T < T' ∧ T' < 1 ∧ (∀ u ∈ Icc T T', ‖B u - B b‖ ≤ e) ∧
      ∀ i ≤ N, a i ≤ T ∨ a i = b := by
  obtain ⟨η, hη, h1⟩ := Metric.continuousWithinAt_iff.1 (hB b ⟨hb.1.le, hb.2⟩) e he
  have h2 : ∀ u ∈ Icc (0:ℝ) 1, |u - b| < η → ‖B u - B b‖ ≤ e := fun u hu h => by
    rw [← dist_eq_norm]; exact (h1 hu (by rwa [Real.dist_eq])).le
  rcases hb.2.lt_or_eq with h | rfl
  · have h3 : b < min (b + η / 2) ((b + 1) / 2) := lt_min (by linarith) (by linarith)
    refine ⟨b, _, hb.1, le_rfl, h3, (min_le_right _ _).trans_lt (by linarith), fun u hu => ?_, fun i hi => Or.inl (ha i hi)⟩
    have h4 := hu.2.trans (min_le_left _ _)
    have h5 := hu.2.trans (min_le_right _ _)
    exact h2 u ⟨hb.1.le.trans hu.1, by linarith⟩ (by rw [abs_lt]; constructor <;> linarith [hu.1])
  · obtain ⟨s, hs, h3⟩ : ∃ s : ℝ, s < 1 ∧ ∀ i ≤ N, a i ≤ s ∨ a i = 1 := by
      clear h1 h2
      induction N with
      | zero =>
        rcases (ha 0 le_rfl).lt_or_eq with h | h
        · exact ⟨a 0, h, fun i hi => by rw [Nat.le_zero.1 hi]; exact Or.inl le_rfl⟩
        · exact ⟨0, one_pos, fun i hi => by rw [Nat.le_zero.1 hi]; exact Or.inr h⟩
      | succ N ih =>
        obtain ⟨s, hs, h3⟩ := ih fun i hi => ha i (by omega)
        rcases (ha (N + 1) le_rfl).lt_or_eq with h | h
        · refine ⟨max s (a (N + 1)), max_lt hs h, fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_iff.2 hi) with k | rfl
          · exact (h3 i (by omega)).imp (fun h => h.trans (le_max_left _ _)) id
          · exact Or.inl (le_max_right _ _)
        · refine ⟨s, hs, fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_iff.2 hi) with k | rfl
          · exact h3 i (by omega)
          · exact Or.inr h
    set T := max s (max (1 / 2) (1 - η / 2)) with hT
    have t1 : s ≤ T := le_max_left _ _
    have t2 : 1 / 2 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
    have t3 : 1 - η / 2 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
    have t4 : T < 1 := max_lt hs (max_lt (by norm_num) (by linarith))
    refine ⟨T, (T + 1) / 2, by linarith, t4.le, by linarith, by linarith, fun u hu => ?_,
      fun i hi => (h3 i hi).imp (fun h => h.trans t1) id⟩
    exact h2 u ⟨by linarith [hu.1], by linarith [hu.2]⟩ (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2])

/-- Every time up to a division point lies in one of the pieces before it. -/
theorem piece {a : ℕ → ℝ} (h0 : a 0 = 0) : ∀ (n : ℕ) (u : ℝ), 0 ≤ u → u ≤ a n → a n = u ∨ ∃ i < n, u ∈ Icc (a i) (a (i + 1)) := by
  intro n
  induction n with
  | zero => exact fun u h1 h2 => Or.inl (le_antisymm (h0 ▸ h1) h2)
  | succ n ih =>
    intro u h1 h2
    rcases le_total (a n) u with h | h
    · exact Or.inr ⟨n, by omega, h, h2⟩
    · rcases ih u h1 h with h3 | ⟨i, hi, h3⟩
      · exact Or.inr ⟨n, by omega, h3.le, h2⟩
      · exact Or.inr ⟨i, by omega, h3⟩

/-- The tip of a crossing is not in the last patch but one. -/
theorem tip_early (hs : R11w.Rom.Site J κ) (hx : x₀ ∈ (J.box κ).F.K) :
    x₀.run 0 ∉ (J.box κ).X.broad.patch ((J.box κ).X.broad.n - 2) := by
  have hL := hs.ok.pos
  obtain ⟨hlab, -, -, -⟩ := site_box hs
  intro h
  have h1 := (site_tube hs).2.2.1 h
  have h2 : (J.box κ).X.B.area ⊆ band 0 (J.L / 2) := by
    cases κ with
    | redraw => exact (hs.ok.valid.1 J.i).2.1
    | walk s => exact (hs.ok.valid.2.1 J.h s hs.allows).2.1
    | free => exact (hs.shape rfl).elim
  have h3 : x₀.run 0 ∈ (J.box κ).F.box.area := by
    obtain ⟨z, hz, e⟩ := cross_sub hlab.valid hx ⟨0, I0, rfl⟩
    exact ⟨z, ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2]⟩, e⟩
  rw [hlab.box] at h3
  have h4 := h2 h3
  have hlev : 8 ≤ lev κ := by cases κ <;> norm_num [lev]
  have h5 : x₀.run 0 ∈ J.e.near (J.L) := near_sub J.e (by nlinarith) h1
  have h6 : x₀.run 0 ∈ half := cross_half hlab.valid hx ⟨0, I0, rfl⟩
  obtain ⟨a1, a2⟩ := h4
  rcases N12_2Fin.near_iff.1 h5 with h7 | ⟨h7, h8, h9⟩
  · rw [h7] at h6
    obtain ⟨w, hw, e⟩ := h6
    have hzero : pt 0 ∉ half := by
      rintro ⟨w, hw, e⟩
      obtain rfl := OnePoint.coe_injective e
      exact lt_irrefl _ (show (0 : ℂ).im > 0 from hw)
    have hpole : pole ∉ half := fun ⟨w, _, e⟩ => OnePoint.coe_ne_infty w e
    have : N12_2Fin.tip J.e ∈ half := ⟨w, hw, e⟩
    cases he : J.e <;> rw [he] at this
    · exact hzero this
    · exact hpole this
  · cases he : J.e <;> rw [he] at h9
    · refine a2 (Or.inr ⟨h8, ?_⟩)
      simp only [End.sign] at h9
      linarith
    · refine a1 (Or.inr ⟨h7, ?_⟩)
      simp only [End.sign] at h9
      linarith

/-- **The route in the disc coordinate.** -/
theorem rt_exists (hs : R11w.Rom.Site J κ) (hx : x₀ ∈ (J.box κ).F.K) :
    ∃ (β : ℝ → ℂ) (u₀ : ℝ) (al : ℕ → ℝ) (e m : ℝ), 0 < e ∧ 0 < m ∧ Rt J κ x₀ β u₀ al e m := by
  have hL := hs.ok.pos
  obtain ⟨hlab, -, -, hbanks⟩ := site_box hs
  obtain ⟨ρ, a, r0, r1, r2, r3, r4, r5, a0, a01, am, ap⟩ := route_exists hs hx
  have hn2 := (site_tube hs).1
  set S := (J.box κ).X.broad with hS
  have hstart : ρ.run 0 = x₀.run 0 := r0
  have hin : ∀ u ∈ Ico (0:ℝ) 1, ρ.run u ∈ half := fun u hu => by
    rcases hu.1.eq_or_lt with rfl | h
    · rw [hstart]; exact cross_half hlab.valid hx ⟨0, I0, rfl⟩
    · exact r3 ⟨u, ⟨h, hu.2⟩, rfl⟩
  have hcl : ρ.trace ⊆ closure half := by
    rintro _ ⟨u, hu, rfl⟩
    rcases hu.2.eq_or_lt with rfl | h
    · refine closure_mono (s := ρ.run '' Ico 0 1) (by rintro _ ⟨v, hv, rfl⟩; exact hin v hv) ?_
      have h1 : (1:ℝ) ∈ closure (Ico (0:ℝ) 1) := by rw [closure_Ico zero_ne_one]; exact I1
      exact ((N11_3Fin.run_cont ρ 1 I1).mono Ico_subset_Icc_self).mem_closure_image h1
    · exact subset_closure (hin u ⟨hu.1, h⟩)
  have hBc : ContinuousOn (dpath ρ) (Icc 0 1) := dpath_cont hcl
  have hBi : InjOn (dpath ρ) (Icc 0 1) := dpath_inj hcl r2
  obtain ⟨e1, he1, U1⟩ := ez_unif hs.ok.models.pos
  have near : ∀ i, i + 1 < S.n → ∀ u ∈ Icc (a i) (a (i + 1)), ∀ z ∈ closure half, ‖mob I z - dpath ρ u‖ ≤ e1 → z ∈ S.patch i := by
    intro i hi u hu z hz h
    have hu1 : u ∈ Icc (0:ℝ) 1 := ⟨(a01 i (by omega)).1.trans hu.1, hu.2.trans (a01 (i + 1) hi).2⟩
    refine ap i hi u hu ⟨U1 _ (hcl ⟨u, hu1, rfl⟩) z hz ?_, hz⟩
    rw [norm_sub_rev]; exact h
  set b := a (S.n - 2) with hb
  have hbm : b ∈ Icc (a (S.n - 2)) (a (S.n - 2 + 1)) := ⟨le_rfl, am _ (by omega)⟩
  have hb01 : b ∈ Icc (0:ℝ) 1 := a01 _ (by omega)
  have hb0 : 0 < b := by
    refine lt_of_le_of_ne hb01.1 fun h => tip_early hs hx ?_
    rw [← hstart]
    refine near _ (by omega) b hbm _ (hcl ⟨0, I0, rfl⟩) ?_
    rw [← h]
    show ‖dpath ρ 0 - dpath ρ 0‖ ≤ e1
    rw [sub_self, norm_zero]; exact he1.le
  have hle : ∀ m j, j + m = S.n - 2 → a j ≤ b := by
    intro m
    induction m with
    | zero => intro j hj; rw [Nat.add_zero] at hj; rw [hb, hj]
    | succ m ih => exact fun j hj => (am j (by omega)).trans (ih (j + 1) (by omega))
  obtain ⟨T, T', t1, t2, t3, t4, t5, t6⟩ := times hBc ⟨hb0, hb01.2⟩ (half_pos he1) a (S.n - 2)
    fun i hi => hle (S.n - 2 - i) i (by omega)
  have hT'0 : 0 < T' := t1.trans t3
  have hTm : T ∈ Icc T T' := ⟨le_rfl, t3.le⟩
  -- near the time `b`
  have nearT : ∀ v ∈ Icc T T', ∀ i, i + 1 < S.n → b ∈ Icc (a i) (a (i + 1)) → ∀ z ∈ closure half,
      ‖mob I z - dpath ρ v‖ ≤ e1 / 2 → z ∈ S.patch i := fun v hv i hi hbi z hz h => by
    refine near i hi b hbi z hz ?_
    have := norm_sub_le_norm_sub_add_norm_sub (mob I z) (dpath ρ v) (dpath ρ b)
    linarith [t5 v hv]
  -- every point has room in some patch
  have some_patch : ∀ v ∈ Icc 0 T', ∃ k, k + 1 < S.n ∧ ∀ z ∈ closure half, ‖mob I z - dpath ρ v‖ ≤ e1 / 2 → z ∈ S.patch k := by
    intro v hv
    rcases le_total v b with h | h
    · rcases piece a0 (S.n - 2) v hv.1 h with h1 | ⟨i, hi, h1⟩
      · exact ⟨S.n - 2, by omega, fun z hz h2 => near _ (by omega) v (h1 ▸ hbm) z hz (by linarith)⟩
      · exact ⟨i, by omega, fun z hz h2 => near i (by omega) v h1 z hz (by linarith)⟩
    · exact ⟨S.n - 2, by omega, nearT v ⟨t2.trans h, hv.2⟩ _ (by omega) hbm⟩
  -- the compact piece
  have hA : IsCompact (ρ.run '' Icc 0 T') :=
    isCompact_Icc.image_of_continuousOn ((N11_3Fin.run_cont ρ).mono (Icc_subset_Icc_right t4.le))
  have hAh : ρ.run '' Icc 0 T' ⊆ half := by
    rintro _ ⟨v, hv, rfl⟩
    exact hin v ⟨hv.1, hv.2.trans_lt t4⟩
  have hAc := hAh.trans subset_closure
  obtain ⟨m1, hm1, G1⟩ := gap hA N17_2Far.isOpen_half.isClosed_compl hAc (disjoint_compl_right.mono_left hAh)
  obtain ⟨m2, hm2, G2⟩ := gap hA (N10_9Fin.isOpen_near J.e (-(14 * J.L))).isClosed_compl hAc (by
    refine disjoint_compl_right.mono_left ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨k, hk, h⟩ := some_patch v hv
    have h1 := hAc ⟨v, hv, rfl⟩
    refine near_sub J.e (by linarith) (hbanks k (by omega) ⟨h _ h1 ?_, h1⟩)
    show ‖dpath ρ v - dpath ρ v‖ ≤ _
    rw [sub_self, norm_zero]; positivity)
  obtain ⟨m3, hm3, G3⟩ := gap hA (zone_closed hlab.valid.1) hAc (r5.mono_left (image_mono (Icc_subset_Icc_right t4.le)))
  set m := min m1 (min m2 (min m3 (e1 / 2))) with hm
  have hm0 : 0 < m := lt_min hm1 (lt_min hm2 (lt_min hm3 (by positivity)))
  have k1 : m ≤ m1 := min_le_left _ _
  have k2 : m ≤ m2 := (min_le_right _ _).trans (min_le_left _ _)
  have k3 : m ≤ m3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k4 : m ≤ e1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have sc : ∀ u ∈ Icc (0:ℝ) 1, T' * u ∈ Icc 0 T' := fun u hu =>
    ⟨mul_nonneg hT'0.le hu.1, mul_le_of_le_one_right hT'0.le hu.2⟩
  have sc1 : ∀ u ∈ Icc (0:ℝ) 1, T' * u ∈ Icc (0:ℝ) 1 := fun u hu => ⟨(sc u hu).1, (sc u hu).2.trans t4.le⟩
  refine ⟨fun u => dpath ρ (T' * u), T / T', fun i => if i = S.n - 1 then T / T' else min (a i) T / T', e1 / 2, m, by positivity, hm0, ?_⟩
  refine ⟨hBc.comp (by fun_prop) sc1, fun u hu v hv h => mul_left_cancel₀ hT'0.ne' (hBi (sc1 u hu) (sc1 v hv) h), ?_,
    fun u hu => ⟨_, hAh ⟨_, sc u hu, rfl⟩, rfl⟩, fun u hu p hp h => ?_, ⟨div_pos t1 hT'0, (div_lt_one hT'0).2 t3⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show mob I (ρ.run (T' * 0)) = _
    rw [mul_zero, hstart]
  · have hu1 := sc1 u ⟨hu.1.le, hu.2⟩
    have h1 : p = ρ.run (T' * u) := dsc_inj (subset_closure (cross_half hlab.valid hx hp)) (hcl ⟨_, hu1, rfl⟩) h
    have h2 : ρ.run (T' * u) = x₀.start := r4 ⟨⟨_, hu1, rfl⟩, h1 ▸ hp⟩
    exact (mul_pos hT'0 hu.1).ne' (r2 hu1 I0 (h2.trans hstart.symm))
  · show (if 0 = S.n - 1 then _ else _) = _
    rw [ite_eq_right (by omega), a0, min_eq_left t1.le, zero_div]
  · exact ite_eq_left rfl
  · intro i hi
    show 0 ≤ if i = S.n - 1 then _ else _
    split_ifs
    · positivity
    · exact div_nonneg (le_min (a01 i hi).1 t1.le) hT'0.le
  · intro i hi
    change i < S.n - 1 at hi
    show (if i = S.n - 1 then _ else _) ≤ if i + 1 = S.n - 1 then _ else _
    rw [ite_eq_right (by omega)]
    refine div_le_div_of_nonneg_right ?_ hT'0.le |>.trans (le_of_eq (ite_div _ _ _ _))
    split_ifs with h
    · exact min_le_right _ _
    · exact min_le_min_right _ (am i (by omega))
  · intro i hi u hu z hz hzu
    change i < S.n - 1 at hi
    change u ∈ Icc (if i = S.n - 1 then _ else _) (if i + 1 = S.n - 1 then _ else _) at hu
    rw [ite_eq_right (by omega)] at hu
    have h1 : min (a i) T ≤ T' * u := by have := (div_le_iff₀ hT'0).1 hu.1; linarith
    by_cases hi2 : i + 1 = S.n - 1
    · rw [ite_eq_left hi2] at hu
      have h2 : T' * u ≤ T := by have := (le_div_iff₀ hT'0).1 hu.2; linarith
      have hi3 : i = S.n - 2 := by omega
      subst hi3
      rw [min_eq_right t2] at h1
      exact nearT _ ⟨h1, h2.trans t3.le⟩ _ (by omega) hbm z hz hzu
    · rw [ite_eq_right hi2] at hu
      have h2 : T' * u ≤ min (a (i + 1)) T := by have := (le_div_iff₀ hT'0).1 hu.2; linarith
      rcases t6 i (by omega) with h3 | h3
      · rw [min_eq_left h3] at h1
        exact near i (by omega) _ ⟨h1, h2.trans (min_le_left _ _)⟩ z hz (by linarith)
      · rw [h3, min_eq_right t2] at h1
        exact nearT _ ⟨h1, (h2.trans (min_le_right _ _)).trans t3.le⟩ i (by omega) ⟨h3.le, h3 ▸ am i (by omega)⟩ z hz hzu
  · intro u hu p hp hbad
    have hq : ρ.run (T' * u) ∈ ρ.run '' Icc 0 T' := mem_image_of_mem _ (sc u hu)
    rcases hbad with h | h | h
    · exact k1.trans_lt (G1 _ hq p hp h)
    · exact k2.trans_lt (G2 _ hq p hp h)
    · by_contra hcon
      obtain ⟨k, hk, h1⟩ := some_patch _ (sc u hu)
      have h2 := h k hk (h1 p hp ((not_lt.1 hcon).trans k4))
      exact absurd (G3 _ hq p hp h2) (not_lt.2 ((not_lt.1 hcon).trans k3))

end IGBlueprint.Lib.N11_4Rot
