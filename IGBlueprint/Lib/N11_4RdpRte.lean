import IGBlueprint.Lib.N11_4Rot
import IGBlueprint.Lib.N11_4RdpDefs

/-!
# Node 11.4, `RearStep`: the route for one crossing, off the block

As `N11_4RotRte`, for the middle box, with the block `K₁` of `FreeDomain` among the bad points: the route of the models
lies in the hull `S`, which is off `K₁`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Rdp

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Fix IGBlueprint.Lib.N11_4FrW IGBlueprint.R11w.Rom IGBlueprint.Lib.N11_4Rot
open IGBlueprint.Lib.N11_4Fre (FreeDomain)
open IGBlueprint.Lib.N11_3Fin (I0 I1)

variable {J : Junction} {r₀ : ℝ} {K₁ U S₀ : Set Sph}

/-- The points which cannot come near a route. -/
def BadK (J : Junction) (K₁ : Set Sph) (p : Sph) : Prop := Bad J .redraw p ∨ p ∈ K₁

/-- **A route for every crossing**, off the block. -/
theorem routeK (hs : R11w.Rom.Site J .redraw) (D : FreeDomain J r₀ K₁ U S₀) {x₀ : Curve} (hx : x₀ ∈ (J.box .redraw).F.K) :
    ∃ (ρ : Curve) (a : ℕ → ℝ), ρ.start = x₀.start ∧ ρ.finish = J.e.turn (pt 0) ∧ ρ.Simple ∧ ρ.openTrace ⊆ half ∧
      ρ.trace ∩ x₀.trace ⊆ {x₀.start} ∧ Disjoint ρ.trace (zone (J.box .redraw).F.box) ∧
      a 0 = 0 ∧ (∀ i < (J.box .redraw).X.broad.n, a i ∈ Icc (0:ℝ) 1) ∧ (∀ i, i + 1 < (J.box .redraw).X.broad.n → a i ≤ a (i + 1)) ∧
      (∀ i, i + 1 < (J.box .redraw).X.broad.n → ∀ u ∈ Icc (a i) (a (i + 1)),
        sBall (ρ.run u) J.δ ∩ closure half ⊆ (J.box .redraw).X.broad.patch i) ∧ Disjoint ρ.trace K₁ := by
  obtain ⟨ρ, h, hS⟩ := rear_route hs.ok D hs.edge hx
  obtain ⟨a, h1, h2, h3, h4⟩ := route_read (S := (J.box .redraw).X.broad) h (hs.guard.lane J.i).1 (hs.guard.lane J.i).2
  have h5 := h.out.2
  rw [N14_1.trace_rev_eq] at h5
  exact ⟨ρ, a, h.start, h.finish, h.simple, h.inside, h.off, h5, h1, h2, h3, h4, D.hull_off.mono_left hS⟩

/-- The route in the disc coordinate, with its margins `e` (patches) and `m` (bad points). -/
structure RtK (J : Junction) (K₁ : Set Sph) (x₀ : Curve) (β : ℝ → ℂ) (u₀ : ℝ) (al : ℕ → ℝ) (e m : ℝ) : Prop where
  path : ContinuousOn β (Icc 0 1)
  inj : InjOn β (Icc 0 1)
  start : β 0 = mob I (x₀.run 0)
  inside : ∀ u ∈ Icc (0:ℝ) 1, ∃ p ∈ half, mob I p = β u
  off : ∀ u ∈ Ioc (0:ℝ) 1, ∀ p ∈ x₀.trace, mob I p ≠ β u
  time : u₀ ∈ Ioo (0:ℝ) 1
  first : al 0 = 0
  last : al ((J.box .redraw).X.broad.n - 1) = u₀
  nonneg : ∀ i < (J.box .redraw).X.broad.n, 0 ≤ al i
  mono : ∀ i < (J.box .redraw).X.broad.n - 1, al i ≤ al (i + 1)
  patches : ∀ i < (J.box .redraw).X.broad.n - 1, ∀ u ∈ Icc (al i) (al (i + 1)), ∀ z ∈ closure half, ‖mob I z - β u‖ ≤ e →
    z ∈ (J.box .redraw).X.broad.patch i
  bad : ∀ u ∈ Icc (0:ℝ) 1, ∀ p ∈ closure half, BadK J K₁ p → m < ‖mob I p - β u‖

/-- **The route in the disc coordinate.** -/
theorem rtK_exists (hs : R11w.Rom.Site J .redraw) (D : FreeDomain J r₀ K₁ U S₀) {x₀ : Curve} (hx : x₀ ∈ (J.box .redraw).F.K) :
    ∃ (β : ℝ → ℂ) (u₀ : ℝ) (al : ℕ → ℝ) (e m : ℝ), 0 < e ∧ 0 < m ∧ RtK J K₁ x₀ β u₀ al e m := by
  have hL := hs.ok.pos
  obtain ⟨hlab, -, -, hbanks⟩ := site_box hs
  obtain ⟨ρ, a, r0, r1, r2, r3, r4, r5, a0, a01, am, ap, r6⟩ := routeK hs D hx
  have hn2 := (site_tube hs).1
  set S := (J.box .redraw).X.broad with hS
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
  obtain ⟨m4, hm4, G4⟩ := gap hA D.closed hAc (r6.mono_left (image_mono (Icc_subset_Icc_right t4.le)))
  set m := min (min m1 m4) (min m2 (min m3 (e1 / 2))) with hm
  have hm0 : 0 < m := lt_min (lt_min hm1 hm4) (lt_min hm2 (lt_min hm3 (by positivity)))
  have k1 : m ≤ m1 := (min_le_left _ _).trans (min_le_left _ _)
  have k5 : m ≤ m4 := (min_le_left _ _).trans (min_le_right _ _)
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
    rcases hbad with (h | h | h) | h
    · exact k1.trans_lt (G1 _ hq p hp h)
    · exact k2.trans_lt (G2 _ hq p hp h)
    · by_contra hcon
      obtain ⟨k, hk, h1⟩ := some_patch _ (sc u hu)
      have h2 := h k hk (h1 p hp ((not_lt.1 hcon).trans k4))
      exact absurd (G3 _ hq p hp h2) (not_lt.2 ((not_lt.1 hcon).trans k3))
    · exact k5.trans_lt (G4 _ hq p hp h)

end IGBlueprint.Lib.N11_4Rdp
