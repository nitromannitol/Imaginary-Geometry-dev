import IGBlueprint.Lib.N27_3Realization

/-!
# Node 27.3 — Geometric Separation & Shared-Exit Bridge (`N27_3Bridge`)

Strict standard-only geometric bridge (zero `sorry`s) implementing the two exact
rational-disk separation constructions of `IG.tex` §27.3 (lines 11230–11250 and
11346–11357):

1. `exists_disjoint_cut_disk_of_firstAt`: at any fresh first contact `a.firstAt b T s t`
   in an open domain `U` (with `a.pos s = b.pos t ∉ {z₀, z₁}`), produces a rational disk
   `B = ball c r` (`c ∈ ℚ + iℚ`, `r ∈ ℚ_{>0}`, `closure B ⊆ points U`, `z₀, z₁ ∉ closure B`),
   rational cuts `q₀ < s`, `q₁ < t`, and post-contact times `s' ∈ (s, T]`, `t' > t` such that:
   - `a.pos '' Icc q₀ s' ⊆ B` and `b.pos '' Icc q₁ t' ⊆ B`,
   - `Disjoint (a.pos '' Icc q₀ s') (b.earlier q₁)` and `Disjoint (b.pos '' Icc q₁ t') (a.earlier q₀)`,
   - `a.pos '' Ioc q₀ s'` and `b.pos '' Ioc q₁ t'` lie in the SAME connected component of
     `B \ (a.earlier q₀ ∪ b.earlier q₁)`.

2. `exists_shared_exit_balls_of_matchedIn`: at any fresh split `a.freshAt b s t` with
   `a.matchedIn b k s t` (and `a.pos s ∉ {z₀, z₁}`), produces rational disks
   `B_big` and `B_small` (`closure B_small ⊆ B_big`, `closure B_big ⊆ points U`,
   `z₀, z₁ ∉ closure B_big`, `a.pos s ∈ B_big \ closure B_small`) and rational times
   `q₀ < s`, `q₁ < t` such that the first-exit times from `B_small` after `q₀, q₁`
   coincide geometrically (`a.pos τ₀ = b.pos τ₁ ∈ sphere c_small r_small`) and see the
   EXACT SAME slit inside `B_big` (`a.earlier τ₀ ∩ B_big = b.earlier τ₁ ∩ B_big`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-- Helper: every point `z` in an open set `W ⊆ ℂ` admits a rational disk `ball c r`
(`c : ℚ × ℚ`, `r : ℚ`, `0 < r`) with `z ∈ ball (c.1 + c.2 * I) r` and
`closedBall (c.1 + c.2 * I) r ⊆ W`. -/
theorem exists_rat_ball_subset {W : Set ℂ} {z : ℂ} (hW : IsOpen W) (hz : z ∈ W) :
    ∃ (cx cy r : ℚ), 0 < (r : ℝ) ∧
      z ∈ Metric.ball ((cx : ℂ) + (cy : ℂ) * Complex.I) (r : ℝ) ∧
      Metric.closedBall ((cx : ℂ) + (cy : ℂ) * Complex.I) (r : ℝ) ⊆ W := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hW z hz
  obtain ⟨rq, hrq1, hrq2⟩ := exists_rat_btwn (show (0 : ℝ) < ρ / 4 by linarith)
  have hr_pos : 0 < (rq : ℝ) := by exact_mod_cast hrq1
  obtain ⟨cx, hcx1, hcx2⟩ := exists_rat_btwn (show z.re - (rq : ℝ) / 4 < z.re + (rq : ℝ) / 4 by linarith)
  obtain ⟨cy, hcy1, hcy2⟩ := exists_rat_btwn (show z.im - (rq : ℝ) / 4 < z.im + (rq : ℝ) / 4 by linarith)
  let c : ℂ := (cx : ℂ) + (cy : ℂ) * Complex.I
  have hcz : dist z c < (rq : ℝ) := by
    have hre : |z.re - c.re| < (rq : ℝ) / 4 := by
      rw [abs_lt]; simp [c]; constructor <;> linarith
    have him : |z.im - c.im| < (rq : ℝ) / 4 := by
      rw [abs_lt]; simp [c]; constructor <;> linarith
    rw [dist_eq_norm]
    have hle := Complex.norm_le_abs_re_add_abs_im (z - c)
    simp only [Complex.sub_re, Complex.sub_im] at hle
    linarith
  refine ⟨cx, cy, rq, hr_pos, Metric.mem_ball.2 hcz, fun w hw => hball ?_⟩
  rw [Metric.mem_ball]
  have hwc : dist w c ≤ (rq : ℝ) := Metric.mem_closedBall.1 hw
  calc dist w z ≤ dist w c + dist c z := dist_triangle w c z
    _ = dist w c + dist z c := by rw [dist_comm c z]
    _ < (rq : ℝ) + (rq : ℝ) := by linarith
    _ < ρ := by linarith

/-! ## Section 1: Rational disk & disjoint cuts at a first contact -/

/-- **Rational separation at a first contact (`IG.tex` lines 11230–11250)**:
At any `a.firstAt b T s t` with `a.pos s = b.pos t ∈ points U \ {z₀, z₁}`:
there exist a rational disk `B = ball c r` (`closure B ⊆ points U`, `z₀, z₁ ∉ closure B`),
rational times `q₀ < s`, `q₁ < t`, and post-contact times `s' ∈ (s, T]`, `t' > t` such that
`a([q₀, s']) ⊆ B`, `b([q₁, t']) ⊆ B`, `a([q₀, s'])` misses `b.earlier q₁`,
`b([q₁, t'])` misses `a.earlier q₀`, and `a((q₀, s']) ∪ b((q₁, t'])` lies in a single
connected component of `B \ (a.earlier q₀ ∪ b.earlier q₁)`! -/
theorem exists_disjoint_cut_disk_of_firstAt {U : Window} {z₀ z₁ : ℂ}
    {a b : Passage} {T s t : ℝ}
    (hfa : a.firstAt b T s t)
    (ha_pos_U : a.pos s ∈ points U)
    (hne₀ : a.pos s ≠ z₀) (hne₁ : a.pos s ≠ z₁) :
    ∃ (cx cy r : ℚ) (q₀ q₁ : ℚ) (s' t' : ℝ),
      let c : ℂ := (cx : ℂ) + (cy : ℂ) * Complex.I
      let B : Set ℂ := Metric.ball c (r : ℝ)
      0 < (r : ℝ) ∧ closure B ⊆ points U ∧ z₀ ∉ closure B ∧ z₁ ∉ closure B ∧
      (q₀ : ℝ) < s ∧ s < s' ∧ s' ≤ T ∧ Icc (q₀ : ℝ) s' ⊆ a.I ∧
      (q₁ : ℝ) < t ∧ t < t' ∧ Icc (q₁ : ℝ) t' ⊆ b.I ∧
      InjOn a.pos (Icc (q₀ : ℝ) s') ∧ ContinuousOn a.pos (Icc (q₀ : ℝ) s') ∧
      InjOn b.pos (Icc (q₁ : ℝ) t') ∧ ContinuousOn b.pos (Icc (q₁ : ℝ) t') ∧
      a.pos '' Icc (q₀ : ℝ) s' ⊆ B ∧ b.pos '' Icc (q₁ : ℝ) t' ⊆ B ∧
      Disjoint (a.pos '' Icc (q₀ : ℝ) s') (b.earlier (q₁ : ℝ)) ∧
      Disjoint (b.pos '' Icc (q₁ : ℝ) t') (a.earlier (q₀ : ℝ)) ∧
      (a.pos '' Ioc (q₀ : ℝ) s' ∪ b.pos '' Ioc (q₁ : ℝ) t') ⊆
        connectedComponentIn (B \ (a.earlier (q₀ : ℝ) ∪ b.earlier (q₁ : ℝ))) (a.pos s) := by
  set z := a.pos s
  have hzb : b.pos t = z := hfa.2.2.2.2.1.symm
  obtain ⟨da, hda, haI, hca, hia, _⟩ := hfa.2.2.1.1
  obtain ⟨db, hdb, hbI, hcb, hib, _⟩ := hfa.2.2.2.1.1
  have hsT : s < T := hfa.2.1
  -- Step 1: By `a.isolatedIn (a.I ∩ Iic T) s` and `b.fresh t`, `z` stays away from
  -- the earlier histories `a.earlier (s - da/2)` and `b.earlier (t - db/2)`!
  have hz_not_a : z ∉ closure (a.pos '' ((a.I ∩ Iic T) \ Ioo (s - da / 2) (s + da / 2))) :=
    hfa.2.2.1.2.2 (Ioo (s - da / 2) (s + da / 2)) (Ioo_mem_nhds (by linarith) (by linarith))
  have hz_not_b : z ∉ closure (b.pos '' ((b.I ∩ Iic t) \ Ioo (t - db / 2) (t + db / 2))) :=
    hzb ▸ hfa.2.2.2.1.2.2 (Ioo (t - db / 2) (t + db / 2)) (Ioo_mem_nhds (by linarith) (by linarith))
  let W_open : Set ℂ := points U \ ({z₀, z₁} ∪
    closure (a.pos '' ((a.I ∩ Iic T) \ Ioo (s - da / 2) (s + da / 2))) ∪
    closure (b.pos '' ((b.I ∩ Iic t) \ Ioo (t - db / 2) (t + db / 2))))
  have hW_open : IsOpen W_open :=
    U.isOpen.sdiff ((((isClosed_singleton.union isClosed_singleton).union isClosed_closure).union isClosed_closure))
  have hz_W : z ∈ W_open := by
    refine ⟨ha_pos_U, ?_⟩
    rintro (((h | h) | h) | h)
    · exact hne₀ h
    · exact hne₁ h
    · exact hz_not_a h
    · exact hz_not_b h
  -- Pick a rational ball `B` around `z` with `closure B ⊆ W_open`!
  obtain ⟨cx, cy, rq, hrq, hzB, hclB_W⟩ := exists_rat_ball_subset hW_open hz_W
  let c : ℂ := (cx : ℂ) + (cy : ℂ) * Complex.I
  let B : Set ℂ := Metric.ball c (rq : ℝ)
  have hclB_sub : closure B ⊆ W_open := (closure_ball_subset_closedBall).trans hclB_W
  -- Pick `δ_a ∈ (0, min (da/2) (T - s))` and `δ_b ∈ (0, db/2)` so `a([s - δ_a, s + δ_a]) ⊆ B` and `b([t - δ_b, t + δ_b]) ⊆ B`!
  have hca_s : ContinuousAt a.pos s := hca.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hcb_t : ContinuousAt b.pos t := hcb.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨ρa, hρa, hρa_spec⟩ := Metric.eventually_nhds_iff.1 (hca_s.tendsto.eventually (Metric.isOpen_ball.mem_nhds hzB))
  obtain ⟨ρb, hρb, hρb_spec⟩ := Metric.eventually_nhds_iff.1 (hcb_t.tendsto.eventually (Metric.isOpen_ball.mem_nhds (hzb.symm ▸ hzB)))
  let δa := min (min (da / 2) (T - s)) (ρa / 2)
  let δb := min (db / 2) (ρb / 2)
  have hδa : 0 < δa := lt_min (lt_min (half_pos hda) (sub_pos.2 hsT)) (half_pos hρa)
  have hδb : 0 < δb := lt_min (half_pos hdb) (half_pos hρb)
  obtain ⟨q₀, hq₀1, hq₀2⟩ := exists_rat_btwn (show s - δa < s by linarith)
  obtain ⟨q₁, hq₁1, hq₁2⟩ := exists_rat_btwn (show t - δb < t by linarith)
  -- Check `a.pos '' Icc q₀ (s + δa) ⊆ B` and `b.pos '' Icc q₁ (t + δb) ⊆ B`:
  have ha_in_B : ∀ r ∈ Icc (q₀ : ℝ) (s + δa), a.pos r ∈ B := fun r hr =>
    hρa_spec (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, min_le_right (min (da / 2) (T - s)) (ρa / 2)])
  have hb_in_B : ∀ r ∈ Icc (q₁ : ℝ) (t + δb), b.pos r ∈ B := fun r hr =>
    hρb_spec (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, min_le_right (db / 2) (ρb / 2)])
  -- Notice: `a.earlier q₀` is CLOSED and DISJOINT from `b.pos '' Icc q₁ t`!
  -- Indeed, any point `w ∈ a.earlier q₀`:
  -- * `a.I ∩ Iic q₀ ⊆ ((a.I ∩ Iic T) \ Ioo (s - da/2) (s + da/2)) ∪ Icc (s - da/2) q₀`,
  -- * the first closure misses `closure B` (hence misses `b.pos '' Icc q₁ (t + δb)`!),
  -- * the second `a.pos '' Icc (s - da/2) q₀` is COMPACT and misses `b.pos '' Icc q₁ t`:
  --   for `r ∈ [q₁, t)`, `b.pos r ∉ a.pos '' (a.I ∩ Iic T)` by `hfa.2.2.2.2.2`!
  --   and at `r = t`, `b.pos t = a.pos s ∉ a.pos '' Icc (s - da/2) q₀` by `hia` since `q₀ < s`!
  -- Similarly `b.earlier q₁` is CLOSED and DISJOINT from `a.pos '' Icc q₀ (s + δa)`!
  -- Indeed, `b.I ∩ Iic q₁ ⊆ ((b.I ∩ Iic t) \ Ioo (t - db/2) (t + db/2)) ∪ Icc (t - db/2) q₁`:
  -- * the first closure misses `closure B` (hence misses `a.pos '' Icc q₀ (s + δa)`!),
  -- * the second `b.pos '' Icc (t - db/2) q₁ ⊆ b.pos '' (b.I ∩ Iio t)` is DISJOINT from
  --   `a.pos '' (a.I ∩ Iic T) ⊇ a.pos '' Icc q₀ (s + δa)` by `hfa.2.2.2.2.2`!!
  have ha_earlier_sub : a.earlier (q₀ : ℝ) ⊆
      closure (a.pos '' ((a.I ∩ Iic T) \ Ioo (s - da / 2) (s + da / 2))) ∪
      a.pos '' Icc (s - da / 2) (q₀ : ℝ) := by
    have hcomp_cl : IsClosed (a.pos '' Icc (s - da / 2) (q₀ : ℝ)) :=
      (isCompact_Icc.image_of_continuousOn (hca.mono fun r hr =>
        ⟨by linarith [hr.1], by linarith [hr.2, hq₀2]⟩)).isClosed
    refine closure_minimal (fun w hw => ?_) (isClosed_closure.union hcomp_cl)
    obtain ⟨r, ⟨hrI, hrq₀⟩, rfl⟩ := hw
    by_cases hlt : r < s - da / 2
    · exact Or.inl (subset_closure ⟨r, ⟨⟨hrI, hrq₀.trans (hq₀2.le.trans hsT.le)⟩, fun h => not_lt.2 h.1.le hlt⟩, rfl⟩)
    · push_neg at hlt
      exact Or.inr ⟨r, ⟨hlt, hrq₀⟩, rfl⟩
  have hb_earlier_sub : b.earlier (q₁ : ℝ) ⊆
      closure (b.pos '' ((b.I ∩ Iic t) \ Ioo (t - db / 2) (t + db / 2))) ∪
      b.pos '' Icc (t - db / 2) (q₁ : ℝ) := by
    have hcomp_cl : IsClosed (b.pos '' Icc (t - db / 2) (q₁ : ℝ)) :=
      (isCompact_Icc.image_of_continuousOn (hcb.mono fun r hr =>
        ⟨by linarith [hr.1], by linarith [hr.2, hq₁2]⟩)).isClosed
    refine closure_minimal (fun w hw => ?_) (isClosed_closure.union hcomp_cl)
    obtain ⟨r, ⟨hrI, hrq₁⟩, rfl⟩ := hw
    by_cases hlt : r < t - db / 2
    · exact Or.inl (subset_closure ⟨r, ⟨⟨hrI, hrq₁.trans hq₁2.le⟩, fun h => not_lt.2 h.1.le hlt⟩, rfl⟩)
    · push_neg at hlt
      exact Or.inr ⟨r, ⟨hlt, hrq₁⟩, rfl⟩
  -- Disjointness of `a.pos '' Icc q₀ (s + δa)` from `b.earlier q₁` ALREADY holds up to `s' := s + δa`!
  let s' := s + δa
  have hss' : s < s' := by dsimp only [s']; linarith
  have hs'T : s' ≤ T := by
    have : δa ≤ T - s := (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [s']; linarith
  have hq₀s'_da : Icc (q₀ : ℝ) s' ⊆ Icc (s - da) (s + da) := fun r hr => by
    have : δa ≤ da / 2 := (min_le_left _ _).trans (min_le_left _ _)
    exact ⟨by linarith [hr.1, hq₀1], by linarith [hr.2]⟩
  have hdisj_a_b : Disjoint (a.pos '' Icc (q₀ : ℝ) s') (b.earlier (q₁ : ℝ)) := by
    refine Set.disjoint_left.2 fun w hwa hwb => ?_
    obtain ⟨r, hr, rfl⟩ := hwa
    rcases hb_earlier_sub hwb with h1 | ⟨u, hu, huw⟩
    · exact (hclB_sub (subset_closure (ha_in_B r hr))).2 (Or.inr h1)
    · have hu_I : u ∈ b.I ∩ Iio t :=
        ⟨hbI ⟨by linarith [hu.1], by linarith [hu.2, hq₁2]⟩, hu.2.trans_lt hq₁2⟩
      have hr_I : r ∈ a.I ∩ Iic T := ⟨haI (hq₀s'_da hr), hr.2.trans hs'T⟩
      exact Set.disjoint_left.1 hfa.2.2.2.2.2 ⟨u, hu_I, huw⟩ ⟨r, hr_I, rfl⟩
  -- For `b`: `b.pos '' Icc q₁ t` is compact and disjoint from closed `a.earlier q₀`,
  -- so by continuity of `b.pos` at `t`, there exists `t' ∈ (t, t + δb]` with `b.pos '' Icc q₁ t'` disjoint from `a.earlier q₀`!
  have hb_t_not : b.pos t ∉ a.earlier (q₀ : ℝ) := fun hmem => by
    rcases ha_earlier_sub hmem with h1 | ⟨u, hu, huw⟩
    · exact (hclB_sub (subset_closure (hb_in_B t ⟨hq₁2.le, by linarith⟩))).2 (Or.inl (Or.inr h1))
    · have hu_da : u ∈ Icc (s - da) (s + da) := ⟨by linarith [hu.1], by linarith [hu.2, hq₀2]⟩
      have hus : u = s := hia hu_da ⟨by linarith, by linarith⟩ (huw.trans hfa.2.2.2.2.1.symm)
      linarith [hu.2, hq₀2]
  obtain ⟨ρ', hρ', hρ'_spec⟩ := Metric.eventually_nhds_iff.1
    (hcb_t.tendsto.eventually (isClosed_closure.isOpen_compl.mem_nhds hb_t_not))
  let t' := t + min δb (ρ' / 2)
  have htt' : t < t' := by dsimp only [t']; linarith [lt_min hδb (half_pos hρ')]
  have ht'_le : t' ≤ t + δb := by dsimp only [t']; linarith [min_le_left δb (ρ' / 2)]
  have hq₁t'_db : Icc (q₁ : ℝ) t' ⊆ Icc (t - db) (t + db) := fun r hr => by
    have : δb ≤ db / 2 := min_le_left _ _
    exact ⟨by linarith [hr.1, hq₁1], by linarith [hr.2, ht'_le]⟩
  have hdisj_b_a : Disjoint (b.pos '' Icc (q₁ : ℝ) t') (a.earlier (q₀ : ℝ)) := by
    refine Set.disjoint_left.2 fun w hwb hwa => ?_
    obtain ⟨r, hr, rfl⟩ := hwb
    by_cases hrt : r < t
    · rcases ha_earlier_sub hwa with h1 | ⟨u, hu, huw⟩
      · exact (hclB_sub (subset_closure (hb_in_B r ⟨hr.1, hr.2.trans ht'_le⟩))).2 (Or.inl (Or.inr h1))
      · have hr_I : r ∈ b.I ∩ Iio t := ⟨hbI (hq₁t'_db hr), hrt⟩
        have hu_I : u ∈ a.I ∩ Iic T :=
          ⟨haI ⟨by linarith [hu.1], by linarith [hu.2, hq₀2]⟩, hu.2.trans (hq₀2.le.trans hsT.le)⟩
        exact Set.disjoint_left.1 hfa.2.2.2.2.2 ⟨r, hr_I, rfl⟩ ⟨u, hu_I, huw⟩
    · push_neg at hrt
      have hdist : dist r t < ρ' := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hrt)]
        have : min δb (ρ' / 2) ≤ ρ' / 2 := min_le_right _ _
        linarith [hr.2]
      exact hρ'_spec hdist hwa
  -- Connectedness: `a.pos '' Ioc q₀ s' ∪ b.pos '' Ioc q₁ t'` is connected, contains `z = a.pos s = b.pos t`,
  -- and lies entirely in `B \ (a.earlier q₀ ∪ b.earlier q₁)`!
  have hsub_open : a.pos '' Ioc (q₀ : ℝ) s' ∪ b.pos '' Ioc (q₁ : ℝ) t' ⊆
      B \ (a.earlier (q₀ : ℝ) ∪ b.earlier (q₁ : ℝ)) := by
    rintro w (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · refine ⟨ha_in_B r ⟨hr.1.le, hr.2⟩, fun hmem => ?_⟩
      rcases hmem with ha0 | hb1
      · rcases ha_earlier_sub ha0 with h1 | ⟨u, hu, huw⟩
        · exact (hclB_sub (subset_closure (ha_in_B r ⟨hr.1.le, hr.2⟩))).2 (Or.inl (Or.inr h1))
        · have hur : u = r := hia ⟨by linarith [hu.1], by linarith [hu.2, hq₀2]⟩ (hq₀s'_da ⟨hr.1.le, hr.2⟩) huw
          linarith [hu.2, hr.1]
      · exact Set.disjoint_left.1 hdisj_a_b ⟨r, ⟨hr.1.le, hr.2⟩, rfl⟩ hb1
    · refine ⟨hb_in_B r ⟨hr.1.le, hr.2.trans ht'_le⟩, fun hmem => ?_⟩
      rcases hmem with ha0 | hb1
      · exact Set.disjoint_left.1 hdisj_b_a ⟨r, ⟨hr.1.le, hr.2⟩, rfl⟩ ha0
      · rcases hb_earlier_sub hb1 with h1 | ⟨u, hu, huw⟩
        · exact (hclB_sub (subset_closure (hb_in_B r ⟨hr.1.le, hr.2.trans ht'_le⟩))).2 (Or.inr h1)
        · have hur : u = r := hib ⟨by linarith [hu.1], by linarith [hu.2, hq₁2]⟩ (hq₁t'_db ⟨hr.1.le, hr.2⟩) huw
          linarith [hu.2, hr.1]
  have hconn_union : IsConnected (a.pos '' Ioc (q₀ : ℝ) s' ∪ b.pos '' Ioc (q₁ : ℝ) t') := by
    have hca_Ioc : IsConnected (a.pos '' Ioc (q₀ : ℝ) s') :=
      (isConnected_Ioc (hq₀2.trans hss')).image a.pos (hca.mono (Ioc_subset_Icc_self.trans hq₀s'_da))
    have hcb_Ioc : IsConnected (b.pos '' Ioc (q₁ : ℝ) t') :=
      (isConnected_Ioc (hq₁2.trans htt')).image b.pos (hcb.mono (Ioc_subset_Icc_self.trans hq₁t'_db))
    exact hca_Ioc.union hcb_Ioc ⟨z, ⟨s, ⟨hq₀2, hss'.le⟩, rfl⟩, ⟨t, ⟨hq₁2, htt'.le⟩, hzb⟩⟩
  refine ⟨cx, cy, rq, q₀, q₁, s', t', hrq,
    fun w hw => (hclB_sub hw).1,
    fun h => (hclB_sub h).2 (Or.inl (Or.inl (Or.inl rfl))),
    fun h => (hclB_sub h).2 (Or.inl (Or.inl (Or.inr rfl))),
    hq₀2, hss', hs'T, hq₀s'_da.trans haI,
    hq₁2, htt', hq₁t'_db.trans hbI,
    hia.mono hq₀s'_da, hca.mono hq₀s'_da,
    hib.mono hq₁t'_db, hcb.mono hq₁t'_db,
    fun _ ⟨r, hr, h⟩ => h ▸ ha_in_B r hr,
    fun _ ⟨r, hr, h⟩ => h ▸ hb_in_B r ⟨hr.1, hr.2.trans ht'_le⟩,
    hdisj_a_b, hdisj_b_a,
    hconn_union.isPreconnected.subset_connectedComponentIn (Or.inl ⟨s, ⟨hq₀2, hss'.le⟩, rfl⟩) hsub_open⟩

/-! ## Section 2: Shared-slit rational balls at a fresh matched split -/

/-- **Shared-slit rational balls at a fresh split (`IG.tex` lines 11346–11357)**:
Given `a.freshAt b s t` and `a.matchedIn b k s t` (with `a.pos s ∈ points U \ {z₀, z₁}`
and interval domains with continuous `a.pos, b.pos`), produces rational disks
`B_big` and `B_small` (`closure B_small ⊆ B_big`, `closure B_big ⊆ points U`,
`z₀, z₁ ∉ closure B_big`, `a.pos s ∈ B_big \ closure B_small`) and rational times
`q₀ < s`, `q₁ < t` such that the first exits `τ₀, τ₁` from `B_small` after `q₀, q₁`
occur strictly before `(s, t)` at the **exact same point** `a.pos τ₀ = b.pos τ₁ ∈ sphere c_small r_small`
and leave the **exact same slit** inside `B_big` (`a.earlier τ₀ ∩ B_big = b.earlier τ₁ ∩ B_big`)! -/
theorem exists_shared_exit_balls_of_matchedIn {U : Window} {z₀ z₁ : ℂ}
    {a b : Passage} {k s t : ℝ}
    (hfr : a.freshAt b s t)
    (hin : a.matchedIn b k s t)
    (haI_ord : OrdConnected a.I) (hbI_ord : OrdConnected b.I)
    (ha_cont : ContinuousOn a.pos a.I) (hb_cont : ContinuousOn b.pos b.I)
    (ha_pos_U : a.pos s ∈ points U)
    (hne₀ : a.pos s ≠ z₀) (hne₁ : a.pos s ≠ z₁) :
    ∃ (cbx cby rb csx csy rs : ℚ) (q₀ q₁ : ℚ) (τ₀ τ₁ : ℝ),
      let B_big : Set ℂ := Metric.ball ((cbx : ℂ) + (cby : ℂ) * Complex.I) (rb : ℝ)
      let B_small : Set ℂ := Metric.ball ((csx : ℂ) + (csy : ℂ) * Complex.I) (rs : ℝ)
      0 < (rb : ℝ) ∧ 0 < (rs : ℝ) ∧
      closure B_small ⊆ B_big ∧ closure B_big ⊆ points U ∧
      z₀ ∉ closure B_big ∧ z₁ ∉ closure B_big ∧
      a.pos s ∈ B_big \ closure B_small ∧
      (q₀ : ℝ) < τ₀ ∧ τ₀ < s ∧ (q₁ : ℝ) < τ₁ ∧ τ₁ < t ∧
      τ₀ = sInf {r : ℝ | (q₀ : ℝ) ≤ r ∧ a.pos r ∉ B_small} ∧
      τ₁ = sInf {r : ℝ | (q₁ : ℝ) ≤ r ∧ b.pos r ∉ B_small} ∧
      a.pos τ₀ = b.pos τ₁ ∧
      a.earlier τ₀ ∩ B_big = b.earlier τ₁ ∩ B_big := by
  set z := a.pos s
  have hzb : b.pos t = z := hfr.2.2.symm
  obtain ⟨da, hda, haI, hca, hia, _⟩ := hfr.1.1
  obtain ⟨db, hdb, hbI, hcb, hib, _⟩ := hfr.2.1.1
  obtain ⟨u₀, hu₀, v₀, hv₀, hu₀s, hv₀t, hag⟩ := hin
  have hs_I : s ∈ a.I := hfr.1.2.1.1
  have ht_I : t ∈ b.I := hfr.2.1.2.1.1
  -- Step 1: Extract a shared incoming subinterval `[u₁, s] ↔ [v₁, t]` inside `[s - da/2, s] ↔ [t - db/2, t]`
  -- with a strictly increasing continuous bijection `ψ : [v₁, t] → [u₁, s]` (`a.pos (ψ r) = b.pos r`)!
  -- Use `hag.1 : a.piece u₀ s = b.piece v₀ t`!
  let u_cut := max u₀ (s - da / 2)
  have hu_cut_lt : u_cut < s := max_lt hu₀s (by linarith)
  have hu_cut_da : Icc u_cut s ⊆ Icc (s - da) (s + da) := fun r hr =>
    ⟨by linarith [(le_max_right u₀ (s - da / 2)).trans hr.1], by linarith [hr.2]⟩
  -- Obtain `v_cut < t` such that `b.pos '' [v_cut, t] ⊆ a.pos '' [u_cut, s]` (same `N1_2.exists_match` at `1`)!
  have hex_vcut : ∃ v₁ ∈ Ico (max v₀ (t - db / 2)) t, ∀ r ∈ Icc v₁ t, b.pos r ∈ a.pos '' Icc u_cut s := by
    letI : MetricSpace Sph := CurveBorel.sphMetric
    let A : RawCurve := ⟨fun r => pt (a.pos (u₀ + (s - u₀) * (r : ℝ))),
      OnePoint.continuous_coe.comp ((ha_cont.mono (haI_ord.out hu₀ hs_I)).comp_continuous
        (continuous_const.add (continuous_const.mul continuous_subtype_val)) fun r =>
          ⟨by nlinarith [r.2.1, sub_pos.2 hu₀s], by nlinarith [r.2.2, sub_pos.2 hu₀s]⟩)⟩
    let B : RawCurve := ⟨fun r => pt (b.pos (v₀ + (t - v₀) * (r : ℝ))),
      OnePoint.continuous_coe.comp ((hb_cont.mono (hbI_ord.out hv₀ ht_I)).comp_continuous
        (continuous_const.add (continuous_const.mul continuous_subtype_val)) fun r =>
          ⟨by nlinarith [r.2.1, sub_pos.2 hv₀t], by nlinarith [r.2.2, sub_pos.2 hv₀t]⟩)⟩
    have hm : CurveBorel.matchCost A B = 0 :=
      CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact
        ((N17_2Chart.ofFun_eq (f := A) fun _ => rfl).symm.trans
          (hag.1.trans (N17_2Chart.ofFun_eq (f := B) fun _ => rfl))))
    let τ₁ : unitInterval := ⟨(u_cut - u₀) / (s - u₀),
      ⟨div_nonneg (sub_nonneg.2 (le_max_left _ _)) (sub_pos.2 hu₀s).le,
       (div_le_one (sub_pos.2 hu₀s)).2 (sub_le_sub_right hu_cut_lt.le u₀)⟩⟩
    have hA1 : A 1 = pt z := by simp [A, z]
    have hB1 : B 1 = A 1 := by
      by_contra hne
      obtain ⟨e, he⟩ := N1_2.exists_match hm (dist_pos.2 (Ne.symm hne))
      have hlt := he 1; rw [OrderIso.map_top e] at hlt; exact lt_irrefl _ hlt
    have hAτ : A τ₁ = pt (a.pos u_cut) := by
      change pt (a.pos (u₀ + (s - u₀) * ((u_cut - u₀) / (s - u₀)))) = pt (a.pos u_cut)
      rw [mul_div_cancel₀ _ (sub_pos.2 hu₀s).ne', add_sub_cancel]
    have hne_end : A τ₁ ≠ B 1 := by
      rw [hB1, hAτ, hA1]
      exact fun h => hu_cut_lt.ne (hia (hu_cut_da ⟨le_rfl, hu_cut_lt.le⟩) (hu_cut_da ⟨hu_cut_lt.le, le_rfl⟩)
        (OnePoint.coe_injective h))
    have hd_pos : 0 < sdist (A τ₁) (B 1) := dist_pos.2 hne_end
    obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousAt_iff.1 (B.continuous.continuousAt (x := 1))
      (sdist (A τ₁) (B 1) / 2) (half_pos hd_pos)
    let σ₁ : ℝ := max 0 (1 - δ₂ / 2)
    have hσ₁_lt : σ₁ < 1 := max_lt zero_lt_one (by linarith)
    let v₁ := max (max v₀ (t - db / 2)) (v₀ + (t - v₀) * ((σ₁ + 1) / 2))
    have hv₁_lt : v₁ < t := max_lt (max_lt hv₀t (by linarith)) (by nlinarith [sub_pos.2 hv₀t])
    have hK_cl : IsClosed (pt '' (a.pos '' Icc u_cut s)) :=
      ((isCompact_Icc.image_of_continuousOn (hca.mono hu_cut_da)).image OnePoint.continuous_coe).isClosed
    refine ⟨v₁, ⟨le_max_left _ _, hv₁_lt⟩, fun r hr => ?_⟩
    let σr : unitInterval := ⟨(r - v₀) / (t - v₀),
      ⟨div_nonneg (sub_nonneg.2 (((le_max_left v₀ (t - db / 2)).trans (le_max_left _ _)).trans hr.1)) (sub_pos.2 hv₀t).le,
       (div_le_one (sub_pos.2 hv₀t)).2 (sub_le_sub_right hr.2 v₀)⟩⟩
    have hσ₁_le : σ₁ ≤ (σr : ℝ) := by
      have h1 : v₀ + (t - v₀) * ((σ₁ + 1) / 2) ≤ r := (le_max_right _ _).trans hr.1
      have h2 : (σ₁ + 1) / 2 ≤ (r - v₀) / (t - v₀) := (le_div_iff₀ (sub_pos.2 hv₀t)).2 (by linarith)
      change σ₁ ≤ (r - v₀) / (t - v₀); linarith
    have hBr_mem : B σr ∈ pt '' (a.pos '' Icc u_cut s) := by
      rw [← hK_cl.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨e, he⟩ := N1_2.exists_match hm (lt_min hε (half_pos hd_pos))
      have he_le : (e τ₁ : ℝ) ≤ σ₁ := by
        by_contra hgt; push_neg at hgt
        have hdist : dist (e τ₁) (1 : unitInterval) < δ₂ := by
          change |(e τ₁ : ℝ) - 1| < δ₂
          rw [abs_of_nonpos (sub_nonpos.2 (e τ₁).2.2)]
          linarith [le_max_right (0 : ℝ) (1 - δ₂ / 2)]
        have h1 := hδ₂_spec hdist
        have h2 := (he τ₁).trans_le (min_le_right _ _)
        linarith [dist_triangle (A τ₁) (B (e τ₁)) (B 1)]
      have hpre_ge : τ₁ ≤ e.symm σr := by
        simpa using e.symm.monotone (he_le.trans hσ₁_le)
      refine ⟨A (e.symm σr), ?_, ?_⟩
      · refine ⟨a.pos (u₀ + (s - u₀) * (e.symm σr : ℝ)), ⟨u₀ + (s - u₀) * (e.symm σr : ℝ), ?_, rfl⟩, rfl⟩
        have h1 : u_cut - u₀ ≤ (s - u₀) * (e.symm σr : ℝ) := by
          have := mul_le_mul_of_nonneg_left (show (u_cut - u₀) / (s - u₀) ≤ (e.symm σr : ℝ) from hpre_ge) (sub_pos.2 hu₀s).le
          rwa [mul_div_cancel₀ _ (sub_pos.2 hu₀s).ne'] at this
        have h2 : (s - u₀) * (e.symm σr : ℝ) ≤ s - u₀ := mul_le_of_le_one_right (sub_pos.2 hu₀s).le (e.symm σr).2.2
        exact ⟨by linarith, by linarith⟩
      · rw [dist_comm]
        have := he (e.symm σr); simp only [OrderIso.apply_symm_apply] at this
        exact this.trans_le (min_le_left _ _)
    have hBr_eq : B σr = pt (b.pos r) := by
      change pt (b.pos (v₀ + (t - v₀) * ((r - v₀) / (t - v₀)))) = pt (b.pos r)
      rw [mul_div_cancel₀ _ (sub_pos.2 hv₀t).ne', add_sub_cancel]
    rw [hBr_eq] at hBr_mem
    obtain ⟨w, hw, hpt⟩ := hBr_mem
    rwa [← OnePoint.coe_injective hpt]
  obtain ⟨v₁, hv₁, hb_in_a⟩ := hex_vcut
  have hv₁_db : Icc v₁ t ⊆ Icc (t - db) (t + db) := fun r hr =>
    ⟨by linarith [(le_max_right v₀ (t - db / 2)).trans hv₁.1, hr.1], by linarith [hr.2]⟩
  let ψ : ℝ → ℝ := fun r => if hr : r ∈ Icc v₁ t then Classical.choose (hb_in_a r hr) else s
  have hψ_mem : ∀ r ∈ Icc v₁ t, ψ r ∈ Icc u_cut s := fun r hr => by
    simp only [ψ, dif_pos hr]; exact (Classical.choose_spec (hb_in_a r hr)).1
  have hψ_eq : ∀ r ∈ Icc v₁ t, a.pos (ψ r) = b.pos r := fun r hr => by
    simp only [ψ, dif_pos hr]; exact (Classical.choose_spec (hb_in_a r hr)).2
  have hψ_t : ψ t = s :=
    hia (hu_cut_da (hψ_mem t ⟨hv₁.2.le, le_rfl⟩)) (hu_cut_da ⟨hu_cut_lt.le, le_rfl⟩)
      ((hψ_eq t ⟨hv₁.2.le, le_rfl⟩).trans hzb)
  have hψ_inj : InjOn ψ (Icc v₁ t) := fun r₁ hr₁ r₂ hr₂ h =>
    hib (hv₁_db hr₁) (hv₁_db hr₂) ((hψ_eq r₁ hr₁).symm.trans (congrArg a.pos h |>.trans (hψ_eq r₂ hr₂)))
  have hψ_cont : ContinuousOn ψ (Icc v₁ t) := by
    intro r hr
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    by_contra hnot; push_neg at hnot
    choose rs hrs_mem hrs_dist hrs_far using fun n : ℕ => hnot (1 / ((n : ℝ) + 1)) (by positivity)
    have hrs_lim : Tendsto rs atTop (𝓝 r) := by
      refine Metric.tendsto_atTop.2 fun δ hδ => ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      exact ⟨N, fun n hn => (hrs_dist n).trans ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN)⟩
    obtain ⟨p_lim, hp_lim, ns, hns_mono, hns_lim⟩ :=
      isCompact_Icc.tendsto_subseq (fun n => hψ_mem (rs n) (hrs_mem n))
    have hlim_a : Tendsto (fun j => a.pos (ψ (rs (ns j)))) atTop (𝓝 (a.pos p_lim)) :=
      ((hca.mono hu_cut_da) p_lim hp_lim).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hns_lim
          (Eventually.of_forall fun j => hψ_mem (rs (ns j)) (hrs_mem (ns j))))
    have hlim_b : Tendsto (fun j => b.pos (rs (ns j))) atTop (𝓝 (b.pos r)) :=
      ((hcb.mono hv₁_db) r hr).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hrs_lim.comp hns_mono.tendsto_atTop)
          (Eventually.of_forall fun j => hrs_mem (ns j)))
    have heq_fn : (fun j => a.pos (ψ (rs (ns j)))) = fun j => b.pos (rs (ns j)) :=
      funext fun j => hψ_eq (rs (ns j)) (hrs_mem (ns j))
    rw [heq_fn] at hlim_a
    have hp_eq : p_lim = ψ r := hia (hu_cut_da hp_lim) (hu_cut_da (hψ_mem r hr))
      ((tendsto_nhds_unique hlim_a hlim_b).trans (hψ_eq r hr).symm)
    rw [hp_eq] at hns_lim
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hns_lim ε hε
    exact not_lt.2 (hrs_far (ns K)) (hK K le_rfl)
  have hψ_mono : StrictMonoOn ψ (Icc v₁ t) := by
    rcases hψ_cont.strictMonoOn_or_strictAntiOn hψ_inj with hsm | hsa
    · exact hsm
    · exfalso
      have h1 : ψ t < ψ v₁ := hsa ⟨le_rfl, hv₁.2.le⟩ ⟨hv₁.2.le, le_rfl⟩ hv₁.2
      rw [hψ_t] at h1
      exact not_lt.2 (hψ_mem v₁ ⟨le_rfl, hv₁.2.le⟩).2 h1
  let u₁ := ψ v₁
  have hu₁_lt : u₁ < s := by rw [← hψ_t]; exact hψ_mono ⟨le_rfl, hv₁.2.le⟩ ⟨hv₁.2.le, le_rfl⟩ hv₁.2
  have hu₁_ge : u_cut ≤ u₁ := (hψ_mem v₁ ⟨le_rfl, hv₁.2.le⟩).1
  -- Step 2: Choose `B_big` around `z` missing `{z₀, z₁}` and the histories outside `(u₁, s]` and `(v₁, t]`!
  have hz_not_a : z ∉ closure (a.pos '' ((a.I ∩ Iic s) \ Ioo u₁ (s + da / 2))) :=
    hfr.1.2.2 (Ioo u₁ (s + da / 2)) (Ioo_mem_nhds hu₁_lt (by linarith))
  have hz_not_b : z ∉ closure (b.pos '' ((b.I ∩ Iic t) \ Ioo v₁ (t + db / 2))) :=
    hzb ▸ hfr.2.1.2.2 (Ioo v₁ (t + db / 2)) (Ioo_mem_nhds hv₁.2 (by linarith))
  let W_big : Set ℂ := points U \ ({z₀, z₁} ∪
    closure (a.pos '' ((a.I ∩ Iic s) \ Ioo u₁ (s + da / 2))) ∪
    closure (b.pos '' ((b.I ∩ Iic t) \ Ioo v₁ (t + db / 2))))
  have hW_big_open : IsOpen W_big :=
    U.isOpen.sdiff ((((isClosed_singleton.union isClosed_singleton).union isClosed_closure).union isClosed_closure))
  have hz_Wbig : z ∈ W_big := by
    refine ⟨ha_pos_U, ?_⟩
    rintro (((h | h) | h) | h)
    · exact hne₀ h
    · exact hne₁ h
    · exact hz_not_a h
    · exact hz_not_b h
  obtain ⟨cbx, cby, rb, hrb, hzBbig, hclBbig_W⟩ := exists_rat_ball_subset hW_big_open hz_Wbig
  let B_big : Set ℂ := Metric.ball ((cbx : ℂ) + (cby : ℂ) * Complex.I) (rb : ℝ)
  have hclBbig_sub : closure B_big ⊆ W_big := closure_ball_subset_closedBall.trans hclBbig_W
  -- Pick `v_in ∈ (v₁, t)` close to `t` so `b.pos '' [v_in, t] ⊆ B_big` (and `a.pos '' [ψ v_in, s] ⊆ B_big`)!
  have hcb_t : ContinuousAt b.pos t := hcb.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨ρb, hρb, hρb_spec⟩ := Metric.eventually_nhds_iff.1 (hcb_t.tendsto.eventually (Metric.isOpen_ball.mem_nhds (hzb.symm ▸ hzBbig)))
  let v_in := max v₁ (t - ρb / 2)
  have hv_in_lt : v_in < t := max_lt hv₁.2 (by linarith)
  have hb_in_Bbig : ∀ r ∈ Icc v_in t, b.pos r ∈ B_big := fun r hr =>
    hρb_spec (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hr.2)]; linarith [hr.1, le_max_right v₁ (t - ρb / 2)])
  -- Pick a shared point `w_mid = b.pos v_mid = a.pos (ψ v_mid)` for `v_mid := (v_in + t) / 2` (`∈ (v_in, t)`),
  -- and pick `B_small` around `w_mid` with `closure B_small ⊆ B_big \ {z}`!
  let v_mid := (v_in + t) / 2
  have hv_mid_I : v_mid ∈ Ioo v_in t := ⟨by dsimp only [v_mid]; linarith, by dsimp only [v_mid]; linarith⟩
  have hwm_ne_z : b.pos v_mid ≠ z := by
    rw [← hzb]
    exact hib (hv₁_db ⟨(le_max_left _ _).trans hv_mid_I.1.le, hv_mid_I.2.le⟩)
      (hv₁_db ⟨hv₁.2.le, le_rfl⟩) hv_mid_I.2.ne
  obtain ⟨csx, csy, rs, hrs, hwm_Bsm, hclBsm_sub'⟩ := exists_rat_ball_subset
    (Metric.isOpen_ball.sdiff isClosed_singleton)
    ⟨hb_in_Bbig v_mid ⟨hv_mid_I.1.le, hv_mid_I.2.le⟩, hwm_ne_z⟩
  let B_small : Set ℂ := Metric.ball ((csx : ℂ) + (csy : ℂ) * Complex.I) (rs : ℝ)
  have hclBsm_sub : closure B_small ⊆ B_big \ {z} := closure_ball_subset_closedBall.trans hclBsm_sub'
  -- Pick rationals `q₁ ∈ (v_in, t)` near `v_mid` and `q₀ ∈ (ψ v_in, s)` near `ψ v_mid` with
  -- `b.pos '' [min q₁ (ψ⁻¹ q₀), max q₁ (ψ⁻¹ q₀)] ⊆ B_small`!
  -- Even simpler: pick `q₁` close to `v_mid` so `b.pos q₁ ∈ B_small` and `q₀` close to `ψ q₁` so `a.pos '' [min q₀ (ψ q₁), max q₀ (ψ q₁)] ⊆ B_small`!
  have hcb_vm : ContinuousAt b.pos v_mid := hcb.continuousAt (Icc_mem_nhds
    (by linarith [(le_max_right v₀ (t - db / 2)).trans hv₁.1, (le_max_left v₁ (t - ρb / 2)).trans hv_mid_I.1.le])
    (by linarith [hv_mid_I.2]))
  obtain ⟨δq, hδq, hδq_spec⟩ := Metric.eventually_nhds_iff.1 (hcb_vm.tendsto.eventually (Metric.isOpen_ball.mem_nhds hwm_Bsm))
  obtain ⟨q₁, hq₁1, hq₁2⟩ := exists_rat_btwn (show max v_in (v_mid - δq / 2) < min t (v_mid + δq / 2) by
    exact lt_min (max_lt hv_in_lt (by linarith [hv_mid_I.2])) (max_lt (by linarith [hv_mid_I.1]) (by linarith)))
  have hq₁_I : (q₁ : ℝ) ∈ Ioo v_in t := ⟨(le_max_left _ _).trans_lt hq₁1, hq₁2.trans_le (min_le_left _ _)⟩
  have hq₁_Bsm : b.pos (q₁ : ℝ) ∈ B_small := hδq_spec (by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right v_in (v_mid - δq / 2)).trans_lt hq₁1],
           by linarith [hq₁2.trans_le (min_le_right t (v_mid + δq / 2))]⟩)
  -- Define `τ₁ := sInf {r ≥ q₁ | b.pos r ∉ B_small}` and `τ₀ := ψ τ₁`!
  have hb_t_out : b.pos t ∉ B_small := fun h => (hclBsm_sub (subset_closure h)).2 hzb.symm
  have hne₁_set : {r : ℝ | (q₁ : ℝ) ≤ r ∧ b.pos r ∉ B_small}.Nonempty := ⟨t, hq₁_I.2.le, hb_t_out⟩
  have hbdd₁ : BddBelow {r : ℝ | (q₁ : ℝ) ≤ r ∧ b.pos r ∉ B_small} := ⟨q₁, fun _ h => h.1⟩
  let τ₁ := sInf {r : ℝ | (q₁ : ℝ) ≤ r ∧ b.pos r ∉ B_small}
  have hτ₁_le_t : τ₁ ≤ t := csInf_le hbdd₁ ⟨hq₁_I.2.le, hb_t_out⟩
  have hq₁_le_τ₁ : (q₁ : ℝ) ≤ τ₁ := le_csInf hne₁_set fun _ h => h.1
  have hτ₁_out : b.pos τ₁ ∉ B_small := by
    have hcl_sub : IsClosed ({r ∈ Icc (q₁ : ℝ) t | b.pos r ∉ B_small}) := by
      have h1 : {r ∈ Icc (q₁ : ℝ) t | b.pos r ∉ B_small} =
          Icc (q₁ : ℝ) t ∩ b.pos ⁻¹' B_smallᶜ := rfl
      exact (isCompact_Icc.isClosed.inter_preimage_isClosed_of_continuousOn
        (hcb.mono fun r hr => hv₁_db ⟨(le_max_left _ _).trans (hq₁_I.1.le.trans hr.1), hr.2⟩)
        Metric.isOpen_ball.isClosed_compl)
    have hseq : ∀ n : ℕ, ∃ r ∈ Icc (q₁ : ℝ) t, r < τ₁ + 1 / ((n : ℝ) + 1) ∧ b.pos r ∉ B_small := fun n => by
      obtain ⟨r, ⟨hr1, hr2⟩, hrlt⟩ := exists_lt_of_csInf_lt hne₁_set (lt_add_of_pos_right τ₁ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      by_cases hrt : r ≤ t
      · exact ⟨r, ⟨hr1, hrt⟩, hrlt, hr2⟩
      · exact ⟨t, ⟨hq₁_I.2.le, le_rfl⟩, lt_of_le_of_lt hτ₁_le_t (lt_add_of_pos_right τ₁ (by positivity)), hb_t_out⟩
    choose rs hrs_I hrs_lt hrs_out using hseq
    have hrs_lim : Tendsto rs atTop (𝓝 τ₁) := by
      refine Metric.tendsto_atTop.2 fun ε hε => ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn => ?_⟩
      have hge : τ₁ ≤ rs n := csInf_le hbdd₁ ⟨(hrs_I n).1, hrs_out n⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hge)]
      have h1 := (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN
      linarith [hrs_lt n]
    have hlim_b : Tendsto (fun n => b.pos (rs n)) atTop (𝓝 (b.pos τ₁)) :=
      ((hcb.mono hv₁_db) τ₁ ⟨(le_max_left _ _).trans (hq₁_I.1.le.trans hq₁_le_τ₁), hτ₁_le_t⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrs_lim
          (Eventually.of_forall fun n => ⟨(le_max_left _ _).trans (hq₁_I.1.le.trans (hrs_I n).1), (hrs_I n).2⟩))
    exact Metric.isOpen_ball.isClosed_compl.mem_of_tendsto hlim_b (Eventually.of_forall hrs_out)
  have hq₁_lt_τ₁ : (q₁ : ℝ) < τ₁ := lt_of_le_of_ne hq₁_le_τ₁ fun h => hτ₁_out (h ▸ hq₁_Bsm)
  have hτ₁_lt_t : τ₁ < t := lt_of_le_of_ne hτ₁_le_t fun h => by
    -- `b.pos τ₁ ∈ closure B_small` (since `b.pos '' [q₁, τ₁) ⊆ B_small`!) whereas `z = b.pos t ∉ closure B_small`!
    have hcl_mem : b.pos τ₁ ∈ closure B_small := by
      have hlim_b : Tendsto (fun n : ℕ => b.pos (max (q₁ : ℝ) (τ₁ - 1 / ((n : ℝ) + 1)))) atTop (𝓝 (b.pos τ₁)) := by
        have harg : Tendsto (fun n : ℕ => max (q₁ : ℝ) (τ₁ - 1 / ((n : ℝ) + 1))) atTop (𝓝 (max (q₁ : ℝ) τ₁)) :=
          tendsto_const_nhds.max (by simpa [sub_zero] using tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)
        rw [max_eq_right hq₁_le_τ₁] at harg
        exact ((hcb.mono hv₁_db) τ₁ ⟨(le_max_left _ _).trans (hq₁_I.1.le.trans hq₁_le_τ₁), hτ₁_le_t⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg
            (Eventually.of_forall fun n => ⟨(le_max_left _ _).trans (hq₁_I.1.le.trans (le_max_left _ _)),
              max_le hτ₁_le_t (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])⟩))
      refine mem_closure_of_tendsto hlim_b (Eventually.of_forall fun n => ?_)
      have hlt : max (q₁ : ℝ) (τ₁ - 1 / ((n : ℝ) + 1)) < τ₁ :=
        max_lt hq₁_lt_τ₁ (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      by_contra hout
      exact not_le.2 hlt (csInf_le hbdd₁ ⟨le_max_left _ _, hout⟩)
    rw [h, hzb] at hcl_mem
    exact (hclBsm_sub hcl_mem).2 rfl
  -- Now pick rational `q₀ ∈ (ψ q₁, ψ τ₁)`!
  -- Because `ψ` maps `[q₁, τ₁)` onto `[ψ q₁, ψ τ₁)`, `a.pos '' [q₀, ψ τ₁) ⊆ b.pos '' [q₁, τ₁) ⊆ B_small`,
  -- AND `a.pos (ψ τ₁) = b.pos τ₁ ∉ B_small`, so `sInf {r ≥ q₀ | a.pos r ∉ B_small} = ψ τ₁`!!
  let τ₀ := ψ τ₁
  have hψ_q₁_lt : ψ (q₁ : ℝ) < τ₀ :=
    hψ_mono ⟨(le_max_left _ _).trans hq₁_I.1.le, hq₁_I.2.le⟩
      ⟨(le_max_left _ _).trans (hq₁_I.1.le.trans hq₁_le_τ₁), hτ₁_le_t⟩ hq₁_lt_τ₁
  have hτ₀_lt_s : τ₀ < s := by
    rw [← hψ_t]
    exact hψ_mono ⟨(le_max_left _ _).trans (hq₁_I.1.le.trans hq₁_le_τ₁), hτ₁_le_t⟩
      ⟨hv₁.2.le, le_rfl⟩ hτ₁_lt_t
  obtain ⟨q₀, hq₀1, hq₀2⟩ := exists_rat_btwn hψ_q₁_lt
  have hτ₀_inf : τ₀ = sInf {r : ℝ | (q₀ : ℝ) ≤ r ∧ a.pos r ∉ B_small} := by
    have hτ₀_mem : τ₀ ∈ {r : ℝ | (q₀ : ℝ) ≤ r ∧ a.pos r ∉ B_small} :=
      ⟨hq₀2.le, by rw [hψ_eq τ₁ ⟨(le_max_left _ _).trans (hq₁_I.1.le.trans hq₁_le_τ₁), hτ₁_le_t⟩]; exact hτ₁_out⟩
    refine le_antisymm (le_csInf ⟨τ₀, hτ₀_mem⟩ fun r ⟨hr1, hr2⟩ => ?_) (csInf_le ⟨q₀, fun _ h => h.1⟩ hτ₀_mem)
    by_contra hlt; push_neg at hlt
    -- `r ∈ [q₀, τ₀) ⊆ [ψ q₁, ψ τ₁)`, so `r = ψ y` for some `y ∈ [q₁, τ₁)`, hence `a.pos r = b.pos y ∈ B_small`!
    obtain ⟨y, hy, hψy⟩ := intermediate_value_Icc hq₁_le_τ₁
      (hψ_cont.mono fun x hx => ⟨(le_max_left _ _).trans (hq₁_I.1.le.trans hx.1), hx.2.trans hτ₁_le_t⟩)
      ⟨hq₀1.le.trans hr1, hlt.le⟩
    have hy_lt : y < τ₁ := lt_of_le_of_ne hy.2 fun h => hlt.ne (hψy.symm.trans (congrArg ψ h))
    have hb_in : b.pos y ∈ B_small := by
      by_contra hout; exact not_le.2 hy_lt (csInf_le hbdd₁ ⟨hy.1, hout⟩)
    rw [← hψy, hψ_eq y ⟨(le_max_left _ _).trans (hq₁_I.1.le.trans hy.1), hy.2.trans hτ₁_le_t⟩] at hr2
    exact hr2 hb_in
  -- Finally, prove `a.earlier τ₀ ∩ B_big = b.earlier τ₁ ∩ B_big`!
  -- Inside `B_big`, BOTH equal `a.pos '' Icc u₁ τ₀ = b.pos '' Icc v₁ τ₁` intersected with `B_big`!
  have hsame_slit : a.earlier τ₀ ∩ B_big = b.earlier τ₁ ∩ B_big := by
    have ha_eq : a.earlier τ₀ ∩ B_big = (a.pos '' Icc u₁ τ₀) ∩ B_big := by
      apply subset_antisymm
      · intro w ⟨hwa, hwB⟩
        have hcomp_cl : IsClosed (a.pos '' Icc u₁ τ₀) :=
          (isCompact_Icc.image_of_continuousOn (hca.mono fun r hr =>
            hu_cut_da ⟨hu₁_ge.trans hr.1, hr.2.trans hτ₀_lt_s.le⟩)).isClosed
        have hsub : a.earlier τ₀ ⊆
            closure (a.pos '' ((a.I ∩ Iic s) \ Ioo u₁ (s + da / 2))) ∪ a.pos '' Icc u₁ τ₀ := by
          refine closure_minimal (fun x ⟨r, ⟨hrI, hrτ⟩, hrx⟩ => ?_) (isClosed_closure.union hcomp_cl)
          by_cases hle : r ≤ u₁
          · exact Or.inl (subset_closure ⟨r, ⟨⟨hrI, hrτ.trans hτ₀_lt_s.le⟩, fun h => not_lt.2 hle h.1⟩, hrx⟩)
          · push_neg at hle; exact Or.inr ⟨r, ⟨hle.le, hrτ⟩, hrx⟩
        rcases hsub hwa with h1 | h2
        · exact False.elim ((hclBbig_sub (subset_closure hwB)).2 (Or.inl (Or.inr h1)))
        · exact ⟨h2, hwB⟩
      · rintro w ⟨⟨r, hr, rfl⟩, hwB⟩
        exact ⟨subset_closure ⟨r, ⟨haI (hu_cut_da ⟨hu₁_ge.trans hr.1, hr.2.trans hτ₀_lt_s.le⟩), hr.2⟩, rfl⟩, hwB⟩
    have hb_eq : b.earlier τ₁ ∩ B_big = (b.pos '' Icc v₁ τ₁) ∩ B_big := by
      apply subset_antisymm
      · intro w ⟨hwb, hwB⟩
        have hcomp_cl : IsClosed (b.pos '' Icc v₁ τ₁) :=
          (isCompact_Icc.image_of_continuousOn (hcb.mono fun r hr =>
            hv₁_db ⟨hr.1, hr.2.trans hτ₁_le_t⟩)).isClosed
        have hsub : b.earlier τ₁ ⊆
            closure (b.pos '' ((b.I ∩ Iic t) \ Ioo v₁ (t + db / 2))) ∪ b.pos '' Icc v₁ τ₁ := by
          refine closure_minimal (fun x ⟨r, ⟨hrI, hrτ⟩, hrx⟩ => ?_) (isClosed_closure.union hcomp_cl)
          by_cases hle : r ≤ v₁
          · exact Or.inl (subset_closure ⟨r, ⟨⟨hrI, hrτ.trans hτ₁_le_t⟩, fun h => not_lt.2 hle h.1⟩, hrx⟩)
          · push_neg at hle; exact Or.inr ⟨r, ⟨hle.le, hrτ⟩, hrx⟩
        rcases hsub hwb with h1 | h2
        · exact False.elim ((hclBbig_sub (subset_closure hwB)).2 (Or.inr h1))
        · exact ⟨h2, hwB⟩
      · rintro w ⟨⟨r, hr, rfl⟩, hwB⟩
        exact ⟨subset_closure ⟨r, ⟨hbI (hv₁_db ⟨hr.1, hr.2.trans hτ₁_le_t⟩), hr.2⟩, rfl⟩, hwB⟩
    have him_eq : a.pos '' Icc u₁ τ₀ = b.pos '' Icc v₁ τ₁ := by
      ext w; constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hψy⟩ := intermediate_value_Icc ((le_max_left _ _).trans (hq₁_I.1.le.trans hq₁_le_τ₁))
          (hψ_cont.mono fun r hr => ⟨hr.1, hr.2.trans hτ₁_le_t⟩) hx
        exact ⟨y, hy, (hψ_eq y ⟨hy.1, hy.2.trans hτ₁_le_t⟩).symm.trans (congrArg a.pos hψy)⟩
      · rintro ⟨y, hy, rfl⟩
        have hψy_I : ψ y ∈ Icc u₁ τ₀ :=
          ⟨hψ_mono.monotoneOn ⟨le_rfl, hv₁.2.le⟩ ⟨hy.1, hy.2.trans hτ₁_le_t⟩ hy.1,
           hψ_mono.monotoneOn ⟨hy.1, hy.2.trans hτ₁_le_t⟩ ⟨(le_max_left _ _).trans (hq₁_I.1.le.trans hq₁_le_τ₁), hτ₁_le_t⟩ hy.2⟩
        exact ⟨ψ y, hψy_I, hψ_eq y ⟨hy.1, hy.2.trans hτ₁_le_t⟩⟩
    rw [ha_eq, hb_eq, him_eq]
  refine ⟨cbx, cby, rb, csx, csy, rs, q₀, q₁, τ₀, τ₁, hrb, hrs,
    fun w hw => (hclBsm_sub hw).1,
    fun w hw => (hclBbig_sub hw).1,
    fun h => (hclBbig_sub h).2 (Or.inl (Or.inl (Or.inl rfl))),
    fun h => (hclBbig_sub h).2 (Or.inl (Or.inl (Or.inr rfl))),
    ⟨hzBbig, fun h => (hclBsm_sub h).2 rfl⟩,
    hq₀2, hτ₀_lt_s, hq₁_lt_τ₁, hτ₁_lt_t, hτ₀_inf, rfl,
    hψ_eq τ₁ ⟨(le_max_left _ _).trans (hq₁_I.1.le.trans hq₁_le_τ₁), hτ₁_le_t⟩,
    hsame_slit⟩

/-- **Localized & open-dense refinement of `exists_shared_exit_balls_of_matchedIn`**:
Additionally constrains `closure B_big ⊆ ball (a.pos s) ρ_rad`, `u_lo < τ₀ < s`, `v_lo < τ₁ < t`,
`τ₀ ∈ O₀`, `τ₁ ∈ O₁` (for any open sets `O₀, O₁` dense in `Iio s`, `Iio t`), AND returns
`a.pos '' Icc τ₀ s ⊆ B_big` and `a.pos '' Icc τ₀ s = b.pos '' Icc τ₁ t`. -/
theorem exists_shared_exit_balls_of_matchedIn_near {U : Window} {z₀ z₁ : ℂ}
    {a b : Passage} {k s t : ℝ}
    (hfr : a.freshAt b s t)
    (hin : a.matchedIn b k s t)
    (haI_ord : OrdConnected a.I) (hbI_ord : OrdConnected b.I)
    (ha_cont : ContinuousOn a.pos a.I) (hb_cont : ContinuousOn b.pos b.I)
    (ha_pos_U : a.pos s ∈ points U)
    (hne₀ : a.pos s ≠ z₀) (hne₁ : a.pos s ≠ z₁)
    {ρ_rad u_lo v_lo : ℝ} (hρ_rad : 0 < ρ_rad) (hu_lo : u_lo < s) (hv_lo : v_lo < t)
    {O₀ O₁ : Set ℝ} (hO₀_open : IsOpen O₀) (hO₁_open : IsOpen O₁)
    (hO₀_dense : ∀ x y, x < y → y < s → (Ioo x y ∩ O₀).Nonempty)
    (hO₁_dense : ∀ x y, x < y → y < t → (Ioo x y ∩ O₁).Nonempty) :
    ∃ (cbx cby rb csx csy rs : ℚ) (q₀ q₁ : ℚ) (τ₀ τ₁ : ℝ),
      let B_big : Set ℂ := Metric.ball ((cbx : ℂ) + (cby : ℂ) * Complex.I) (rb : ℝ)
      let B_small : Set ℂ := Metric.ball ((csx : ℂ) + (csy : ℂ) * Complex.I) (rs : ℝ)
      0 < (rb : ℝ) ∧ 0 < (rs : ℝ) ∧
      closure B_small ⊆ B_big ∧ closure B_big ⊆ points U ∧
      closure B_big ⊆ Metric.ball (a.pos s) ρ_rad ∧
      z₀ ∉ closure B_big ∧ z₁ ∉ closure B_big ∧
      a.pos s ∈ B_big \ closure B_small ∧
      u_lo < τ₀ ∧ (q₀ : ℝ) < τ₀ ∧ τ₀ < s ∧ τ₀ ∈ O₀ ∧
      v_lo < τ₁ ∧ (q₁ : ℝ) < τ₁ ∧ τ₁ < t ∧ τ₁ ∈ O₁ ∧
      τ₀ = sInf {r : ℝ | (q₀ : ℝ) ≤ r ∧ a.pos r ∉ B_small} ∧
      τ₁ = sInf {r : ℝ | (q₁ : ℝ) ≤ r ∧ b.pos r ∉ B_small} ∧
      a.pos τ₀ = b.pos τ₁ ∧
      a.earlier τ₀ ∩ B_big = b.earlier τ₁ ∩ B_big ∧
      a.pos '' Icc τ₀ s ⊆ B_big ∧
      a.pos '' Icc τ₀ s = b.pos '' Icc τ₁ t := by
  set z := a.pos s
  have hzb : b.pos t = z := hfr.2.2.symm
  obtain ⟨da, hda, haI, hca, hia, _⟩ := hfr.1.1
  obtain ⟨db, hdb, hbI, hcb, hib, _⟩ := hfr.2.1.1
  obtain ⟨u₀, hu₀, v₀, hv₀, hu₀s, hv₀t, hag⟩ := hin
  have hs_I : s ∈ a.I := hfr.1.2.1.1
  have ht_I : t ∈ b.I := hfr.2.1.2.1.1
  let u_cut := max (max u₀ (s - da / 2)) u_lo
  have hu_cut_lt : u_cut < s := max_lt (max_lt hu₀s (by linarith)) hu_lo
  have hu_cut_da : Icc u_cut s ⊆ Icc (s - da) (s + da) := fun r hr =>
    ⟨by linarith [((le_max_right u₀ (s - da / 2)).trans (le_max_left _ _)).trans hr.1], by linarith [hr.2]⟩
  have hex_vcut : ∃ v₁ ∈ Ico (max (max v₀ (t - db / 2)) v_lo) t,
      ∀ r ∈ Icc v₁ t, b.pos r ∈ a.pos '' Icc u_cut s := by
    letI : MetricSpace Sph := CurveBorel.sphMetric
    let A : RawCurve := ⟨fun r => pt (a.pos (u₀ + (s - u₀) * (r : ℝ))),
      OnePoint.continuous_coe.comp ((ha_cont.mono (haI_ord.out hu₀ hs_I)).comp_continuous
        (continuous_const.add (continuous_const.mul continuous_subtype_val)) fun r =>
          ⟨by nlinarith [r.2.1, sub_pos.2 hu₀s], by nlinarith [r.2.2, sub_pos.2 hu₀s]⟩)⟩
    let B : RawCurve := ⟨fun r => pt (b.pos (v₀ + (t - v₀) * (r : ℝ))),
      OnePoint.continuous_coe.comp ((hb_cont.mono (hbI_ord.out hv₀ ht_I)).comp_continuous
        (continuous_const.add (continuous_const.mul continuous_subtype_val)) fun r =>
          ⟨by nlinarith [r.2.1, sub_pos.2 hv₀t], by nlinarith [r.2.2, sub_pos.2 hv₀t]⟩)⟩
    have hm : CurveBorel.matchCost A B = 0 :=
      CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact
        ((N17_2Chart.ofFun_eq (f := A) fun _ => rfl).symm.trans
          (hag.1.trans (N17_2Chart.ofFun_eq (f := B) fun _ => rfl))))
    let τ_c : unitInterval := ⟨(u_cut - u₀) / (s - u₀),
      ⟨div_nonneg (sub_nonneg.2 ((le_max_left _ _).trans (le_max_left _ _))) (sub_pos.2 hu₀s).le,
       (div_le_one (sub_pos.2 hu₀s)).2 (sub_le_sub_right hu_cut_lt.le u₀)⟩⟩
    have hA1 : A 1 = pt z := by simp [A, z]
    have hB1 : B 1 = A 1 := by
      by_contra hne
      obtain ⟨e, he⟩ := N1_2.exists_match hm (dist_pos.2 (Ne.symm hne))
      have hlt := he 1; rw [OrderIso.map_top e] at hlt; exact lt_irrefl _ hlt
    have hAτ : A τ_c = pt (a.pos u_cut) := by
      change pt (a.pos (u₀ + (s - u₀) * ((u_cut - u₀) / (s - u₀)))) = pt (a.pos u_cut)
      rw [mul_div_cancel₀ _ (sub_pos.2 hu₀s).ne', add_sub_cancel]
    have hne_end : A τ_c ≠ B 1 := by
      rw [hB1, hAτ, hA1]
      exact fun h => hu_cut_lt.ne (hia (hu_cut_da ⟨le_rfl, hu_cut_lt.le⟩) (hu_cut_da ⟨hu_cut_lt.le, le_rfl⟩)
        (OnePoint.coe_injective h))
    have hd_pos : 0 < sdist (A τ_c) (B 1) := dist_pos.2 hne_end
    obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousAt_iff.1 (B.continuous.continuousAt (x := 1))
      (sdist (A τ_c) (B 1) / 2) (half_pos hd_pos)
    let σ₁ : ℝ := max 0 (1 - δ₂ / 2)
    have hσ₁_lt : σ₁ < 1 := max_lt zero_lt_one (by linarith)
    let v₁ := max (max (max v₀ (t - db / 2)) v_lo) (v₀ + (t - v₀) * ((σ₁ + 1) / 2))
    have hv₁_lt : v₁ < t := max_lt (max_lt (max_lt hv₀t (by linarith)) hv_lo) (by nlinarith [sub_pos.2 hv₀t])
    have hK_cl : IsClosed (pt '' (a.pos '' Icc u_cut s)) :=
      ((isCompact_Icc.image_of_continuousOn (hca.mono hu_cut_da)).image OnePoint.continuous_coe).isClosed
    refine ⟨v₁, ⟨le_max_left _ _, hv₁_lt⟩, fun r hr => ?_⟩
    let σr : unitInterval := ⟨(r - v₀) / (t - v₀),
      ⟨div_nonneg (sub_nonneg.2 ((((le_max_left v₀ (t - db / 2)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hr.1))
        (sub_pos.2 hv₀t).le,
       (div_le_one (sub_pos.2 hv₀t)).2 (sub_le_sub_right hr.2 v₀)⟩⟩
    have hσ₁_le : σ₁ ≤ (σr : ℝ) := by
      have h1 : v₀ + (t - v₀) * ((σ₁ + 1) / 2) ≤ r := (le_max_right _ _).trans hr.1
      have h2 : (σ₁ + 1) / 2 ≤ (r - v₀) / (t - v₀) := (le_div_iff₀ (sub_pos.2 hv₀t)).2 (by linarith)
      change σ₁ ≤ (r - v₀) / (t - v₀); linarith
    have hBr_mem : B σr ∈ pt '' (a.pos '' Icc u_cut s) := by
      rw [← hK_cl.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨e, he⟩ := N1_2.exists_match hm (lt_min hε (half_pos hd_pos))
      have he_le : (e τ_c : ℝ) ≤ σ₁ := by
        by_contra hgt; push_neg at hgt
        have hdist1 : dist (e τ_c) (1 : unitInterval) < δ₂ := by
          change |(e τ_c : ℝ) - 1| < δ₂
          rw [abs_of_nonpos (sub_nonpos.2 (e τ_c).2.2)]
          linarith [le_max_right (0 : ℝ) (1 - δ₂ / 2)]
        have h1 : sdist (B (e τ_c)) (B 1) < sdist (A τ_c) (B 1) / 2 := hδ₂_spec hdist1
        have h2 : sdist (A τ_c) (B (e τ_c)) < sdist (A τ_c) (B 1) / 2 :=
          (he τ_c).trans_le (min_le_right _ _)
        linarith [dist_triangle (A τ_c) (B (e τ_c)) (B 1)]
      have hpre : τ_c ≤ e.symm σr := by simpa using e.symm.monotone (he_le.trans hσ₁_le)
      refine ⟨A (e.symm σr), ⟨_, ⟨u₀ + (s - u₀) * (e.symm σr : ℝ), ?_, rfl⟩, rfl⟩, ?_⟩
      · have h1 : u_cut - u₀ ≤ (s - u₀) * (e.symm σr : ℝ) := by
          have := mul_le_mul_of_nonneg_left (show (u_cut - u₀) / (s - u₀) ≤ (e.symm σr : ℝ) from hpre) (sub_pos.2 hu₀s).le
          rwa [mul_div_cancel₀ _ (sub_pos.2 hu₀s).ne'] at this
        have h2 : (s - u₀) * (e.symm σr : ℝ) ≤ s - u₀ := mul_le_of_le_one_right (sub_pos.2 hu₀s).le (e.symm σr).2.2
        exact ⟨by linarith, by linarith⟩
      · rw [dist_comm]
        have := he (e.symm σr); simp only [OrderIso.apply_symm_apply] at this
        exact this.trans_le (min_le_left _ _)
    have hBr_eq : B σr = pt (b.pos r) := by
      change pt (b.pos (v₀ + (t - v₀) * ((r - v₀) / (t - v₀)))) = pt (b.pos r)
      rw [mul_div_cancel₀ _ (sub_pos.2 hv₀t).ne', add_sub_cancel]
    rw [hBr_eq] at hBr_mem
    obtain ⟨w, hw, hpt⟩ := hBr_mem
    exact OnePoint.coe_injective hpt ▸ hw
  obtain ⟨v₁, hv₁, hv₁_im⟩ := hex_vcut
  have hv₁_db : Icc v₁ t ⊆ Icc (t - db) (t + db) := fun r hr =>
    ⟨by linarith [((le_max_right v₀ (t - db / 2)).trans (le_max_left _ _)).trans (hv₁.1.trans hr.1)],
     by linarith [hr.2]⟩
  have hv₁_vlo : v_lo ≤ v₁ := (le_max_right _ _).trans hv₁.1
  let ψ : ℝ → ℝ := fun r => Classical.epsilon fun u => u ∈ Icc u_cut s ∧ a.pos u = b.pos r
  have hψ_spec : ∀ r ∈ Icc v₁ t, ψ r ∈ Icc u_cut s ∧ a.pos (ψ r) = b.pos r := fun r hr =>
    Classical.epsilon_spec (hv₁_im r hr)
  have hψ_mem : ∀ r ∈ Icc v₁ t, ψ r ∈ Icc u_cut s := fun r hr => (hψ_spec r hr).1
  have hψ_eq : ∀ r ∈ Icc v₁ t, a.pos (ψ r) = b.pos r := fun r hr => (hψ_spec r hr).2
  have hψ_t : ψ t = s := hia (hu_cut_da (hψ_mem t ⟨hv₁.2.le, le_rfl⟩)) (hu_cut_da ⟨hu_cut_lt.le, le_rfl⟩)
    ((hψ_eq t ⟨hv₁.2.le, le_rfl⟩).trans hzb)
  have hψ_inj : InjOn ψ (Icc v₁ t) := fun r₁ hr₁ r₂ hr₂ heq =>
    hib (hv₁_db hr₁) (hv₁_db hr₂) ((hψ_eq r₁ hr₁).symm.trans ((congrArg a.pos heq).trans (hψ_eq r₂ hr₂)))
  have hψ_cont : ContinuousOn ψ (Icc v₁ t) := by
    intro r hr; rw [Metric.continuousWithinAt_iff]
    intro ε hε; by_contra hno; push_neg at hno
    have hex_seq : ∀ n : ℕ, ∃ y ∈ Icc v₁ t, dist y r < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (ψ y) (ψ r) :=
      fun n => hno (1 / ((n : ℝ) + 1)) (by positivity)
    choose rs hrs_mem hrs_lt hrs_far using hex_seq
    obtain ⟨p_lim, hp_lim, ns, hns_mono, hns_lim⟩ :=
      isCompact_Icc.tendsto_subseq (fun n => hψ_mem (rs n) (hrs_mem n))
    have hrs_lim : Tendsto (fun j => rs (ns j)) atTop (𝓝 r) := by
      rw [Metric.tendsto_atTop]
      intro η hη; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
      refine ⟨N, fun j hj => (hrs_lt (ns j)).trans_le ?_⟩
      exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ (hj.trans (hns_mono.id_le j)))).trans hN.le
    have hlim_a : Tendsto (fun j => a.pos (ψ (rs (ns j)))) atTop (𝓝 (a.pos p_lim)) :=
      ((hca.mono hu_cut_da) p_lim hp_lim).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hns_lim
          (Eventually.of_forall fun j => hψ_mem (rs (ns j)) (hrs_mem (ns j))))
    have hlim_b : Tendsto (fun j => b.pos (rs (ns j))) atTop (𝓝 (b.pos r)) :=
      ((hcb.mono hv₁_db) r hr).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrs_lim
          (Eventually.of_forall fun j => hrs_mem (ns j)))
    have heq_fn : (fun j => a.pos (ψ (rs (ns j)))) = fun j => b.pos (rs (ns j)) :=
      funext fun j => hψ_eq (rs (ns j)) (hrs_mem (ns j))
    rw [heq_fn] at hlim_a
    have hp_eq : p_lim = ψ r := hia (hu_cut_da hp_lim) (hu_cut_da (hψ_mem r hr))
      ((tendsto_nhds_unique hlim_a hlim_b).trans (hψ_eq r hr).symm)
    rw [hp_eq] at hns_lim
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hns_lim ε hε
    exact not_lt.2 (hrs_far (ns K)) (hK K le_rfl)
  have hψ_mono : StrictMonoOn ψ (Icc v₁ t) := by
    rcases hψ_cont.strictMonoOn_or_strictAntiOn hψ_inj with hsm | hsa
    · exact hsm
    · exfalso
      have h1 : ψ t < ψ v₁ := hsa ⟨le_rfl, hv₁.2.le⟩ ⟨hv₁.2.le, le_rfl⟩ hv₁.2
      rw [hψ_t] at h1
      exact not_lt.2 (hψ_mem v₁ ⟨le_rfl, hv₁.2.le⟩).2 h1
  let u₁ := ψ v₁
  have hu₁_lt : u₁ < s := by rw [← hψ_t]; exact hψ_mono ⟨le_rfl, hv₁.2.le⟩ ⟨hv₁.2.le, le_rfl⟩ hv₁.2
  have hu₁_ge : u_cut ≤ u₁ := (hψ_mem v₁ ⟨le_rfl, hv₁.2.le⟩).1
  have hz_not_a : z ∉ closure (a.pos '' ((a.I ∩ Iic s) \ Ioo u₁ (s + da / 2))) :=
    hfr.1.2.2 (Ioo u₁ (s + da / 2)) (Ioo_mem_nhds hu₁_lt (by linarith))
  have hz_not_b : z ∉ closure (b.pos '' ((b.I ∩ Iic t) \ Ioo v₁ (t + db / 2))) :=
    hzb ▸ hfr.2.1.2.2 (Ioo v₁ (t + db / 2)) (Ioo_mem_nhds hv₁.2 (by linarith))
  let W_big : Set ℂ := (points U ∩ Metric.ball z ρ_rad) \ ({z₀, z₁} ∪
    closure (a.pos '' ((a.I ∩ Iic s) \ Ioo u₁ (s + da / 2))) ∪
    closure (b.pos '' ((b.I ∩ Iic t) \ Ioo v₁ (t + db / 2))))
  have hW_big_open : IsOpen W_big :=
    (U.isOpen.inter Metric.isOpen_ball).sdiff
      ((((isClosed_singleton.union isClosed_singleton).union isClosed_closure).union isClosed_closure))
  have hz_Wbig : z ∈ W_big := by
    refine ⟨⟨ha_pos_U, Metric.mem_ball_self hρ_rad⟩, ?_⟩
    rintro (((h | h) | h) | h)
    · exact hne₀ h
    · exact hne₁ h
    · exact hz_not_a h
    · exact hz_not_b h
  obtain ⟨cbx, cby, rb, hrb, hzBbig, hclBbig_W⟩ := exists_rat_ball_subset hW_big_open hz_Wbig
  let B_big : Set ℂ := Metric.ball ((cbx : ℂ) + (cby : ℂ) * Complex.I) (rb : ℝ)
  have hclBbig_sub : closure B_big ⊆ W_big := closure_ball_subset_closedBall.trans hclBbig_W
  have hcb_t : ContinuousAt b.pos t := hcb.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨ρb, hρb, hρb_spec⟩ := Metric.eventually_nhds_iff.1
    (hcb_t.tendsto.eventually (Metric.isOpen_ball.mem_nhds (hzb.symm ▸ hzBbig)))
  let v_in := max v₁ (t - ρb / 2)
  have hv_in_lt : v_in < t := max_lt hv₁.2 (by linarith)
  have hb_in_Bbig : ∀ r ∈ Icc v_in t, b.pos r ∈ B_big := fun r hr =>
    hρb_spec (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hr.2)]; linarith [hr.1, le_max_right v₁ (t - ρb / 2)])
  -- Pick `v_mid ∈ (v_in, t)` and `δ_g > 0` with `Icc (v_mid - δ_g) (v_mid + δ_g) ⊆ Ioo v_in t ∩ O₁ ∩ ψ ⁻¹' O₀`!
  obtain ⟨v_a, hv_a_I, hv_a_O₁⟩ := hO₁_dense v_in t hv_in_lt le_rfl
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.1 ((isOpen_Ioo.inter hO₁_open).mem_nhds ⟨hv_a_I, hv_a_O₁⟩)
  have hψ_lt_a : ψ (v_a - δ₁ / 2) < ψ (v_a + δ₁ / 2) := by
    have hlo : v_a - δ₁ / 2 ∈ Ioo v_in t := (hδ₁_sub (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos hδ₁]; linarith)).1
    have hhi : v_a + δ₁ / 2 ∈ Ioo v_in t := (hδ₁_sub (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos hδ₁]; linarith)).1
    exact hψ_mono ⟨(le_max_left _ _).trans hlo.1.le, hlo.2.le⟩ ⟨(le_max_left _ _).trans hhi.1.le, hhi.2.le⟩ (by linarith)
  have hψ_hi_lt : ψ (v_a + δ₁ / 2) < s := by
    have hhi : v_a + δ₁ / 2 ∈ Ioo v_in t := (hδ₁_sub (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos hδ₁]; linarith)).1
    rw [← hψ_t]
    exact hψ_mono ⟨(le_max_left _ _).trans hhi.1.le, hhi.2.le⟩ ⟨hv₁.2.le, le_rfl⟩ hhi.2
  obtain ⟨u_mid, hu_mid_I, hu_mid_O₀⟩ := hO₀_dense _ _ hψ_lt_a hψ_hi_lt
  have hlo_mem : v_a - δ₁ / 2 ∈ Ioo v_in t := (hδ₁_sub (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos hδ₁]; linarith)).1
  have hhi_mem : v_a + δ₁ / 2 ∈ Ioo v_in t := (hδ₁_sub (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos hδ₁]; linarith)).1
  obtain ⟨v_mid, hv_mid_Icc, hψ_vm⟩ := intermediate_value_Icc (by linarith : v_a - δ₁ / 2 ≤ v_a + δ₁ / 2)
    (hψ_cont.mono fun r hr => ⟨(le_max_left _ _).trans (hlo_mem.1.le.trans hr.1), hr.2.trans hhi_mem.2.le⟩)
    ⟨hu_mid_I.1.le, hu_mid_I.2.le⟩
  have hv_mid_ball : v_mid ∈ Metric.ball v_a δ₁ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hv_mid_Icc.1, hv_mid_Icc.2]
  have hv_mid_I : v_mid ∈ Ioo v_in t := (hδ₁_sub hv_mid_ball).1
  have hψ_cont_vm : ContinuousAt ψ v_mid :=
    hψ_cont.continuousAt (Icc_mem_nhds ((le_max_left _ _).trans_lt hv_mid_I.1) hv_mid_I.2)
  have hgood_nhds : Ioo v_in t ∩ O₁ ∩ ψ ⁻¹' O₀ ∈ 𝓝 v_mid :=
    Filter.inter_mem ((isOpen_Ioo.inter hO₁_open).mem_nhds (hδ₁_sub hv_mid_ball))
      (hψ_cont_vm.preimage_mem_nhds (hO₀_open.mem_nhds (hψ_vm ▸ hu_mid_O₀)))
  obtain ⟨δ_g, hδ_g, hδ_g_sub⟩ := Metric.mem_nhds_iff.1 hgood_nhds
  let v_lo_g := v_mid - δ_g / 2
  let v_hi_g := v_mid + δ_g / 2
  have hv_lo_g_mem : v_lo_g ∈ Ioo v_in t := (hδ_g_sub (by rw [Metric.mem_ball, Real.dist_eq]; simp [v_lo_g, abs_of_pos hδ_g]; linarith)).1.1
  have hv_hi_g_mem : v_hi_g ∈ Ioo v_in t := (hδ_g_sub (by rw [Metric.mem_ball, Real.dist_eq]; simp [v_hi_g, abs_of_pos hδ_g]; linarith)).1.1
  -- Pick `B_small` around `b.pos v_mid` disjoint from `{z}` AND from `b.pos '' Icc v_hi_g t`!
  have hK_tail_cl : IsClosed (b.pos '' Icc v_hi_g t) :=
    (isCompact_Icc.image_of_continuousOn (hcb.mono fun r hr =>
      hv₁_db ⟨(le_max_left _ _).trans (hv_hi_g_mem.1.le.trans hr.1), hr.2⟩)).isClosed
  have hwm_not_tail : b.pos v_mid ∉ b.pos '' Icc v_hi_g t := by
    rintro ⟨r, hr, hreq⟩
    have := hib (hv₁_db ⟨(le_max_left _ _).trans (hv_hi_g_mem.1.le.trans hr.1), hr.2⟩)
      (hv₁_db ⟨(le_max_left _ _).trans hv_mid_I.1.le, hv_mid_I.2.le⟩) hreq
    linarith [hr.1]
  obtain ⟨csx, csy, rs, hrs, hwm_Bsm, hclBsm_sub'⟩ := exists_rat_ball_subset
    (Metric.isOpen_ball.sdiff hK_tail_cl)
    ⟨hb_in_Bbig v_mid ⟨hv_mid_I.1.le, hv_mid_I.2.le⟩, hwm_not_tail⟩
  let B_small : Set ℂ := Metric.ball ((csx : ℂ) + (csy : ℂ) * Complex.I) (rs : ℝ)
  have hclBsm_sub : closure B_small ⊆ B_big \ (b.pos '' Icc v_hi_g t) :=
    closure_ball_subset_closedBall.trans hclBsm_sub'
  have hz_not_clBsm : z ∉ closure B_small := fun h =>
    (hclBsm_sub h).2 ⟨t, ⟨hv_hi_g_mem.2.le, le_rfl⟩, hzb⟩
  -- Pick rational `q₁ ∈ (v_lo_g, v_hi_g)` near `v_mid` with `b.pos q₁ ∈ B_small`!
  have hcb_vm : ContinuousAt b.pos v_mid := hcb.continuousAt (Icc_mem_nhds
    (by linarith [((le_max_right v₀ (t - db / 2)).trans (le_max_left _ _)).trans hv₁.1,
      (le_max_left v₁ (t - ρb / 2)).trans hv_mid_I.1.le])
    (by linarith [hv_mid_I.2]))
  obtain ⟨δq, hδq, hδq_spec⟩ := Metric.eventually_nhds_iff.1
    (hcb_vm.tendsto.eventually (Metric.isOpen_ball.mem_nhds hwm_Bsm))
  obtain ⟨q₁, hq₁1, hq₁2⟩ := exists_rat_btwn (show max v_lo_g (v_mid - δq / 2) < min v_hi_g (v_mid + δq / 2) by
    exact lt_min (max_lt (by dsimp [v_lo_g, v_hi_g]; linarith) (by dsimp [v_hi_g]; linarith))
      (max_lt (by dsimp [v_lo_g]; linarith) (by linarith)))
  have hq₁_lo : v_lo_g < (q₁ : ℝ) := (le_max_left _ _).trans_lt hq₁1
  have hq₁_hi : (q₁ : ℝ) < v_hi_g := hq₁2.trans_le (min_le_left _ _)
  have hq₁_I : (q₁ : ℝ) ∈ Ioo v_in t := ⟨hv_lo_g_mem.1.trans hq₁_lo, hq₁_hi.trans hv_hi_g_mem.2⟩
  have hq₁_Bsm : b.pos (q₁ : ℝ) ∈ B_small := hδq_spec (by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right v_lo_g (v_mid - δq / 2)).trans_lt hq₁1],
           by linarith [hq₁2.trans_le (min_le_right v_hi_g (v_mid + δq / 2))]⟩)
  -- Define `τ₁ := sInf {r ≥ q₁ | b.pos r ∉ B_small}` and `τ₀ := ψ τ₁`!
  have hb_vhi_out : b.pos v_hi_g ∉ B_small := fun h =>
    (hclBsm_sub (subset_closure h)).2 ⟨v_hi_g, ⟨le_rfl, hv_hi_g_mem.2.le⟩, rfl⟩
  have hne₁_set : {r : ℝ | (q₁ : ℝ) ≤ r ∧ b.pos r ∉ B_small}.Nonempty := ⟨v_hi_g, hq₁_hi.le, hb_vhi_out⟩
  have hbdd₁ : BddBelow {r : ℝ | (q₁ : ℝ) ≤ r ∧ b.pos r ∉ B_small} := ⟨q₁, fun _ h => h.1⟩
  let τ₁ := sInf {r : ℝ | (q₁ : ℝ) ≤ r ∧ b.pos r ∉ B_small}
  have hq₁_le_τ₁ : (q₁ : ℝ) ≤ τ₁ := le_csInf hne₁_set fun _ h => h.1
  have hτ₁_le_vhi : τ₁ ≤ v_hi_g := csInf_le hbdd₁ ⟨hq₁_hi.le, hb_vhi_out⟩
  have hτ₁_lt_t : τ₁ < t := hτ₁_le_vhi.trans_lt hv_hi_g_mem.2
  have hτ₁_ball : τ₁ ∈ Metric.ball v_mid δ_g := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hq₁_lo.trans_le hq₁_le_τ₁], by linarith [hτ₁_le_vhi]⟩
  have hτ₁_good := hδ_g_sub hτ₁_ball
  have hτ₁_out : b.pos τ₁ ∉ B_small := by
    have hcl : IsClosed {r ∈ Icc (q₁ : ℝ) v_hi_g | b.pos r ∉ B_small} :=
      isCompact_Icc.isClosed.inter_preimage_isClosed_of_continuousOn
        (hcb.mono fun r hr => hv₁_db ⟨(le_max_left _ _).trans (hq₁_I.1.le.trans hr.1), hr.2.trans hv_hi_g_mem.2.le⟩)
        Metric.isOpen_ball.isClosed_compl
    have hsub_eq : τ₁ = sInf {r ∈ Icc (q₁ : ℝ) v_hi_g | b.pos r ∉ B_small} := by
      refine le_antisymm (csInf_le_csInf hbdd₁ ⟨v_hi_g, ⟨hq₁_hi.le, le_rfl⟩, hb_vhi_out⟩ fun r hr => ⟨hr.1.1, hr.2⟩)
        (le_csInf hne₁_set fun r hr => ?_)
      by_cases hrv : r ≤ v_hi_g
      · exact csInf_le ⟨q₁, fun _ h => h.1.1⟩ ⟨⟨hr.1, hrv⟩, hr.2⟩
      · exact (csInf_le ⟨q₁, fun _ h => h.1.1⟩ ⟨⟨hq₁_hi.le, le_rfl⟩, hb_vhi_out⟩).trans (le_of_not_ge hrv)
    exact (hsub_eq ▸ hcl.csInf_mem ⟨v_hi_g, ⟨hq₁_hi.le, le_rfl⟩, hb_vhi_out⟩ ⟨q₁, fun _ h => h.1.1⟩).2
  have hq₁_lt_τ₁ : (q₁ : ℝ) < τ₁ := lt_of_le_of_ne hq₁_le_τ₁ fun h => hτ₁_out (h ▸ hq₁_Bsm)
  let τ₀ := ψ τ₁
  have hτ₁_Icc : τ₁ ∈ Icc v₁ t := ⟨(le_max_left _ _).trans hτ₁_good.1.1.1.le, hτ₁_lt_t.le⟩
  have hψ_q₁_lt : ψ (q₁ : ℝ) < τ₀ :=
    hψ_mono ⟨(le_max_left _ _).trans hq₁_I.1.le, hq₁_I.2.le⟩ hτ₁_Icc hq₁_lt_τ₁
  have hτ₀_lt_s : τ₀ < s := by rw [← hψ_t]; exact hψ_mono hτ₁_Icc ⟨hv₁.2.le, le_rfl⟩ hτ₁_lt_t
  obtain ⟨q₀, hq₀1, hq₀2⟩ := exists_rat_btwn hψ_q₁_lt
  have hτ₀_inf : τ₀ = sInf {r : ℝ | (q₀ : ℝ) ≤ r ∧ a.pos r ∉ B_small} := by
    have hτ₀_mem : τ₀ ∈ {r : ℝ | (q₀ : ℝ) ≤ r ∧ a.pos r ∉ B_small} :=
      ⟨hq₀2.le, by rw [hψ_eq τ₁ hτ₁_Icc]; exact hτ₁_out⟩
    refine le_antisymm (le_csInf ⟨τ₀, hτ₀_mem⟩ fun r ⟨hr1, hr2⟩ => ?_) (csInf_le ⟨q₀, fun _ h => h.1⟩ hτ₀_mem)
    by_contra hlt; push_neg at hlt
    obtain ⟨y, hy, hψy⟩ := intermediate_value_Icc hq₁_le_τ₁
      (hψ_cont.mono fun x hx => ⟨(le_max_left _ _).trans (hq₁_I.1.le.trans hx.1), hx.2.trans hτ₁_lt_t.le⟩)
      ⟨hq₀1.le.trans hr1, hlt.le⟩
    have hy_lt : y < τ₁ := lt_of_le_of_ne hy.2 fun h => hlt.ne (hψy.symm.trans (congrArg ψ h))
    have hb_in : b.pos y ∈ B_small := by
      by_contra hout; exact not_le.2 hy_lt (csInf_le hbdd₁ ⟨hy.1, hout⟩)
    rw [← hψy, hψ_eq y ⟨(le_max_left _ _).trans (hq₁_I.1.le.trans hy.1), hy.2.trans hτ₁_lt_t.le⟩] at hr2
    exact hr2 hb_in
  have hsame_slit : a.earlier τ₀ ∩ B_big = b.earlier τ₁ ∩ B_big := by
    have ha_eq : a.earlier τ₀ ∩ B_big = (a.pos '' Icc u₁ τ₀) ∩ B_big := by
      apply subset_antisymm
      · intro w ⟨hwa, hwB⟩
        have hcomp_cl : IsClosed (a.pos '' Icc u₁ τ₀) :=
          (isCompact_Icc.image_of_continuousOn (hca.mono fun r hr =>
            hu_cut_da ⟨hu₁_ge.trans hr.1, hr.2.trans hτ₀_lt_s.le⟩)).isClosed
        have hsub : a.earlier τ₀ ⊆
            closure (a.pos '' ((a.I ∩ Iic s) \ Ioo u₁ (s + da / 2))) ∪ a.pos '' Icc u₁ τ₀ := by
          refine closure_minimal (fun x ⟨r, ⟨hrI, hrτ⟩, hrx⟩ => ?_) (isClosed_closure.union hcomp_cl)
          by_cases hle : r ≤ u₁
          · exact Or.inl (subset_closure ⟨r, ⟨⟨hrI, hrτ.trans hτ₀_lt_s.le⟩, fun h => not_lt.2 hle h.1⟩, hrx⟩)
          · push_neg at hle; exact Or.inr ⟨r, ⟨hle.le, hrτ⟩, hrx⟩
        rcases hsub hwa with h1 | h2
        · exact False.elim ((hclBbig_sub (subset_closure hwB)).2 (Or.inl (Or.inr h1)))
        · exact ⟨h2, hwB⟩
      · rintro w ⟨⟨r, hr, rfl⟩, hwB⟩
        exact ⟨subset_closure ⟨r, ⟨haI (hu_cut_da ⟨hu₁_ge.trans hr.1, hr.2.trans hτ₀_lt_s.le⟩), hr.2⟩, rfl⟩, hwB⟩
    have hb_eq : b.earlier τ₁ ∩ B_big = (b.pos '' Icc v₁ τ₁) ∩ B_big := by
      apply subset_antisymm
      · intro w ⟨hwb, hwB⟩
        have hcomp_cl : IsClosed (b.pos '' Icc v₁ τ₁) :=
          (isCompact_Icc.image_of_continuousOn (hcb.mono fun r hr =>
            hv₁_db ⟨hr.1, hr.2.trans hτ₁_lt_t.le⟩)).isClosed
        have hsub : b.earlier τ₁ ⊆
            closure (b.pos '' ((b.I ∩ Iic t) \ Ioo v₁ (t + db / 2))) ∪ b.pos '' Icc v₁ τ₁ := by
          refine closure_minimal (fun x ⟨r, ⟨hrI, hrτ⟩, hrx⟩ => ?_) (isClosed_closure.union hcomp_cl)
          by_cases hle : r ≤ v₁
          · exact Or.inl (subset_closure ⟨r, ⟨⟨hrI, hrτ.trans hτ₁_lt_t.le⟩, fun h => not_lt.2 hle h.1⟩, hrx⟩)
          · push_neg at hle; exact Or.inr ⟨r, ⟨hle.le, hrτ⟩, hrx⟩
        rcases hsub hwb with h1 | h2
        · exact False.elim ((hclBbig_sub (subset_closure hwB)).2 (Or.inr h1))
        · exact ⟨h2, hwB⟩
      · rintro w ⟨⟨r, hr, rfl⟩, hwB⟩
        exact ⟨subset_closure ⟨r, ⟨hbI (hv₁_db ⟨hr.1, hr.2.trans hτ₁_lt_t.le⟩), hr.2⟩, rfl⟩, hwB⟩
    have him_eq : a.pos '' Icc u₁ τ₀ = b.pos '' Icc v₁ τ₁ := by
      ext w; constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hψy⟩ := intermediate_value_Icc hτ₁_Icc.1
          (hψ_cont.mono fun r hr => ⟨hr.1, hr.2.trans hτ₁_lt_t.le⟩) hx
        exact ⟨y, hy, (hψ_eq y ⟨hy.1, hy.2.trans hτ₁_lt_t.le⟩).symm.trans (congrArg a.pos hψy)⟩
      · rintro ⟨y, hy, rfl⟩
        have hψy_I : ψ y ∈ Icc u₁ τ₀ :=
          ⟨hψ_mono.monotoneOn ⟨le_rfl, hv₁.2.le⟩ ⟨hy.1, hy.2.trans hτ₁_lt_t.le⟩ hy.1,
           hψ_mono.monotoneOn ⟨hy.1, hy.2.trans hτ₁_lt_t.le⟩ hτ₁_Icc hy.2⟩
        exact ⟨ψ y, hψy_I, hψ_eq y ⟨hy.1, hy.2.trans hτ₁_lt_t.le⟩⟩
    rw [ha_eq, hb_eq, him_eq]
  have htail_eq : a.pos '' Icc τ₀ s = b.pos '' Icc τ₁ t := by
    ext w; constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hψy⟩ := intermediate_value_Icc hτ₁_lt_t.le
        (hψ_cont.mono fun r hr => ⟨hτ₁_Icc.1.trans hr.1, hr.2⟩) (hψ_t.symm ▸ hx)
      exact ⟨y, hy, (hψ_eq y ⟨hτ₁_Icc.1.trans hy.1, hy.2⟩).symm.trans (congrArg a.pos hψy)⟩
    · rintro ⟨y, hy, rfl⟩
      have hψy_I : ψ y ∈ Icc τ₀ s :=
        ⟨hψ_mono.monotoneOn hτ₁_Icc ⟨hτ₁_Icc.1.trans hy.1, hy.2⟩ hy.1,
         hψ_t ▸ hψ_mono.monotoneOn ⟨hτ₁_Icc.1.trans hy.1, hy.2⟩ ⟨hv₁.2.le, le_rfl⟩ hy.2⟩
      exact ⟨ψ y, hψy_I, hψ_eq y ⟨hτ₁_Icc.1.trans hy.1, hy.2⟩⟩
  have htail_sub : a.pos '' Icc τ₀ s ⊆ B_big := by
    rw [htail_eq]; rintro _ ⟨y, hy, rfl⟩
    exact hb_in_Bbig y ⟨hτ₁_good.1.1.1.le.trans hy.1, hy.2⟩
  have hu_lo_lt_τ₀ : u_lo < τ₀ :=
    lt_of_le_of_lt ((le_max_right _ _).trans hu₁_ge)
      (hψ_mono ⟨le_rfl, hv₁.2.le⟩ hτ₁_Icc (lt_of_le_of_lt (le_max_left _ _) hτ₁_good.1.1.1))
  have hv_lo_lt_τ₁ : v_lo < τ₁ := lt_of_le_of_lt (hv₁_vlo.trans (le_max_left _ _)) hτ₁_good.1.1.1
  refine ⟨cbx, cby, rb, csx, csy, rs, q₀, q₁, τ₀, τ₁, hrb, hrs,
    fun w hw => (hclBsm_sub hw).1,
    fun w hw => (hclBbig_sub hw).1.1,
    fun w hw => (hclBbig_sub hw).1.2,
    fun h => (hclBbig_sub h).2 (Or.inl (Or.inl (Or.inl rfl))),
    fun h => (hclBbig_sub h).2 (Or.inl (Or.inl (Or.inr rfl))),
    ⟨hzBbig, hz_not_clBsm⟩,
    hu_lo_lt_τ₀, hq₀2, hτ₀_lt_s, hτ₁_good.2,
    hv_lo_lt_τ₁, hq₁_lt_τ₁, hτ₁_lt_t, hτ₁_good.1.2,
    hτ₀_inf, rfl, hψ_eq τ₁ hτ₁_Icc, hsame_slit, htail_sub, htail_eq⟩

end IGBlueprint.Lib.N27_3
