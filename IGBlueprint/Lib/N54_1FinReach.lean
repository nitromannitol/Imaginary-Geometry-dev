import IGBlueprint.Lib.N54_1FinMatch

/-!
# Node 54.1: a further contact is hit

`shoreReach`: step 5.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N54_1Fin

open IGBlueprint IGBlueprint.Lib.N27_4Fin

/-- **Step 5.** -/
theorem shoreReach {k b : ℝ} (hk : flowing k) (hb : 0 < b) (hu : b / lam k < 2) : ShoreReach k b := by
  rintro e ⟨a, c, s, t, x⟩ ⟨-, -, ia, ic, m1, m2, hx, hl⟩ ca cc ⟨W, R', hW⟩
  simp only at ia ic m1 m2 hx hl ca cc hW
  have hR' := hW.pos
  -- a window around the contact
  obtain ⟨T, hT, t1, t2, t3, t4⟩ : ∃ T > 0, s.1 < x.1 - T ∧ x.1 + T < t.1 ∧ s.2 < x.2 - T ∧ x.2 + T < t.2 := by
    have q1 := sub_pos.2 m1.1
    have q2 := sub_pos.2 m1.2
    have q3 := sub_pos.2 m2.1
    have q4 := sub_pos.2 m2.2
    refine ⟨min (min (x.1 - s.1) (t.1 - x.1)) (min (x.2 - s.2) (t.2 - x.2)) / 2, by positivity, ?_, ?_, ?_, ?_⟩
    · have := (min_le_left (min (x.1 - s.1) (t.1 - x.1)) (min (x.2 - s.2) (t.2 - x.2))).trans (min_le_left _ _); linarith
    · have := (min_le_left (min (x.1 - s.1) (t.1 - x.1)) (min (x.2 - s.2) (t.2 - x.2))).trans (min_le_right _ _); linarith
    · have := (min_le_right (min (x.1 - s.1) (t.1 - x.1)) (min (x.2 - s.2) (t.2 - x.2))).trans (min_le_left _ _); linarith
    · have := (min_le_right (min (x.1 - s.1) (t.1 - x.1)) (min (x.2 - s.2) (t.2 - x.2))).trans (min_le_right _ _); linarith
  have hxac : a.pos x.1 = c.pos x.2 := hx.2
  refine ⟨?_, fun R f hf r hr => ?_⟩
  · -- the shore is a chart of the outer side
    obtain ⟨δ, hδ, hoff⟩ := hW.off
    have far : ∀ (g : ℝ → ℂ) (u₀ l m : ℝ), Continuous g → InjOn g (Icc l m) → u₀ ∈ Icc l m → g u₀ = c.pos x.2 →
        IsClosed (g '' (Icc l m ∩ (ball u₀ δ)ᶜ)) ∧ c.pos x.2 ∉ g '' (Icc l m ∩ (ball u₀ δ)ᶜ) := fun g u₀ l m hg hi hu h0 => by
      refine ⟨((isCompact_Icc.inter_right isOpen_ball.isClosed_compl).image hg).isClosed, ?_⟩
      rintro ⟨u, ⟨h1, h2⟩, h3⟩
      exact h2 (hi h1 hu (h3.trans h0.symm) ▸ mem_ball_self hδ)
    obtain ⟨c1, n1⟩ := far a.pos x.1 s.1 t.1 ca ia (Ioo_subset_Icc_self m1) hxac
    obtain ⟨c2, n2⟩ := far c.pos x.2 s.2 t.2 cc ic (Ioo_subset_Icc_self m2) rfl
    obtain ⟨R₀, hR₀, hR₀R, h1⟩ := halfDisk_shrink hR' hW.cont ((c1.union c2).isOpen_compl) (by
      rw [hW.zero]; rintro (h | h); exacts [n1 h, n2 h])
    obtain ⟨R₁, hR₁, w1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hW.fwd (t.2 - x.2) (sub_pos.2 m2.2))
    obtain ⟨R₂, hR₂, w2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hW.bwd (x.2 - s.2) (sub_pos.2 m2.1))
    have hR₁ : 0 < R₁ := hR₁
    have hR₂ : 0 < R₂ := hR₂
    set R := min R₀ (min R₁ R₂) with hR
    have r0 : R ≤ R₀ := min_le_left _ _
    have hs : closure (halfDisk R) ⊆ closure (halfDisk R') := closure_mono (halfDisk_mono (r0.trans hR₀R.le))
    refine ⟨R, W, lt_min hR₀ (lt_min hR₁ hR₂), hW.zero, hW.cont.mono hs, hW.inj.mono hs,
      hW.hol.mono (halfDisk_mono (r0.trans hR₀R.le)), ?_, fun y hy => ⟨?_, ?_⟩⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ h2
      have h3 := h1 z (subset_closure (halfDisk_mono r0 hz))
      obtain ⟨o1, o2⟩ := hoff z (halfDisk_mono (r0.trans hR₀R.le) hz)
      rcases h2 with ⟨u, hu, h4⟩ | ⟨u, hu, h4⟩
      · by_cases h5 : |u - x.1| < δ
        · exact o1 u h5 h4
        · exact h3 (Or.inl ⟨u, ⟨hu, fun h6 => h5 (by rwa [mem_ball, Real.dist_eq] at h6)⟩, h4⟩)
      · by_cases h5 : |u - x.2| < δ
        · exact o2 u h5 h4
        · exact h3 (Or.inr ⟨u, ⟨hu, fun h6 => h5 (by rwa [mem_ball, Real.dist_eq] at h6)⟩, h4⟩)
    · have : W _ ∈ c.pos '' Ioo x.2 (x.2 + (t.2 - x.2)) := w1 ⟨hy.1, hy.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
      rwa [show x.2 + (t.2 - x.2) = t.2 by ring] at this
    · have : W _ ∈ c.pos '' Ioo (x.2 - (x.2 - s.2)) x.2 := w2 ⟨hy.1, hy.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
      rwa [show x.2 - (x.2 - s.2) = s.2 by ring] at this
  · obtain ⟨hR, f0, fc, fi, fd, fdis, fray⟩ := hf
    simp only at f0 fdis fray
    rw [Set.disjoint_right] at fdis
    -- on a small half-disc the sides stay in the window
    have at0 : ∀ {i : Side}, f ((i.sign * (0 : ℝ) : ℝ) : ℂ) = c.pos x.2 := by
      intro i; rw [mul_zero, Complex.ofReal_zero, f0]
    obtain ⟨-, fp⟩ := arc_times (T := t.2 - x.2) hR (sub_pos.2 m2.2) (side_real_cont hR fc e.opp) (g := fun v => c.pos (x.2 + v))
      (by fun_prop) (fun u hu v hv h => add_left_cancel (ic ⟨by linarith [hu.1, m2.1], by linarith [hu.2]⟩
        ⟨by linarith [hv.1, m2.1], by linarith [hv.2]⟩ h)) (by rw [at0, add_zero]) fun y hy => by
        obtain ⟨v, hv, h1⟩ := (fray y hy).1
        exact ⟨v - x.2, ⟨by linarith [hv.1], by linarith [hv.2]⟩, by rw [← h1]; show c.pos _ = c.pos v; congr 1; ring⟩
    obtain ⟨-, fm⟩ := arc_times (T := x.2 - s.2) hR (sub_pos.2 m2.1) (side_real_cont hR fc e) (g := fun v => c.pos (x.2 - v))
      (by fun_prop) (fun u hu v hv h => sub_right_injective (ic ⟨by linarith [hu.2], by linarith [hu.1, m2.2]⟩
        ⟨by linarith [hv.2], by linarith [hv.1, m2.2]⟩ h)) (by rw [at0, sub_zero]) fun y hy => by
        obtain ⟨v, hv, h1⟩ := (fray y hy).2
        exact ⟨x.2 - v, ⟨by linarith [hv.2], by linarith [hv.1]⟩, by rw [← h1]; show c.pos _ = c.pos v; congr 1; ring⟩
    obtain ⟨r₁, hr₁, l1⟩ := fp T hT
    obtain ⟨r₂, hr₂, l2⟩ := fm T hT
    set R₀ := min R (min r₁ r₂) with hR₀
    have h0R : R₀ ≤ R := min_le_left _ _
    have hs : closure (halfDisk R₀) ⊆ closure (halfDisk R) := closure_mono (halfDisk_mono h0R)
    have hO : Outer e a.pos c.pos x.1 x.2 T f R₀ := by
      refine ⟨lt_min hR (lt_min hr₁ hr₂), fc.mono hs, fi.mono hs, fd.mono (halfDisk_mono h0R), f0, fun u hu h => ?_, fun u hu h => ?_,
        fun y hy => ?_, fun y hy => ?_⟩
      · have := abs_lt.1 hu
        exact fdis (Or.inl ⟨u, ⟨by linarith, by linarith⟩, rfl⟩) (image_mono (halfDisk_mono h0R) h)
      · have := abs_lt.1 hu
        exact fdis (Or.inr ⟨u, ⟨by linarith, by linarith⟩, rfl⟩) (image_mono (halfDisk_mono h0R) h)
      · obtain ⟨v, hv, h1⟩ := l1 y ⟨hy.1, hy.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
        exact ⟨v, hv, h1.symm⟩
      · obtain ⟨v, hv, h1⟩ := l2 y ⟨hy.1, hy.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
        exact ⟨v, hv, h1.symm⟩
    obtain ⟨r₃, ⟨hr₃, hr₃R⟩, ζ, zc, zi, zd, zm, z0, zr, zf⟩ := shore_match hW hT cc.continuousOn
      (ic.mono (Icc_subset_Icc t3.le t4.le)) hO
    -- the further contacts, seen in the shore
    set σ := e.opp.sign with hσ
    set ρ := R' / 2 with hρ
    have ρ0 : 0 < ρ := half_pos hR'
    have np : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
    let E : ℕ → Set ℝ := fun n => {y | 1 / ((n : ℝ) + 1) ≤ σ * y ∧ σ * y ≤ ρ} ∩
      (fun y : ℝ => W (y : ℂ)) ⁻¹' (a.pos '' Icc (x.1 + 1 / ((n : ℝ) + 1)) (x.1 + T))
    have habs : ∀ {y : ℝ}, 0 < σ * y → |y| = σ * y := fun h => by rw [← side_abs e.opp, abs_of_pos h]
    have hE : ∀ n, IsCompact (E n) := fun n => by
      have hA : IsClosed {y : ℝ | 1 / ((n : ℝ) + 1) ≤ σ * y ∧ σ * y ≤ ρ} := by
        have h1 : Continuous fun y : ℝ => σ * y := continuous_const.mul continuous_id
        exact (isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)
      refine (isCompact_closedBall (0 : ℝ) ρ).of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed
        (hW.cont.comp Complex.continuous_ofReal.continuousOn fun y hy => ?_) hA (isCompact_Icc.image ca).isClosed) fun y hy => ?_
      · refine real_mem_halfDisk hR' ?_
        rw [habs ((np n).trans_le hy.1)]
        exact hy.2.trans (half_le_self hR'.le)
      · rw [mem_closedBall_zero_iff, Real.norm_eq_abs, habs ((np n).trans_le hy.1.1)]
        exact hy.1.2
    have hE0 : ∀ n, (0 : ℝ) ∉ E n := fun n h => by
      have h1 : 1 / ((n : ℝ) + 1) ≤ σ * 0 := h.1.1
      rw [mul_zero] at h1
      exact absurd h1 (not_le.2 (np n))
    have hD : Dense0 k b e (⋃ n, E n) := by
      refine (hW.dense T hT).near ρ0 fun y ⟨hy, v, hv, h1⟩ hyρ => ?_
      have hy : 0 < σ * y := hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hy (sub_pos.2 hv.1))
      obtain ⟨n1, n2⟩ := lt_min_iff.1 hn
      exact mem_iUnion.2 ⟨n, ⟨n1.le, by rw [← habs hy]; exact hyρ.le⟩, v, ⟨by linarith, hv.2.le⟩, h1⟩
    have h1 := localHit hk hb hu e r₃ ζ hr₃ zc zi zd zm z0 zr E hE hE0 hD
    set r₄ := min r (r₃ / 2) with hr₄
    have r40 : 0 < r₄ := lt_min hr.1 (half_pos hr₃)
    obtain ⟨n, hn⟩ := h1 r₄ ⟨r40, (min_le_right _ _).trans_lt (half_lt_self hr₃)⟩
    have r3r : r₃ < R := hr₃R.trans_le h0R
    have small : ∀ {y : ℝ}, |y| ≤ r₄ / 2 → |y| < r₃ ∧ |y| < r := fun h =>
      ⟨by linarith [min_le_right r (r₃ / 2)], by linarith [min_le_left r (r₃ / 2)]⟩
    let S : Set ℝ := Icc (-(r₄ / 2)) (r₄ / 2) ∩ (fun y : ℝ => ζ (y : ℂ)) ⁻¹' (Complex.ofReal '' E n)
    have hSr : ∀ y ∈ S, |y| ≤ r₄ / 2 := fun y hy => abs_le.2 hy.1
    have hS : IsCompact S := by
      refine isCompact_Icc.of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed
        (zc.comp Complex.continuous_ofReal.continuousOn fun y hy => ?_) isClosed_Icc
        ((hE n).image Complex.continuous_ofReal).isClosed) inter_subset_left
      exact real_mem_halfDisk hr₃ (small (abs_le.2 hy)).1.le
    -- the points of the set
    have hpt : ∀ y ∈ S, ∃ v ∈ Icc (x.1 + 1 / ((n : ℝ) + 1)) (x.1 + T), a.pos v = f y ∧ f y ∈ c.pos '' Ioo x.2 t.2 := by
      rintro y hy
      have hyr := small (hSr y hy)
      obtain ⟨w, ⟨⟨hw1, hw2⟩, v, hv, h2⟩, h3⟩ := hy.2
      have h3 : (w : ℂ) = ζ y := h3
      have h2 : a.pos v = W w := h2
      have hw0 : 0 < σ * w := (np n).trans_le hw1
      refine ⟨v, hv, by rw [h2, h3, zf _ (real_mem_halfDisk hr₃ hyr.1.le)], ?_⟩
      -- the side of the point
      have hy0 : y ≠ 0 := fun h => by
        rw [h, Complex.ofReal_zero, z0] at h3
        have : w = 0 := by exact_mod_cast h3
        rw [this, mul_zero] at hw0
        exact lt_irrefl _ hw0
      obtain ⟨i, hi⟩ := side_of hy0
      obtain ⟨y', hy', h4⟩ := zr i y hi hyr.1
      have h5 : w = y' := by rw [h4] at h3; exact_mod_cast h3
      rcases N6_5Fin.side_or i e with rfl | rfl
      · exfalso
        have h6 : 0 < i.sign * y' := hy'
        rw [h5, hσ, side_opp_sign] at hw0
        linarith
      · have h6 : 0 < σ * y := hi
        have h7 := (fray (σ * y) ⟨h6, by rw [← habs h6]; exact hyr.1.trans r3r⟩).1
        rwa [show e.opp.sign * (σ * y) = y by rw [← hσ, ← mul_assoc, hσ, side_sq, one_mul]] at h7
    refine ⟨f '' (Complex.ofReal '' S), ?_, ?_, ?_, hn.trans_le (measure_mono ?_)⟩
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨v, hv, h2, h3⟩ := hpt y hy
      exact ⟨⟨⟨v, ⟨by linarith [hv.1, np n], by linarith [hv.2]⟩, h2⟩, h3⟩, _, ⟨y, abs_lt.1 (small (hSr y hy)).2, rfl⟩, rfl⟩
    · refine (hS.image Complex.continuous_ofReal).image_of_continuousOn (fc.mono ?_)
      rintro _ ⟨y, hy, rfl⟩
      exact real_mem_halfDisk hR ((small (hSr y hy)).1.trans r3r).le
    · rintro ⟨_, ⟨y, hy, rfl⟩, h2⟩
      obtain ⟨v, hv, h3, -⟩ := hpt y hy
      have := ia ⟨by linarith [hv.1, np n, m1.1], by linarith [hv.2]⟩ (Ioo_subset_Icc_self m1) (h3.trans h2)
      linarith [hv.1, np n]
    · rintro X ⟨u, hu, h2, y, hy, h3, w, hw, h4⟩
      refine ⟨u, hu, h2.trans (image_mono (ball_subset_ball (min_le_left _ _))), _, ⟨y, ⟨abs_le.1 hy, w, hw, h4.symm⟩, rfl⟩, ?_⟩
      rw [h3]; rfl

end IGBlueprint.Lib.N54_1Fin
