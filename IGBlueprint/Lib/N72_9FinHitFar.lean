import IGBlueprint.Lib.N72_9FinCovCor

/-!
# Node 72.9, `HitStep`: no bank passes the opening on another sheet

`only_pole`: before the full fusion the path has a continuous argument, so the lifted path is over the opening `1` only at its start. `lap_far`: the lap is not over `1`, since the
old right bank is simple and ends at the opening, and the lap ends over another point (72.7 at the critical weight). `rim_far`: so a point of the banks over `1` is the opening.
(The proof of `rim_far` is an ADAPTED COPY of a part of `N72_9FinCov.axis_rim`; the two random parts of `CoverStep` are not used.)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_9FinHit
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_9Fin.Cut
open IGBlueprint.Lib.N72_9FinCov
open IGBlueprint.Lib.N72_2Fin (Whole)
open IGBlueprint.ConeCollision (collisionTime raw)

local notation "𝕀" => unitInterval

theorem proj_pole : coneProjection pole = pt 1 := by rw [← kp_zero, proj_kp, Complex.exp_zero]

variable {r : Radial} {T : ℝ≥0} {X : Curve}

/-- **The lifted path is over the opening only at its start**, if its end is not over the opening. -/
theorem only_pole (hr : Whole r) (harg : ∀ t < T, ∃ ω : ℂ → ℝ, ContinuousOn ω (r.trace t) ∧ ∀ z ∈ r.trace t, ArgOf (ω z) z) (hT0 : 0 < T)
    (hc : ContinuousOn coneProjection X.trace) (hX : X.map coneProjection = r.arc T) (x0 : X.start = pole) {s' : ℝ} (hs' : s' ∈ 𝕀)
    (he : coneProjection (X.run s') = pt 1) (hfin : coneProjection X.finish ≠ pt 1) : X.run s' = pole := by
  obtain ⟨φ, a1, a2, a3, -, a5, -⟩ := N77_3Fin.Sup.map_clock hc
  have hrun := N17_2Window.continuous_run X
  have hnz : ∀ u ∈ 𝕀, X.run u ≠ pt 0 := fun u hu e => by
    have h1 : coneProjection (X.run u) ∈ (r.arc T).trace := by rw [← hX, ← a5 u hu]; exact ⟨φ u, a2 hu, rfl⟩
    rw [e, proj_source, hr.arc_trace] at h1
    obtain ⟨z, hz, e2⟩ := h1
    exact zero_off hr T (by rw [← OnePoint.coe_injective e2]; exact hz)
  have hkv : ContinuousOn (fun u => kv (X.run u)) 𝕀 := fun u hu => ((kv_cont (hnz u hu)).comp hrun.continuousAt).continuousWithinAt
  have i1 : (1 : ℝ) ∈ 𝕀 := ⟨zero_le_one, le_rfl⟩
  rcases (a2 hs').2.eq_or_lt with h1 | h1
  · -- the clock is at its end
    refine absurd ?_ hfin
    show coneProjection (X.run 1) = _
    rw [← he, ← a5 1 i1, ← a5 s' hs', h1, le_antisymm (a2 i1).2 (h1.ge.trans (a1 hs' i1 hs'.2))]
  · obtain ⟨ψ, b⟩ := N62_7Fin.exists_clocked (hr.cont_arc T)
    obtain ⟨v, hv, ev⟩ := b.surj (a2 hs')
    have hv1 : v < 1 := hv.2.lt_of_ne fun e => by
      rw [e, b.toClk.one] at ev; exact absurd h1 (not_lt.2 ev.le)
    set t : ℝ≥0 := ((T : ℝ) * v).toNNReal with ht
    have htT : t < T := (Real.toNNReal_lt_iff_lt_coe (mul_nonneg T.coe_nonneg hv.1)).2 (mul_lt_of_lt_one_right (NNReal.coe_pos.2 hT0) hv1)
    obtain ⟨ω, w1, w2⟩ := harg t htT
    have hsub : Icc 0 s' ⊆ 𝕀 := Icc_subset_Icc_right hs'.2
    have hin : ∀ u ∈ Icc 0 s', ∃ z ∈ r.trace t, coneProjection (X.run u) = pt z := fun u hu => by
      have hu' := hsub hu
      obtain ⟨q, hq, eq⟩ := b.surj (a2 hu')
      obtain ⟨q', hq', hqv, eq'⟩ : ∃ q' ∈ Icc (0 : ℝ) 1, q' ≤ v ∧ ψ q' = φ u := by
        rcases le_total q v with h2 | h2
        · exact ⟨q, hq, h2, eq⟩
        · exact ⟨v, hv, le_rfl, le_antisymm (eq ▸ b.mono hv hq h2) (ev ▸ a1 hu' hs' hu.2)⟩
      refine ⟨r.tip ((T : ℝ) * q').toNNReal, ⟨_, ⟨zero_le, Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left hqv T.2)⟩, rfl⟩, ?_⟩
      rw [← a5 u hu', hX, ← eq']; exact b.run q' hq'
    set f : ℝ → ℂ := fun u => Complex.exp (kv (X.run u)) with hf
    have hfe : ∀ u ∈ Icc 0 s', coneProjection (X.run u) = pt (f u) := fun u hu => by
      conv_lhs => rw [← kp_kv (hnz u (hsub hu)), proj_kp]
    have hft : ∀ u ∈ Icc 0 s', f u ∈ r.trace t := fun u hu => by
      obtain ⟨z, hz, e⟩ := hin u hu
      rw [hfe u hu] at e
      rw [OnePoint.coe_injective e]; exact hz
    have ms : (0 : ℝ) ∈ Icc 0 s' := ⟨le_rfl, hs'.1⟩
    have ms' : s' ∈ Icc 0 s' := ⟨hs'.1, le_rfl⟩
    have g1 := argOf_kv (hnz 0 (hsub ms)) (hfe 0 ms)
    obtain ⟨n, hn⟩ := argOf_diff g1 (w2 _ (hft 0 ms))
    have hfc : ContinuousOn f (Icc 0 s') := Complex.continuous_exp.comp_continuousOn (hkv.mono hsub)
    have key : EqOn (fun u => (kv (X.run u)).im) (fun u => ω (f u) + n * (2 * π)) (Icc 0 s') :=
      N5_3LiftBase.arg_lifts_eqOn (D := Icc 0 s') isPreconnected_Icc (f := f) (Complex.continuous_im.comp_continuousOn (hkv.mono hsub))
        ((w1.comp hfc hft).add continuousOn_const) (fun u hu => argOf_kv (hnz u (hsub hu)) (hfe u hu)) (fun u hu => by
          obtain ⟨h1, h2⟩ := w2 _ (hft u hu)
          refine ⟨h1, h2.trans ?_⟩
          congr 1
          unfold cis
          exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, by push_cast; ring⟩) ms hn
    have f0 : f 0 = 1 := by
      show Complex.exp (kv X.start) = 1
      rw [x0, kv_pole, Complex.exp_zero]
    have f1 : f s' = 1 := OnePoint.coe_injective ((hfe s' ms').symm.trans he)
    have k0 : (kv (X.run 0)).im = ω 1 + n * (2 * π) := by have := key ms; simp only [f0] at this; exact this
    have k1 : (kv (X.run s')).im = ω 1 + n * (2 * π) := by have := key ms'; simp only [f1] at this; exact this
    have k2 : (kv (X.run s')).im = 0 := by
      rw [k1, ← k0, show X.run 0 = pole from x0, kv_pole]; rfl
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 f1
    have k3 : kv (X.run s') = 0 := Complex.ext (by rw [hm]; simp) k2
    rw [← kp_kv (hnz s' hs'), k3, kp_zero]

variable {p : ConeProfile} {x : DiskPair} {d : ConeCollision} {TT : WalkTests}

/-- **A point of the banks over the opening is the opening.** -/
theorem rim_far (hr : d.record p x) (ho : d.OldLap TT p x) (hg : d.glued p x) (hc : p.c = crit p.K) (hW : Whole x.1)
    (harg : ∀ t < collisionTime p x, ∃ ω : ℂ → ℝ, ContinuousOn ω (x.1.trace t) ∧ ∀ z ∈ x.1.trace t, ArgOf (ω z) z)
    (hA0 : (p.lift x).start = pole) (hAc : ContinuousOn coneProjection (p.lift x).trace) {y : ℝ} (hy1 : cpt y = pt 1) (hy : ax y ∈ (p.banks x).rim) : ax y = pole := by
  have h := lap_of hr ho hc
  obtain ⟨e0, e1, e2⟩ := h.ends
  obtain ⟨t, ht, t1, t2⟩ := h.time
  set X := (p.lift x).through {d.lap.start} with hX
  have x0 : X.start = pole := by rw [← t2, N60_4Fin.part_start]; exact hA0
  have x1 : X.finish = d.lap.start := by rw [← t2, N60_4Fin.part_finish]; exact t1
  have xA : X.trace ⊆ (p.lift x).trace := by rw [← t2]; exact N72_2Fin.part_trace subset_rfl ht
  have hold : ∀ s, (d.old s).trace ⊆ X.trace := fun s => (h.old.1.2.2.2.2.2.2.1 s).1
  have hs1 : (d.old .right).finish = pole := (h.old.1.1 .right).2.2.trans x0
  have htr : (d.old .right).trace = d.lap.trace ∪ d.remainder.trace := by rw [h.right]; exact N7_3Fin.trace_join h.rem.symm
  have lX : d.lap.trace ⊆ X.trace := (htr ▸ subset_union_left).trans (hold .right)
  have rX : d.remainder.trace ⊆ X.trace := (htr ▸ subset_union_right).trans (hold .right)
  have lf : d.lap.finish ∈ d.lap.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have ls : d.lap.start ∈ d.lap.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have c1 : coneProjection d.lap.finish ≠ pt 1 := h.crit.2
  have c0 : coneProjection d.lap.start ≠ pt 1 := by rw [h.proj_ends]; exact c1
  -- the points of the path over the opening
  have hT0 : 0 < collisionTime p x := by
    refine pos_iff_ne_zero.2 fun h0 => c1 ?_
    have h1 : ∀ z ∈ X.trace, coneProjection z = pt (x.1.tip 0) := fun z hz => by
      have h2 : coneProjection z ∈ (X.map coneProjection).trace := by rw [N61_3Fin.map_trace (hAc.mono xA)]; exact mem_image_of_mem _ hz
      rw [h.arc, h.cut, h0, hW.arc_trace] at h2
      obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := h2
      rw [← e, le_antisymm hs.2 hs.1]
    rw [h1 _ (lX lf), ← h1 pole ⟨0, ⟨le_rfl, zero_le_one⟩, x0⟩, proj_pole]
  have hpX : ∀ z ∈ X.trace, coneProjection z = pt 1 → z = pole := by
    rintro _ ⟨s, hs, rfl⟩ e
    exact only_pole hW harg hT0 (hAc.mono xA) (by rw [h.arc, h.cut]) x0 hs e (by rw [x1]; exact c0)
  -- the lap is not over the opening
  have hlap : ∀ z ∈ d.lap.trace, coneProjection z ≠ pt 1 := fun z hz e => by
    have h1 := hpX z (lX hz) e
    obtain ⟨u, hu, rfl⟩ := hz
    obtain ⟨κ, c⟩ := N62_7Fin.exists_clocked (N1_1J.continuous_joinF h.rem.symm).continuousOn
    have run : ∀ u ∈ Icc (0 : ℝ) 1, (d.old .right).run (κ (u / 2)) = d.lap.run u := fun u hu => by
      have k1 : (d.lap.join d.remainder).run (κ (u / 2)) = N1_1J.joinF d.lap d.remainder (u / 2) := c.run _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [h.right, k1, N15_6P.joinF_lo (by linarith [hu.2]), mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have m : ∀ u ∈ Icc (0 : ℝ) 1, u / 2 ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have k2 : κ (u / 2) = 1 := h.simple (c.maps (m u hu)) i1 (by rw [run u hu, h1]; exact hs1.symm)
    have k3 : κ (1 / 2) = 1 := le_antisymm (c.maps (m 1 i1)).2 (k2.ge.trans (c.mono (m u hu) (m 1 i1) (by linarith [hu.2])))
    have k4 := run 1 i1
    rw [k3, show (d.old .right).run 1 = pole from hs1] at k4
    refine c1 ?_
    rw [show d.lap.finish = pole from k4.symm, proj_pole]
  have hin : ∀ v ∈ Ioo (-1 : ℝ) 0, coneProjection (d.embed (realPt v)) ≠ pt 1 := fun v hv =>
    hlap _ (by rw [e2]; exact ⟨_, ⟨v, ⟨hv.1.le, hv.2.le⟩, rfl⟩, rfl⟩)
  -- the walls
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ffut, -⟩, ⟨wf, wr, wl, wa, -, -, -, -, -, -, -, -, -, -, wv⟩, -⟩ := hr
  have wh : ∀ s, (d.walls s).trace ⊆ closure half := fun s => (wa s).2.2.1.trans ffut
  have wm : ∀ s, ((d.walls s).map d.embed).trace = d.embed '' (d.walls s).trace := fun s => N61_3Fin.map_trace (h.cont.mono (wh s))
  have wall : ∀ s, ax y ∉ ((d.walls s).map d.embed).trace := fun s hy => by
    rw [wm s] at hy
    obtain ⟨_, ⟨u, hu, rfl⟩, eu⟩ := hy
    have hp : coneProjection (d.embed ((d.walls s).run u)) = pt 1 := by rw [eu, proj_ax, hy1]
    rcases N5_2Fin.closure_half_cases' (wh s ⟨u, hu, rfl⟩) with h1 | h1 | ⟨v, h1⟩
    · exact absurd (h.upper ⟨_, h1, eu⟩) (ax_off y)
    · rw [h1, h.source] at eu; exact absurd eu.symm (kp_ne _)
    · have shift : ∀ j : ℤ, v - j ∈ Ioo (-1 : ℝ) 0 → False := fun j hj => hin _ hj (by
        have := raw_shift (v - j) j
        rw [sub_add_cancel] at this
        rw [h.proj_real, ← this, ← h.proj_real, ← h1, hp])
      rcases hu.1.eq_or_lt with h2 | h2
      · have h3 : (d.walls s).run u = pole := by rw [← h2]; exact (wa s).1
        rw [h3] at h1; exact absurd h1.symm (OnePoint.coe_ne_infty _)
      rcases hu.2.eq_or_lt with h3 | h3
      · have h4 : (d.walls s).run u = (d.walls s).finish := by rw [h3]; rfl
        cases s with
        | left => rw [h4, wl, ← e0] at hp; exact c0 hp
        | right =>
          rw [h4, wr] at h1
          have h5 : d.foot = v := Complex.ofReal_injective (OnePoint.coe_injective h1)
          exact shift 0 (by rw [Int.cast_zero, sub_zero, ← h5]; exact wf)
      · rcases wv s u ⟨h2, h3⟩ ⟨v, h1.symm⟩ with ⟨j, -, -, v', hv', e'⟩ | ⟨-, -, h4⟩
        · have h5 : v' = v := Complex.ofReal_injective (OnePoint.coe_injective (e'.trans h1))
          rw [h5] at hv'
          exact shift j ⟨by push_cast; linarith [hv'.1], by push_cast; linarith [hv'.2, wf.2]⟩
        · have h5 : d.reading s u = v := by unfold ConeCollision.reading; rw [h1]; exact Complex.ofReal_re v
          rw [h5] at h4
          rcases h4.1.eq_or_lt with h6 | h6
          · rw [h1, ← h6, ← e0] at hp; exact c0 hp
          · exact shift 1 ⟨by push_cast; linarith, by push_cast; linarith [h4.2, wf.2]⟩
  -- the glued banks
  obtain ⟨-, -, g1, g2, g3, g4, g5, g6, -, -, -⟩ := hg
  obtain ⟨m1, m2⟩ := N17_2Step.firstTime_spec g6.1
  obtain ⟨m3, m4⟩ := N17_2Step.firstTime_spec lf
  set B := d.lap.between (d.embed (realPt d.foot)) d.lap.finish with hB
  have b0 : B.start = d.embed (realPt d.foot) := (N60_4Fin.part_start _ _ _).trans m2
  have b1 : B.finish = d.lap.finish := (N60_4Fin.part_finish _ _ _).trans m4
  have bX : B.trace ⊆ d.lap.trace := part_sub _ m1 m3
  have j1 : B.finish = d.remainder.start := b1.trans h.rem.symm
  have trR : (p.banks x .right).trace = ((d.walls .right).map d.embed).trace ∪ (B.trace ∪ d.remainder.trace) := by
    rw [g4, N7_3Fin.trace_join (g1.trans (by rw [N62_5Fin.start_join j1, b0])), N7_3Fin.trace_join j1]
  have trL : (p.banks x .left).trace = ((d.walls .left).map d.embed).trace ∪ (d.old .left).trace := by
    rw [g5, N7_3Fin.trace_join g3]
  have hyX : ax y ∈ X.trace := by
    rcases hy with hy | hy
    · rw [trL] at hy
      exact hy.elim (fun h => absurd h (wall _)) fun h => hold _ h
    · rw [trR] at hy
      rcases hy with hy | hy | hy
      · exact absurd hy (wall _)
      · exact lX (bX hy)
      · exact rX hy
  exact hpX _ hyX (by rw [proj_ax, hy1])

end IGBlueprint.Lib.N72_9FinHit
