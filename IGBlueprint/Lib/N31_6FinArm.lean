import IGBlueprint.Lib.N31_6FinGeo
import IGBlueprint.Lib.N29_11FinContact

/-!
# Node 31.6: the arms

`stripLift`: an arm has a lift in every strip. `freeTail`: the join of two arms of the opposite
angle has no displacement. `arm_of_cr`, `arm_of_nr`, `noRun_of_nr`: rays of the same angle and of
the opposite angle are arms, by the contact rules. For the opposite angle no direction of crossing
is allowed (`not_dir`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N31_6Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {e : PlaneRay} {v u : ℂ} {c : ℤ} {x : ℝ → ℂ}

/-- The lift of a curve read in the time of the path. -/
theorem lift_path (hx : Ridge x u) {l : ℝ → ℂ} (hl : Lft (crv x u) v l) :
    Continuous (l ∘ ck hx) ∧ prj v (l ∘ ck hx) = x := by
  have h1 : ∀ s, ck hx s ∈ Ico (0 : ℝ) 1 := fun s => ⟨(ck_mem hx s).1.le, (ck_mem hx s).2⟩
  refine ⟨hl.cont.comp_continuous (continuous_ck hx) h1, funext fun s => ?_⟩
  have h2 := hl.val _ (h1 s)
  rw [run_ck] at h2
  exact OnePoint.coe_injective h2

theorem freeTail : FreeTail := by
  rintro e v c x u y w l l' s t n H hx hn hl hl' hs ht ⟨E, hE⟩
  obtain ⟨hb, hp⟩ := lift_path hx hl.lift
  obtain ⟨σ, rfl⟩ := exists_ck hx hs
  -- a point off the lower wall
  obtain ⟨_, ⟨t₁, h1, rfl⟩, h2⟩ := not_subset.1 (hn _ hb hp c σ (σ + 1) (by linarith))
  obtain ⟨hU, hD, -, hcov, -⟩ := (properLine H.nice c).sides
  have hO : IsOpen (range (line e c))ᶜ := by rw [← hcov]; exact hU.union hD
  obtain ⟨ε, hε, h3⟩ := Metric.isOpen_iff.1 (hO.preimage hb) t₁ h2
  -- close to it a point off the upper wall
  obtain ⟨_, ⟨t₂, h4, rfl⟩, h5⟩ := not_subset.1 (hn _ hb hp (c + 1) t₁ (t₁ + ε / 2) (by linarith))
  have h6 : (l ∘ ck hx) t₂ ∉ range (line e c) := h3 (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [h4.1])]; linarith [h4.2])
  have hr : ck hx t₂ ∈ Ico (ck hx σ) 1 :=
    ⟨(ck_strictMono hx).monotone (h1.1.trans h4.1), (ck_mem hx t₂).2⟩
  have h7 := gap_of_strip H.nice (hl.strip _ ⟨(ck_mem hx t₂).1.le, (ck_mem hx t₂).2⟩) h6 h5
  have h8 := hE ⟨_, hr⟩
  have h9 := hl'.strip _ ⟨ht.1.le.trans (E ⟨_, hr⟩).2.1, (E ⟨_, hr⟩).2.2⟩
  have h10 : l' (E ⟨_, hr⟩) = l (ck hx t₂) + turn (-n) := by
    rw [h8]; unfold turn; push_cast; ring
  rw [h10] at h9
  have := gapOnce e v H c _ _ h7 h9
  omega

/-- A lift of the whole curve up to its end. -/
theorem exists_lft (hx : Ridge x u) (hv : ∀ t, x t ≠ v) (hu : u ≠ v) :
    ∃ l, Lft (crv x u) v l := by
  have hpt : ∀ s ∈ Ico (0 : ℝ) 1, ∃ p : ℂ, p ≠ v ∧ (crv x u).run s = pt p := fun s hs => by
    rcases hs.1.lt_or_eq with h | rfl
    · obtain ⟨r, rfl⟩ := exists_ck hx ⟨h, hs.2⟩
      exact ⟨_, hv r, run_ck hx r⟩
    · exact ⟨u, hu, run_zero hx⟩
  let g : ℝ → ℝ := fun r => 1 - Real.exp (-max r 0)
  have hg : ∀ r, g r ∈ Ico (0 : ℝ) 1 := fun r => by
    have h1 := Real.exp_pos (-max r 0)
    have h2 : Real.exp (-max r 0) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [le_max_right r 0])
    exact ⟨by simp only [g]; linarith, by simp only [g]; linarith⟩
  have hgc : Continuous g := by fun_prop
  have hrun : Continuous (crv x u).run := by
    have : (crv x u).run = fun t => (crv x u).rep (projIcc 0 1 zero_le_one t) :=
      funext fun t => N17_2Window.run_eq _ t
    rw [this]; exact (crv x u).rep.continuous.comp continuous_projIcc
  let Y : ℝ → ℂ := fun r => value ((crv x u).run (g r)) - v
  have hYc : Continuous Y := by
    refine Continuous.sub (continuous_iff_continuousAt.2 fun r => ?_) continuous_const
    obtain ⟨p, -, hp⟩ := hpt _ (hg r)
    have h1 : ContinuousAt value (pt p) := OnePoint.continuousAt_coe.2 continuousAt_id
    exact ContinuousAt.comp (f := fun r => (crv x u).run (g r)) (by rw [hp]; exact h1)
      (hrun.comp hgc).continuousAt
  have hYn : ∀ r, Y r ≠ 0 := fun r => by
    obtain ⟨p, hpv, hp⟩ := hpt _ (hg r)
    show value _ - v ≠ 0
    rw [hp]; exact sub_ne_zero.2 hpv
  obtain ⟨B, hB, hBY⟩ := N23_1.exists_logLift hYc hYn
  refine ⟨fun s => B (-Real.log (1 - s)), ?_, fun s hs => ?_⟩
  · refine hB.comp_continuousOn (ContinuousOn.neg (ContinuousOn.log (by fun_prop) fun s hs => ?_))
    have : (0 : ℝ) < 1 - s := by linarith [hs.2]
    exact this.ne'
  · have h1 : (0 : ℝ) < 1 - s := by linarith [hs.2]
    have h2 : g (-Real.log (1 - s)) = s := by
      have h3 : 0 ≤ -Real.log (1 - s) := by
        linarith [Real.log_nonpos h1.le (by linarith [hs.1] : 1 - s ≤ 1)]
      simp only [g, max_eq_left h3, neg_neg, Real.exp_log h1]
      ring
    obtain ⟨p, -, hp⟩ := hpt s hs
    simp only [hBY, Y, h2, hp]
    exact congrArg pt (sub_add_cancel p v)

theorem strip_shift (he : Nice e) {c n : ℤ} {p : ℂ} (h : p ∈ Strip e c) :
    p + turn n ∈ Strip e (c + n) := by
  have hc : Continuous fun q : ℂ => q + turn n := continuous_id.add continuous_const
  refine ⟨map_mem_closure (f := fun q => q + turn n) hc h.1 fun q hq => (shift_sides he c n q).1.2 hq, ?_⟩
  rw [show c + n + 1 = c + 1 + n by ring]
  exact map_mem_closure (f := fun q => q + turn n) hc h.2 fun q hq => (shift_sides he (c + 1) n q).2.2 hq

theorem stripLift : StripLift := by
  intro e v x u H hA c
  obtain ⟨l, hl⟩ := exists_lft hA.ridge hA.miss hA.ne
  obtain ⟨hb, hp⟩ := lift_path hA.ridge hl
  obtain ⟨c', hc'⟩ := N29_1.exists_between (F := line e) (fun i => properLine H.nice i)
    (c := fullTurn) (by unfold fullTurn; positivity)
    (fun i t => by unfold line deck; push_cast; ring) (B := range (l ∘ ck hA.ridge))
    ⟨_, 0, rfl⟩ (hA.side _ hb hp)
  have h1 : ∀ s ∈ Ioo (0 : ℝ) 1, l s ∈ Strip e c' := fun s hs => by
    obtain ⟨r, rfl⟩ := exists_ck hA.ridge hs
    exact hc' ⟨r, rfl⟩
  have h2 : ∀ s ∈ Ico (0 : ℝ) 1, l s ∈ Strip e c' := fun s hs => by
    have hcl : IsClosed (Strip e c') := isClosed_closure.inter isClosed_closure
    have h3 : s ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]; exact ⟨hs.1, hs.2.le⟩
    have h4 := ((hl.cont s hs).mono Ioo_subset_Ico_self).mem_closure h3 (t := Strip e c') h1
    rwa [hcl.closure_eq] at h4
  have h3 : c' + (c - c') = c := by ring
  have hl' : Lft (crv x u) v fun s => l s + turn (c - c') :=
    ⟨hl.cont.add continuousOn_const, fun s hs => by rw [exp_turn]; exact hl.val s hs⟩
  have h4 : ∀ s ∈ Ico (0 : ℝ) 1, l s + turn (c - c') ∈ Strip e c := fun s hs => by
    have := strip_shift H.nice (n := c - c') (h2 s hs)
    rwa [h3] at this
  have hz : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have h5 : ∀ i, l 0 + turn (c - c') ∉ range (line e i) := by
    rintro i ⟨t, ht⟩
    have h6 := hl'.val 0 hz
    rw [run_zero hA.ridge] at h6
    have h7 := OnePoint.coe_injective h6
    rw [← ht, exp_line H.nice] at h7
    exact hA.off t h7
  exact ⟨_, hl', gap_of_strip H.nice (h4 0 hz) (h5 _) (h5 _), h4⟩

/-! ### Arms from the contact rules -/

/-- A ray of the same angle. -/
theorem arm_of_cr (he : Nice e) (hx : Ridge x u) (hv : ∀ t, x t ≠ v) (hu : u ≠ v)
    (ho : ∀ t, pos e v t ≠ u) (h : ∀ s t, pos e v s = x t → CR (pos e v) x s t) : Arm e v x u := by
  refine ⟨hx, hv, hu, ho, fun b hb hp i => ?_⟩
  subst hp
  exact side_of_cr (z := v) (properLine he i) hb (by rw [prj_line he]; exact he.ridge v) hx
    (by rw [prj_line he]; exact h)

/-- For opposite angles no direction of crossing is allowed. -/
theorem not_dir {k θ : ℝ} (hk : flowing k) (d : Side) : ¬ Dir k (hd k θ (θ + π)) d := by
  rintro ⟨m, h1, h2⟩
  have hP : 0 < π * chi k := mul_pos Real.pi_pos (chi_pos' hk)
  have e1 : hd k θ (θ + π) + m * period k = (2 * m - 1) * (π * chi k) := by
    unfold hd period; ring
  rw [e1] at h1 h2
  have h3 : -1 < d.sign * (2 * m - 1 : ℝ) := by
    by_contra hcon
    nlinarith
  have h4 : d.sign * (2 * m - 1 : ℝ) < 0 := by
    by_contra hcon
    nlinarith
  cases d
  · have h5 : (-1 : ℝ) < (-1) * (2 * m - 1) := h3
    have h6 : (-1 : ℝ) * (2 * m - 1) < 0 := h4
    have h7 : ((0 : ℤ) : ℝ) < m := by push_cast; linarith
    have h8 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 h7
    have := Int.cast_lt.1 h8
    omega
  · have h5 : (-1 : ℝ) < 1 * (2 * m - 1) := h3
    have h6 : (1 : ℝ) * (2 * m - 1) < 0 := h4
    have h7 : ((0 : ℤ) : ℝ) < m := by push_cast; linarith
    have h8 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 h7
    have := Int.cast_lt.1 h8
    omega

/-- A ray without common arcs with `e`. -/
theorem noRun_of_nr {k D : ℝ} (he : Nice e) (hx : Ridge x u)
    (h : ∀ s t, pos e v s = x t → NR k D (pos e v) x s t) : NoRun e v x := by
  rintro b hb rfl i p q hpq hsub
  obtain ⟨t, -, s, hs, h1⟩ := exists_run (z := v) (properLine he i) hb hx.arc hpq hsub
  rw [prj_line he] at h1
  have h2 := h s t (by rw [← prj_line he i]; exact prj_eq hs)
  exact h1.elim h2.out h2.rev

/-- A ray of the opposite angle. -/
theorem arm_of_nr {k θ : ℝ} (hk : flowing k) (he : Nice e) (hx : Ridge x u) (hv : ∀ t, x t ≠ v)
    (hu : u ≠ v) (ho : ∀ t, pos e v t ≠ u)
    (h : ∀ s t, pos e v s = x t → NR k (hd k θ (θ + π)) (pos e v) x s t) : Arm e v x u := by
  refine ⟨hx, hv, hu, ho, fun b hb hp i => ?_⟩
  have hf := properLine he i
  have hno : ∀ (d : Side) t, ¬ N29_1.Switches b (sd1 (line e i) d) (sd1 (line e i) d.opp) t := by
    intro d t hs
    obtain ⟨s, hst⟩ := N29_1.mem_range_of_switch hf hb (pair_sd _ d) hs
    obtain ⟨F, hF⟩ := exists_flat (locArc_line hf v s)
    have h1 := (switched_iff hf hb hst hF d).2 hs
    have h2 := prj_eq (z := v) hst
    rw [prj_line he] at hF h2
    rw [hp] at h1 h2
    exact not_dir hk d ((h s t h2).dir d F hF h1)
  exact N29_1.oneSided_of_no_switch hf hb (fun p q hpq => noRun_of_nr he hx h b hb hp i p q hpq)
    (hno .left) (hno .right)

end IGBlueprint.Lib.N31_6Fin
