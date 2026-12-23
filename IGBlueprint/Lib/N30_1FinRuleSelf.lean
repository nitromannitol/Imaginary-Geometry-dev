import IGBlueprint.Lib.N30_1FinRuleRun

/-!
# Node 30.1: one ray and itself (`GoalSelf`)

No later interval of a nice ray runs in the older trace (`nice_new`), so a common germ of the ray with itself is at one
time (`nice_germ_eq`), and a common arc is at overlapping times. In a flattening of the ray at a time the ray stays on
one closed side near every later visit (`nice_later_side`); `no_switch_of_side` exchanges the two visits.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N30_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

/-- Near `x s` the real axis of a flattening of `x` at `s` is a short arc of `x`. -/
theorem flat_arc {x : ℝ → ℂ} (hx : Continuous x) {s d : ℝ} (hd : 0 < d) {f : Flattening}
    (hf : f.straight (pass x) s) : ∀ᶠ z in 𝓝 (x s), (f.F z).im = 0 → z ∈ x '' Icc (s - d) (s + d) := by
  obtain ⟨-, h0, N, hN, hm, hr⟩ := hf
  obtain ⟨ε, hε, hεN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN
  rw [Real.closedBall_eq_Icc] at hεN
  have h1 : Icc (s - min d ε) (s + min d ε) ⊆ N := (Icc_subset_Icc (by linarith [min_le_right d ε])
    (by linarith [min_le_right d ε])).trans hεN
  have hS : N27_3Fin.Straight f.F x s (min d ε) :=
    ⟨lt_min hd hε, h0, hm.mono h1, fun u hu => hr u (h1 hu)⟩
  filter_upwards [hS.on_arc hx.continuousOn] with z hz h
  exact image_mono (Icc_subset_Icc (by linarith [min_le_left d ε]) (by linarith [min_le_left d ε])) (hz h)

theorem flat_real {x : ℝ → ℂ} {s : ℝ} {f : Flattening} (hf : f.straight (pass x) s) :
    ∀ᶠ u in 𝓝 s, (f.F (x u)).im = 0 := by
  obtain ⟨-, -, N, hN, -, hr⟩ := hf
  filter_upwards [hN] with u hu using hr u hu

variable {e : PlaneRay}

theorem nice_cont (h : Nice e) (z : ℂ) : Continuous (pos e z) := (h.ridge z).cont

theorem nice_new (h : Nice e) {a b : ℝ} (hab : a < b) : ∃ u ∈ Icc a b, e.η u ∉ e.trace a :=
  exists_new_time (h.ord b).1 hab le_rfl h.cont.continuousOn

theorem mem_trace {z : ℂ} {u v a : ℝ} (h : pos e z u = pos e z v) (hv : v ≤ a) : e.η u ∈ e.trace a :=
  mem_insert_of_mem _ ⟨v, hv, (add_right_cancel h).symm⟩

/-- A germ of the ray is not repeated later. -/
theorem nice_not_germ (h : Nice e) {z : ℂ} {s t : ℝ} (hst : s < t) : ¬ Germ (pos e z) (pos e z) s t := by
  rintro ⟨ε, hε, σ, h0, hσ⟩
  set m := min (s + ε) t with hm
  have hsm : s < m := lt_min (by linarith) hst
  have hsub : Icc s m ⊆ Icc (s - ε) (s + ε) := Icc_subset_Icc (by linarith) (min_le_left _ _)
  have h1 : t < σ m := by
    rw [← h0]; exact hσ.mono (hsub ⟨le_rfl, hsm.le⟩) (hsub ⟨hsm.le, le_rfl⟩) hsm
  obtain ⟨u, hu, hu'⟩ := nice_new h h1
  rw [← h0] at hu
  obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc hsm.le (hσ.cont.mono hsub) hu
  exact hu' (mem_trace (hσ.pos r (hsub hr)) (hr.2.trans (min_le_right _ _)))

theorem nice_germ_eq (h : Nice e) {z : ℂ} {s t : ℝ} (hg : Germ (pos e z) (pos e z) s t) : s = t := by
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact absurd hg (nice_not_germ h h1)
  · exact h1
  · exact absurd (N29_11Fin.Germ.symm hg) (nice_not_germ h h1)

/-- **A later visit is on one closed side.** -/
theorem nice_later_side (h : Nice e) {z : ℂ} {r s : ℝ} (hrs : r < s) (h0 : pos e z r = pos e z s) {f : Flattening}
    (hf : f.straight (pass (pos e z)) r) : ∃ δ > 0,
      (∀ u ∈ Icc (s - δ) (s + δ), 0 ≤ (f.F (pos e z u)).im) ∨ ∀ u ∈ Icc (s - δ) (s + δ), (f.F (pos e z u)).im ≤ 0 := by
  have hd : 0 < (s - r) / 3 := by linarith
  have hx := nice_cont h z
  have hr0 : f.F (pos e z r) = 0 := hf.2.1
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), w.im = 0 → f.F.symm w ∈ pos e z '' Icc (r - (s - r) / 3) (r + (s - r) / 3) := by
    have h2 : Tendsto f.F.symm (𝓝 0) (𝓝 (pos e z r)) := by
      have := f.F.symm.continuous.tendsto (f.F (pos e z r))
      rwa [f.F.symm_apply_apply, hr0] at this
    filter_upwards [h2.eventually (flat_arc hx hd hf)] with w hw hw0
    exact hw (by rw [f.F.apply_symm_apply]; exact hw0)
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h4 : ∀ᶠ u in 𝓝 s, f.F (pos e z u) ∈ ball (0 : ℂ) ε := by
    have h5 : Tendsto (fun u => f.F (pos e z u)) (𝓝 s) (𝓝 (f.F (pos e z s))) := (f.F.continuous.comp hx).tendsto s
    rw [← h0, hr0] at h5
    exact h5.eventually (ball_mem_nhds _ hε)
  obtain ⟨δ₀, hδ₀, h5⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h4
  rw [Real.closedBall_eq_Icc] at h5
  set δ := min δ₀ ((s - r) / 3) with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ hd
  have hδ1 : δ ≤ δ₀ := min_le_left _ _
  have hδ2 : δ ≤ (s - r) / 3 := min_le_right _ _
  refine ⟨δ, hδ0, ?_⟩
  refine side_of_noCross (e := e) (a := s - δ) (b := s + δ) (h.ord (s + δ)).1 (by linarith) le_rfl h.cont.continuousOn
    ((Homeomorph.addRight z).trans f.F) (ε := ε) (fun w hw hw0 => ?_) fun u hu => ?_
  · obtain ⟨v, hv, hv'⟩ := h3 _ hw hw0
    have h6 : pos e z v = w + z := by rw [hv']; exact f.F.symm_apply_apply _
    exact mem_insert_of_mem _ ⟨v, show v ≤ s - δ by linarith [hv.2], add_right_cancel h6⟩
  · exact h5 ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- **One ray and itself.** -/
theorem goalSelf : GoalSelf := by
  intro e z h
  have hx := nice_cont h z
  have hR := h.ridge z
  refine ⟨fun J hJ => ?_, fun a b c d hab hcd hsub hinj => ?_, ∅, finite_empty, fun s t hst _ => ?_⟩
  · have h1 : {s | ∃ t ∈ J, Germ (pos e z) (pos e z) s t} = J := by
      ext s
      constructor
      · rintro ⟨t, ht, hg⟩
        rw [nice_germ_eq h hg]; exact ht
      · exact fun hs => ⟨s, hs, Germ.refl _ _⟩
    rw [h1]; exact hJ
  · -- the two intervals of time meet
    rcases lt_or_ge b c with h1 | h1
    · exfalso
      have hex : ∀ r, ∃ q, r ∈ Icc a b → q ∈ Icc c d ∧ pos e z q = pos e z r := fun r => by
        by_cases hr : r ∈ Icc a b
        · obtain ⟨q, hq, h2⟩ := hsub (mem_image_of_mem _ hr)
          exact ⟨q, fun _ => ⟨hq, h2⟩⟩
        · exact ⟨0, fun h2 => absurd h2 hr⟩
      choose R hR' using hex
      have hRc : ContinuousOn R (Icc a b) := contOn_time hx.continuousOn hinj hx.continuousOn
        (fun r hr => (hR' r hr).1) fun r hr => (hR' r hr).2
      obtain ⟨r, hr, hne⟩ := LocArc.moves (hR.arc a) hab
      have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
      have h2 : R a ≠ R r := fun he => hne (by rw [← (hR' a ha).2, ← (hR' r hr).2, he])
      have h3 : min (R a) (R r) < max (R a) (R r) := min_lt_max.2 h2
      obtain ⟨u, hu, hu'⟩ := nice_new h h3
      have h4 : uIcc a r ⊆ Icc a b := by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc le_rfl hr.2
      obtain ⟨v, hv, rfl⟩ := intermediate_value_uIcc (hRc.mono h4) hu
      refine hu' (mem_trace (hR' v (h4 hv)).2 ?_)
      exact (h4 hv).2.trans (h1.le.trans (le_min (hR' a ha).1.1 (hR' r hr).1.1))
    rcases lt_or_ge d a with h2 | h2
    · exfalso
      obtain ⟨u, hu, hu'⟩ := nice_new h hab
      obtain ⟨v, hv, hv'⟩ := hsub (mem_image_of_mem _ hu)
      exact hu' (mem_trace hv'.symm (hv.2.trans h2.le))
    · exact ⟨max a c, ⟨le_max_left _ _, max_le hab.le h1⟩, max a c, ⟨le_max_right _ _, max_le h2 hcd.le⟩, Germ.refl _ _⟩
  · obtain ⟨f, hf⟩ := exists_flat (hR.arc t)
    refine ⟨f.F, ⟨hf.2.1, flat_real hf⟩, ?_⟩
    rcases lt_trichotomy s t with h1 | rfl | h1
    · obtain ⟨g, hg⟩ := exists_flat (hR.arc s)
      obtain ⟨δ, hδ, h2⟩ := nice_later_side h h1 hst hg
      refine no_switch_of_side hx.continuousAt g.F f.F hg.2.1 (flat_real hg) (B := pos e z '' Icc (t - δ) (t + δ)) ?_ ?_
      · rw [hst]; exact flat_arc hx hδ hf
      · refine h2.imp (fun h3 => Eventually.of_forall ?_) fun h3 => Eventually.of_forall ?_
        · rintro _ ⟨u, hu, rfl⟩; exact h3 u hu
        · rintro _ ⟨u, hu, rfl⟩; exact h3 u hu
    · exact noSwitch_of_side (Or.inl ((flat_real hf).mono fun u hu => hu.ge))
    · obtain ⟨δ, hδ, h2⟩ := nice_later_side h h1 hst.symm hf
      have h3 : Icc (s - δ) (s + δ) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
      refine noSwitch_of_side (h2.imp (fun h4 => ?_) fun h4 => ?_)
      · filter_upwards [h3] with u hu using h4 u hu
      · filter_upwards [h3] with u hu using h4 u hu

end IGBlueprint.Lib.N30_1Fin
