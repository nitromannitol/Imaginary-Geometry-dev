import IGBlueprint.Lib.N72_8FinSstPln
import IGBlueprint.Lib.N72_8FinLstBnk
import IGBlueprint.Lib.N77_3FinWide

/-!
# Node 72.8, `StartStage`: the chart near the start of the lap

`Rim`: the conclusion of `RimStep`. `rim_inj`: the chart of `Near` is injective near the point `s` of the diameter. `cover`: the image of the diameter near `s` has, after the projection,
the points of the wall line just above `0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_8Fin.Sst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Good)
open IGBlueprint.Lib.N72_7Fin IGBlueprint.Lib.N72_7Fin.Abf
open QuantumZipper (H Hbar)

/-- The conclusion of `RimStep`. -/
structure Rim (d : IGBlueprint.ConeCollision) (f : SphereMap) (s δ : ℝ) (ν : ℝ → ℝ) : Prop where
  pos : 0 < δ
  cont : ContinuousOn ν (Ioo (s - δ) (s + δ))
  anti : StrictAntiOn ν (Ioo (s - δ) (s + δ))
  maps : MapsTo ν (Ioo (s - δ) (s + δ)) (Ioo 0 1)
  fin : (d.old .right).run (ν s) = d.lap.finish
  old : ∀ u ∈ Ioo (s - δ) (s + δ), coneProjection (f (realPt u)) = coneProjection ((d.old .right).run (ν u))

variable {p : ConeProfile} {x : DiskPair} {d : IGBlueprint.ConeCollision} {v : ℝ≥0} {y ρ s δ : ℝ} {f : SphereMap} {ν : ℝ → ℝ}

/-- A point of the closed half-plane over the disc is inside. -/
theorem in_half {q : Sph} (hq : q ∈ closure half) (h : coneProjection q ∈ disc \ {pt 0}) : q ∈ half := by
  rcases N5_3Fin.closed_half_cases hq with e | ⟨w, hw, e⟩
  · exact absurd (by have := h.1; rw [e, cone_pole] at this; exact this) N72_7Fin.one_disc
  · by_contra hn
    have h1 : w.im = 0 := by
      by_contra h2
      exact hn ⟨w, lt_of_le_of_ne hw (Ne.symm h2), e.symm⟩
    have h2 : q = realPt w.re := e.trans (congrArg pt (Complex.ext (by simp) (by simp [h1])))
    by_cases h3 : w.re = 0
    · exact h.2 (by rw [h2, h3]; exact N72_5Fin.cone_zero)
    · exact cone_real h3 (h2 ▸ h.1)

theorem emb_cl (hd : d.record p x) {q : Sph} (hq : q ∈ closure half) : d.embed q ∈ closure half := by
  have h1 := Lst.emb_cont hd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h2, -⟩ := hd.1
  exact closure_mono h2 (h1.image_closure ⟨q, hq, rfl⟩)

/-- **The start and the finish of the lap lie over the disc.** -/
theorem lap_half (hd : d.record p x) (hN : Near p x v y ρ f) (e1 : f (realPt s) = d.lap.start) : d.lap.start ∈ half ∧ d.lap.finish ∈ half := by
  obtain ⟨a, b⟩ := lap_start hd
  have h1 := hN.off _ (N72_3Fin.real_cl s)
  rw [e1] at h1
  refine ⟨in_half (a ▸ emb_cl hd (N72_3Fin.real_cl 0)) h1, in_half (b ▸ emb_cl hd (N72_3Fin.real_cl (-1))) ?_⟩
  have h2 := cone_turn hd (-1)
  rw [neg_add_cancel, ← a, ← b] at h2
  rwa [← h2]

/-- **A simple curve is near a point only at near times.** -/
theorem time_near {c : Curve} (hc : c.Simple) {θ a b : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hab : θ ∈ Ioo a b) :
    ∀ᶠ P in 𝓝 (c.run θ), ∀ t ∈ Icc (0 : ℝ) 1, c.run t = P → t ∈ Ioo a b := by
  have h1 : IsCompact (c.run '' (Icc 0 1 \ Ioo a b)) := (isCompact_Icc.diff isOpen_Ioo).image (N17_2Window.continuous_run c)
  have h2 : c.run θ ∉ c.run '' (Icc 0 1 \ Ioo a b) := by
    rintro ⟨t, ht, e⟩
    exact ht.2 (hc ht.1 hθ e ▸ hab)
  filter_upwards [h1.isClosed.isOpen_compl.mem_nhds h2] with P hP t ht e
  by_contra h3
  exact hP ⟨t, ⟨ht, h3⟩, e⟩

/-- The chart near `s`. -/
theorem f_near (hN : Near p x v y ρ f) {O : Set Sph} (hO : IsOpen O) (hs : f (realPt s) ∈ O) : ∃ r > 0, ∀ z : ℂ, 0 ≤ z.im → ‖z - s‖ < r → f (pt z) ∈ O := by
  have h1 : ContinuousOn (fun z : ℂ => f (pt z)) {z | 0 ≤ z.im} := hN.chart.1.2.comp OnePoint.continuous_coe.continuousOn fun z hz => N4_5.pt_mem_closure_half hz
  have h2 := h1 (s : ℂ) (by simp)
  obtain ⟨r, hr, h3⟩ := Metric.mem_nhdsWithin_iff.1 (h2 (hO.mem_nhds hs))
  exact ⟨r, hr, fun z hz hzr => h3 ⟨by rw [mem_ball, dist_eq_norm]; exact hzr, hz⟩⟩

/-- A window near a point of the half-plane where the projection is injective. -/
theorem win_near {P : Sph} (hP : P ∈ half) : ∃ V : Window, points V ⊆ H ∧ InjOn (localCoord coneProjection) (points V) ∧ P ∈ onSphere V ∧ IsOpen (onSphere V) ∧
    ∀ q ∈ onSphere V, ∀ q' ∈ onSphere V, coneProjection q = coneProjection q' → q = q' := by
  obtain ⟨P, hP, rfl⟩ := hP
  obtain ⟨r, hr, h1, h2⟩ := Lst.proj_ball hP
  have e : points (win (ball P r)) = ball P r := Lst.win_pts isOpen_ball
  refine ⟨win (ball P r), by rw [e]; exact h1, by rw [e]; exact h2, ⟨P, by rw [e]; exact mem_ball_self hr, rfl⟩, OnePoint.isOpenEmbedding_coe.isOpenMap _ (win _).isOpen, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
  rw [e] at hz hw
  exact congrArg pt (h2 hz hw (congrArg value h))

/-- **The chart is injective near `s`.** -/
theorem rim_inj (hd : d.record p x) (ho : (d.old .right).Simple) (hN : Near p x v y ρ f) (e1 : f (realPt s) = d.lap.start) (hR : Rim d f s δ ν) :
    ∃ r > 0, ∀ z w : ℂ, 0 ≤ z.im → 0 ≤ w.im → ‖z - s‖ < r → ‖w - s‖ < r → f (pt z) = f (pt w) → z = w := by
  obtain ⟨V, -, -, h1, h2, h3⟩ := win_near (lap_half hd hN e1).2
  have ms : s ∈ Ioo (s - δ) (s + δ) := ⟨by linarith [hR.pos], by linarith [hR.pos]⟩
  have hc : ContinuousAt (fun u => (d.old .right).run (ν u)) s :=
    ContinuousAt.comp (f := ν) (g := (d.old .right).run) (N17_2Window.continuous_run _).continuousAt (hR.cont.continuousAt (Ioo_mem_nhds ms.1 ms.2))
  obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff_ball.1 ((hc.eventually (h2.mem_nhds (show (d.old .right).run (ν s) ∈ _ by rw [hR.fin]; exact h1))).and (eventually_mem_set.2 (Ioo_mem_nhds ms.1 ms.2)))
  have hop : IsOpen (f '' half) := hN.chart.1.1.2.1.1
  have key : ∀ z w : ℂ, 0 < z.im → w.im = 0 → f (pt z) ≠ f (pt w) := fun z w hz hw e => by
    have h5 := N77_3Fin.real_front hN.chart.1 w.re
    rw [show realPt w.re = pt w from congrArg pt (Complex.ext (by simp) (by simp [hw])), ← e] at h5
    exact (hop.frontier_eq ▸ h5).2 ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨r, hr, fun z w hz hw hzr hwr e => ?_⟩
  rcases hz.lt_or_eq with a | a <;> rcases hw.lt_or_eq with b | b
  · exact OnePoint.coe_injective (hN.chart.1.1.2.2.1.injOn ⟨z, a, rfl⟩ ⟨w, b, rfl⟩ e)
  · exact absurd e (key z w a b.symm)
  · exact absurd e.symm (key w z b a.symm)
  · have ez : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← a])
    have ew : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← b])
    have mz : z.re ∈ ball s r := by
      rw [ez, ← Complex.ofReal_sub, Complex.norm_real] at hzr; rw [mem_ball, dist_eq_norm]; exact hzr
    have mw : w.re ∈ ball s r := by
      rw [ew, ← Complex.ofReal_sub, Complex.norm_real] at hwr; rw [mem_ball, dist_eq_norm]; exact hwr
    obtain ⟨z1, z2⟩ := h4 _ mz
    obtain ⟨w1, w2⟩ := h4 _ mw
    have h5 : coneProjection (f (realPt z.re)) = coneProjection (f (realPt w.re)) := by
      show coneProjection (f (pt ((z.re : ℝ) : ℂ))) = coneProjection (f (pt ((w.re : ℝ) : ℂ)))
      rw [← ez, ← ew, e]
    rw [hR.old _ z2, hR.old _ w2] at h5
    have h6 := hR.anti.injOn z2 w2 (ho (Ioo_subset_Icc_self (hR.maps z2)) (Ioo_subset_Icc_self (hR.maps w2)) (h3 _ z1 _ w1 h5))
    rw [ez, ew, h6]

/-- **The diameter near `s` has the points just above `0`.** -/
theorem cover (hg : Good p x.1) (hd : d.record p x) (ho : (d.old .right).Simple) (hR : Rim d f s δ ν) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ y ∈ Ioo (0 : ℝ) ε, ∃ u ∈ Ioo (s - r) (s + r), coneProjection (f (realPt u)) = coneProjection (d.embed (realPt y)) := by
  obtain ⟨μ, -, -, m3, m4⟩ := Lst.old_clock hg hd
  set r' := min r δ / 2 with hr'
  have hr0 : 0 < r' := half_pos (lt_min hr hR.pos)
  have hr1 : r' < r := (half_lt_self (lt_min hr hR.pos)).trans_le (min_le_left _ _)
  have hr2 : r' < δ := (half_lt_self (lt_min hr hR.pos)).trans_le (min_le_right _ _)
  have ms : s ∈ Ioo (s - δ) (s + δ) := ⟨by linarith [hR.pos], by linarith [hR.pos]⟩
  have m1 : s - r' ∈ Ioo (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
  have m2 : s + r' ∈ Ioo (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
  have hν : ν s ∈ Ioo (ν (s + r')) (ν (s - r')) := ⟨hR.anti ms m2 (by linarith), hR.anti m1 ms (by linarith)⟩
  have h1 := time_near ho (Ioo_subset_Icc_self (hR.maps ms)) hν
  rw [hR.fin, (lap_start hd).2, show (-1 : ℝ) = 0 - 1 by norm_num] at h1
  have hc : ContinuousAt (fun y : ℝ => d.embed (realPt (y - 1))) 0 := by
    have h2 : Continuous fun y : ℝ => realPt (y - 1) := OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
    exact ((Lst.emb_cont hd).comp_continuous h2 fun y => N72_3Fin.real_cl _).continuousAt
  have h2 := hc.eventually h1
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  refine ⟨min ε 1, lt_min hε one_pos, fun y hy => ?_⟩
  have hy1 : y - 1 ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith [hy.1], by linarith [hy.2.trans_le (min_le_right _ _)]⟩
  have h4 := h3 y (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy.1]; exact hy.2.trans_le (min_le_left _ _)) (μ (y - 1)) (Ioo_subset_Icc_self (m3 hy1)) (m4 _ hy1).symm
  obtain ⟨u, hu, e⟩ := intermediate_value_Ioo' (show s - r' ≤ s + r' by linarith) (hR.cont.mono fun a ha => ⟨m1.1.trans_le ha.1, ha.2.trans_lt m2.2⟩) h4
  refine ⟨u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
  rw [hR.old u ⟨m1.1.trans hu.1, hu.2.trans m2.2⟩, e, ← m4 _ hy1, ← cone_turn hd (y - 1), sub_add_cancel]

end IGBlueprint.Lib.N72_8Fin.Sst
