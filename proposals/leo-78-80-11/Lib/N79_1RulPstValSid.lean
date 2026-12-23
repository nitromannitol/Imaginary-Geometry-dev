import IGBlueprint.Lib.N79_1RulPstValHlf
import IGBlueprint.Lib.N79_1RulPstTop

/-!
# `ValueStep`: a chart on one side of the moving line, inside a disk

`sec_symm`: the secant argument is symmetric. `side_chart`: for a real point `x` between the edges and off the tip, the hydrodynamic inverse followed by
the chart of the disk is a chart on one side of the moving line (`Shore`), and the turns of the disk and of the path give a turn which fits (`Fit`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1RulPstVal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N79_1Rul
open IGBlueprint.Lib.N79_1RulMov IGBlueprint.Lib.N79_1RulPst
open IGBlueprint.Lib.N79_1Rul.Rai (look Fit)

/-- **The secant argument is symmetric.** -/
theorem sec_symm {F : ℂ → ℂ} {Λ : ℂ × ℂ → ℝ} (hΛ : SecArg F Λ) {p : ℂ × ℂ} (hp : p ∈ Tq F) : Λ p = Λ p.swap := by
  have hsw : ∀ p ∈ Tq F, p.swap ∈ Tq F := by
    rintro p (h1 | h1)
    · exact Or.inl ⟨h1.2, h1.1⟩
    · exact Or.inr ⟨h1.2.1, h1.1, h1.2.2.symm⟩
  have hds : ∀ p : ℂ × ℂ, dslope F p.swap.1 p.swap.2 = dslope F p.1 p.2 := fun p => by
    by_cases h1 : p.2 = p.1
    · show dslope F p.2 p.1 = _
      rw [h1]
    · rw [dslope_of_ne _ h1, dslope_of_ne _ (show p.swap.2 ≠ p.swap.1 from fun h2 => h1 h2.symm)]
      exact slope_comm _ _ _
  have hc2 : ContinuousOn (fun p => Λ p.swap) (Tq F) := hΛ.cont.comp continuous_swap.continuousOn hsw
  have hHH : IsPreconnected (H ×ˢ H : Set (ℂ × ℂ)) := (N29_7Fin.convex_H.prod N29_7Fin.convex_H).isPreconnected
  have hsub : (H ×ˢ H : Set (ℂ × ℂ)) ⊆ Tq F := fun _ => Or.inl
  obtain ⟨j, hj⟩ := N29_7Fin.arg_const hHH (hΛ.cont.mono hsub) (hc2.mono hsub) (z := fun p => dslope F p.1 p.2)
    (fun p hp => hΛ.arg p (hsub hp)) fun p hp => by rw [← hds p]; exact hΛ.arg _ (hsw p (hsub hp))
  have hI : ((Complex.I, Complex.I) : ℂ × ℂ) ∈ (H ×ˢ H : Set (ℂ × ℂ)) := ⟨show 0 < Complex.I.im by simp, show 0 < Complex.I.im by simp⟩
  have h0 : ((j : ℝ) * (2 * π)) = 0 := by have := hj _ hI; simp only [Prod.swap_prod_mk] at this; linarith
  have key : EqOn Λ (fun p => Λ p.swap) (H ×ˢ H) := fun p hp => by rw [hj p hp, h0, add_zero]
  have hcl : Tq F ⊆ closure (H ×ˢ H) := by
    rintro p (h1 | h1)
    · exact subset_closure h1
    · rw [closure_prod_eq]; exact ⟨N29_7Fin.H_mem_closure h1.1, N29_7Fin.H_mem_closure h1.2.1⟩
  have hne : (𝓝[H ×ˢ H] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl hp)
  refine tendsto_nhds_unique (((hΛ.cont p hp).mono hsub).tendsto) ((((hc2 p hp).mono hsub).tendsto).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with q hq using (key hq).symm

theorem closure_im {z : ℂ} (hz : z ∈ closure H) : 0 ≤ z.im :=
  closure_minimal (fun _ (h : 0 < Complex.im _) => h.le) (isClosed_le continuous_const Complex.continuous_im) hz

/-- The chart of a disk is continuous on the closed half-plane, if the disk is bounded. -/
theorem chart_contOn {D : Chamber} (hD : D.marked) (hp : pole ∉ closure D.U) :
    ContinuousOn (localCoord D.chart) (closure H) ∧ InjOn (localCoord D.chart) (closure H) ∧
      ∀ z ∈ closure H, pt (localCoord D.chart z) = D.chart (pt z) := by
  have hcl : ∀ z ∈ closure H, 0 ≤ z.im := fun z hz => closure_im hz
  have hm : ∀ z ∈ closure H, pt z ∈ closure half := fun z hz => N59_2Fin.pt_mem_closure (hcl z hz)
  have hne : ∀ z ∈ closure H, D.chart (pt z) ≠ pole := fun z hz h => hp (h ▸ chart_image hD ⟨_, hm z hz, rfl⟩)
  have hv : ∀ z ∈ closure H, pt (localCoord D.chart z) = D.chart (pt z) := fun z hz => by
    show pt (value (D.chart (pt z))) = _
    obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 (hne z hz)
    rw [← hu]; rfl
  refine ⟨?_, fun z hz y hy h => ?_, hv⟩
  · have h1 : ContinuousOn (fun z : ℂ => D.chart (pt z)) (closure H) := (chart_cont hD).comp OnePoint.continuous_coe.continuousOn hm
    have h2 : ContinuousOn (fun z : ℂ => pt (localCoord D.chart z)) (closure H) := h1.congr hv
    exact fun z hz => OnePoint.isOpenEmbedding_coe.isInducing.continuousWithinAt_iff.2 (h2 z hz)
  · exact OnePoint.coe_injective (chart_inj hD (hm z hz) (hm y hy) ((hv z hz).symm.trans ((congrArg pt h).trans (hv y hy))))

/-- The real points of the side `e` of the tip. -/
def bankSet (X : HalfPath) (t : ℝ≥0) (W : ℝ) (e : Side) : Set ℝ := e.select (Ioo (X.edge .left t) W) (Ioo W (X.edge .right t))

/-- The times of the points of one bank. -/
theorem bank_times (hO : PathOrder) {X : HalfPath} {t : ℝ≥0} {d : ℝ≥0 → ℝ} (ha : X.valid) (hi : Function.Injective X.η) (hd : X.driven d) (ht : 0 < t)
    (e : Side) : ∃ θ : ℝ → ℝ≥0, (∀ y ∈ bankSet X t (d t) e, θ y ∈ Ioo 0 t ∧ Fi X t y = X.η (θ y)) ∧
      ∀ y ∈ bankSet X t (d t) e, ∀ y' ∈ bankSet X t (d t) e, y < y' → e.select (θ y < θ y') (θ y' < θ y) := by
  obtain ⟨h1, h2⟩ := hO X d t ha hi hd ht
  have hm := driven_mem ha hi hd t
  have hsub : ∀ y ∈ bankSet X t (d t) e, y ∈ Ioo (X.edge .left t) (X.edge .right t) ∧ y ≠ d t := fun y hy => by
    cases e
    · exact ⟨⟨hy.1, hy.2.trans_le hm.2⟩, hy.2.ne⟩
    · exact ⟨⟨hm.1.trans_lt hy.1, hy.2⟩, hy.1.ne'⟩
  have h3 : ∀ y : ℝ, ∃ s : ℝ≥0, y ∈ bankSet X t (d t) e → s ∈ Ioo 0 t ∧ Fi X t y = X.η s := fun y => by
    by_cases hy : y ∈ bankSet X t (d t) e
    · obtain ⟨s, h4, h5⟩ := h1 y (hsub y hy).1 (hsub y hy).2
      exact ⟨s, fun _ => ⟨h4, h5⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose θ hθ using h3
  refine ⟨θ, hθ, fun y hy y' hy' hlt => ?_⟩
  have h4 := h2 y y' (hsub y hy).1.1 hlt (hsub y' hy').1.2 _ (hθ y hy).1 _ (hθ y' hy').1 (hθ y hy).2 (hθ y' hy').2
  cases e
  · exact h4.1 hy'.2
  · exact h4.2 hy.1

/-- The chart on one side of the moving line. -/
def sideMap (D : Chamber) (X : HalfPath) (t : ℝ≥0) (x : ℝ) (w : ℂ) : ℂ := localCoord D.chart (Fi X t (x + w))

theorem shift_im (x : ℝ) (w : ℂ) : ((x : ℂ) + w).im = w.im := by simp

theorem half_closure {r : ℝ} {w : ℂ} (hw : w ∈ closure (halfDisk r)) : 0 ≤ w.im ∧ ‖w‖ ≤ r := by
  have h1 : closure (halfDisk r) ⊆ {w : ℂ | 0 ≤ w.im} ∩ closedBall 0 r := by
    refine closure_minimal (fun z hz => ⟨le_of_lt (show 0 < z.im from hz.1), ball_subset_closedBall hz.2⟩) ?_
    exact (isClosed_le continuous_const Complex.continuous_im).inter isClosed_closedBall
  exact ⟨(h1 hw).1, mem_closedBall_zero_iff.1 (h1 hw).2⟩

/-- All what is given at one stop, for one disk and one path. -/
structure Site (I : AnnularCut) (A L C : Curve) (D : Chamber) (X : HalfPath) (t : ℝ≥0) (u : ℝ) (d : ℝ≥0 → ℝ) (σ : ℝ≥0 → ℝ) : Prop where
  marked : D.marked
  away : pole ∉ closure D.U
  strip : MapsTo (localCoord D.chart) H I.openStrip
  diff : DifferentiableOn ℂ (localCoord D.chart) H
  valid : X.valid
  inj : Function.Injective X.η
  driven : X.driven d
  pos : 0 < t
  simple : L.Simple
  fin : ∀ s ∈ Icc (0 : ℝ) 1, pt (value (L.run s)) = L.run s
  le : u ≤ 1
  placed : Placed L D X t u σ
  inside : ∀ z ∈ X.exterior t, place I D z ∈ points (offTwo I A C)

namespace Site

variable {I : AnnularCut} {A L C : Curve} {D : Chamber} {X : HalfPath} {t : ℝ≥0} {u : ℝ} {d : ℝ≥0 → ℝ} {σ : ℝ≥0 → ℝ} (Z : Site I A L C D X t u d σ)
include Z

theorem Fi_cl {y : ℂ} (hy : 0 ≤ y.im) : Fi X t y ∈ closure H := by
  have h1 := (Fi_nearId Z.valid t).cont y hy
  have : (𝓝[H] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (N29_7Fin.H_mem_closure hy)
  refine mem_closure_of_tendsto (b := 𝓝[H] y) (h1.mono fun v (hv : v ∈ H) => le_of_lt (show 0 < v.im from hv)).tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with v hv using ((Fi_conf Z.valid t).2.mapsTo hv).1

/-- The place on the line of a point of a bank. -/
theorem at_bank {θ : ℝ → ℝ≥0} {e : Side} (hθ : ∀ y ∈ bankSet X t (d t) e, θ y ∈ Ioo 0 t ∧ Fi X t y = X.η (θ y)) {y : ℝ}
    (hy : y ∈ bankSet X t (d t) e) : localCoord D.chart (Fi X t y) = value (L.run (σ (θ y))) := by
  rw [(Z.placed.1 _ (hθ y hy).1).2, (hθ y hy).2]; rfl

theorem place_eq {θ : ℝ → ℝ≥0} {e : Side} (hθ : ∀ y ∈ bankSet X t (d t) e, θ y ∈ Ioo 0 t ∧ Fi X t y = X.η (θ y)) {y : ℝ}
    (hy : y ∈ bankSet X t (d t) e) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (h : localCoord D.chart (Fi X t y) = value (L.run s)) : s = σ (θ y) := by
  have h1 := (Z.placed.1 _ (hθ y hy).1).1
  have h2 : σ (θ y) ∈ Icc (0 : ℝ) 1 := ⟨h1.1.le, h1.2.le.trans Z.le⟩
  rw [Z.at_bank hθ hy] at h
  have h3 := (Z.fin _ h2).symm.trans ((congrArg pt h).trans (Z.fin s ⟨hs.1.le, hs.2.le⟩))
  exact (Z.simple h2 ⟨hs.1.le, hs.2.le⟩ h3).symm

/-- **The chart is a chart on one side of the line.** -/
theorem shore {θ : ℝ → ℝ≥0} {e : Side} (hθ : ∀ y ∈ bankSet X t (d t) e, θ y ∈ Ioo 0 t ∧ Fi X t y = X.η (θ y))
    (hθm : ∀ y ∈ bankSet X t (d t) e, ∀ y' ∈ bankSet X t (d t) e, y < y' → e.select (θ y < θ y') (θ y' < θ y))
    {x r : ℝ} (hr : 0 < r) (hx : ∀ w ∈ Icc (-r) r, x + w ∈ bankSet X t (d t) e) : Shore L (clearTwo I A C) e u r (sideMap D X t x) := by
  obtain ⟨c1, c2, c3⟩ := chart_contOn Z.marked Z.away
  have hF := Fi_nearId Z.valid t
  have him : ∀ w ∈ closure (halfDisk r), 0 ≤ ((x : ℂ) + w).im := fun w hw => by rw [shift_im]; exact (half_closure hw).1
  have hH : ∀ w ∈ halfDisk r, (x : ℂ) + w ∈ H := fun w hw => by
    show 0 < ((x : ℂ) + w).im
    rw [shift_im]; exact hw.1
  have hreal : ∀ w ∈ closure (halfDisk r), w.im = 0 → w.re ∈ Icc (-r) r ∧ (x : ℂ) + w = ((x + w.re : ℝ) : ℂ) := fun w hw h0 => by
    refine ⟨abs_le.1 ((Complex.abs_re_le_norm w).trans (half_closure hw).2), Complex.ext (by simp) (by simp [h0])⟩
  have hsig : ∀ y ∈ bankSet X t (d t) e, σ (θ y) ∈ Ioo 0 u := fun y hy => (Z.placed.1 _ (hθ y hy).1).1
  have hinj : ∀ y ∈ bankSet X t (d t) e, ∀ y' ∈ bankSet X t (d t) e, Fi X t y = Fi X t y' → y = y' := fun y hy y' hy' h => by
    rw [(hθ y hy).2, (hθ y' hy').2] at h
    have h1 := Z.inj h
    rcases lt_trichotomy y y' with h2 | h2 | h2
    · have h3 := hθm y hy y' hy' h2
      rw [h1] at h3; cases e <;> exact absurd h3 (lt_irrefl _)
    · exact h2
    · have h3 := hθm y' hy' y hy h2
      rw [h1] at h3; cases e <;> exact absurd h3 (lt_irrefl _)
  refine ⟨hr, ?_, fun w hw v hv h => ?_, ?_, fun w hw => ?_, fun w hw => ?_, fun w hw v hv hlt s hs s' hs' h1 h2 => ?_⟩
  · exact c1.comp (hF.cont.comp (continuous_const.add continuous_id).continuousOn him) fun w hw => Z.Fi_cl (him w hw)
  · have h1 : Fi X t (x + w) = Fi X t (x + v) := c2 (Z.Fi_cl (him w hw)) (Z.Fi_cl (him v hv)) h
    have h2 : (x : ℂ) + w = x + v := by
      rcases (half_closure hw).1.eq_or_lt with a | a <;> rcases (half_closure hv).1.eq_or_lt with b | b
      · obtain ⟨a1, a2⟩ := hreal w hw a.symm
        obtain ⟨b1, b2⟩ := hreal v hv b.symm
        rw [a2, b2] at h1 ⊢
        rw [hinj _ (hx _ a1) _ (hx _ b1) h1]
      · obtain ⟨a1, a2⟩ := hreal w hw a.symm
        refine absurd ?_ (Fi_bdry Z.valid (t := t) (x + w.re)).2.1
        rw [← a2, h1]
        exact (Fi_conf Z.valid t).2.mapsTo (show 0 < ((x : ℂ) + v).im by rw [shift_im]; exact b)
      · obtain ⟨b1, b2⟩ := hreal v hv b.symm
        refine absurd ?_ (Fi_bdry Z.valid (t := t) (x + v.re)).2.1
        rw [← b2, ← h1]
        exact (Fi_conf Z.valid t).2.mapsTo (show 0 < ((x : ℂ) + w).im by rw [shift_im]; exact a)
      · exact (Fi_conf Z.valid t).2.injOn (show 0 < ((x : ℂ) + w).im by rw [shift_im]; exact a)
          (show 0 < ((x : ℂ) + v).im by rw [shift_im]; exact b) h1
    exact add_left_cancel h2
  · refine Z.diff.comp ((Fi_conf Z.valid t).1.comp (differentiableOn_const _ |>.add differentiableOn_id) hH) fun w hw => ?_
    exact ((Fi_conf Z.valid t).2.mapsTo (hH w hw)).1
  · have h1 := (Fi_conf Z.valid t).2.mapsTo (hH w hw)
    refine ⟨Z.strip h1.1, ?_⟩
    exact Z.inside _ (by rw [ext_eq Z.valid]; exact h1)
  · refine ⟨σ (θ (x + w)), hsig _ (hx w hw), ?_⟩
    unfold sideMap
    rw [← Complex.ofReal_add]
    exact Z.at_bank hθ (hx w hw)
  · unfold sideMap at h1 h2
    rw [← Complex.ofReal_add] at h1 h2
    rw [Z.place_eq hθ (hx w hw) hs h1, Z.place_eq hθ (hx v hv) hs' h2]
    have h3 := hθm _ (hx w hw) _ (hx v hv) (add_lt_add_right hlt x)
    cases e
    · exact Z.placed.2 (hθ _ (hx w hw)).1 (hθ _ (hx v hv)).1 h3
    · exact Z.placed.2 (hθ _ (hx v hv)).1 (hθ _ (hx w hw)).1 h3

/-- **The turn fits.** `T` is the turn of the chart of the disk, `Λ` the turn of the hydrodynamic inverse. -/
theorem fit {θ : ℝ → ℝ≥0} {e : Side} (hθ : ∀ y ∈ bankSet X t (d t) e, θ y ∈ Ioo 0 t ∧ Fi X t y = X.η (θ y))
    (hθm : ∀ y ∈ bankSet X t (d t) e, ∀ y' ∈ bankSet X t (d t) e, y < y' → e.select (θ y < θ y') (θ y' < θ y))
    {x r : ℝ} (hr : 0 < r) (hx : ∀ w ∈ Icc (-r) r, x + w ∈ bankSet X t (d t) e)
    {T : ℂ → ℂ → ℝ} {a : ℂ → ℝ} (hT : PairLift (closure H) (localCoord D.chart) T)
    (hTa : ∀ z ∈ H, Tendsto (Function.uncurry T) (𝓝[{w | w.1 ≠ w.2}] (z,z)) (𝓝 (a z))) {S : ℝ≥0 → ℝ≥0 → ℝ}
    (hS : ∀ s ∈ Ioo 0 t, ∀ v ∈ Ioo 0 t, s < v → logSecants univ (I.extendedLine L).pos (σ s) (σ v) = T (X.η s) (X.η v) + S s v)
    {Λ : ℂ × ℂ → ℝ} (hΛ : SecArg (Fi X t) Λ) (hP : ∀ (y y' : ℝ) (s v : ℝ≥0), s < v → v ≤ t → Fi X t y = X.η s → Fi X t y' = X.η v →
      Λ ((y : ℂ), (y' : ℂ)) = S s v - ((y' : ℂ) - y).arg) :
    Fit I L e r (sideMap D X t x) (fun z w => T (Fi X t (x + z)) (Fi X t (x + w)) + Λ ((x : ℂ) + z, (x : ℂ) + w))
      fun w => a (Fi X t (x + w)) - N29_8Fin.al X t (x + w) := by
  have hsh := Z.shore hθ hθm hr hx
  have hF := Fi_nearId Z.valid t
  have him : ∀ w ∈ closure (halfDisk r), 0 ≤ ((x : ℂ) + w).im := fun w hw => by rw [shift_im]; exact (half_closure hw).1
  have hcl : ∀ w ∈ closure (halfDisk r), Fi X t (x + w) ∈ closure H := fun w hw => Z.Fi_cl (him w hw)
  have hne : ∀ z ∈ closure (halfDisk r), ∀ w ∈ closure (halfDisk r), z ≠ w → Fi X t (x + z) ≠ Fi X t (x + w) := fun z hz w hw h h1 =>
    h (hsh.2.2.1 hz hw (congrArg (localCoord D.chart) h1))
  have hTq : ∀ z ∈ closure (halfDisk r), ∀ w ∈ closure (halfDisk r), z ≠ w → ((x : ℂ) + z, (x : ℂ) + w) ∈ Tq (Fi X t) := fun z hz w hw h =>
    Or.inr ⟨him z hz, him w hw, hne z hz w hw h⟩
  have hFc : ContinuousOn (fun w : ℂ => Fi X t (x + w)) (closure (halfDisk r)) :=
    hF.cont.comp (continuous_const.add continuous_id).continuousOn him
  refine ⟨⟨?_, fun z hz w hw h => ⟨?_, ?_⟩⟩, fun z hz => ?_, fun y hy y' hy' s hs s' hs' h1 h2 hlt => ?_⟩
  · refine ContinuousOn.add ?_ ?_
    · have h1 : ContinuousOn (fun q : ℂ × ℂ => (Fi X t (x + q.1), Fi X t (x + q.2)))
          {q : ℂ × ℂ | q.1 ∈ closure (halfDisk r) ∧ q.2 ∈ closure (halfDisk r) ∧ q.1 ≠ q.2} :=
        (hFc.comp continuousOn_fst fun q hq => hq.1).prodMk (hFc.comp continuousOn_snd fun q hq => hq.2.1)
      exact hT.1.comp h1 fun q hq => ⟨hcl _ hq.1, hcl _ hq.2.1, hne _ hq.1 _ hq.2.1 hq.2.2⟩
    · exact hΛ.cont.comp (f := fun q : ℂ × ℂ => ((x : ℂ) + q.1, (x : ℂ) + q.2)) (by fun_prop) fun q hq => hTq _ hq.1 _ hq.2.1 hq.2.2
  · have h1 := (hT.2 _ (hcl z hz) _ (hcl w hw) (hne z hz w hw h)).1
    have h2 := hΛ.arg _ (hTq z hz w hw h)
    have h3 : (x : ℂ) + w ≠ x + z := fun h4 => h (add_left_cancel h4).symm
    rw [show dslope (Fi X t) ((x : ℂ) + z, (x : ℂ) + w).1 ((x : ℂ) + z, (x : ℂ) + w).2 = (Fi X t (x + w) - Fi X t (x + z)) / (w - z) by
      rw [dslope_of_ne _ h3, slope_def_field]; congr 1; ring] at h2
    have h4 := N4_1.argOf_mul' h1 h2
    have h5 : Fi X t (x + w) - Fi X t (x + z) ≠ 0 := sub_ne_zero.2 (hne z hz w hw h).symm
    rw [show (sideMap D X t x w - sideMap D X t x z) / (w - z) = (localCoord D.chart (Fi X t (x + w)) - localCoord D.chart (Fi X t (x + z))) /
      (Fi X t (x + w) - Fi X t (x + z)) * ((Fi X t (x + w) - Fi X t (x + z)) / (w - z)) by
        unfold sideMap; rw [div_mul_div_cancel₀ h5]]
    exact h4
  · show T _ _ + Λ _ = T _ _ + Λ _
    rw [(hT.2 _ (hcl z hz) _ (hcl w hw) (hne z hz w hw h)).2, sec_symm hΛ (hTq z hz w hw h)]; rfl
  · have hzH : (x : ℂ) + z ∈ H := by show 0 < ((x : ℂ) + z).im; rw [shift_im]; exact hz.1
    have hFz := ((Fi_conf Z.valid t).2.mapsTo hzH).1
    have hcz : ContinuousAt (fun w : ℂ => Fi X t (x + w)) z :=
      ContinuousAt.comp (g := Fi X t) (f := fun w : ℂ => (x : ℂ) + w) ((Fi_conf Z.valid t).1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hzH)).continuousAt
        (continuous_const.add continuous_id).continuousAt
    have hhd : ∀ᶠ w in 𝓝[≠] z, w ∈ halfDisk r := nhdsWithin_le_nhds ((QuantumZipper.isOpen_H.inter isOpen_ball).mem_nhds hz)
    have h1 : Tendsto (fun w => T (Fi X t (x + z)) (Fi X t (x + w))) (𝓝[≠] z) (𝓝 (a (Fi X t (x + z)))) := by
      refine (hTa _ hFz).comp (tendsto_nhdsWithin_iff.2 ⟨(tendsto_const_nhds.prodMk_nhds hcz.tendsto).mono_left nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [hhd, self_mem_nhdsWithin] with w hw h2
      exact hne z (subset_closure hz) w (subset_closure hw) (Ne.symm h2)
    have h2 : Tendsto (fun w => Λ ((x : ℂ) + z, (x : ℂ) + w)) (𝓝[≠] z) (𝓝 (Λ ((x : ℂ) + z, (x : ℂ) + z))) := by
      have h3 : ContinuousAt Λ ((x : ℂ) + z, (x : ℂ) + z) :=
        (hΛ.cont _ (Or.inl ⟨hzH, hzH⟩)).continuousAt (mem_of_superset ((QuantumZipper.isOpen_H.prod QuantumZipper.isOpen_H).mem_nhds ⟨hzH, hzH⟩)
          fun _ => Or.inl)
      exact (ContinuousAt.comp (g := Λ) (f := fun w : ℂ => ((x : ℂ) + z, (x : ℂ) + w)) h3 (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
    have h3 := h1.add h2
    rw [al_sec Z.valid hΛ hzH, ← sub_eq_add_neg] at h3
    exact h3
  · unfold sideMap at h1 h2
    rw [← Complex.ofReal_add] at h1 h2
    have e1 := Z.place_eq hθ (hx y hy) hs h1
    have e2 := Z.place_eq hθ (hx y' hy') hs' h2
    have k1 := hθ _ (hx y hy)
    have k2 := hθ _ (hx y' hy')
    have hlt' : θ (x + y) < θ (x + y') := by
      by_contra h3
      rcases (not_lt.1 h3).eq_or_lt with h4 | h4
      · rw [e1, e2, h4] at hlt; exact lt_irrefl _ hlt
      · have := Z.placed.2 k2.1 k1.1 h4
        rw [e1, e2] at hlt; exact lt_asymm hlt this
    have h4 := hP (x + y) (x + y') _ _ hlt' k2.1.2.le k1.2 k2.2
    rw [e1, e2, hS _ k1.1 _ k2.1 hlt']
    show _ = T (Fi X t (x + (y : ℂ))) (Fi X t (x + (y' : ℂ))) + Λ ((x : ℂ) + (y : ℂ), (x : ℂ) + (y' : ℂ)) + e.select 0 π
    rw [← Complex.ofReal_add, ← Complex.ofReal_add, h4, k1.2, k2.2]
    have h5 : (((x + y' : ℝ) : ℂ) - ((x + y : ℝ) : ℂ)).arg = e.select 0 π := by
      rw [← Complex.ofReal_sub]
      have hyy : y ≠ y' := fun h => by rw [h] at hlt'; exact lt_irrefl _ hlt'
      cases e
      · have h6 : y < y' := by
          by_contra h7
          exact lt_asymm hlt' (hθm _ (hx y' hy') _ (hx y hy) (add_lt_add_right (lt_of_le_of_ne (not_lt.1 h7) hyy.symm) x))
        exact Complex.arg_ofReal_of_nonneg (by linarith)
      · have h6 : y' < y := by
          by_contra h7
          exact lt_asymm hlt' (hθm _ (hx y hy) _ (hx y' hy') (add_lt_add_right (lt_of_le_of_ne (not_lt.1 h7) hyy) x))
        exact Complex.arg_ofReal_of_neg (by linarith)
    rw [h5]; ring

end Site

end IGBlueprint.Lib.N79_1RulPstVal
