import IGBlueprint.Lib.N28_2FinPerScene
import IGBlueprint.Lib.N28_2FinPerSpot
import IGBlueprint.Lib.N28_2FinLocal

/-!
# Node 28.2, persistence, piece P8d: two rides on one curve

`exists_common_clock`: two clocks of one curve differ by a change of clock. `out_of_clock`: a passage which follows
another one after a visit at which they arrive together, with equal heights, leaves together with it.
`matched_of_rides`: two passages which ride on one curve in one chart, and arrive together at a visit, leave together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N27_5Fin (regions)
open IGBlueprint.Lib.N28_2Fin (IsPath ratC Fine Track)

namespace IGBlueprint.Lib.N28_2P8

/-- **Two clocks with the same values differ by a change of clock.** -/
theorem exists_common_clock {ρ ρ' : ℝ → ℝ} {τ τ' ω ω' : ℝ} (hτ : τ < τ') (hω : ω < ω') (c1 : ContinuousOn ρ (Icc τ τ'))
    (m1 : StrictMonoOn ρ (Icc τ τ')) (c2 : ContinuousOn ρ' (Icc ω ω')) (m2 : StrictMonoOn ρ' (Icc ω ω'))
    (h0 : ρ τ = ρ' ω) (h1 : ρ τ' = ρ' ω') : ∃ f : ℝ → ℝ, ContinuousOn f (Icc τ τ') ∧ StrictMonoOn f (Icc τ τ') ∧
      f τ = ω ∧ f τ' ≤ ω' ∧ ∀ r ∈ Icc τ τ', ρ' (f r) = ρ r := by
  have hsub : ∀ r ∈ Icc τ τ', ∃ y ∈ Icc ω ω', ((ρ' y : ℝ) : ℂ) = ((ρ r : ℝ) : ℂ) := fun r hr => by
    have h2 : ρ r ∈ Icc (ρ' ω) (ρ' ω') := by
      rw [← h0, ← h1]
      exact ⟨m1.monotoneOn (left_mem_Icc.2 hτ.le) hr hr.1, m1.monotoneOn hr (right_mem_Icc.2 hτ.le) hr.2⟩
    obtain ⟨y, hy, h3⟩ := intermediate_value_Icc hω.le c2 h2
    exact ⟨y, hy, by rw [h3]⟩
  obtain ⟨f, f1, f2, f3, f4, f5⟩ := N28_2Fin.follow_of_subset (α := fun r => ((ρ r : ℝ) : ℂ))
    (β := fun r => ((ρ' r : ℝ) : ℂ)) hτ hω.le (Complex.continuous_ofReal.comp_continuousOn c1)
    (Complex.continuous_ofReal.comp_continuousOn c2) (fun x hx y hy h => m1.injOn hx hy (Complex.ofReal_injective h))
    (fun x hx y hy h => m2.injOn hx hy (Complex.ofReal_injective h)) (by rw [h0]) hsub
  exact ⟨f, f1, f2, f3, f4, fun r hr => Complex.ofReal_injective (f5 r hr)⟩

/-- **Two passages which arrive together and follow each other afterwards leave together.** -/
theorem out_of_clock {k : ℝ} {a c : Passage} (pa : IsPath a) (pc : IsPath c) {s s' v : ℝ} {f : ℝ → ℝ} (hs : s < s')
    (hsI : s ∈ a.I) (hsI' : s' ∈ a.I) (hvI : v ∈ c.I) (hf : ContinuousOn f (Icc s s')) (hm : StrictMonoOn f (Icc s s'))
    (hv : f s = v) (hp : ∀ r ∈ Icc s s', c.pos (f r) = a.pos r) (hfI : ∀ r ∈ Icc s s', f r ∈ c.I)
    (hi : InjOn a.pos (Icc s s')) (hin : a.matchedIn c k s v) : a.matchedOut c k s v := by
  obtain ⟨u, hu, σ, hσ, T⟩ := (N28_2Fin.matchedIn_iff pa pc hsI hvI).1 hin
  -- the two clocks together
  set ρ : ℝ → ℝ := fun r => if r ≤ s then σ r else f r with hρ
  have e1 : EqOn ρ σ (Icc u s) := fun r hr => by simp [hρ, hr.2]
  have e2 : EqOn ρ f (Icc s s') := fun r hr => by
    rcases hr.1.eq_or_lt with rfl | h
    · simp [hρ, hσ, hv]
    · simp [hρ, not_le.2 h]
  have hU : Icc u s ∪ Icc s s' = Icc u s' := Icc_union_Icc_eq_Icc hu.le hs.le
  have hc : ContinuousOn ρ (Icc u s') := by
    rw [← hU]; exact (T.cont.congr e1).union_of_isClosed (hf.congr e2) isClosed_Icc isClosed_Icc
  have hρm : StrictMonoOn ρ (Icc u s') := by
    rw [← hU]
    exact (T.mono.congr e1.symm).union (hm.congr e2.symm) (isGreatest_Icc hu.le) (isLeast_Icc hs.le)
  have hρp : ∀ r ∈ Icc u s', c.pos (ρ r) = a.pos r := fun r hr => by
    rw [← hU] at hr
    rcases hr with hr | hr
    · rw [e1 hr]; exact T.pos r hr
    · rw [e2 hr]; exact hp r hr
  have hρs : ρ s = v := by rw [e1 ⟨hu.le, le_rfl⟩, hσ]
  -- the heights near the visit
  have key := N28_2Fin.hgt_near (k := k) (pa.arc s hsI) (hρs ▸ pc.arc v hvI) hc hρm hρp ⟨hu.le, hs.le⟩ (by
    have h1 := T.hgt s ⟨hu.le, le_rfl⟩
    have h2 : ∃ᶠ z in 𝓝 (s, s), z.1 ∈ Icc u s ∧ z.2 ∈ Icc u s ∧ z.1 < z.2 := by
      refine Metric.nhds_basis_ball.frequently_iff.2 fun ε hε => ?_
      have h3 : 0 < min (ε / 2) (s - u) := lt_min (by linarith) (by linarith)
      refine ⟨(s - min (ε / 2) (s - u), s), ?_, ⟨by linarith [min_le_right (ε / 2) (s - u)], by linarith⟩,
        ⟨hu.le, le_rfl⟩, by simp only; linarith⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      simp only [Real.dist_eq, sub_self, abs_zero]
      refine ⟨?_, hε⟩
      rw [show s - min (ε / 2) (s - u) - s = -min (ε / 2) (s - u) by ring, abs_neg, abs_of_pos h3]
      linarith [min_le_left (ε / 2) (s - u)]
    refine (h2.and_eventually h1).mono fun z hz => ?_
    obtain ⟨⟨h3, h4, h5⟩, h6⟩ := hz
    refine ⟨⟨h3.1, h3.2.trans hs.le⟩, ⟨h4.1, h4.2.trans hs.le⟩, h5, ?_⟩
    rw [e1 h3, e1 h4]; exact h6 h3 h4 h5)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 key
  set w := min s' (s + δ / 2) with hw
  have hsw : s < w := lt_min hs (by linarith)
  have hws : w ≤ s' := min_le_left _ _
  have hI : Icc s w ⊆ Icc s s' := Icc_subset_Icc le_rfl hws
  have hnear : ∀ r ∈ Icc s w, dist r s < δ := fun r hr => by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
    linarith [hr.2, min_le_right s' (s + δ / 2)]
  have T' : Track a c k s w f := by
    refine ⟨hf.mono hI, hm.mono hI, fun r hr => hp r (hI hr), fun x _ => Eventually.of_forall fun z z1 z2 z3 => ?_⟩
    have h3 := hball (y := z) (by rw [Prod.dist_eq]; exact max_lt (hnear _ z1) (hnear _ z2))
      ⟨hu.le.trans z1.1, (hI z1).2⟩ ⟨hu.le.trans z2.1, (hI z2).2⟩ z3
    rwa [e2 (hI z1), e2 (hI z2)] at h3
  have hwm : w ∈ Icc s w := ⟨hsw.le, le_rfl⟩
  have hwI : w ∈ a.I := pa.ord.out hsI hsI' (hI hwm)
  have h1 := T'.agreesOn hsw (pa.contIcc hsI hwI) (pc.contIcc (hfI s ⟨le_rfl, hs.le⟩) (hfI w (hI hwm))) (hi.mono hI)
  have h2 := T'.lt hsw
  rw [hv] at h1 h2
  exact ⟨w, hwI, f w, hfI w (hI hwm), hsw, h2, h1⟩

/-- **Two rides on one curve.** -/
theorem matched_of_rides {k : ℝ} {a c : Passage} (pa : IsPath a) (pc : IsPath c) {N : Nest} (hN : N.valid) {χ : ℂ → ℂ}
    (hχ : InjOn χ (closure (points N.outer.inside))) {d : Curve} {τ τ' ω ω' s s' v : ℝ} (h1 : Rides N χ d a.pos τ τ')
    (h2 : Rides N χ d c.pos ω ω') (hω : Icc ω ω' ⊆ c.I) (hτ : τ ≤ s) (hs : s < s') (hI : Icc τ s' ⊆ a.I)
    (hi : InjOn a.pos (Icc τ s')) (hc : ∀ r ∈ Icc τ s', ∃ w ∈ closure (points N.inner.inside),
      w ∉ value '' N.inner.edge.trace ∧ a.pos r = χ w) (hv : ω ≤ v) (hvI : v ∈ c.I) (hci : InjOn c.pos (Icc ω v))
    (he : a.pos s = c.pos v) (hm : a.matchedIn c k s v) : a.matchedOut c k s v := by
  obtain ⟨hlt, ⟨ρ, c1, m1, z1, o1, p1⟩, hin, hlast⟩ := h1
  obtain ⟨hlt', ⟨ρ', c2, m2, z2, o2, p2⟩, -, -⟩ := h2
  -- the first ride does not stop before `s'`
  have hsτ : s' < τ' := by
    by_contra hcon
    obtain ⟨w, hw, hw', h3⟩ := hc τ' ⟨hlt.le, not_lt.1 hcon⟩
    have h4 := p1 τ' ⟨hlt.le, le_rfl⟩
    rw [o1] at h4
    refine hw' ⟨d.run 1, hlast, ?_⟩
    exact hχ (inner_sub_outer hN (hin 1 ⟨zero_le_one, le_rfl⟩)) (inner_sub_outer hN hw) (h4.symm.trans h3)
  obtain ⟨f, f1, f2, f3, f4, f5⟩ := exists_common_clock hlt hlt' c1 m1 c2 m2 (z1.trans z2.symm) (o1.trans o2.symm)
  have hmem : ∀ r ∈ Icc τ τ', f r ∈ Icc ω ω' := fun r hr =>
    ⟨f3 ▸ f2.monotoneOn ⟨le_rfl, hlt.le⟩ hr hr.1, (f2.monotoneOn hr ⟨hlt.le, le_rfl⟩ hr.2).trans f4⟩
  have hpos : ∀ r ∈ Icc τ τ', c.pos (f r) = a.pos r := fun r hr => by
    rw [p2 _ (hmem r hr), f5 r hr, p1 r hr]
  have hsub : Icc s s' ⊆ Icc τ τ' := Icc_subset_Icc hτ hsτ.le
  have hsm : s ∈ Icc τ τ' := hsub ⟨le_rfl, hs.le⟩
  -- the visit `v` is the time of the common clock
  have hfs : f s = v := by
    rcases le_or_gt (f s) v with h | h
    · exact hci ⟨(hmem s hsm).1, h⟩ ⟨hv, le_rfl⟩ ((hpos s hsm).trans he)
    · obtain ⟨r, hr, h3⟩ := intermediate_value_Icc hτ (f1.mono (Icc_subset_Icc le_rfl hsm.2))
        (show v ∈ Icc (f τ) (f s) from ⟨f3 ▸ hv, h.le⟩)
      have h4 : a.pos r = a.pos s := by
        rw [← hpos r ⟨hr.1, hr.2.trans hsm.2⟩, h3, he]
      have h5 := hi ⟨hr.1, hr.2.trans hs.le⟩ ⟨hτ, hs.le⟩ h4
      rw [← h3, h5] at h
      exact absurd h (lt_irrefl _)
  exact out_of_clock pa pc hs (hI ⟨hτ, hs.le⟩) (hI ⟨hτ.trans hs.le, le_rfl⟩) hvI (f1.mono hsub) (f2.mono hsub) hfs
    (fun r hr => hpos r (hsub hr)) (fun r hr => hω (hmem r (hsub hr))) (hi.mono (Icc_subset_Icc hτ le_rfl)) hm

end IGBlueprint.Lib.N28_2P8
