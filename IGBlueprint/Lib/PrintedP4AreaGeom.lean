/-
Geometry for the area rate of a curve that generates the hulls of a Loewner chain up to filling:
a point which the curve comes within distance `r` of has conformal radius of order at most `r` at
some time at which it is not yet swallowed.
-/
import IGBlueprint.Lib.PrintedP4ConeBoundary
import IGBlueprint.Lib.N4_5ZA
import QuantumZipper.Proofs.RS.OnePointFinalKoebe

noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.AreaRate

open QuantumZipper QuantumZipper.RS InteractingSLE

/-- Koebe's quarter theorem for the forward map: the conformal radius at `w` is at most a
constant times the distance from `w` to any point outside the complement of the hull. -/
theorem koebe_logCR_le_dist_of_notMem {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {s : ℝ}
    (hs : 0 ≤ s) {w q : ℂ} (hw : w ∈ QuantumZipper.H \ fwdHull W s) (hq : q ∉ QuantumZipper.H \
        fwdHull W s) :
    CA.Koebe.koebeCovConst * Real.exp (QuantumZipper.FwdClock.fwdLogCR W s w) ≤ dist w q := by
  have hgz : fwdMap W s w ∈ QuantumZipper.H := FwdHolo.mapsTo_fwdMap hW hs hw
  have hfg : fwdMapInv W s (fwdMap W s w) = w := fwdMapInv_fwdMap hW hW0 hs hw
  have hg := FwdHolo.hasDerivAt_fwdMap hW hs hw
  have hf : HasDerivAt (fwdMapInv W s) (deriv (fwdMapInv W s) (fwdMap W s w)) (fwdMap W s w) :=
    (differentiableAt_fwdMapInv hW hW0 hs hgz).hasDerivAt
  have hopen : IsOpen (QuantumZipper.H \ fwdHull W s) := FwdHolo.isOpen_compl_fwdHull hW hs
  have hcomp : HasDerivAt (fwdMapInv W s ∘ fwdMap W s)
      (deriv (fwdMapInv W s) (fwdMap W s w) * Complex.exp (logDerivFwd W s w)) w :=
    hf.comp w hg
  have hid : HasDerivAt (fwdMapInv W s ∘ fwdMap W s) 1 w := by
    refine (hasDerivAt_id w).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hw] with v hv
    exact fwdMapInv_fwdMap hW hW0 hs hv
  have hprod := hcomp.unique hid
  have hnorm : ‖deriv (fwdMapInv W s) (fwdMap W s w)‖ = Real.exp (-(logDerivFwd W s w).re) := by
    have h1 := congrArg norm hprod
    rw [norm_mul, Complex.norm_exp, norm_one] at h1
    rw [Real.exp_neg]; exact eq_inv_of_mul_eq_one_left h1
  have hK := CA.Koebe.infDist_compl_image_ge (differentiableOn_fwdMapInv hW hW0 hs)
    (injOn_fwdMapInv hW hW0 hs) (z := fwdMap W s w) hgz
  have himg : fwdMapInv W s '' {z : ℂ | 0 < z.im} = QuantumZipper.H \ fwdHull W s :=
    image_fwdMapInv_H hW hW0 hs
  rw [hfg, himg, hnorm] at hK
  have hexp : Real.exp (QuantumZipper.FwdClock.fwdLogCR W s w)
      = (fwdMap W s w).im * Real.exp (-(logDerivFwd W s w).re) := by
    rw [QuantumZipper.FwdClock.fwdLogCR, Real.exp_sub, Real.exp_log hgz, Real.exp_neg,
        div_eq_mul_inv]
  rw [hexp, ← mul_assoc]
  exact hK.trans (infDist_le_dist_of_mem (show q ∈ (QuantumZipper.H \ fwdHull W s)ᶜ from hq))

section Curve

variable {W : ℝ → ℝ} {γ : ℝ≥0 → ℂ} {T : ℝ≥0}

/-- The curve keeps the hulls growing: if after time `v` it only visits the hull of time `v` and
the closed lower half plane until time `u`, then `u = v`. -/
theorem eq_of_stays (hW : Continuous W) (hγ : ContinuousOn γ (Iic T))
    (hfill : ∀ s : ℝ≥0, s ≤ T → IsFilling (fwdHull W s) (γ '' Icc 0 s))
    {v u : ℝ≥0} (hvu : v ≤ u) (hu : u ≤ T)
    (h : ∀ t ∈ Ioc v u, γ t ∈ fwdHull W v ∨ (γ t).im ≤ 0) : u = v := by
  have hv : v ≤ T := hvu.trans hu
  have hbdd : IsBounded (γ '' Icc 0 u) :=
    (isCompact_Icc.image_of_continuousOn (hγ.mono fun t ht => ht.2.trans hu)).isBounded
  obtain ⟨⟨z₀, -, hC⟩, hCu⟩ := hfill v hv
  have hsub : QuantumZipper.H \ fwdHull W v ⊆ QuantumZipper.H \ (γ '' Icc 0 v) := by
    rw [← hC]; exact connectedComponentIn_subset _ _
  have hpre : IsPreconnected (QuantumZipper.H \ fwdHull W v) := by
    rw [← hC]; exact isPreconnected_connectedComponentIn
  have hdisj : Disjoint (QuantumZipper.H \ fwdHull W v) (γ '' Icc 0 u) := by
    rw [disjoint_left]
    rintro p hp ⟨t, ht, rfl⟩
    rcases le_or_gt t v with htv | htv
    · exact (hsub hp).2 ⟨t, ⟨ht.1, htv⟩, rfl⟩
    · rcases h t ⟨htv, ht.2⟩ with h1 | h1
      · exact hp.2 h1
      · exact absurd hp.1 (not_lt.2 h1)
  have h1 : QuantumZipper.H \ fwdHull W v ⊆ QuantumZipper.H \ fwdHull W u :=
    IGBlueprint.Lib.N4_5ZA.subset_compl_filling hbdd (hfill u hu) hpre (fun p hp => hp.1)
      hdisj hCu
  have hmono : fwdHull W v ⊆ fwdHull W u := fun p hp =>
    ⟨hp.1, hp.2.trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast hvu))⟩
  have hKK : fwdHull W u = fwdHull W v := by
    refine Subset.antisymm (fun p hp => ?_) hmono
    by_contra hpv
    exact (h1 ⟨hp.1, hpv⟩).2 hp
  have hfu := hfill u hu
  have hfv : IsFilling (fwdHull W v) (γ '' Icc 0 u) := hKK ▸ hfu
  have := IGBlueprint.PrintedIV.ConeBdry.time_eq_of_filling hW (NNReal.coe_nonneg u)
      (NNReal.coe_nonneg v) hbdd hfu hfv
  exact_mod_cast this

/-- The greatest time up to `u` at which the curve lies in a closed set containing its start. -/
theorem exists_last (hγ : ContinuousOn γ (Iic T)) {u : ℝ≥0} (hu : u ≤ T) {F : Set ℂ}
    (hF : IsClosed F) (h0 : γ 0 ∈ F) :
    ∃ v ≤ u, γ v ∈ F ∧ ∀ t ∈ Ioc v u, γ t ∉ F := by
  have hS : IsClosed (Icc 0 u ∩ γ ⁻¹' F) :=
    (hγ.mono fun t ht => ht.2.trans hu).preimage_isClosed_of_isClosed isClosed_Icc hF
  have hc : IsCompact (Icc 0 u ∩ γ ⁻¹' F) := isCompact_Icc.of_isClosed_subset hS inter_subset_left
  obtain ⟨v, hv, hmax⟩ := hc.exists_isGreatest ⟨0, ⟨le_rfl, zero_le⟩, h0⟩
  refine ⟨v, hv.1.2, hv.2, fun t ht htF => ?_⟩
  exact absurd (hmax ⟨⟨zero_le, ht.2⟩, htF⟩) (not_le.2 ht.1)

/-- The curve stays in the closed upper half plane. -/
theorem im_nonneg (hW : Continuous W) (hγ : ContinuousOn γ (Iic T)) (hγ0 : γ 0 = 0)
    (hfill : ∀ s : ℝ≥0, s ≤ T → IsFilling (fwdHull W s) (γ '' Icc 0 s))
    {u : ℝ≥0} (hu : u ≤ T) : 0 ≤ (γ u).im := by
  obtain ⟨v, hvu, hv, hlast⟩ := exists_last hγ hu (F := {p : ℂ | 0 ≤ p.im})
    (isClosed_le continuous_const Complex.continuous_im) (by simp [hγ0])
  have := eq_of_stays hW hγ hfill hvu hu fun t ht => Or.inr (not_le.1 (hlast t ht)).le
  rw [this]; exact hv

/-- The curve never enters the interior of an earlier hull. -/
theorem notMem_interior (hW : Continuous W) (hγ : ContinuousOn γ (Iic T)) (hγ0 : γ 0 = 0)
    (hfill : ∀ s : ℝ≥0, s ≤ T → IsFilling (fwdHull W s) (γ '' Icc 0 s))
    {s u : ℝ≥0} (hsu : s < u) (hu : u ≤ T) : γ u ∉ interior (fwdHull W s) := by
  intro hmem
  have h0 : γ 0 ∈ (interior (fwdHull W s))ᶜ := by
    intro h
    have : (0 : ℝ) < (γ 0).im := (interior_subset h).1
    simp [hγ0] at this
  obtain ⟨v, hvu, hv, hlast⟩ := exists_last hγ hu isOpen_interior.isClosed_compl h0
  have hvu' : v < u := lt_of_le_of_ne hvu fun h => hv (h ▸ hmem)
  have h1u : max s v ≤ u := (max_lt hsu hvu').le
  have := eq_of_stays hW hγ hfill h1u hu fun t ht => Or.inl ?_
  · exact absurd this (ne_of_gt (max_lt hsu hvu'))
  have h2 : γ t ∈ interior (fwdHull W s) :=
    not_notMem.1 (hlast t ⟨(le_max_right _ _).trans_lt ht.1, ht.2⟩)
  have h3 := interior_subset h2
  refine ⟨h3.1, h3.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact_mod_cast le_max_left s v

/-- A point which the curve comes within distance `r ≤ Im w` of has conformal radius below a
constant times `r` at some time at which it is not yet swallowed. -/
theorem exists_small_radius (hW : Continuous W) (hW0 : W 0 = 0) (hγ : ContinuousOn γ (Iic T))
    (hγ0 : γ 0 = 0)
    (hfill : ∀ s : ℝ≥0, s ≤ T → IsFilling (fwdHull W s) (γ '' Icc 0 s))
    {w : ℂ} (hw : 0 < w.im) {r : ℝ} (hr : r ≤ w.im) {u : ℝ≥0} (hu : u ≤ T)
    (huw : dist (γ u) w < r) :
    ∃ s : ℝ≥0, s ≤ T ∧ w ∉ fwdHull W s ∧
      CA.Koebe.koebeCovConst * Real.exp (QuantumZipper.FwdClock.fwdLogCR W s w) < r := by
  set r' := dist (γ u) w with hr'
  have hS : IsClosed (Icc 0 u ∩ γ ⁻¹' closedBall w r') :=
    (hγ.mono fun t ht => ht.2.trans hu).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_closedBall
  have hc : IsCompact (Icc 0 u ∩ γ ⁻¹' closedBall w r') :=
    isCompact_Icc.of_isClosed_subset hS inter_subset_left
  obtain ⟨s1, hs1, hmin⟩ := hc.exists_isLeast ⟨u, ⟨zero_le, le_rfl⟩, mem_closedBall.2 le_rfl⟩
  have hr'w : r' < w.im := lt_of_lt_of_le huw hr
  have hs10 : (0 : ℝ≥0) < s1 := by
    refine pos_iff_ne_zero.2 fun h => ?_
    have h1 : dist (γ s1) w ≤ r' := hs1.2
    rw [h, hγ0, dist_zero_left] at h1
    have h2 : w.im ≤ ‖w‖ := (le_abs_self _).trans (Complex.abs_im_le_norm w)
    linarith
  have hs1T : s1 ≤ T := hs1.1.2.trans hu
  have hfar : ∀ v < s1, r' < dist (γ v) w := by
    intro v hv
    by_contra h
    exact absurd (hmin ⟨⟨zero_le, hv.le.trans hs1.1.2⟩, mem_closedBall.2 (not_lt.1 h)⟩)
      (not_le.2 hv)
  have hnot : ∀ v < s1, w ∉ fwdHull W v := by
    intro v hv hwv
    have hvT : v ≤ T := hv.le.trans hs1T
    have hcpt : IsCompact (γ '' Icc 0 v) :=
      isCompact_Icc.image_of_continuousOn (hγ.mono fun t ht => ht.2.trans hvT)
    have hne : (γ '' Icc 0 v).Nonempty := ⟨γ 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩
    obtain ⟨p, ⟨t, ht, rfl⟩, hp⟩ := hcpt.exists_infDist_eq_dist hne w
    have hδ : r' < infDist w (γ '' Icc 0 v) := by
      rw [hp, dist_comm]; exact hfar t (ht.2.trans_lt hv)
    set ρ := min (infDist w (γ '' Icc 0 v)) w.im with hρ
    have hr'ρ : r' < ρ := lt_min hδ hr'w
    have hρ0 : 0 < ρ := lt_of_le_of_lt dist_nonneg hr'ρ
    have hball : ball w ρ ⊆ QuantumZipper.H \ (γ '' Icc 0 v) := by
      intro q hq
      rw [mem_ball] at hq
      refine ⟨?_, fun hqA => ?_⟩
      · have h1 : |(q - w).im| ≤ ‖q - w‖ := Complex.abs_im_le_norm _
        rw [Complex.sub_im, ← dist_eq_norm] at h1
        have h2 := (abs_le.1 (h1.trans (hq.le.trans (min_le_right _ _)))).1
        have h3 := (abs_le.1 h1).1
        have h4 : dist q w < w.im := hq.trans_le (min_le_right _ _)
        show 0 < q.im
        linarith
      · have h1 := infDist_le_dist_of_mem (x := w) hqA
        rw [dist_comm] at h1
        exact absurd (h1.trans_lt hq) (not_lt.2 (min_le_left _ _))
    obtain ⟨⟨z₀, -, hC⟩, -⟩ := hfill v hvT
    have hsub : ball w ρ ⊆ fwdHull W v := by
      intro q hq
      by_contra hqK
      have hqC : q ∈ connectedComponentIn (QuantumZipper.H \ (γ '' Icc 0 v)) z₀ := by
        rw [hC]; exact ⟨(hball hq).1, hqK⟩
      have h1 : ball w ρ ⊆ connectedComponentIn (QuantumZipper.H \ (γ '' Icc 0 v)) z₀ := by
        rw [connectedComponentIn_eq hqC]
        exact (convex_ball w ρ).isPreconnected.subset_connectedComponentIn hq hball
      have h2 := h1 (mem_ball_self hρ0)
      rw [hC] at h2
      exact h2.2 hwv
    have hint : γ s1 ∈ interior (fwdHull W v) :=
      interior_maximal hsub isOpen_ball (mem_ball.2 (lt_of_le_of_lt hs1.2 hr'ρ))
    exact notMem_interior hW hγ hγ0 hfill hv hs1T hint
  have hcont : ContinuousWithinAt γ (Iio s1) s1 :=
    (hγ s1 hs1T).mono fun t ht => (le_of_lt ht).trans hs1T
  have hnb : (𝓝[<] s1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs10⟩
  have hlim : Tendsto (fun t => dist (γ t) w) (𝓝[<] s1) (𝓝 (dist (γ s1) w)) :=
    Tendsto.dist hcont tendsto_const_nhds
  have hev : ∀ᶠ t in 𝓝[<] s1, dist (γ t) w < r :=
    hlim.eventually (Iio_mem_nhds (lt_of_le_of_lt hs1.2 huw))
  obtain ⟨v, hv1, hv2⟩ := (hev.and self_mem_nhdsWithin).exists
  have hvT : v ≤ T := (le_of_lt hv2).trans hs1T
  have hq : γ v ∉ QuantumZipper.H \ fwdHull W v := by
    intro h
    obtain ⟨⟨z₀, -, hC⟩, -⟩ := hfill v hvT
    have h1 : γ v ∈ connectedComponentIn (QuantumZipper.H \ (γ '' Icc 0 v)) z₀ := by rw [hC]; exact
        h
    exact (connectedComponentIn_subset _ _ h1).2 ⟨v, ⟨zero_le, le_rfl⟩, rfl⟩
  have hk := koebe_logCR_le_dist_of_notMem hW hW0 (NNReal.coe_nonneg v) (w := w) (q := γ v) ⟨hw,
      hnot v hv2⟩ hq
  rw [dist_comm] at hk
  exact ⟨v, hvT, hnot v hv2, hk.trans_lt hv1⟩

end Curve

end IGBlueprint.PrintedIV.AreaRate
