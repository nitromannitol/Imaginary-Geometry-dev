import IGBlueprint.Lib.N27_1CapExit

/-! Node 27.1 (board draft, igc-c2): **a deterministic bound for the cap exit clock.**

* `exists_tip_lt_le`: a quantitative `CapExit.exists_tip_lt`. Within radial time
  `log (1/δ) + 1` the tip comes within `δ` of `0`. The proof is the same; only times in
  `[0, log (1/δ) + 1]` are used.
* `capBound o N`: a number read from the opening and the nest alone,
  `log (1 / min δ 1) + 1`, where `δ` is the least norm on the compact image `o.f '' closure inner`.
* `exitClock_le_capBound`: for a valid radial path of infinite life starting at the tip angle of a
  usable opening, the cap exit clock is at most `capBound o N`. Until the exit the path stays in the
  closed inner cap (`CapTrap.trap`), so the radial tip stays in the image, at norm `≥ δ`.

The bound truncates the radial-clock stops of the chain without changing them on the cap events. -/

noncomputable section

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CapBound

/-- **The radial tip comes within `δ` of `0` before radial time `log (1/δ) + 1`.** -/
theorem exists_tip_lt_le {W : Angle} (hW : Continuous W) (hdg : ∀ t, diskGenerated W t) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ t : ℝ≥0, t ≤ (Real.log (1 / δ) + 1).toNNReal ∧ ‖radialTip W t‖ < δ := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, t = (Real.log (1 / δ) + 1).toNNReal := ⟨_, rfl⟩
  have hw := RadSew.contW hW t
  let f := radialInv W t
  have hf : DifferentiableOn ℂ f D := radialInv_differentiableOn hw
  have hbij : BijOn f D (radialDomain W t) := RadGen.bijOn_radialInv hw
  have hD : IsOpen D := isOpen_ball
  let e := QuantumZipper.CA.univalentOPH hD hf hbij.injOn
  have hge : EqOn (radialMap W t) e.symm (radialDomain W t) := by
    intro z hz
    have hs : radialMap W t z ∈ D := radialMap_mem hz
    have hse : radialMap W t z ∈ e.source := hs
    have he := e.left_inv hse
    change e.symm (radialInv W t (radialMap W t z)) = radialMap W t z at he
    rw [radialInv_radialMap hz] at he
    exact he.symm
  have hderiv := QuantumZipper.CA.differentiableOn_univalentOPH_symm hD hf hbij.injOn
  rw [hbij.image_eq] at hderiv
  have hd : DifferentiableOn ℂ (radialMap W t) (radialDomain W t) := hderiv.congr hge
  have h₀ : radialMap W t 0 = 0 := RadGen.radialMap_zero hw
  have hU := (hdg t).2.2.2.2.2
  have hball : ball (0 : ℂ) δ ⊆ radialDomain W t := by
    have hU' : radialDomain W t = connectedComponentIn (D \ radialTip W '' Icc 0 t) 0 := hU
    rw [hU']
    refine (convex_ball (0 : ℂ) δ).isPreconnected.subset_connectedComponentIn
      (mem_ball_self hδ) ?_
    intro z hz
    have hz1 : ‖z‖ < δ := mem_ball_zero_iff.1 hz
    refine ⟨mem_ball_zero_iff.2 (lt_of_lt_of_le hz1 hδ1), ?_⟩
    rintro ⟨τ, hτI, hτ⟩
    have h1 := hcon τ (ht ▸ hτI.2)
    rw [hτ] at h1
    linarith
  have hmap : MapsTo (radialMap W t) (ball (0 : ℂ) δ) (closedBall (radialMap W t 0) 1) := by
    rw [h₀]
    intro z hz
    exact ball_subset_closedBall (radialMap_mem (hball hz))
  have hbound := Complex.norm_deriv_le_div_of_mapsTo_ball (hd.mono hball) hmap hδ
  rw [RadGen.deriv_radialMap_zero hw, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hbound
  have htt : Real.log (1 / δ) + 1 ≤ (t : ℝ) := by
    rw [ht]
    exact Real.le_coe_toNNReal _
  have hlt : 1 / δ < Real.exp (t : ℝ) := by
    have h1 : Real.exp (Real.log (1 / δ)) = 1 / δ := Real.exp_log (by positivity)
    rw [← h1]
    exact Real.exp_lt_exp.2 (by linarith)
  linarith

/-- The least norm on the image of the closed inner cap. -/
def capNorm (o : Opening) (N : Nest) : ℝ :=
  sInf ((fun y : ℂ => ‖y‖) '' (o.f '' closure (points N.inner.inside)))

/-- **The cap clock bound**, read from the opening and the nest. -/
def capBound (o : Opening) (N : Nest) : ℝ :=
  Real.log (1 / min (capNorm o N) 1) + 1

/-- The image of the closed inner cap is compact, misses `0`, and contains `o.f 0`; its least
norm is positive and bounds every norm on it. -/
theorem capNorm_pos (o : Opening) (hz : 0 < o.z.im) (N : Nest) (hN : N.inner.valid)
    (hzN : o.z ∉ closure (points N.inner.inside)) :
    0 < capNorm o N ∧ ∀ y ∈ o.f '' closure (points N.inner.inside), capNorm o N ≤ ‖y‖ := by
  obtain ⟨R, hR⟩ := CapTrap.exists_norm_le_of_pole hN.2.2.2.2.2.2.2
  have hKc : IsCompact (closure (points N.inner.inside)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (isBounded_iff_forall_norm_le.2 ⟨R, hR⟩)
  have hKim : ∀ w ∈ closure (points N.inner.inside), 0 ≤ w.im := by
    intro w hw
    have hsub : points N.inner.inside ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz' =>
      (CapTrap.im_pos_of_mem hN.2.2.2.2.2.1 hz').le
    exact closure_minimal hsub (isClosed_le continuous_const Complex.continuous_im) hw
  have hfc : ContinuousOn o.f (closure (points N.inner.inside)) := fun w hw =>
    (OpeningLift.continuousAt_f o hz (hKim w hw)).continuousWithinAt
  have hcpt : IsCompact (o.f '' closure (points N.inner.inside)) := hKc.image_of_continuousOn hfc
  have hne0 : ∀ y ∈ o.f '' closure (points N.inner.inside), y ≠ 0 := by
    rintro _ ⟨w, hw, rfl⟩ h
    have hP : o.poleImage ≠ 0 := OpeningLift.poleImage_ne_zero o hz
    have hwz : w ≠ o.z := fun h' => hzN (h' ▸ hw)
    have hws : w - star o.z ≠ 0 := by
      intro h'
      have h2 := congrArg Complex.im h'
      rw [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at h2
      linarith [hKim w hw]
    unfold Opening.f at h
    rw [div_eq_zero_iff] at h
    rcases h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact hP h
      · exact hwz (sub_eq_zero.1 h)
    · exact hws h
  have hne : (o.f '' closure (points N.inner.inside)).Nonempty :=
    ⟨o.f 0, 0, zero_mem_closure_points hN, rfl⟩
  obtain ⟨y0, hy0, hmin⟩ := hcpt.exists_isMinOn hne continuous_norm.continuousOn
  have hinf : capNorm o N = ‖y0‖ := by
    unfold capNorm
    refine le_antisymm (csInf_le ⟨0, ?_⟩ (mem_image_of_mem _ hy0)) ?_
    · rintro _ ⟨y, -, rfl⟩
      exact norm_nonneg y
    · exact le_csInf (hne.image _) (by
        rintro _ ⟨y, hy, rfl⟩
        exact isMinOn_iff.1 hmin y hy)
  rw [hinf]
  exact ⟨norm_pos_iff.2 (hne0 y0 hy0), fun y hy => isMinOn_iff.1 hmin y hy⟩

/-- **The cap exit clock is at most `capBound o N`.** -/
theorem exitClock_le_capBound (o : Opening) (hz : 0 < o.z.im) (N : Nest) (hN : N.inner.valid)
    {r : Radial} (hv : r.valid) (hl : r.life = ⊤) (hW : Continuous r.W)
    (h0 : r.tip 0 = cis o.a.w) (hzN : o.z ∉ closure (points N.inner.inside)) :
    (o.exitClock N r : ℝ) ≤ capBound o N := by
  obtain ⟨hδ, hδle⟩ := capNorm_pos o hz N hN hzN
  set δ := min (capNorm o N) 1 with hδdef
  have hδ0 : 0 < δ := lt_min hδ one_pos
  have hτ := CapTrap.continuous_tip hv hl
  have h0P : r.tip 0 ≠ o.poleImage := h0 ▸ CapTrap.cis_w_ne_poleImage o hz
  have h00 : o.inv (r.tip 0) ∈ closure (points N.inner.inside) := by
    rw [h0, CapTrap.inv_cis_w o hz]
    exact zero_mem_closure_points hN
  obtain ⟨t, htT, htlt⟩ := exists_tip_lt_le hW
    (fun t => hv.2 t (by rw [hl]; exact ENNReal.coe_lt_top)) hδ0 (min_le_right _ _)
  have hpos : 0 ≤ Real.log (1 / δ) + 1 := by
    have : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by
      rw [le_div_iff₀ hδ0, one_mul]
      exact min_le_right _ _)
    linarith
  by_contra hcon
  push_neg at hcon
  have hTlt : (Real.log (1 / δ) + 1).toNNReal < o.exitClock N r := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hpos]
    exact hcon
  have hnot : ∀ t' < (Real.log (1 / δ) + 1).toNNReal,
      pt (o.inv (r.tip t')) ∉ N.inner.edge.trace := by
    intro t' ht' hmem
    have hle : o.exitClock N r ≤ t' := csInf_le (OrderBot.bddBelow _)
      (show t' ∈ {u : ℝ≥0 | pt (o.inv (r.tip u)) ∈ N.inner.edge.trace} from hmem)
    exact absurd (lt_of_lt_of_le hTlt hle) (not_lt.2 ht'.le)
  have hall := CapTrap.trap o hz hN hτ (MapBack.tip_norm_le_one hv hl) h0P h00
    (T := (Real.log (1 / δ) + 1).toNNReal) hnot t htT
  have hmem : r.tip t ∈ o.f '' closure (points N.inner.inside) :=
    ⟨o.inv (r.tip t), hall.2, OpeningLift.f_inv o hz hall.1⟩
  have h1 := hδle _ hmem
  have h2 : ‖r.tip t‖ < δ := htlt
  have h3 : δ ≤ capNorm o N := min_le_left _ _
  linarith

end CapBound

end IGBlueprint.Lib.N27_1
