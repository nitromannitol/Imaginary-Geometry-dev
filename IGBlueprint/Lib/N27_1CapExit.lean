import IGBlueprint.Lib.N20_1Interior
import IGBlueprint.Lib.N15_1Back
import IGBlueprint.Lib.N27_1CapTrap
import IGBlueprint.Lib.N24_5ScaleCore

/-! Node 27.1 (board draft, igc-c2): **the cap exit happens, at a positive time.**

* `exists_tip_lt`: the tip of a radial Loewner path with continuous driver comes arbitrarily
  close to `0`. If the tips stayed outside `ball 0 δ`, that ball would lie in every radial domain
  (the component of `D` minus the tips that contains `0`). The Schwarz bound for the normalized
  map `g_t` (`g_t 0 = 0`, `g_t' 0 = e^t`, `g_t` into `D`) would then give `e^t ≤ 1/δ` for all `t`.
  The holomorphy of `g_t` is taken from the univalent inverse, as in Lib `N20_1.radialDomain_ne_D`.
* `exit_mem`: if the opening point `o.z` is off the closed inner cap, the tip in opening
  coordinates reaches the inner edge. Otherwise, by the trap (`CapTrap.trap`), it would stay in
  the closed cap forever, so the radial tip would stay in the compact `o.f '' closure`, which
  misses `0`. The exit clock is attained (`csInf_mem_closure` and continuity at the exit clock).
* `zero_not_mem_edge`: `pt 0` is not on the crosscut edge of a valid cap.
* `edge_clock_pos`: the raw edge curve has positive length. It starts at `pt 0` and ends on the
  edge (`N15_1.clock_pos_of`). This is MapBack's side condition `hL`. -/

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CapExit

/-- **The radial tip comes arbitrarily close to `0`.** -/
theorem exists_tip_lt {W : Angle} (hW : Continuous W) (hdg : ∀ t, diskGenerated W t) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ t : ℝ≥0, ‖radialTip W t‖ < δ := by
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
  -- the ball of radius `δ` lies in the radial domain
  have hU := (hdg t).2.2.2.2.2
  have hball : ball (0 : ℂ) δ ⊆ radialDomain W t := by
    have hU' : radialDomain W t = connectedComponentIn (D \ radialTip W '' Icc 0 t) 0 := hU
    rw [hU']
    refine (convex_ball (0 : ℂ) δ).isPreconnected.subset_connectedComponentIn
      (mem_ball_self hδ) ?_
    intro z hz
    have hz1 : ‖z‖ < δ := mem_ball_zero_iff.1 hz
    refine ⟨mem_ball_zero_iff.2 (lt_of_lt_of_le hz1 hδ1), ?_⟩
    rintro ⟨τ, -, hτ⟩
    have h1 := hcon τ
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

/-- `pt 0` is not on the edge of a valid cap. The edge is a crosscut of the half-plane from
`realPt l` to `realPt r` with `l < 0 < r`. -/
theorem zero_not_mem_edge {A : Cap} (hA : A.valid) : pt 0 ∉ A.edge.trace := by
  rintro ⟨u, hu, hpu⟩
  obtain ⟨hl, hr, hcc, hs, hf, -⟩ := hA
  rcases eq_or_lt_of_le hu.1 with h0 | h0
  · have hstart : A.edge.run 0 = realPt A.l := hs
    rw [← h0] at hpu
    rw [hpu] at hstart
    have := OnePoint.coe_injective hstart
    have h' := congrArg Complex.re this
    simp at h'
    linarith
  rcases eq_or_lt_of_le hu.2 with h1 | h1
  · have hfin : A.edge.run 1 = realPt A.r := hf
    rw [h1] at hpu
    rw [hpu] at hfin
    have := OnePoint.coe_injective hfin
    have h' := congrArg Complex.re this
    simp at h'
    linarith
  · have hopen : A.edge.run u ∈ half := hcc.1.2.1 ⟨u, ⟨h0, h1⟩, rfl⟩
    rw [hpu] at hopen
    obtain ⟨w, hw, hwe⟩ := hopen
    have hw0 : w = 0 := OnePoint.coe_injective hwe
    have hwi : 0 < w.im := hw
    rw [hw0, Complex.zero_im] at hwi
    exact lt_irrefl 0 hwi

/-- **The exit happens, at the exit clock.** -/
theorem exit_mem (o : Opening) (hz : 0 < o.z.im) (N : Nest) (hN : N.inner.valid) {r : Radial}
    (hv : r.valid) (hl : r.life = ⊤) (hW : Continuous r.W) (h0 : r.tip 0 = cis o.a.w)
    (hzN : o.z ∉ closure (points N.inner.inside)) :
    pt (o.inv (r.tip (o.exitClock N r))) ∈ N.inner.edge.trace := by
  have hτ := CapTrap.continuous_tip hv hl
  have h0P : r.tip 0 ≠ o.poleImage := h0 ▸ CapTrap.cis_w_ne_poleImage o hz
  have h00 : o.inv (r.tip 0) ∈ closure (points N.inner.inside) := by
    rw [h0, CapTrap.inv_cis_w o hz]
    exact zero_mem_closure_points hN
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ≥0, S = {t | pt (o.inv (r.tip t)) ∈ N.inner.edge.trace} :=
    ⟨_, rfl⟩
  -- the hitting set is nonempty
  have hSne : S.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hnot : ∀ t, pt (o.inv (r.tip t)) ∉ N.inner.edge.trace := fun t ht => by
      have : t ∈ S := by rw [hS]; exact ht
      rw [hne] at this
      exact absurd this (notMem_empty t)
    have hall : ∀ t, r.tip t ≠ o.poleImage ∧
        o.inv (r.tip t) ∈ closure (points N.inner.inside) := fun t =>
      CapTrap.trap o hz hN hτ (MapBack.tip_norm_le_one hv hl) h0P h00
        (T := t) (fun t' _ => hnot t') t le_rfl
    -- the closed cap is compact and misses `o.z`; its image under `o.f` misses `0`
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
    -- a positive lower bound for the norm on the image
    obtain ⟨δ, hδ, hδle⟩ : ∃ δ > 0, ∀ y ∈ o.f '' closure (points N.inner.inside), δ ≤ ‖y‖ := by
      rcases (o.f '' closure (points N.inner.inside)).eq_empty_or_nonempty with he | he
      · exact ⟨1, one_pos, fun y hy => by rw [he] at hy; exact absurd hy (notMem_empty y)⟩
      obtain ⟨y0, hy0, hmin⟩ := hcpt.exists_isMinOn he continuous_norm.continuousOn
      exact ⟨‖y0‖, norm_pos_iff.2 (hne0 y0 hy0), fun y hy => isMinOn_iff.1 hmin y hy⟩
    obtain ⟨t, htlt⟩ := exists_tip_lt hW (fun t => hv.2 t (by rw [hl]; exact ENNReal.coe_lt_top))
      (lt_min hδ one_pos) (min_le_right _ _)
    have hmem : r.tip t ∈ o.f '' closure (points N.inner.inside) :=
      ⟨o.inv (r.tip t), (hall t).2, OpeningLift.f_inv o hz (hall t).1⟩
    have h1 := hδle _ hmem
    have h2 : ‖r.tip t‖ < δ := lt_of_lt_of_le htlt (min_le_left _ _)
    exact absurd h1 (not_le.2 h2)
  -- the exit clock is in the closure of the hitting set, and the curve is continuous there
  have hT : o.exitClock N r = sInf S := by
    rw [hS]
    rfl
  have hcl : o.exitClock N r ∈ closure S := by
    rw [hT]
    exact csInf_mem_closure hSne (OrderBot.bddBelow S)
  have hnoP := (CapTrap.before_exit o hz N hN hv hl h0P h00 _ le_rfl).1
  have hcont : ContinuousAt (fun t => pt (o.inv (r.tip t))) (o.exitClock N r) :=
    (OnePoint.continuous_coe : Continuous pt).continuousAt.comp_of_eq
      ((OpeningLift.continuousAt_inv o hnoP).comp_of_eq hτ.continuousAt rfl) rfl
  have himg := mem_closure_image hcont hcl
  have hsub : (fun t => pt (o.inv (r.tip t))) '' S ⊆ N.inner.edge.trace := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hS] at ht
    exact ht
  have hEc : IsClosed N.inner.edge.trace :=
    (isCompact_Icc.image (N17_2Window.continuous_run N.inner.edge)).isClosed
  exact closure_minimal hsub hEc himg

/-- **The raw edge curve has positive length** (MapBack's side condition `hL`). -/
theorem edge_clock_pos (o : Opening) (hz : 0 < o.z.im) (N : Nest) (hN : N.inner.valid)
    {r : Radial} (hv : r.valid) (hl : r.life = ⊤) (hW : Continuous r.W) (h0 : r.tip 0 = cis o.a.w)
    (hzN : o.z ∉ closure (points N.inner.inside))
    (hne : ∀ t ≤ o.exitClock N r, r.tip t ≠ o.poleImage) :
    0 < Curve.clock (MapBack.edgeRaw o N r (CapTrap.continuous_tip hv hl) hne) 1 := by
  refine N15_1.clock_pos_of ?_
  have he0 : MapBack.edgeRaw o N r (CapTrap.continuous_tip hv hl) hne 0 = pt 0 := by
    show pt (o.inv (r.tip (((o.exitClock N r : ℝ) * ((0 : unitInterval) : ℝ)).toNNReal))) = pt 0
    have hz0 : ((o.exitClock N r : ℝ) * ((0 : unitInterval) : ℝ)).toNNReal = 0 := by
      simp
    rw [hz0, h0, CapTrap.inv_cis_w o hz]
  have he1 : MapBack.edgeRaw o N r (CapTrap.continuous_tip hv hl) hne 1 =
      pt (o.inv (r.tip (o.exitClock N r))) := by
    show pt (o.inv (r.tip (((o.exitClock N r : ℝ) * ((1 : unitInterval) : ℝ)).toNNReal))) = _
    have hz1 : ((o.exitClock N r : ℝ) * ((1 : unitInterval) : ℝ)).toNNReal = o.exitClock N r := by
      simp
    rw [hz1]
  rw [he0, he1]
  intro h
  have hmem := exit_mem o hz N hN hv hl hW h0 hzN
  rw [← h] at hmem
  exact zero_not_mem_edge hN hmem

/-! ### Stop data -/

/-- `cis` does not see the reduction `fracTurn` (with a sign). -/
theorem cis_neg_fracTurn (x : ℝ) : cis (-fracTurn x) = cis (-x) := by
  have h := N24_5Scale.cis_fracTurn x
  unfold cis at h ⊢
  rw [Complex.ofReal_neg, Complex.ofReal_neg, neg_mul, neg_mul, Complex.exp_neg, Complex.exp_neg, h]

/-- **The inward radial tip starts at the tip angle of the lifted opening.** -/
theorem inward_tip_zero {e : PlaneRay} (hg : e.generated) (s ρ : ℝ) :
    (e.inward s).tip 0 = cis (e.lifted ρ s).w := by
  obtain ⟨-, hv, hl⟩ := MapBack.inward_good_at hg s
  rw [CapTrap.tip_zero hv hl]
  show cis (e.w s - (e.U (s + ((0 : ℝ≥0) : ℝ)) - e.U s)) = cis (-e.U s)
  rw [NNReal.coe_zero, add_zero, sub_self, sub_zero]
  exact cis_neg_fracTurn (e.U s)

/-- **All per-cap side conditions of the map-back at a stop.** For a generated ray, a lifted
opening at the stop `s` whose point is off the closed inner cap of a nest with a valid inner cap:
the tip avoids the pole image up to the exit (`hne`), the raw edge curve lies in a compact
`pt '' {w | 0 ≤ w.im ∧ ‖w‖ ≤ R}` (`hK`), and it has positive length (`hL`). -/
theorem stop_side_conditions (o : Opening) (hz : 0 < o.z.im) (N : Nest) (hN : N.inner.valid)
    {e : PlaneRay} (hg : e.generated) (s ρ : ℝ) (ho : o.a = e.lifted ρ s)
    (hzN : o.z ∉ closure (points N.inner.inside)) :
    ∃ R, ∃ hne : ∀ t ≤ o.exitClock N (e.inward s), (e.inward s).tip t ≠ o.poleImage,
      (∀ u, MapBack.edgeRaw o N (e.inward s) (MapBack.continuous_inward_tip hg s) hne u ∈
        pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R}) ∧
      0 < Curve.clock (MapBack.edgeRaw o N (e.inward s) (MapBack.continuous_inward_tip hg s)
        hne) 1 := by
  obtain ⟨hW, hv, hl⟩ := MapBack.inward_good_at hg s
  have h0 : (e.inward s).tip 0 = cis o.a.w := by
    rw [ho]
    exact inward_tip_zero hg s ρ
  obtain ⟨R, hne, hK⟩ := CapTrap.edgeRaw_mem o hz N hN hv hl h0
  exact ⟨R, hne, hK, edge_clock_pos o hz N hN hv hl hW h0 hzN hne⟩

end CapExit

end IGBlueprint.Lib.N27_1
