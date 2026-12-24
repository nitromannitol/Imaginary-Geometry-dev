import IGBlueprint.Lib.N78_MsmShr
import IGBlueprint.Lib.N63_2FinSid
import IGBlueprint.Lib.N15_8FinVisit
import IGBlueprint.Lib.N27_4FinEarly
import IGBlueprint.Lib.N78_MyfSet

/-!
# Node 78.1, `FactF`: the side of a line read in a flattening

`bank_shore`: the bank of a pocket is a shore along the line; the turn between the secants of the line and the lift of the chart is a constant, for topological reasons.
`bank_side`: a flattening which is straight at a point of the bank has the pocket on the side of the pocket. **`side_near`**: near an inner point of the simple line `X` the points
off `X` are on the right of `X` iff the flattening has negative imaginary part.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mzx
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N62_8Fin (base)
open IGBlueprint.Lib.N79_1FedMrg (Turns linePass path_of)
open IGBlueprint.Lib.N63_2Fin (Shore shore_flat flatAt flatAt_im)
open IGBlueprint.Lib.N78_Msm (bank_clock chart_cl)

attribute [-instance] curveTopology

variable {X : Curve} {𝔭 : Pocket} {k y t : ℝ} {G : HField} {S : ℝ → ℝ → ℝ} {L : ℂ → ℂ → ℝ} {f : Flattening}

/-- The ends of a pocket are not in the half plane. -/
theorem ends_out (hp : 𝔭.ofChord X) : X.run 𝔭.first ∉ half ∧ X.run 𝔭.last ∉ half := by
  have ho := N17_2Far.isOpen_half
  have hr : ∀ r : ℝ, 0 < r → 𝔭.chart (realPt (𝔭.side.sign * r)) ∈ halfᶜ := fun r hr => by
    obtain ⟨y, -, e, -⟩ := Msc.base_pt hp (x := 𝔭.side.sign * r) (by
      show 0 < 𝔭.side.sign * (𝔭.side.sign * r)
      rw [← mul_assoc, Msc.sign_sq, one_mul]; exact hr)
    rw [e]
    rintro ⟨u, hu, hu'⟩
    have h1 : u = (y : ℂ) := OnePoint.coe_injective hu'
    rw [h1] at hu
    have h2 : 0 < ((y : ℂ)).im := hu
    simp at h2
  have h0 : 𝔭.chart (pt 0) = X.run 𝔭.first := hp.2.2.2.2.1.1.2.1
  have h1 : 𝔭.chart pole = X.run 𝔭.last := hp.2.2.2.2.1.1.2.2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := N27_4Fin.tendsto_ray_zero 𝔭 hp
    exact (ho.isClosed_compl.mem_of_tendsto this (by filter_upwards [self_mem_nhdsWithin] with r h using hr r h)) (h0 ▸ h : 𝔭.chart (pt 0) ∈ half)
  · have := N27_4Fin.tendsto_ray_top 𝔭 hp
    exact (ho.isClosed_compl.mem_of_tendsto this (by filter_upwards [eventually_gt_atTop 0] with r h using hr r h)) (h1 ▸ h : 𝔭.chart pole ∈ half)

/-- **The bank of a pocket is a shore**, with a turn which is known up to whole turns. -/
theorem bank_shore (hT : Turns k G X 0 S) (hX1 : X.run 1 = pole) (hp : 𝔭.ofChord X) (hy : y ∈ 𝔭.side.opp.ray)
    (hL : PairLift (closure H) (localCoord 𝔭.chart) L) :
    ∃ c r ω, Shore (linePass X S) 𝔭.side 𝔭.chart L y c r ω ∧ ω 0 ∈ Ioo (0:ℝ) 1 ∧ X.run (ω 0) = 𝔭.chart (realPt y) := by
  obtain ⟨T, Tc, Tm, Te⟩ := bank_clock hT.simple hp
  set e := 𝔭.side with he
  set g := localCoord 𝔭.chart with hg
  have hclH : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  obtain ⟨hfin, hfc, hfi⟩ := chart_cl hT.simple hX1 hp
  have hy0 : 0 < |y| := abs_pos.2 fun h => by
    have : 0 < e.opp.sign * y := hy
    rw [h, mul_zero] at this; exact lt_irrefl _ this
  set d := |y| with hd
  have hray : ∀ x ∈ Ioo (-d) d, y + x ∈ e.opp.ray := fun x hx => by
    have h1 : 0 < e.opp.sign * y := hy
    show 0 < e.opp.sign * (y + x)
    cases h : e.opp <;> rw [h] at h1 <;> simp only [Side.sign] at h1 ⊢
    · rw [hd, abs_of_neg (by linarith)] at hx; linarith [hx.1, hx.2]
    · rw [hd, abs_of_pos (by linarith)] at hx; linarith [hx.1, hx.2]
  have hb : ∀ z ∈ base d, (y : ℂ) + z ∈ closure H := fun z hz => by
    have h1 : 0 ≤ z.im := hz.1
    rw [hclH]; show 0 ≤ ((y : ℂ) + z).im
    simpa using h1
  have hrl : ∀ x : ℝ, (y : ℂ) + (x : ℝ) ∈ closure H := fun x => by rw [hclH]; show 0 ≤ ((y : ℂ) + (x : ℝ)).im; simp
  have hTv : ∀ x ∈ Ioo (-d) d, g ((y : ℂ) + (x : ℝ)) = value (X.run (T (y + x))) := fun x hx => by
    rw [← (Te _ (hray x hx)).2]
    show value (𝔭.chart (pt _)) = value (𝔭.chart (pt _))
    push_cast; rfl
  have hTc : ContinuousOn (fun x => T (y + x)) (Ioo (-d) d) := Tc.comp (by fun_prop) hray
  have hTI : ∀ x ∈ Ioo (-d) d, T (y + x) ∈ Ico (0:ℝ) 1 := fun x hx => Ioo_subset_Ico_self (Te _ (hray x hx)).1
  have hTm : ∀ x ∈ Ioo (-d) d, ∀ x' ∈ Ioo (-d) d, x < x' → e.opp.sign * T (y + x) < e.opp.sign * T (y + x') := fun x hx x' hx' h =>
    Tm (hray x hx) (hray x' hx') (by linarith)
  -- the turn
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ x ∈ Ioo (-d) d, ∀ x' ∈ Ioo (-d) d, x < x' →
      S (min (T (y + x)) (T (y + x'))) (max (T (y + x)) (T (y + x'))) - (L (y + (x : ℝ)) (y + (x' : ℝ)) + e.select 0 π) = m * fullTurn := by
    let D : ℝ × ℝ → ℝ := fun q => S (min (T (y + q.1)) (T (y + q.2))) (max (T (y + q.1)) (T (y + q.2))) - (L (y + (q.1 : ℝ)) (y + (q.2 : ℝ)) + e.select 0 π)
    have a1 : ContinuousOn (fun q : ℝ × ℝ => T (y + q.1)) (secantDomain (Ioo (-d) d)) := hTc.comp continuousOn_fst fun q hq => hq.1
    have a2 : ContinuousOn (fun q : ℝ × ℝ => T (y + q.2)) (secantDomain (Ioo (-d) d)) := hTc.comp continuousOn_snd fun q hq => hq.2.1
    have hmm : ∀ q ∈ secantDomain (Ioo (-d) d), (min (T (y + q.1)) (T (y + q.2)), max (T (y + q.1)) (T (y + q.2))) ∈ secantDomain (Ico (0:ℝ) 1) := fun q hq => by
      have h1 := hTI _ hq.1
      have h2 := hTI _ hq.2.1
      have h3 := hTm _ hq.1 _ hq.2.1 hq.2.2
      have h4 : T (y + q.1) ≠ T (y + q.2) := fun h => by rw [h] at h3; exact lt_irrefl _ h3
      refine ⟨⟨le_min h1.1 h2.1, (min_le_left _ _).trans_lt h1.2⟩, ⟨h1.1.trans (le_max_left _ _), max_lt h1.2 h2.2⟩, min_lt_max.2 h4⟩
    have hDc : ContinuousOn D (secantDomain (Ioo (-d) d)) := by
      refine (hT.secants.1.comp (f := fun q : ℝ × ℝ => (min (T (y + q.1)) (T (y + q.2)), max (T (y + q.1)) (T (y + q.2)))) ((continuous_min.comp_continuousOn (a1.prodMk a2)).prodMk (continuous_max.comp_continuousOn (a1.prodMk a2))) hmm).sub
        (ContinuousOn.add ?_ continuousOn_const)
      exact hL.1.comp (f := fun q : ℝ × ℝ => ((y : ℂ) + (q.1 : ℝ), (y : ℂ) + (q.2 : ℝ))) (by fun_prop) fun q hq =>
        ⟨hrl _, hrl _, fun h => hq.2.2.ne (Complex.ofReal_injective (add_left_cancel h))⟩
    have hDi : ∀ q ∈ secantDomain (Ioo (-d) d), ∃ j : ℤ, D q = j * fullTurn := fun q hq => by
      have h1 := hT.secants.2 _ (hmm q hq)
      have h2 := N27_3Fin.pairLift_add hL (hrl q.1) (hrl q.2) (x := 0) (by
        have h8 : 0 < q.2 - q.1 := sub_pos.2 hq.2.2
        have h9 := N27_1Fin.argOf_arg (w := ((q.2 - q.1 : ℝ) : ℂ)) (by exact_mod_cast h8.ne')
        rw [Complex.arg_ofReal_of_nonneg h8.le] at h9
        rwa [add_sub_add_left_eq_sub, ← Complex.ofReal_sub])
      rw [zero_add] at h2
      rw [hTv _ hq.1, hTv _ hq.2.1] at h2
      have h3 := hTm _ hq.1 _ hq.2.1 hq.2.2
      refine N27_1Fin.argOf_diff h1 ?_
      cases h4 : e <;> rw [h4] at h3 <;> simp only [Side.opp, Side.sign] at h3
      · have h5 : T (y + q.1) < T (y + q.2) := by linarith
        show ArgOf (_ + 0) _
        simp only [min_eq_left h5.le, max_eq_right h5.le, add_zero]; exact h2
      · have h5 : T (y + q.2) < T (y + q.1) := by linarith
        show ArgOf (_ + π) _
        simp only [min_eq_right h5.le, max_eq_left h5.le]
        have h6 : ArgOf π (-1 : ℂ) := by
          have := N27_1Fin.argOf_arg (w := (-1 : ℂ)) (by norm_num)
          rwa [Complex.arg_neg_one] at this
        have h7 := N27_3Fin.argOf_mul h2 h6
        rwa [mul_neg_one, neg_sub] at h7
    have p0 : ((0:ℝ), d / 2) ∈ secantDomain (Ioo (-d) d) := ⟨⟨by show -d < 0; linarith, hy0⟩, ⟨by show -d < d / 2; linarith, by show d / 2 < d; linarith⟩, by show 0 < d / 2; linarith⟩
    obtain ⟨m, hm⟩ := hDi _ p0
    exact ⟨m, fun x hx x' hx' h => (N29_1.connected_turn_constant (N27_5.convex_secantDomain_Ioo _ _).isPreconnected hDc hDi (x := (x, x')) ⟨hx, hx', h⟩ p0).trans hm⟩
  have hTy := Te y hy
  have px : N28_2Fin.IsPath (linePass X S) := path_of (hT.cont.mono Ioo_subset_Ico_self) (N27_5.liftedSecants_mono Ioo_subset_Ico_self hT.secants)
  refine ⟨e.select 0 π + m * fullTurn, d, fun x => T (y + x), ⟨hy0, hfc.comp (by fun_prop) hb, fun z hz => hfin _ (hb z hz), ?_, hTc,
    fun x hx x' hx' h => hTm x hx x' hx' h, hTv, fun x hx x' hx' h => ?_⟩, ?_, ?_⟩
  · show (linePass X S).localArc (T (y + 0))
    rw [add_zero]; exact px.arc _ hTy.1
  · have := hm x hx x' hx' h
    show S _ _ = _
    linarith
  · show T (y + 0) ∈ _
    rw [add_zero]; exact hTy.1
  · show X.run (T (y + 0)) = _
    rw [add_zero]; exact hTy.2.symm

/-- The lift of the chart of a pocket. -/
theorem pocket_lift (hX : X.Simple) (hX1 : X.run 1 = pole) (hp : 𝔭.ofChord X) : ∃ L, PairLift (closure H) (localCoord 𝔭.chart) L := by
  obtain ⟨c1, -, -, -, c5⟩ := N4_5J.pocket_facts hp
  obtain ⟨-, hfc, hfi⟩ := chart_cl hX hX1 hp
  obtain ⟨L, hL, -⟩ := N27_4.exists_pairLift_diag (U := H) (c := Complex.I) (isOpen_lt continuous_const Complex.continuous_im) (convex_halfSpace_im_gt 0)
    (by show 0 < Complex.I.im; simp) hfc hfi c1 hp.2.2.2.2.2.2.2.2.2.1
  exact ⟨L, hL⟩

/-- **The pocket is on its side of the flattening.** -/
theorem bank_flat (hT : Turns k G X 0 S) (hX1 : X.run 1 = pole) (hp : 𝔭.ofChord X) (hy : y ∈ 𝔭.side.opp.ray) (ht : t ∈ Ioo (0:ℝ) 1)
    (hty : 𝔭.chart (realPt y) = X.run t) (hf : f.straight (linePass X S) t) :
    ∃ r > 0, ∀ v ∈ H, ‖v - y‖ < r → 0 < 𝔭.side.opp.sign * (f.F (localCoord 𝔭.chart v)).im := by
  obtain ⟨L, hL⟩ := pocket_lift hT.simple hX1 hp
  obtain ⟨c, r, ω, hS, h0, h1⟩ := bank_shore hT hX1 hp hy hL
  have e : ω 0 = t := hT.simple (Ioo_subset_Icc_self h0) (Ioo_subset_Icc_self ht) (h1.trans hty)
  obtain ⟨r', hr, _, -, h2⟩ := shore_flat hS hL (by rw [e]; exact hf)
  refine ⟨r', hr.1, fun v hv hvy => ?_⟩
  have hi : (v - (y : ℂ)).im = v.im := by simp
  have hv0 : 0 < v.im := hv
  have h3 := (h2 (v - y) ⟨by rw [hi]; exact hv0.le, hvy⟩).1 (by rw [hi]; exact hv0)
  rwa [flatAt_im, add_sub_cancel] at h3

/-- **The side of the points near a line.** -/
theorem side_near (hT : Turns k G X 0 S) (hG : N5_3Fin.Good X) (hX1 : X.run 1 = pole) (ht : t ∈ Ioo (0:ℝ) 1) (hin : X.run t ∈ half)
    (hf : f.straight (linePass X S) t) :
    ∀ᶠ q in 𝓝 (value (X.run t)), pt q ∉ X.trace → (f.F q).im ≠ 0 ∧ (onRight X q ↔ (f.F q).im < 0) := by
  obtain ⟨-, hf0, N, hN, hNm, hN0⟩ := id hf
  set c := value (X.run t) with hc
  replace hf0 : f.F c = 0 := hf0
  have hptc : pt c = X.run t := N79_1Cross.pt_value (hT.finite t (Ioo_subset_Ico_self ht))
  have hcH : c ∈ H := by obtain ⟨u, hu, hu'⟩ := hin; rw [← hptc] at hu'; rwa [← OnePoint.coe_injective hu']
  obtain ⟨δ, hδ, hδN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hN (Ioo_mem_nhds ht.1 ht.2))
  rw [Real.closedBall_eq_Icc] at hδN
  have m0 : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have m1 : t - δ ∈ Icc (t - δ) (t + δ) := ⟨le_rfl, by linarith⟩
  have m2 : t + δ ∈ Icc (t - δ) (t + δ) := ⟨by linarith, le_rfl⟩
  let g : ℝ → ℝ := fun u => (f.F (value (X.run u))).re
  have hg0 : g t = 0 := by show (f.F c).re = 0; rw [hf0]; rfl
  have g1 : g (t - δ) < 0 := by rw [← hg0]; exact hNm (hδN m1).1 (hδN m0).1 (by linarith)
  have g2 : 0 < g (t + δ) := by rw [← hg0]; exact hNm (hδN m0).1 (hδN m2).1 (by linarith)
  have hgc : ContinuousOn g (Icc (t - δ) (t + δ)) :=
    Complex.continuous_re.comp_continuousOn (f.F.continuous.comp_continuousOn (hT.cont.mono fun u hu => Ioo_subset_Ico_self (hδN hu).2))
  set K : Set Sph := X.run '' (Icc 0 1 \ Ioo (t - δ) (t + δ)) with hK
  have hKc : IsClosed K := ((isCompact_Icc.diff isOpen_Ioo).image (N17_2Window.continuous_run X)).isClosed
  have htK : X.run t ∉ K := by
    rintro ⟨u, ⟨hu, hu'⟩, e⟩
    rw [hT.simple hu (Ioo_subset_Icc_self ht) e] at hu'
    exact hu' ⟨by linarith, by linarith⟩
  have hev : ∀ᶠ q in 𝓝 c, pt q ∉ K ∧ q ∈ H := by
    refine Filter.Eventually.and ?_ (N27_1Fin.isOpen_H.mem_nhds hcH)
    exact OnePoint.continuous_coe.continuousAt.eventually (hKc.isOpen_compl.mem_nhds (by show pt c ∉ K; rw [hptc]; exact htK))
  have hev' : ∀ᶠ w in 𝓝 (0:ℂ), pt (f.F.symm w) ∉ K ∧ f.F.symm w ∈ H := by
    have h1 : Tendsto f.F.symm (𝓝 0) (𝓝 c) := by
      have := f.F.symm.continuous.tendsto 0
      rwa [← hf0, f.F.symm_apply_apply, hf0] at this
    exact h1.eventually hev
  obtain ⟨r₀, hr₀, hr₁⟩ := Metric.eventually_nhds_iff.1 hev'
  set r := min r₀ (min (-g (t - δ)) (g (t + δ))) with hr
  have r0 : 0 < r := lt_min hr₀ (lt_min (by linarith) g2)
  have k1 : ∀ q, ‖f.F q‖ < r → pt q ∉ K ∧ q ∈ H := fun q hq => by
    have := hr₁ (y := f.F q) (by rw [dist_zero_right]; exact hq.trans_le (min_le_left _ _))
    rwa [f.F.symm_apply_apply] at this
  have k2 : ∀ q, ‖f.F q‖ < r → pt q ∈ X.trace → (f.F q).im = 0 := fun q hq hqX => by
    obtain ⟨u, hu, e⟩ := hqX
    have h1 : u ∈ Ioo (t - δ) (t + δ) := by
      by_contra h
      exact (k1 q hq).1 ⟨u, ⟨hu, h⟩, e⟩
    have h2 := hN0 u (hδN (Ioo_subset_Icc_self h1)).1
    change (f.F (value (X.run u))).im = 0 at h2
    rwa [e] at h2
  have k3 : ∀ q, ‖f.F q‖ < r → (f.F q).im = 0 → pt q ∈ X.trace := fun q hq hq0 => by
    have h1 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hq)
    have h3 : r ≤ -g (t - δ) := (min_le_right _ _).trans (min_le_left _ _)
    have h4 : r ≤ g (t + δ) := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc (by linarith) hgc (show (f.F q).re ∈ Icc (g (t - δ)) (g (t + δ)) from ⟨by linarith, by linarith⟩)
    have h5 : f.F (value (X.run u)) = f.F q := Complex.ext e ((hN0 u (hδN hu).1).trans hq0.symm)
    rw [← f.F.injective h5, N79_1Cross.pt_value (hT.finite u (Ioo_subset_Ico_self (hδN hu).2))]
    exact ⟨u, Ioo_subset_Icc_self (hδN hu).2, rfl⟩
  have key : ∀ (σ : Side) (q₀ : ℂ), ‖f.F q₀‖ < r → 0 < σ.opp.sign * (f.F q₀).im → (onRight X q₀ ↔ σ = .right) := fun σ q₀ hq₀ hq₁ => by
    set B : Set ℂ := {w | ‖w‖ < r ∧ 0 < σ.opp.sign * w.im} with hB
    have hBc : Convex ℝ B := by
      have h1 : B = ball 0 r ∩ (Complex.imLm ⁻¹' {y | 0 < σ.opp.sign * y}) := by ext w; simp [hB]
      rw [h1]
      refine (convex_ball _ _).inter (Convex.linear_preimage ?_ _)
      cases σ <;> simp only [Side.opp, Side.sign]
      · have : {y : ℝ | 0 < 1 * y} = Ioi 0 := by ext y; simp
        rw [this]; exact convex_Ioi _
      · have : {y : ℝ | 0 < -1 * y} = Iio 0 := by ext y; simp
        rw [this]; exact convex_Iio _
    set V : Set ℂ := f.F.symm '' B with hV
    have hVm : ∀ w, w ∈ V ↔ f.F w ∈ B := fun w => by rw [hV, f.F.symm.image_eq_preimage_symm]; rfl
    have hVc : IsPreconnected V := hBc.isPreconnected.image _ f.F.symm.continuous.continuousOn
    have hVX : V ⊆ H \ X.finiteTrace := fun w hw => by
      have h1 := (hVm w).1 hw
      refine ⟨(k1 w h1.1).2, fun h2 => ?_⟩
      have h3 := h1.2
      rw [k2 w h1.1 h2, mul_zero] at h3; exact lt_irrefl _ h3
    have hqV : q₀ ∈ V := (hVm _).2 ⟨hq₀, hq₁⟩
    obtain ⟨𝔭, hat⟩ := Msc.exists_at hG (hVX hqV).1 (hVX hqV).2
    rw [Msc.onRight_iff hat]
    have hp := hat.1
    have hVd : V ⊆ points 𝔭.dom := by
      have hz := Msc.at_dom hat
      obtain ⟨w, -, hw⟩ := hp.2.2.2.1
      rw [hw] at hz ⊢
      rw [connectedComponentIn_eq hz]
      exact hVc.subset_connectedComponentIn hqV hVX
    let q : ℝ → ℂ := fun x => f.F.symm (((σ.opp.sign * x : ℝ) : ℂ) * Complex.I)
    have hFq : ∀ x, f.F (q x) = ((σ.opp.sign * x : ℝ) : ℂ) * Complex.I := fun x => f.F.apply_symm_apply _
    have hσ : σ.opp.sign * σ.opp.sign = 1 := Msc.sign_sq _
    have hσ' : |σ.opp.sign| = 1 := by cases σ <;> simp [Side.opp, Side.sign]
    have hqV' : ∀ x ∈ Ioo 0 r, q x ∈ V := fun x hx => by
      rw [hVm, hFq]
      refine ⟨?_, ?_⟩
      · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, hσ', one_mul, abs_of_pos hx.1]; exact hx.2
      · rw [Complex.im_ofReal_mul, Complex.I_im, mul_one, ← mul_assoc, hσ, one_mul]; exact hx.1
    obtain ⟨-, -, -, c4, -⟩ := N4_5J.pocket_facts hp
    obtain ⟨hfin, -, -⟩ := chart_cl hT.simple hX1 hp
    have hvx : ∀ x ∈ Ioo 0 r, ∃ v ∈ H, localCoord 𝔭.chart v = q x := fun x hx => by
      have h1 := hVd (hqV' x hx)
      rw [← c4] at h1; exact h1
    choose! v hvH hve using hvx
    have hl : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 r := Ioo_mem_nhdsGT r0
    set U := Ultrafilter.of (𝓝[>] (0:ℝ)) with hU
    have hUl : (U : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
    have hUe := hl.filter_mono hUl
    have hcomp : IsCompact (closure half) := isClosed_closure.isCompact
    obtain ⟨p, hpc, hpU⟩ := hcomp.ultrafilter_le_nhds (U.map fun x => pt (v x)) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact mem_map.2 (hUe.mono fun x hx => subset_closure (N4_5.pt_mem_half (hvH x hx))))
    have hpT : Tendsto (fun x => pt (v x)) U (𝓝 p) := hpU
    have hcc : ContinuousOn 𝔭.chart (closure half) := hp.2.2.2.2.1.1.1.2
    have hpc' : 𝔭.chart p = X.run t := by
      have h1 : Tendsto (fun x => 𝔭.chart (pt (v x))) U (𝓝 (𝔭.chart p)) :=
        (hcc p hpc).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hpT, hUe.mono fun x hx => subset_closure (N4_5.pt_mem_half (hvH x hx))⟩)
      have h2 : Tendsto (fun x => pt (q x)) U (𝓝 (pt c)) := by
        have h3 : Continuous fun x => pt (q x) := OnePoint.continuous_coe.comp (f.F.symm.continuous.comp (by fun_prop))
        have h4 : q 0 = c := by
          show f.F.symm (((σ.opp.sign * 0 : ℝ) : ℂ) * Complex.I) = c
          rw [mul_zero, Complex.ofReal_zero, zero_mul, ← hf0, f.F.symm_apply_apply]
        have h5 := (h3.tendsto 0).mono_left ((hUl.trans nhdsWithin_le_nhds) : (U : Filter ℝ) ≤ 𝓝 0)
        rwa [h4] at h5
      rw [← hptc]
      refine tendsto_nhds_unique (h1.congr' ?_) h2
      filter_upwards [hUe] with x hx
      rw [hfin _ (subset_closure (hvH x hx)), hve x hx]
    have hbad := ends_out hp
    have hXt : X.run t ∈ X.trace := ⟨t, Ioo_subset_Icc_self ht, rfl⟩
    rcases N7_3Fin.closed_cases hpc with h1 | h1 | ⟨y, h1⟩
    · obtain ⟨u, hu, rfl⟩ := h1
      have h2 := (N7_3Pocket.dom_in hp (N9_8.image_half hp ▸ mem_image_of_mem _ (N4_5.pt_mem_half hu))).2
      rw [hpc'] at h2; exact absurd hXt h2
    · rw [h1] at hpc'
      exact absurd (hpc' ▸ hin) (show 𝔭.chart pole ∉ half from hp.2.2.2.2.1.1.2.2 ▸ hbad.2)
    have hy0 : y ≠ 0 := fun h => by
      rw [h1, h] at hpc'
      exact (show 𝔭.chart (pt 0) ∉ half from hp.2.2.2.2.1.1.2.1 ▸ hbad.1) (by rw [← hpc'] at hin; simpa [realPt] using hin)
    rcases N78_Myf.ray_cases hy0 𝔭.side with h2 | h2
    · obtain ⟨y', -, e1, e2, -⟩ := Msc.base_pt hp h2
      rw [← e1, ← h1, hpc'] at e2; exact absurd hXt e2
    obtain ⟨r₁, hr₁, h3⟩ := bank_flat hT hX1 hp h2 ht (h1 ▸ hpc') hf
    have h4 : Tendsto v U (𝓝 (y : ℂ)) := by
      rw [h1] at hpT
      exact OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.2 hpT
    obtain ⟨x, h5, h6⟩ := ((h4.eventually (ball_mem_nhds _ hr₁)).and hUe).exists
    have h7 := h3 (v x) (hvH x h6) (by rw [← dist_eq_norm]; exact h5)
    rw [hve x h6, hFq, Complex.im_ofReal_mul, Complex.I_im, mul_one] at h7
    have h8 := h6.1
    cases h9 : 𝔭.side <;> cases h10 : σ <;> rw [h9, h10] at h7 <;> simp only [Side.opp, Side.sign] at h7 <;> simp <;> linarith
  have hball : ∀ᶠ q in 𝓝 c, ‖f.F q‖ < r := by
    have h1 : Tendsto (fun q => ‖f.F q‖) (𝓝 c) (𝓝 ‖f.F c‖) := (continuous_norm.comp f.F.continuous).tendsto c
    rw [hf0, norm_zero] at h1
    exact h1.eventually (gt_mem_nhds r0)
  filter_upwards [hball] with q hq hqX
  have h0 : (f.F q).im ≠ 0 := fun h => hqX (k3 q hq h)
  refine ⟨h0, ?_⟩
  rcases lt_or_gt_of_ne h0 with h | h
  · have := key .right q hq (by show 0 < (-1:ℝ) * _; linarith)
    exact iff_of_true (this.2 rfl) h
  · have := key .left q hq (by show 0 < (1:ℝ) * _; linarith)
    exact iff_of_false (fun h' => by simpa using this.1 h') (not_lt.2 h.le)

end IGBlueprint.Lib.N78_Mzx
