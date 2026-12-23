import IGBlueprint.Lib.N50_2FinGbj
import IGBlueprint.Lib.N63_1FinUms
import IGBlueprint.Lib.N63_1FinSit
import IGBlueprint.Lib.N63_1FinNat

/-!
# Node 50.2, `LaterStep` and `InnerStep`: the common disk has no multiple of the period

`shore_of`: on a fresh shore the common disk is real. `disk_form`: the explicit argument `Aex` is the diagonal of the lift of the common disk plus the
argument of the cover. Both fields have the native heights on a fresh shore, and there both arguments vanish.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (clH_half gi coverIn_pt coverOut_pt gi_mem gi_diff neg_inv_mem neg_inv_inv arg_neg_inv arg_contH H_ne)
open IGBlueprint.Lib.N47_2FinLaw (cl_iff isOpen_H convex_H conf_neginv)
open IGBlueprint.Lib.N42_1Fin (Conf)
open IGBlueprint.Lib.N47_4Fin (dg)
open IGBlueprint.Host (common outD)
open IGBlueprint.Lib.N63_1Fin (outC_inj com_spec depths Shr Inc fr ft pos fr_iff cor Dep Arcs ft_pole shr_of exch_cl exch_exch pos_nonneg)

variable {d : Host} {F : SphereMap} {C : Chamber}

theorem Fra.inc (h : Fra d F C) : Inc (F ∘ exchange) where
  cont := h.strip'.1.1.2
  up := fun _ hp => h.sub (h.strip'.1.1.1.2.2.1.mapsTo hp)
  inj := h.strip'.1.1.1.2.2.1.injOn
  diff := h.rdiff

/-- Where the common disk is inside the half-plane, the outer coordinate is `Mo`. -/
theorem com_in (hX : N63_1Fin.Sit d) (hc : d.clean) (S : Site d) (R : resolved d) (h : Fra d F C) {z : ℂ} (hz : z ∈ closure H) (hv : Rch F z ∈ H) :
    common d (pt z) = pt (Mo d F z) := by
  obtain ⟨h1, h2⟩ := com_spec hX R (clH_half hz)
  refine outC_inj hc h1 (subset_closure ⟨_, neg_inv_mem (gi_mem S.q_mem hv), rfl⟩) ?_
  rw [h2]
  have h3 := h.eq (exch_cl (clH_half hz))
  show inD d (exchange (pt z)) = d.inC (exchange (pt (-(gi d.q (Rch F z))⁻¹)))
  rw [← h3, N6_3.exchange_pt (H_ne (neg_inv_mem (gi_mem S.q_mem hv))), neg_inv_inv, ← coverIn_pt hv, h.val hz]
  rfl

/-- **On a fresh shore the common disk is real.** -/
theorem shore_of (hX : N63_1Fin.Sit d) (hc : d.clean) (S : Site d) (R : resolved d) (h : Fra d F C) : ∃ (s : Side) (X₀ : ℝ), 0 ≤ X₀ ∧
    Shore (Rch F) s X₀ ∧ ∀ x : ℝ, X₀ < s.sign * x → realPt x ∈ fr (depth d) s := by
  have he := depths R
  have hS := shr_of hX hc R S
  obtain ⟨s, hs⟩ : ∃ s : Side, ft (depth d) s ≠ pole := by
    by_contra hn
    push Not at hn
    have h1 : depth d .right = 0 := (ft_pole (e := depth d) .left).1 (hn .left)
    have h2 : depth d .left = 0 := (ft_pole (e := depth d) .right).1 (hn .right)
    have := he.lt
    rw [h1, h2] at this; exact lt_irrefl _ this
  have hfr : ∀ x : ℝ, s.sign * pos (depth d) s < s.sign * x → realPt x ∈ fr (depth d) s := fun x hx => (fr_iff he).2 ⟨hs, hx⟩
  have hreal : ∀ x : ℝ, s.sign * pos (depth d) s < s.sign * x → (Rch F x).im = 0 := fun x hx => by
    refine le_antisymm (not_lt.1 fun hlt => ?_) ?_
    · have h1 := com_in hX hc S R h (real_cl' x) hlt
      obtain ⟨y, hy⟩ := hS.real s _ (hfr x hx)
      have h2 : pt (y : ℂ) = pt (Mo d F x) := hy.trans h1
      have h3 := neg_inv_mem (gi_mem S.q_mem hlt)
      have h4 : (y : ℂ) = Mo d F x := OnePoint.coe_injective h2
      have h5 : 0 < (Mo d F x).im := h3
      rw [← h4, Complex.ofReal_im] at h5
      exact lt_irrefl _ h5
    · have h1 : Rch F x ∈ closure H := ((h.rcont _ (real_cl' x)).mono subset_closure).mem_closure (real_cl' x) fun _ hw => h.rmaps hw
      exact cl_iff.1 h1
  refine ⟨s, _, pos_nonneg he s, ⟨hreal, ?_⟩, hfr⟩
  have hJo : IsOpen {x : ℝ | s.sign * pos (depth d) s < s.sign * x} := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have hJc : {x : ℝ | s.sign * pos (depth d) s < s.sign * x}.OrdConnected := by
    have e : {x : ℝ | s.sign * pos (depth d) s < s.sign * x} = (fun x : ℝ => s.sign * x) ⁻¹' Ioi (s.sign * pos (depth d) s) := rfl
    have hc1 : Convex ℝ ((fun x : ℝ => s.sign * x) ⁻¹' Ioi (s.sign * pos (depth d) s)) :=
      (convex_Ioi _).is_linear_preimage (IsLinearMap.isLinearMap_smul (R := ℝ) (M := ℝ) s.sign)
    rw [e]; exact hc1.ordConnected
  have hm := h.inc.mono hJo hJc fun y hy => ⟨(Rch F y).re, by
    show pt (((Rch F y).re : ℝ) : ℂ) = (F ∘ exchange) (pt y)
    rw [← h.val (real_cl' y)]
    exact congrArg pt (Complex.ext rfl (by simp [hreal y hy]))⟩
  exact fun x y hx hy hxy => hm hx hy hxy

theorem shift_back (Y : HField) (c : ℝ) : shift (shift Y c) (-c) = Y := by
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]; ring

/-- **The field of the common disk.** No multiple of the period is left. -/
theorem disk_form {W : Side → ℝ → ℂ} {t : Side → ℝ} {ρ : ℂ → ℂ → ℝ} (hK : narrow d.K) (hX : N63_1Fin.Sit d) (hc : d.clean) (S : Site d) (R : resolved d)
    (h : Fra d F C) (hA : Arcs d.K (depth d) (field d)) (hN : ∀ s e, boundaryValue (d.native s) e.ray (d.genuine s e))
    (hCt : Ctr W t (Rch F)) (hρ : Crd W t (Rch F) ρ) : ∀ z ∈ H, Aex d F z = dg ρ z + coverArgument (Rch F z) := by
  obtain ⟨hMc, hL, hfld⟩ := disk_raw hK hc S R h
  obtain ⟨s, X₀, hX0, hsh, hfr⟩ := shore_of hX hc S R h
  have he := depths R
  have hS := shr_of hX hc R S
  have hχ0 : chi (dual d.K) ≠ 0 := (N28_4Fin.chi_pos' (N36_2Fin.flw hK.1)).ne'
  obtain ⟨u, hu1, hu2⟩ := (((hCt.shore_top hsh).eventually_gt_atTop 1).and (eventually_gt_atTop X₀)).exists
  set x : ℝ := s.sign * u with hx
  have hxs : X₀ < s.sign * x := by rw [hx, ← mul_assoc, sg_sq, one_mul]; exact hu2
  -- the two parts of the short form vanish
  obtain ⟨-, -, -, -, -, -, -, -, t1⟩ := hρ.far_real hCt hsh hX0 hxs
  have hval : Rch F x = ((Rch F x).re : ℂ) := hsh.eq hxs
  have t2 : Tendsto (fun z => coverArgument (Rch F z)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
    have h1 : Tendsto (Rch F) (𝓝[H] (x : ℂ)) (𝓝[H] (((Rch F x).re : ℝ) : ℂ)) := by
      rw [← hval]
      refine tendsto_nhdsWithin_iff.2 ⟨((h.rcont _ (real_cl' x)).mono subset_closure).tendsto, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz using h.rmaps hz
    exact (cov_lim (s := s) hu1).comp h1
  have t3 : Tendsto (fun z => dg ρ z + coverArgument (Rch F z)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
    have := t1.add t2; rwa [add_zero] at this
  -- the real extension of the outer coordinate
  set g : ℂ → ℂ := localCoord (common d) with hg
  have hgM : ∀ z ∈ H, g z = Mo d F z := fun z hz => by
    show value (common d (pt z)) = _
    rw [com_in hX hc S R h (subset_closure hz) (h.rmaps hz)]; rfl
  set δ : ℝ := s.sign * x - X₀ with hδd
  have hδ : 0 < δ := sub_pos.2 hxs
  have hop : ∀ y : ℝ, |y - x| < δ → X₀ < s.sign * y := fun y hy => by
    have h1 : |s.sign * y - s.sign * x| = |y - x| := by rw [← mul_sub, abs_mul, sg_abs, one_mul]
    rw [← h1, abs_lt] at hy
    linarith [hy.1]
  have hgr : ∀ y : ℝ, X₀ < s.sign * y → common d (pt y) = pt ((cor (common d) y : ℝ) : ℂ) := fun y hy => hS.val (hfr y hy)
  have hgc : ContinuousOn g (ball (x : ℂ) δ ∩ closure H) := fun z hz => by
    have h1 : common d (pt z) ≠ pole := by
      rcases (cl_iff.1 hz.2).lt_or_eq with h1 | h1
      · rw [com_in hX hc S R h hz.2 (h.rmaps h1)]; exact OnePoint.coe_ne_infty _
      · have h2 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl h1.symm
        rw [h2, hgr z.re (hop _ (by
          have h3 := hz.1
          rwa [h2, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at h3))]
        exact OnePoint.coe_ne_infty _
    have h2 : ContinuousAt value (common d (pt z)) := N4_5.continuousAt_value h1
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := common d ∘ pt) h2
      ((hS.inc.cont (pt z) (clH_half hz.2)).comp OnePoint.continuous_coe.continuousWithinAt fun w hw => clH_half hw.2)
  have hgd : DifferentiableOn ℂ g H := hS.inc.diff
  have hgi : InjOn g H := fun z hz w hw e => hMc.inj hz hw (by rw [← hgM z hz, ← hgM w hw, e])
  have hgm : MapsTo g H H := fun z hz => by rw [hgM z hz]; exact hMc.maps hz
  obtain ⟨L, hLp⟩ := N29_5Fin.exists_pairLift convex_H isOpen_H ⟨Complex.I, I_mem⟩ Subset.rfl subset_closure hgd hgd.continuousOn hgi
  obtain ⟨G, r, -, hr, hrδ, hRH, hGu, hGl, hGre, -, -⟩ := real_lift_on (S := H) Subset.rfl subset_closure (x₀ := x) hδ hgc hgd hgi hgm
    (fun y hy => by show (value (common d (pt y))).im = 0; rw [hgr y (hop y hy)]; exact Complex.ofReal_im _) hLp
  have hxr : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self hr
  have hGx : (G x).re = cor (common d) x := by
    rw [hGu _ hxr (by simp)]; rfl
  -- the boundary values
  have hb1 := N62_8Fin.bv_shift (c := -(Side.left.θ * chi (dual d.K))) (hN .left s)
  have hb2 := N62_8Fin.bv_shift (c := -(Side.left.θ * chi (dual d.K))) (hA.read .left s)
  have e1 : d.native .left = shift (centeredOut (dual d.K) d.g) (Side.left.θ * chi (dual d.K)) := by
    show shift (centeredOut (dual d.K) d.g) ((Side.left.θ + π - π) * chi (dual d.K)) = _
    rw [add_sub_cancel_right]
  rw [e1, shift_back] at hb1
  have hb2' : boundaryValue (ofl d) (realPt ⁻¹' fr (depth d) s) (d.genuine .left s + -(Side.left.θ * chi (dual d.K))) := by
    have e2 : shift (shift (ofl d) (Side.left.θ * chi (dual d.K))) (-(Side.left.θ * chi (dual d.K))) = ofl d := shift_back _ _
    rw [← e2]; exact hb2
  have hcm : cor (common d) x ∈ s.ray := by
    obtain ⟨y, hy, e⟩ := hS.maps he (hfr x hxs)
    have e' : pt (y : ℂ) = pt ((cor (common d) x : ℝ) : ℂ) := e.trans (hgr x hxs)
    have := Complex.ofReal_injective (OnePoint.coe_injective e')
    rw [← this]; exact hy
  have t4 := bv_int hχ0 hfld hMc.inj hMc.maps hL hr hRH (fun z hz => (hGu z hz.1 (le_of_lt hz.2)).trans (hgM z hz.2)) hGl hGre
    (I := {y : ℝ | X₀ < s.sign * y}) (J := s.ray) (isOpen_lt continuous_const (continuous_const.mul continuous_id)) hxs
    (isOpen_lt continuous_const (continuous_const.mul continuous_id)) (by rw [hGx]; exact hcm) hb1 (N62_8Fin.bv_mono hb2' fun y hy => hfr y hy)
  -- two arguments of one map
  have hL2 : Lift H (Mo d F) (fun z => dg ρ z + coverArgument (Rch F z)) := by
    have l1 := dg_lift h.rdiff (h.rinj.mono subset_closure) (N27_3Fin.pairLift_mono hρ.pair subset_closure)
    have l2 := N59_2Fin.lift_cover S.q_mem
    refine ⟨l1.1.add (l2.1.comp h.rdiff.continuousOn h.rmaps), fun z hz => ?_⟩
    have k2 := l2.2 _ (h.rmaps hz)
    have e2 : Mo d F =ᶠ[𝓝 z] localCoord (coverOut d.q) ∘ Rch F := by
      filter_upwards [isOpen_H.mem_nhds hz] with w hw
      show _ = value (coverOut d.q (pt (Rch F w)))
      rw [coverOut_pt S.q_mem (h.rmaps hw)]; rfl
    have dd : DifferentiableAt ℂ (localCoord (coverOut d.q)) (Rch F z) := by
      by_contra hn; exact k2.1 (deriv_zero_of_not_differentiableAt hn)
    show ArgOf (dg ρ z + coverArgument (Rch F z)) (deriv (Mo d F) z)
    rw [e2.deriv_eq, deriv_comp z dd (h.rdiff.differentiableAt (isOpen_H.mem_nhds hz)), add_comm]
    exact N49_1Fin.ArgOf.mul' k2 (l1.2 z hz)
  intro z hz
  have hnb : (𝓝[H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_cl' x)
  have h1 := t4.sub t3
  rw [sub_zero] at h1
  have h2 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with w hw using N7_3Fin.lift_diff convex_H.isPreconnected hL hL2 hz hw))
  exact (sub_eq_zero.1 h2.symm)

/-- The field of the common disk with the lift from the walks. -/
theorem disk_field {W : Side → ℝ → ℂ} {t : Side → ℝ} {ρ : ℂ → ℂ → ℝ} (hK : narrow d.K) (hX : N63_1Fin.Sit d) (hc : d.clean) (S : Site d) (R : resolved d)
    (h : Fra d F C) (hA : Arcs d.K (depth d) (field d)) (hN : ∀ s e, boundaryValue (d.native s) e.ray (d.genuine s e))
    (hCt : Ctr W t (Rch F)) (hρ : Crd W t (Rch F) ρ) :
    ofl d = coordField hWin (Mo d F) (fun z => dg ρ z + coverArgument (Rch F z)) (chi (dual d.K)) (centeredOut (dual d.K) d.g) := by
  obtain ⟨-, -, hfld⟩ := disk_raw hK hc S R h
  have h1 := disk_form hK hX hc S R h hA hN hCt hρ
  refine hfld.trans (N14_1.pullAdd_congrOn (V := hWin) (fun _ _ => rfl) (fun z hz => ?_) _)
  show -chi (dual d.K) * Aex d F z = -chi (dual d.K) * _
  rw [h1 z hz]

end IGBlueprint.Lib.N50_2Fin
