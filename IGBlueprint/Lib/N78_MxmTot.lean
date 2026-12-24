import IGBlueprint.Lib.N78_MxmSid
import IGBlueprint.Lib.N78_MxmMea
import IGBlueprint.Lib.N78_MuaTrp
import IGBlueprint.Lib.N79_1RulLevTrn
import IGBlueprint.Lib.N78_MhgEdg
import IGBlueprint.Lib.N78_MvpTur

/-!
# Node 78.1, `terminal_limit`: mean and turn at one place of the edge, in a coordinate which makes the place finite

`G = mob 1 β`, `G z = z/(β z + 1)`: with `β = 0` the coordinate of the chamber, with `β x' + 1 = 0` a coordinate in which the leave is the real point `x'`. `Qp β t` is the place
`G t` on the sphere. `total_lim`: `mean + χ τ` read through `G` tends at `x'` to the height of the edge.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N78_Mxm

open IGBlueprint IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N79_1RulHld IGBlueprint.Lib.N78_Mua
open IGBlueprint.E3 (HeldPath SideChart)
open IGBlueprint.Lib.N79_1Rul (IsLast)

variable {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber} {β : ℝ}

/-- The boundary place of the Moebius coordinate. -/
def Qp (β t : ℝ) : Sph := if β * t + 1 = 0 then pole else realPt (1 * t / (β * t + 1))

theorem mob_pt {t : ℝ} (h : β * t + 1 ≠ 0) : pt (mob 1 β t) = Qp β t := by
  unfold Qp; rw [ite_eq_right h, mob_real]; rfl

theorem qp_mem (β t : ℝ) : Qp β t ∈ closure half \ half := by
  unfold Qp
  split_ifs
  · exact ⟨N4_5.pole_mem_closure_half, fun ⟨z, _, h⟩ => OnePoint.coe_ne_infty _ h⟩
  · exact ⟨N9_8.realPt_mem_closure_half _, N7_3Fin.realPt_not_half _⟩

theorem mob_punct (β t : ℝ) : Tendsto (fun z : ℂ => pt (mob 1 β z)) (𝓝[≠] (t : ℂ)) (𝓝 (Qp β t)) := by
  by_cases h : β * t + 1 = 0
  · have hβ : β ≠ 0 := by rintro rfl; simp at h
    have ht : t ≠ 0 := by rintro rfl; simp at h
    unfold Qp; rw [ite_eq_left h]
    refine (OnePoint.tendsto_coe_infty (X := ℂ)).comp ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have h1 : Tendsto (fun z : ℂ => (β : ℂ) * z + 1) (𝓝[≠] (t : ℂ)) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz h2 => hz ?_⟩
      · have : Continuous fun z : ℂ => (β : ℂ) * z + 1 := by fun_prop
        refine ((this.tendsto (t : ℂ)).mono_left nhdsWithin_le_nhds).trans_eq ?_
        congr 1; exact_mod_cast h
      · have h3 : (β : ℂ) * t + 1 = 0 := by exact_mod_cast h
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hβ) (by rw [mem_singleton_iff] at h2; linear_combination h2 - h3)
    have h2 : Tendsto (fun z : ℂ => ‖((β : ℂ) * z + 1)⁻¹‖) (𝓝[≠] (t : ℂ)) atTop := by
      have h4 := (tendsto_norm_nhdsNE_zero (E := ℂ)).comp h1
      exact h4.inv_tendsto_nhdsGT_zero.congr fun z => (norm_inv _).symm
    have h3 : Tendsto (fun z : ℂ => ‖((1 : ℝ) : ℂ) * z‖) (𝓝[≠] (t : ℂ)) (𝓝 ‖(t : ℂ)‖) := by
      have : Continuous fun z : ℂ => ‖((1 : ℝ) : ℂ) * z‖ := by fun_prop
      refine ((this.tendsto (t : ℂ)).mono_left nhdsWithin_le_nhds).trans_eq ?_
      simp
    refine (h3.pos_mul_atTop (norm_pos_iff.2 (Complex.ofReal_ne_zero.2 ht)) h2).congr fun z => ?_
    show ‖((1 : ℝ) : ℂ) * z‖ * ‖((β : ℂ) * z + 1)⁻¹‖ = ‖mob 1 β z‖
    unfold mob; rw [div_eq_mul_inv, norm_mul (((1 : ℝ) : ℂ) * z)]
  · rw [← mob_pt h]
    exact ((OnePoint.continuous_coe.tendsto _).comp (mob_diff (by exact_mod_cast h)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds

theorem half_punct (t : ℝ) : 𝓝[H] (t : ℂ) ≤ 𝓝[≠] (t : ℂ) := nhdsWithin_mono _ fun z hz h => by
  have h1 : 0 < z.im := hz
  rw [show z = (t : ℂ) from h] at h1; simp at h1

theorem den_punct (β t : ℝ) : ∀ᶠ s in 𝓝[≠] t, β * s + 1 ≠ 0 := by
  by_cases h : β * t + 1 = 0
  · have hβ : β ≠ 0 := by rintro rfl; simp at h
    exact eventually_nhdsWithin_of_forall fun s hs h1 => hs (mul_left_cancel₀ hβ (by linarith))
  · have hc : Continuous fun s : ℝ => β * s + 1 := by fun_prop
    exact (hc.continuousAt.eventually_ne h).filter_mono nhdsWithin_le_nhds

/-- The places near `x'` on the real line. -/
theorem qp_near (β t : ℝ) : Tendsto (Qp β) (𝓝[≠] t) (𝓝[closure half \ half] (Qp β t)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun s => qp_mem β s⟩
  have h1 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] t) (𝓝[≠] (t : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s hs h => hs (Complex.ofReal_injective h)⟩
  exact ((mob_punct β t).comp h1).congr' ((den_punct β t).mono fun s hs => mob_pt hs)

/-- The chart in the Moebius coordinate at a boundary point. -/
theorem chart_mob (hm : D.marked) {t : ℝ} {q : ℂ} (h : D.chart (Qp β t) = pt q) :
    Tendsto (fun z => localCoord D.chart (mob 1 β z)) (𝓝[H] (t : ℂ)) (𝓝 q) := by
  have h1 : Tendsto (fun z => pt (mob 1 β z)) (𝓝[H] (t : ℂ)) (𝓝[closure half] (Qp β t)) := tendsto_nhdsWithin_iff.2
    ⟨(mob_punct β t).mono_left (half_punct t), eventually_nhdsWithin_of_forall fun z hz => subset_closure ⟨_, mob_mem one_pos hz, rfl⟩⟩
  have h2 := ((N79_1Rul.chart_cont hm) _ (qp_mem β t).1).tendsto.comp h1
  rw [h] at h2
  exact (N74_1Full.continuousAt_value' q).tendsto.comp h2

/-- **Near a place of the edge with a half disc the wall is the edge.** -/
theorem near_edge (hs : D.U ⊆ I.strip) (hm : D.marked) {y δ : ℝ} (hδ : 0 < δ) (hsub : pt '' Dsc I.modulus y δ ⊆ D.U) {ξ : Sph} (hξ : ξ ∈ closure half)
    (h : D.chart ξ = pt (ed I.modulus y)) {N : Set ℝ} (hN : N ∈ 𝓝 y) :
    ∀ᶠ ζ in 𝓝[closure half \ half] ξ, ∃ y' ∈ N, D.chart ζ = pt (ed I.modulus y') := by
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 hN
  have h2 : pt '' ball (ed I.modulus y) (min δ ε) ∈ 𝓝 (D.chart ξ) := by
    rw [h]; exact (OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨_, mem_ball_self (lt_min hδ hε), rfl⟩
  have h3 := (((N79_1Rul.chart_cont hm) ξ hξ).mono (sdiff_subset (t := half))).tendsto.eventually h2
  filter_upwards [h3, self_mem_nhdsWithin] with ζ ⟨w, hw, e⟩ hζ
  have c1 : pt w ∈ closure D.U := e ▸ N79_1Rul.chart_image hm ⟨ζ, hζ.1, rfl⟩
  have c2 : w.re ≤ I.modulus := by
    have h4 : w ∈ closure {z : ℂ | z.re ∈ Ioo 0 I.modulus} := closure_pt.1 (closure_mono hs c1)
    exact closure_minimal (fun z hz => hz.2.le) (isClosed_le Complex.continuous_re continuous_const) h4
  have c3 : pt w ∉ D.U := fun h4 => by
    rw [← (N79_1Rul.chart_strip hm).1.1.1.2.2.1.image_eq] at h4
    obtain ⟨u, hu, hu'⟩ := h4
    exact hζ.2 (N79_1Rul.chart_inj hm (subset_closure hu) hζ.1 (hu'.trans e) ▸ hu)
  have c4 : w.re = I.modulus := c2.eq_or_lt.resolve_right fun h4 => c3 (hsub ⟨w, ⟨(mem_ball.1 hw).trans_le (min_le_left _ _), h4⟩, rfl⟩)
  have c5 : w = ed I.modulus w.im := Complex.ext (by rw [ed_re]; simp [c4]) (by rw [ed_im]; simp)
  refine ⟨w.im, h1 ?_, by rw [← e, ← c5]⟩
  have h5 := (mem_ball.1 hw).trans_le (min_le_right _ _)
  rwa [c5, ed_dist, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at h5

/-- The turn in the Moebius coordinate (`lift_mob` for any map). -/
theorem lift_pull {f : ℂ → ℂ} {τ : ℂ → ℝ} (β : ℝ) (h : Lift H f τ) : Lift H (fun z => f (mob 1 β z)) fun z => τ (mob 1 β z) - 2 * dag β z := by
  have hm : MapsTo (mob 1 β) H H := fun z hz => mob_mem one_pos hz
  refine ⟨(h.1.comp (fun z hz => (mob_diff (den_ne hz)).continuousAt.continuousWithinAt) hm).sub (continuousOn_const.mul dag_cont), fun z hz => ?_⟩
  obtain ⟨h0, h1⟩ := h.2 _ (hm hz)
  have hd : DifferentiableAt ℂ f (mob 1 β z) := differentiableAt_of_deriv_ne_zero h0
  have e : deriv (fun z => f (mob 1 β z)) z = deriv f (mob 1 β z) * (((1 : ℝ) : ℂ) / ((β : ℂ) * z + 1) ^ 2) :=
    (hd.hasDerivAt.comp z (mob_diff (α := 1) (den_ne hz))).deriv
  have hn := den_ne (β := β) hz
  have h3 : ArgOf (-(dag β z) + -(dag β z)) (((1 : ℝ) : ℂ) / ((β : ℂ) * z + 1) ^ 2) := by
    have := N78_Mvp.argOf_mul' (N78_Mvp.argOf_inv hn) (N78_Mvp.argOf_inv hn)
    rwa [show ((1 : ℝ) : ℂ) / ((β : ℂ) * z + 1) ^ 2 = ((β : ℂ) * z + 1)⁻¹ * ((β : ℂ) * z + 1)⁻¹ by
      rw [Complex.ofReal_one, one_div, sq, mul_inv]]
  show ArgOf (τ (mob 1 β z) - 2 * dag β z) _
  rw [e, show τ (mob 1 β z) - 2 * dag β z = τ (mob 1 β z) + (-(dag β z) + -(dag β z)) by ring]
  exact N78_Mvp.argOf_mul' ⟨h0, h1⟩ h3

variable {p : PairParameters}

/-- **Mean and turn at a place of the edge.** -/
theorem total_lim (hI : I.marked) (hA : HeldPath I A second) (hD : IsLast I A second D) {v : Word} (hv : I.terminalWord p second A D v) {τ : ℂ → ℝ}
    (hτ : Lift H (localCoord D.chart) τ) {Φ : ℂ → ℂ} {α : ℂ → ℝ} (hS : SideChart I (I.pieces A second).1 (localCoord D.chart Complex.I) Φ α)
    {y δ : ℝ} (hy : y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∉ I.rightBank.changes) (hδ : 0 < δ) (hsub : pt '' Dsc I.modulus y δ ⊆ D.U)
    {x₀ x : ℝ} (h0 : 0 < x₀) (h0β : 0 < β * x₀ + 1) (harc : ∀ᶠ ξ in 𝓝 (1 * x₀ / (β * x₀ + 1)), D.chart (realPt ξ) ∈ (I.pieces A second).1.trace)
    (ht : Tendsto (fun ζ => τ ζ - α (invFunOn Φ QuantumZipper.H (localCoord D.chart ζ))) (𝓝[H] ((1 * x₀ / (β * x₀ + 1) : ℝ) : ℂ)) (𝓝 0))
    (hx : x ≠ 0) (hne : x₀ ≠ x) (hiff : x₀ < x ↔ 0 < x) (hc : D.chart (Qp β x) = pt (ed I.modulus y)) :
    Tendsto (fun z => v.mean p.q (mob 1 β z) + chi p.q * τ (mob 1 β z)) (𝓝[H] (x : ℂ)) (𝓝 (I.rightHeight p y + (if second then p.d else 0))) := by
  have hm : D.marked := hD.1.2.1
  obtain ⟨B, o⟩ := id hA
  have hne' : (closure D.U ∩ I.oneEdge).Nonempty := ⟨_, N79_1Rul.leave_mem hm, hD.2⟩
  have hp : pole ∉ closure D.U := (N78_Mto.last_facts hI o hD.1 hne').2.2.2
  have hs : D.U ⊆ I.strip := by
    obtain ⟨⟨z, -, hz⟩, -⟩ := hD.1
    rw [hz]; exact (connectedComponentIn_subset _ _).trans Set.sdiff_subset
  obtain ⟨Y, M, S, one, below⟩ := exists_sd hI hA hD hS
  obtain ⟨d1, d2, d3⟩ := disk_map hm hs
  have hyY := below y δ hδ hsub
  have hG : MapsTo (mob 1 β) H H := fun z hz => mob_mem one_pos hz
  have hGi : InjOn (mob 1 β) H := fun a ha b hb e => by
    have h1 := (div_eq_div_iff (den_ne (β := β) ha) (den_ne (β := β) hb)).1 e
    push_cast at h1
    linear_combination h1
  have hGd : DifferentiableOn ℂ (mob 1 β) H := fun z hz => (mob_diff (den_ne hz)).differentiableAt.differentiableWithinAt
  -- the turn
  have fine : ∀ t : ℝ, ∃ q : ℂ, D.chart (Qp β t) = pt q := fun t =>
    exists_pt fun h => hp (h ▸ N79_1Rul.chart_image hm ⟨_, (qp_mem β t).1, rfl⟩)
  have hcE : ContinuousAt (fun t : ℝ => 1 * t / (β * t + 1)) x₀ := ContinuousAt.div (by fun_prop) (by fun_prop) h0β.ne'
  have hqE : ∀ᶠ t in 𝓝 x₀, D.chart (Qp β t) ∈ (I.pieces A second).1.trace := by
    have hc : Continuous fun s : ℝ => β * s + 1 := by fun_prop
    filter_upwards [hcE.eventually harc, hc.continuousAt.eventually_ne h0β.ne'] with t h1 h2
    unfold Qp; rwa [ite_eq_right h2]
  have offE : ∀ q : ℂ, pt q ∈ (I.pieces A second).1.trace →
      q ∉ connectedComponentIn (I.openStrip \ pt ⁻¹' (I.pieces A second).1.trace) (localCoord D.chart Complex.I) := fun q hq h =>
    (connectedComponentIn_subset _ _ h).2 hq
  obtain ⟨q₀, hq₀⟩ := fine x₀
  have hx₀' : 0 < 1 * x₀ / (β * x₀ + 1) := div_pos (by linarith) h0β
  have turn := edge_turn (Y := Y) (τ := fun z => τ (mob 1 β z) - 2 * dag β z) (φ := fun z => localCoord D.chart (mob 1 β z)) (x₀ := x₀) (x := x) (y := y) (q₀ := q₀)
    S hS.2.2.1 (fun ξ y' hy' hl => hS.2.2.2.2 ξ y' (fun h => by
      have := one _ h (by simp); simp at this; linarith) hl)
    (d1.comp hGd hG) (fun a ha b hb e => hGi ha hb (d2 (hG ha) (hG hb) e)) (fun z hz => E3.Piece.chart_mem I A second D hD.1 _ (hG hz))
    (lift_pull β hτ) hne hyY
    (by
      filter_upwards [hqE] with t h1
      obtain ⟨q, hq⟩ := fine t
      exact ⟨q, offE q (hq ▸ h1), chart_mob hm hq⟩)
    (chart_mob hm hq₀) (fun y' hy' e => by
      have h1 : pt q₀ ∈ (I.pieces A second).1.trace := hq₀ ▸ hqE.self_of_nhds
      have := one q₀ h1 (by rw [e, ed_re]; simp)
      rw [e, ed_im] at this; simp at this; linarith)
    (by
      have h1 := (qp_near β x).eventually (near_edge hs hm hδ hsub (qp_mem β x).1 hc univ_mem)
      filter_upwards [eventually_nhdsWithin_iff.1 h1] with t h2
      by_cases h3 : t = x
      · subst h3; exact ⟨_, S.edge_out y, chart_mob hm hc⟩
      · obtain ⟨y', -, h4⟩ := h2 h3
        exact ⟨_, S.edge_out y', chart_mob hm h4⟩)
    (chart_mob hm hc)
    (by
      have h1 := ht.comp (mob_tendsto (α := 1) (β := β) one_pos h0β.ne')
      have h2 := dag_lim (α := 1) (β := β) one_pos h0.ne' h0β.ne'
      rw [show (QAbs.τ (1 * x₀ / (β * x₀ + 1)) - QAbs.τ x₀) / 2 = 0 by unfold QAbs.τ; rw [ite_eq_left hx₀', ite_eq_left h0]; ring] at h2
      have h3 := h1.sub (h2.const_mul 2)
      rw [mul_zero, sub_zero] at h3
      refine h3.congr fun z => ?_
      exact sub_right_comm (τ (mob 1 β z)) (α (invFunOn Φ QuantumZipper.H (localCoord D.chart (mob 1 β z)))) (2 * dag β z))
  have eτ : (if x₀ < x then π / 2 else -(3 * π / 2)) = QAbs.τ x := by unfold QAbs.τ; simp only [hiff]
  rw [eτ] at turn
  -- the mean
  obtain ⟨T, u1, u2⟩ := pull_ext p.q v β
  have fin2 : {t : ℝ | β * t + 1 ≠ 0 ∧ 1 * t / (β * t + 1) ∈ v.breaks}.Finite := by
    refine Set.Finite.of_finite_image (f := fun t => 1 * t / (β * t + 1)) (v.breaks.finite_toSet.subset ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩; exact ht.2
    · intro a ha b hb hab
      have h1 := (div_eq_div_iff ha.1 hb.1).1 hab
      linear_combination h1
  have fin3 : ∀ᶠ t in 𝓝[≠] x, t ∉ {t : ℝ | β * t + 1 ≠ 0 ∧ 1 * t / (β * t + 1) ∈ v.breaks} := by
    have h1 : ({t : ℝ | β * t + 1 ≠ 0 ∧ 1 * t / (β * t + 1) ∈ v.breaks} \ {x})ᶜ ∈ 𝓝 x := (fin2.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with t h2 h3 h4 using h2 ⟨h4, h3⟩
  have near := (qp_near β x).eventually (near_edge hs hm hδ hsub (qp_mem β x).1 hc
    ((N78_Mhg.ok_near (I := I) (t := y) hy).and (N79_1Rul.right_near (p := p) hI hy)))
  have mean := rem_lim (x := x) (c := I.rightHeight p y + (if second then p.d else 0) - chi p.q * QAbs.τ x) u1 u2 (by
    filter_upwards [near, fin3, den_punct β x, (tau_near hx).filter_mono nhdsWithin_le_nhds] with t ⟨y', ⟨h1, h2⟩, h3⟩ h4 h5 h6
    have h7 : D.chart (realPt (1 * t / (β * t + 1))) = pt (ed I.modulus y') := by rw [← h3]; unfold Qp; rw [ite_eq_right h5]
    have h8 := hv.2.2 _ (fun h => h4 ⟨h5, h⟩) y' h7 h1
    have h9 : v.heights p.q (1 * t / (β * t + 1)) = I.rightHeight p y' + (if second then p.d else 0) - chi p.q * QAbs.τ (1 * t / (β * t + 1)) := h8
    unfold pullH
    rw [h9, h2, h6]; ring)
  refine ((mean.add (turn.const_mul (chi p.q))).congr fun z => ?_).trans_eq ?_
  · ring
  · congr 1; ring

end IGBlueprint.Lib.N78_Mxm
