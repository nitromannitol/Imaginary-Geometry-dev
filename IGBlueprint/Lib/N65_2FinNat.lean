import IGBlueprint.Lib.N65_2FinRea
import IGBlueprint.Lib.N65_2FinEmb
import IGBlueprint.Lib.N60_4FinStp
import IGBlueprint.Lib.N47_2FinPieDsc
import IGBlueprint.Lib.N60_3FinArm

/-!
# Node 65.2: real points which a late comparison has seen (`NativeStep`)

`stem_off`: the path up to a time before the cut misses the slit of the comparison. So the root of the comparison, the other end of the slit, is still
accessible from `0` at the time `τ` of the real point (`stem_closure`), and `sheet_of` gives the turn up to `τ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N65_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverTip_zero)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N57_2Fin (wp wp_up wp_ne wc_wp)
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N47_2Fin (Whole turn_frame placeStep pre_of_ordered)
open IGBlueprint.Lib.N60_3Fin (Late)

theorem lapOf_wp (η : ℝ) : lapOf (wp η) = η / (2 * π) := by
  unfold lapOf coverLap
  by_cases h : η = 0
  · subst h
    rw [Complex.ofReal_zero, N57_2Fin.wp_zero]
    show -1 / (fullTurn * (0 : ℂ).re) = _
    simp
  · have h1 : wp (η : ℂ) = pt (((-η⁻¹ : ℝ)) : ℂ) := by
      unfold wp; rw [N59_2Fin.exchange_of_ne (Complex.ofReal_ne_zero.2 h)]; congr 1; push_cast; rfl
    rw [h1]
    show -1 / (fullTurn * ((-η⁻¹ : ℝ) : ℂ).re) = _
    rw [Complex.ofReal_re]; unfold fullTurn; have := Real.pi_pos.ne'; field_simp

section Late

variable {d : Fusion} {c : Candidate} {r : ℝ≥0} (hW : Whole (Fusion.r d)) (hL : Late d c r)
include hW hL

/-- The end of the cut path is visited once. -/
theorem tip_new {s : ℝ≥0} (hs : s < r) : (Fusion.r d).tip s ≠ (Fusion.r d).tip r := fun e => by
  have hr : 0 < r := (zero_le (a := s)).trans_lt hs
  have hb : (c.banks d.K d.w d.u d.g).bandLaw d.K ((Fusion.r d).arc r) := by
    rw [show (Fusion.r d).arc r = _ from hL.rep.2]; exact hL.comp.2.2.1
  have hp := pre_of_ordered hb.1
  have hm : ∀ s, ((Fusion.r d).arc r).finish ∈ (c.banks d.K d.w d.u d.g s).trace := fun s => by
    rw [← (hp.walk s).2.1]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨v, hv⟩ := encard_eq_one.1 (hp.once _ ⟨hm _, hm _⟩)
  have h1 : (1 : ℝ) ∈ ((Fusion.r d).arc r).times ((Fusion.r d).arc r).finish := ⟨⟨zero_le_one, le_rfl⟩, rfl⟩
  have h2 : N47_2Fin.clk (Fusion.r d) r (s / r) ∈ ((Fusion.r d).arc r).times ((Fusion.r d).arc r).finish :=
    ⟨N47_2Fin.clk_mem _ _, by rw [hW.arc_run hr hs.le, hW.arc_finish, e]⟩
  rw [hv] at h1 h2
  exact (hW.clk_lt hs).ne (h2.trans h1.symm)

theorem place_cont (hu : d.u ∈ H) : ContinuousOn (c.place d.u) (closure half) := (placeStep c d.u hu hL.valid.1 hL.valid.2.1).1

theorem cut_facts (hu : d.u ∈ H) : let q := N47_2Fin.boundary c d.K d.w d.u d.g
    let p := c.place d.u (c.slit d.K d.w d.g).state.past.finish
    ((c.slit d.K d.w d.g).state.past.map (c.place d.u)).finish = p ∧ q.run (q.firstTime {p}) = p ∧ (Fusion.r d).arc r = q.part 0 (q.firstTime {p}) := by
  intro q p
  have h1 : ((c.slit d.K d.w d.g).state.past.map (c.place d.u)).finish = p := N15_4Fin.finish_map_on (place_cont hW hL hu) hL.slit.geo.sub
  obtain ⟨-, -, htq, -, -⟩ := hL.comp.1
  rw [h1] at htq
  exact ⟨h1, (N17_2Step.firstTime_spec htq).2, hL.rep.2⟩

theorem tip_eq (hu : d.u ∈ H) : c.place d.u (c.slit d.K d.w d.g).state.past.finish = pt ((Fusion.r d).tip r) := by
  obtain ⟨-, h2, h3⟩ := cut_facts hW hL hu
  rw [← hW.arc_finish, h3, N31_6.finish_part, h2]

/-- **The path before the cut misses the slit.** -/
theorem stem_off (hu : d.u ∈ H) {s : ℝ≥0} (hs : s < r) : pt ((Fusion.r d).tip s) ∉ c.place d.u '' (c.slit d.K d.w d.g).state.past.trace := by
  intro h
  obtain ⟨h1, h2, h3⟩ := cut_facts hW hL hu
  have h4 := tip_eq hW hL hu
  obtain ⟨-, -, -, -, hdis⟩ := hL.comp.1
  rw [h1] at hdis
  set q := N47_2Fin.boundary c d.K d.w d.u d.g
  set p := c.place d.u (c.slit d.K d.w d.g).state.past.finish
  have hm := N15_3G1Cut.firstTime_mem q {p}
  have h5 : pt ((Fusion.r d).tip s) ∈ ((Fusion.r d).arc r).trace := by rw [hW.arc_trace]; exact ⟨_, ⟨s, ⟨zero_le, hs.le⟩, rfl⟩, rfl⟩
  rw [h3, N15_1.trace_part _ le_rfl hm.1 hm.2] at h5
  obtain ⟨v, hv, e⟩ := h5
  rcases hv.2.lt_or_eq with h6 | h6
  · refine disjoint_left.1 (hdis v ⟨hv.1, h6⟩) ?_ (by
      rw [N19_2.trace_map_eq hL.slit.geo.sub (place_cont hW hL hu)]; exact h)
    rw [N15_1.trace_part _ le_rfl hv.1 (h6.le.trans hm.2)]
    exact ⟨v, ⟨hv.1, le_rfl⟩, e⟩
  · rw [h6, h2, h4] at e
    exact tip_new hW hL hs (OnePoint.coe_injective e).symm

/-- The other end of the slit on the circle. -/
theorem root_at (hu : d.u ∈ H) : ∃ ρ ∈ Ioo 0 (2 * π), zz d.u ρ = c.root ∧ c.place d.u (pt 0) = pt (cis (2 * d.u.arg + ρ)) := by
  have hx : c.place d.u (pt 0) = roundIn d.u (exchange (realPt (N47_2Fin.Pie.root c))) := by
    rw [N47_2Fin.Pie.place_eq d.u hL.valid.1 hL.valid.2.1]
    show roundIn d.u (exchange (translate _ (pt 0))) = _
    rw [show translate ((N47_2Fin.Pie.root c : ℝ) : ℂ) (pt 0) = pt (0 + ((N47_2Fin.Pie.root c : ℝ) : ℂ)) from rfl, zero_add]; rfl
  have hroot : c.root = N47_2Fin.Pie.root c := by
    have hT := turn_frame hL.valid.1 hL.valid.2.1
    have h1 : c.frame (pt 0) = exchange (realPt (N47_2Fin.Pie.root c)) := by
      have h2 := congrArg (diskToHalf d.u) hx
      rwa [(N47_2Fin.dth_roundIn hu (N3_2.mapsTo_exchange (N9_8.realPt_mem_closure_half _))).2,
        show c.place d.u (pt 0) = roundIn d.u (c.frame (pt 0)) from rfl,
        (N47_2Fin.dth_roundIn hu (hT.maps' N6_6.pt_zero_mem_closure_half)).2] at h2
    show (value (exchange (c.frame (pt 0)))).re = _
    rw [h1, N3_2.exchange_exchange]
    exact Complex.ofReal_re _
  obtain ⟨ρ, hρ, e⟩ := zz_surj hu c.root
  refine ⟨ρ, hρ, e, ?_⟩
  have h3 := real_turn hu hρ
  have h4 : diskToHalf d.u (pt (cis (2 * d.u.arg) * Complex.exp (Complex.I * ρ))) = exchange (realPt c.root) := by
    have h5 := congrArg exchange h3
    rw [e] at h5
    rw [← h5]
    show _ = exchange (exchange (diskToHalf d.u (coverDisk d.u (wp ρ))))
    rw [N3_2.exchange_exchange, N57_2Fin.cover_wp]
  rw [hx, ← hroot, ← h4, N64_1Fin.cis_I, N47_2Fin.roundIn_dth hu (N47_2Fin.mem_cdisc.2 (by
    rw [norm_mul, N60_2Fin.norm_cis, N60_2Fin.norm_cis, one_mul])), ← N61_2Fin.cis_add]

end Late

/-- A point of the closure of the component of `0`, inside the disc and off the set, is in the component. -/
theorem comp_closed {A : Set ℂ} (hA : IsClosed A) {z : ℂ} (hz : z ∈ D \ A) (hc : z ∈ closure (connectedComponentIn (D \ A) 0)) :
    z ∈ connectedComponentIn (D \ A) 0 := by
  have hO : IsOpen (D \ A) := isOpen_ball.sdiff hA
  obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hc _ hO.connectedComponentIn (mem_connectedComponentIn hz)
  rw [connectedComponentIn_eq hw', ← connectedComponentIn_eq hw]
  exact mem_connectedComponentIn hz

theorem spot_wp (d : Fusion) (t : ℝ≥0) : spot d t = wp (radialCoverTip (Fusion.r d).W t - radialCoverTip (Fusion.r d).W 0) := (wp_up _).symm

/-- The points of the lifted path. -/
theorem arc_spots {d : Fusion} (h : Good d) (hF : N60_4Fin.Fused d) {r : ℝ≥0} (hr : r ≤ Fusion.time d) {x : Sph}
    (hx : x ∈ (coverTrace d.u ((Fusion.r d).arc r)).trace) : ∃ τ ≤ r, x = spot d τ := by
  obtain ⟨χ, hχ⟩ := N60_4Fin.stopStep d hF
  have hA := h.run.gen
  set W := (Fusion.r d).W with hW
  set E : ℝ → ℂ := fun s => Complex.I * (radialCoverTip W ((r : ℝ) * s).toNNReal - radialCoverTip W 0) with hE
  have hEc : Continuous E := continuous_const.mul (((N23_1Fin.continuous_coverTip hA).comp (continuous_real_toNNReal.comp
    (continuous_const.mul continuous_id))).sub continuous_const)
  have hE0 : E 0 = 0 := by simp [hE]
  have harc : (Fusion.r d).arc r = Curve.ofFun fun s => pt (cis (2 * d.u.arg) * Complex.exp (E s)) := by
    refine congrArg Curve.ofFun (funext fun s => ?_)
    show pt (radialTip W _) = _
    rw [← N64_1Fin.exp_path hA, ← h.start, ← N64_1Fin.cis_I, ← h.start', ← Complex.exp_add]
    congr 2; simp only [hE]; ring
  have h1 := hχ.lift r hr
  rw [harc] at h1
  rw [harc, N60_2Fin.lift_eq hEc.continuousOn hE0 h1, N5_2.trace_ofFun (N60_2Fin.contOn_up hEc.continuousOn)] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  refine ⟨((r : ℝ) * s).toNNReal, ?_, rfl⟩
  rw [Real.toNNReal_le_iff_le_coe]; exact mul_le_of_le_one_right r.2 hs.2

theorem nativeStep : NativeStep := by
  intro d c r h hF hL x hx hreal
  have hu := h.pos
  have hW := h.run.whole
  have hA := h.run.gen
  obtain ⟨τ, hτ, rfl⟩ := arc_spots h hF hL.lt.le hx
  obtain ⟨z, hz⟩ := hreal
  obtain ⟨η, hη, e1⟩ := zz_surj hu z
  obtain ⟨ρ, hρ, e2, e3⟩ := root_at hW hL hu
  set W := (Fusion.r d).W with hWd
  -- the angle of the tip
  have hval : radialCoverTip W 0 = (2 * d.u.arg : ℝ) := by rw [h.start', h.start]
  have htip : radialTip W τ = cis (2 * d.u.arg + η) := by
    have h1 : coverOut d.u (spot d τ) = coverOut d.u (wp η) := by rw [real_turn hu hη, e1, hz]
    rw [spot_wp] at h1
    obtain ⟨n, hn⟩ := fibre hu (wp_ne _) (wp_ne _) h1
    rw [wc_wp, wc_wp] at hn
    rw [← N64_1Fin.exp_path hA, show radialCoverTip W τ = ((2 * d.u.arg + η : ℝ) : ℂ) + 2 * π * n by
      push_cast at hval ⊢; linear_combination hn + hval, mul_add, Complex.exp_add,
      show Complex.I * (2 * π * n) = (n : ℂ) * (2 * π * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one, N64_1Fin.cis_I]
  have htn : ‖radialTip W τ‖ = 1 := by rw [htip]; exact N60_2Fin.norm_cis _
  obtain ⟨hPc, hPi, hPb, -⟩ := placeStep c d.u hu hL.valid.1 hL.valid.2.1
  have hgeo := hL.slit.geo
  have hrD : radialTip W r ∈ D := by
    have h1 := hPb.mapsTo hL.slit.tip
    rw [tip_eq hW hL hu] at h1
    obtain ⟨y, hy, e⟩ := h1
    have h2 : y = (Fusion.r d).tip r := OnePoint.coe_injective e
    show (Fusion.r d).tip r ∈ D
    rw [← h2]; exact hy
  have hτr : τ < r := lt_of_le_of_ne hτ fun e => by
    rw [e] at htn; exact (mem_ball_zero_iff.1 hrD).ne htn
  -- the slit in the disc
  set q := (c.slit d.K d.w d.g).state.past with hq
  have hpts : ∀ y ∈ q.trace, ∃ v : ℂ, c.place d.u y = pt v ∧ ‖v‖ ≤ 1 := fun y hy => by
    have h1 : c.place d.u y ∈ closure disc := hPb.mapsTo.closure_of_continuousOn hPc (hgeo.sub hy)
    generalize c.place d.u y = p at h1
    induction p using OnePoint.rec with
    | infty => exact absurd h1 N47_2Fin.pole_cdisc
    | coe v => exact ⟨v, rfl, N47_2Fin.mem_cdisc.1 h1⟩
  set S : Set ℂ := (fun y => value (c.place d.u y)) '' q.trace with hS
  have hSp : ∀ v ∈ S, pt v ∈ c.place d.u '' q.trace ∧ ‖v‖ ≤ 1 := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨v, e, hv⟩ := hpts y hy
    refine ⟨⟨y, hy, ?_⟩, ?_⟩ <;> simp only [e]
    · rfl
    · exact hv
  have hSc : IsPreconnected S := by
    refine (isPreconnected_Icc.image q.run (N17_2Window.continuous_run q).continuousOn).image _ fun y hy => ?_
    obtain ⟨v, e, -⟩ := hpts y hy
    exact ContinuousAt.comp_continuousWithinAt (g := value) (e ▸ N59_2Fin.continuousAt_value) ((hPc y (hgeo.sub hy)).mono hgeo.sub)
  have hrS : radialTip W r ∈ S := ⟨q.finish, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, by
    show value (c.place d.u q.finish) = _
    rw [tip_eq hW hL hu]; rfl⟩
  have hρS : cis (2 * d.u.arg + ρ) ∈ S := ⟨pt 0, by rw [← hgeo.start]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, by
    show value (c.place d.u (pt 0)) = _
    rw [e3]; rfl⟩
  -- the root is accessible at the time `τ`
  set A := radialTip W '' Icc 0 τ with hAd
  have hAc : IsClosed A := (isCompact_Icc.image hW.tip_cont).isClosed
  have hdisj : Disjoint S A := disjoint_left.2 fun v hv ⟨s, hs, e⟩ => stem_off hW hL hu (hs.2.trans_lt hτr) (by
    show pt (radialTip W s) ∈ _
    rw [e]; exact (hSp v hv).1)
  have hdom : radialDomain W τ = connectedComponentIn (D \ A) 0 := (hA.gen0 τ).2.2.2.2.2
  have hrU : radialTip W r ∈ connectedComponentIn (D \ A) 0 := by
    refine comp_closed hAc ⟨hrD, disjoint_left.1 hdisj hrS⟩ ?_
    rw [← hdom]
    exact closure_mono (N23_1.radialDomain_mono_of_generated (hA.gen0 τ) (hA.gen0 r) hτ)
      (frontier_subset_closure (N23_1.radialInv_circle_mem_frontier hA.cont (hA.gen0 r) (N61_2Fin.cis_mem _)))
  have hρU := stem_closure hAc hSc (fun v hv => (hSp v hv).2) hdisj hrS hrU hρS
  obtain ⟨u1, u2, u3⟩ := N64_1Fin.dom_facts hA τ
  rw [hdom] at u1 u2 u3
  have himg : (fun s : ℝ => Complex.exp (Complex.I * radialCoverTip W s.toNNReal)) '' Icc 0 (τ : ℝ) = A := N64_1Fin.path_image hA τ
  obtain ⟨hne, hv⟩ := sheet_of (P := fun s : ℝ => radialCoverTip W s.toNNReal) (a := 0) (b := τ) (θ₀ := 2 * d.u.arg) (ρ := ρ) (η := η) τ.2
    ((N23_1Fin.continuous_coverTip hA).comp continuous_real_toNNReal).continuousOn (fun s _ => N23_1.radialCoverTip_im_nonneg hA.cont (hA.gen0 _)) u1 (by rw [himg]; exact u2) u3
    (by rw [himg]; exact disjoint_left.1 hdisj hρS) hρU hρ hη (by simp only [Real.toNNReal_zero]; rw [hval, N64_1Fin.cis_I])
    (by simp only [Real.toNNReal_coe]; rw [N64_1Fin.exp_path hA, htip])
  simp only [Real.toNNReal_zero, Real.toNNReal_coe] at hv
  have hlap : spot d τ = wp ((if η < ρ then η else η - 2 * π : ℝ) : ℂ) := by rw [spot_wp, ← hv]
  show (value (coverOut d.u (spot d τ))).re ≠ c.root ∧ lapOf (spot d τ) ∈ (c.direction (coverOut d.u (spot d τ))).select (Ioo 0 1) (Ioo (-1) 0)
  have hzr : (value (coverOut d.u (spot d τ))).re = zz d.u η := by rw [← hz, e1]; exact Complex.ofReal_re _
  have hpi := Real.two_pi_pos
  refine ⟨by rw [hzr, ← e2]; exact fun e => hne ((zz_mono hu).injOn hη hρ e), ?_⟩
  unfold Candidate.direction
  rw [hzr, ← e2, hlap, lapOf_wp]
  by_cases hlt : η < ρ
  · rw [ite_eq_left hlt, ite_eq_left (zz_mono hu hη hρ hlt)]
    exact ⟨div_pos hη.1 hpi, (div_lt_one hpi).2 hη.2⟩
  · have h5 : ρ < η := lt_of_le_of_ne (not_lt.1 hlt) hne.symm
    rw [ite_eq_right hlt, ite_eq_right (not_lt.2 (zz_mono hu hρ hη h5).le)]
    exact ⟨by rw [lt_div_iff₀ hpi]; linarith [hη.1], div_neg_of_neg_of_pos (by linarith [hη.2]) hpi⟩

end IGBlueprint.Lib.N65_2Fin
