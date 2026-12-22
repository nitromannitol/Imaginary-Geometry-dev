import IGBlueprint.Lib.N17_3FinTwo

/-!
# Node 17.3: general weights from the critical weights

`gen_star`: if the critical chord is invariant under the reversed reflection, so are the chords with two weights
at least the critical one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N17_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.N17_1Fin
open IGBlueprint.Lib.N3_2 (starPath measurable_starPath)
open IGBlueprint.Lib.N5_3Fin (Good)
open QuantumZipper (chiC)
open InteractingSLE.Sec7.StripSysField

variable {K l r : ℝ} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {X : Ω → Stage} {E : History Ω}

theorem duo_valid : (duo K l r).valid := isPC_of_two

theorem star_good {c : Curve} (h : Good c) : Good (starPath c) := ⟨N3_2.star_simple h.1, N3_2.star_half h.2⟩

theorem ray_star : starPath (alongRay .right) = alongRay .right := by
  refine chord_sub (star_good ray_good) ray_good ?_
  rw [N3_2.trace_star]
  have h0 : pt 0 ∈ (alongRay .right).trace := by rw [← ray_good.2.1]; exact N15_8Fin.start_mem _
  have h1 : pole ∈ (alongRay .right).trace := by rw [← ray_good.2.2.1]; exact N15_8Fin.finish_mem _
  rintro _ ⟨z, hz, rfl⟩
  induction z using OnePoint.rec with
  | infty => rw [show antiExchange OnePoint.infty = pt 0 from N3_2.anti_pole]; exact h0
  | coe z =>
    obtain ⟨y, hy⟩ := N15_8Fin.ray_sub (show pt z ∈ _ from hz)
    have h2 : 0 ≤ y := N15_8Fin.ray_mem.1 (hy ▸ hz)
    rw [show ((z : ℂ) : Sph) = realPt y from hy.symm]
    rcases h2.eq_or_lt with rfl | h3
    · rw [← pt_zero_real, N3_2.anti_zero]; exact h1
    · rw [N3_2.anti_real h3.ne']; exact N15_8Fin.ray_mem.2 (inv_nonneg.2 h2)

omit [StandardBorelSpace Ω] in
/-- The law of a line of the field. -/
theorem line_law (hK : narrow K) {s : Side} {Γ : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞} {ρ σ : ℝ} (hρ : -2 < ρ) (hσ : -2 < σ)
    (hw : (duo K l r).word (dual K) 0 (ang s) = .adjacent ρ σ)
    (hF : IsFlowLine (dual K) (duo K l r).value (duo K l r).changes 0 (ang s) P h Γ ζ) :
    HasLawOn P (lineOf Γ ζ) (adjLaw (dual K) ρ σ) := by
  have hk := flow_dual hK
  have hr := N5_2.ready_of_legal (hw ▸ N7_1.legal_adj hρ hσ)
  have hP := (N27_4Fin.path_line hk hr hF).1
  refine ⟨measurable_fst.comp_aemeasurable hP.1, ?_⟩
  rw [adjLaw, ← hw, ← N15_6.paired_fst hk.1 hr.1, ← hP.2,
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hP.1]
  rfl

theorem front_line {A L : Curve} (hA : Good A) (hL : Good L) (h : A.finiteTrace ⊆ L.finiteTrace) : A = L :=
  chord_sub hA hL (trace_sub_of_finite hA.2 hL.2 h)

/-- **Two weights above the critical one.** -/
theorem star_two (hK : narrow K) (hl : crit K < l) (hr : crit K < r)
    (hcrit : (critical K).map starPath = critical K) : (adjLaw K l r).map starPath = adjLaw K l r := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hk := flow_dual hK
  have hc := crit_gt hK
  obtain ⟨Ω, _, _, P, _, h, X, E, F⟩ := exists_frame hK.1 (duo_valid (K := K) (l := l) (r := r))
    (N7_1.legal_adj (by linarith) (by linarith)) (duo_word hK0)
  obtain ⟨p1, p2⟩ := wall_legal hK .left hl.le hr.le (by simp) fun _ => hr
  obtain ⟨q1, q2⟩ := wall_legal hK .right hl.le hr.le (fun _ => hl) (by simp)
  have w1 := wall_word (K := K) (l := l) (r := r) .left
  have w2 := wall_word (K := K) (l := l) (r := r) .right
  obtain ⟨Γ, ζ, f1, f2⟩ := first_line hK F .left (by rw [w1]; exact N7_1.legal_adj p1 p2)
  obtain ⟨Δ, ξ, g1, g2⟩ := first_line hK F .right (by rw [w2]; exact N7_1.legal_adj q1 q2)
  have m1 := line_law hK p1 p2 w1 f1
  have m2 := line_law hK q1 q2 w2 g1
  have hang : ang .right < ang .left := by simp [ang, Side.sign]; linarith [Real.pi_pos]
  obtain ⟨hD, hcond, -⟩ := N27_4Fin.pair_law hk F.valid hang (by rw [w1]; exact N7_1.legal_adj p1 p2)
    (by rw [w2]; exact N7_1.legal_adj q1 q2) f1 g1
  have hw : ∀ᵐ ω ∂P, Walls K (duo K l r) X E (fun ω => (lineOf Γ ζ ω, lineOf Δ ξ ω)) ω := by
    filter_upwards [f2, g2, F.front (by linarith [hK.1])] with ω a1 a2 ⟨L, R, a3, a4, a5⟩
    obtain rfl := front_line a1.1 ⟨a3.order.1, a3.order.2.2.1⟩ (a4 ▸ a1.2.2)
    obtain rfl := front_line a2.1 ⟨a3.order.2.1, a3.order.2.2.2.1⟩ (a5 ▸ a2.2.2)
    exact ⟨a1.1, a2.1, a3, a4, a5⟩
  have hv : ∀ᵐ ω ∂P, Lined K (duo K l r) E ω := by
    filter_upwards [f2, g2, hw] with ω a1 a2 a3
    exact ⟨fun p hp hn => absurd (a2.2.1 (a3.2.2.2.2.symm ▸ hp)) hn,
      fun p hp _ hn => absurd (a1.2.1 (a3.2.2.2.1.symm ▸ hp)) hn⟩
  refine chord_star hK F hv (m1.1.prodMk m2.1) hw ?_ hcrit
  have hlam : 0 < lam (dual K) := lam_pos hk.1
  have hD' := div_pos hD hlam
  obtain ⟨M, hM, hR⟩ := hcond
  exact pair_star (b := (ang .left - ang .right) * chi (dual K) / lam (dual K) - 2) hk p1 p2 q1 q2 (by linarith) m1 (R := lineOf Δ ξ)
    ⟨M, hM, hR.mono fun c h => by rw [← w2]; exact h.1⟩

/-- **One critical weight.** -/
theorem star_one (hK : narrow K) (hr : crit K < r) (hcrit : (critical K).map starPath = critical K) :
    (adjLaw K (crit K) r).map starPath = adjLaw K (crit K) r := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hk := flow_dual hK
  have hc := crit_gt hK
  have hl := lam_pos hK0
  obtain ⟨Ω, _, _, P, _, h, X, E, F⟩ := exists_frame hK.1 (duo_valid (K := K) (l := crit K) (r := r))
    (N7_1.legal_adj hc (by linarith)) (duo_word hK0)
  obtain ⟨p1, p2⟩ := wall_legal hK .left le_rfl hr.le (by simp) fun _ => hr
  have w1 := wall_word (K := K) (l := crit K) (r := r) .left
  obtain ⟨Γ, ζ, f1, f2⟩ := first_line hK F .left (by rw [w1]; exact N7_1.legal_adj p1 p2)
  have m1 := line_law hK p1 p2 w1 f1
  have hR : InteractingSLE.PiecewiseConstantBoundaryData.rightLim (duo K (crit K) r).value 0 = -sleLambda K :=
    N16_1Fin.rightLim_of_eq (v := 1) one_pos fun x hx => by
      rw [duo_right hx.1]; ring
  have hL : InteractingSLE.PiecewiseConstantBoundaryData.leftLim (duo K (crit K) r).value 0 =
      sleLambda K * (crit K + 1 - r) :=
    N16_1Fin.leftLim_of_eq (u := -1) (by norm_num) fun x hx => duo_left hx.2
  have hw : ∀ᵐ ω ∂P, Walls K (duo K (crit K) r) X E (fun ω => (lineOf Γ ζ ω, alongRay .right)) ω := by
    filter_upwards [f2, F.front (by linarith [hK.1]), right_walk hK F hR (by rw [hL]; nlinarith) fun x hx => by
      have h := (Finset.mem_filter.1 hx).1
      have : x = 0 := by simpa [duo] using h
      exact this.le] with ω a1 ⟨L, R, a3, a4, a5⟩ a6
    obtain rfl := front_line a1.1 ⟨a3.order.1, a3.order.2.2.1⟩ (a4 ▸ a1.2.2)
    obtain rfl := right_wall a3 (a5 ▸ a6)
    exact ⟨a1.1, ray_good, a3, a4, a5⟩
  have hv : ∀ᵐ ω ∂P, Lined K (duo K (crit K) r) E ω := by
    filter_upwards [f2, hw] with ω a1 a3
    refine ⟨fun p hp _ => ?_, fun p hp _ hn => absurd (a1.2.1 (a3.2.2.2.1.symm ▸ hp)) hn⟩
    have h1 : p ∈ (alongRay .right).finiteTrace := a3.2.2.2.2.symm ▸ hp
    rw [ray_finite] at h1
    obtain ⟨x, hx, rfl⟩ := h1
    rw [Complex.ofReal_re]
    show (if x < 0 then _ else _) = _
    rw [ite_eq_right (not_lt.2 hx)]; ring
  refine chord_star hK F hv (m1.1.prodMk aemeasurable_const) hw ?_ hcrit
  have hS := measurable_starPath
  have hq : Measurable fun c : Curve => (c, alongRay .right) := measurable_id.prodMk measurable_const
  have e : P.map (fun ω => (lineOf Γ ζ ω, alongRay .right)) = (P.map (lineOf Γ ζ)).map fun c => (c, alongRay .right) := by
    rw [AEMeasurable.map_map_of_aemeasurable hq.aemeasurable m1.1]; rfl
  rw [e, m1.2, Measure.map_map (hS.prodMap hS) hq]
  have e2 : Prod.map starPath starPath ∘ (fun c : Curve => (c, alongRay .right)) =
      (fun c => (c, alongRay .right)) ∘ starPath := by
    funext c
    exact Prod.ext rfl ray_star
  rw [e2, ← Measure.map_map hq hS, adj_star hk p1 p2]

theorem star_mirror (c : Curve) : starPath (c.map mirror) = (starPath c).map mirror := by
  have hu : IsCompact (univ : Set Sph) := isCompact_univ
  have he := N3_2.continuous_mirror.continuousOn (s := univ)
  have ha := N3_2.continuous_antiExchange.continuousOn (s := univ)
  show (c.map mirror).rev.map antiExchange = (c.rev.map antiExchange).map mirror
  rw [show (c.map mirror).rev = c.rev.map mirror from turn_map (r := true) hu (subset_univ _) he,
    N17_2Chart.map_map hu hu (subset_univ _) he (mapsTo_univ _ _) ha,
    N17_2Chart.map_map hu hu (subset_univ _) ha (mapsTo_univ _ _) he]
  refine N17_2Chart.map_congr (subset_univ _) fun z _ => ?_
  show antiExchange (mirror z) = mirror (antiExchange z)
  rw [anti_comm, N1_1.mirror_mirror]
  show _ = mirror (mirror (exchange z))
  rw [N1_1.mirror_mirror]

theorem mirror_star (hK : 0 < K) {a b : ℝ} (h : (adjLaw K a b).map starPath = adjLaw K a b) :
    (adjLaw K b a).map starPath = adjLaw K b a := by
  have hS := measurable_starPath
  have hm : Measurable fun c : Curve => c.map mirror := N61_1.measurable_cmap N3_2.continuous_mirror
  have e : adjLaw K b a = (adjLaw K a b).map fun c => c.map mirror := (N3_2.adj_mirror K b a hK).symm
  have e2 : starPath ∘ (fun c : Curve => c.map mirror) = (fun c => c.map mirror) ∘ starPath := funext star_mirror
  rw [e, Measure.map_map hS hm, e2, ← Measure.map_map hm hS, h]

/-- **General weights from the critical weights.** -/
theorem gen_star (hK : narrow K) (hl : crit K ≤ l) (hr : crit K ≤ r)
    (hcrit : (critical K).map starPath = critical K) : (adjLaw K l r).map starPath = adjLaw K l r := by
  have hK0 : 0 < K := by linarith [hK.1]
  rcases hl.eq_or_lt with rfl | hl
  · rcases hr.eq_or_lt with rfl | hr
    · exact hcrit
    · exact star_one hK hr hcrit
  · rcases hr.eq_or_lt with rfl | hr
    · exact mirror_star hK0 (star_one hK hl hcrit)
    · exact star_two hK hl hr hcrit

end IGBlueprint.Lib.N17_3Fin
