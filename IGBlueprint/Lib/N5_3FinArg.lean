import IGBlueprint.Lib.N5_3FinMatch
import IGBlueprint.Lib.N5_3LiftComposition
import IGBlueprint.Lib.N5_3LiftOrder

/-! The derivative lifts of a gap agree in the two orders. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N6_6Region QuantumZipper.CA

variable {σ : Side} {c y : Curve} {p q p' q' : Pocket}

theorem round_comp (hq : q.ofChord c) {z : ℂ} (hz : z ∈ closure (ball (0:ℂ) 1)) :
    roundChart p (roundChart q z) = toRound (p.chart (q.chart (ofRound z))) := by
  unfold roundChart
  rw [ofRound_toRound (chart_closed hq (ofRound_mem (mem_closure_unit.1 hz)))]

/-- The endpoint sum of the two lifts of a gap is the secant lift of the holder. -/
theorem gap_end_sum (hc : Good c) (hp : p.ofChord c)
    (hq : q.ofChord (p.branch y)) {a : ℝ × ℝ → ℝ} (ha : ChordLift c a)
    {B B' : ℂ × ℂ → ℝ} (hB : PocketLift p B) (hB' : PocketLift q B') {s t : ℝ}
    (hs' : s ∈ unitInterval) (ht' : t ∈ unitInterval) (hst : s < t)
    (es : p.chart (q.chart (pt 0)) = c.run s) (et : p.chart (q.chart pole) = c.run t) :
    extendFrom (ball (0:ℂ) 1 ×ˢ ball (0:ℂ) 1) B (roundChart q (-1),roundChart q 1) +
      extendFrom (ball (0:ℂ) 1 ×ˢ ball (0:ℂ) 1) B' (-1,1) = a (s,t) := by
  have h0 := chart_closed hq zero_half
  have h1 := chart_closed hq N17_2Chart.pole_mem
  have m0 := (run_mem hp hc.1 hs').1 (es ▸ N6_6Branch.closed_image hp ▸ mem_image_of_mem _ h0)
  have m1 := (run_mem hp hc.1 ht').1 (et ▸ N6_6Branch.closed_image hp ▸ mem_image_of_mem _ h1)
  rw [secant_points hc hp ha hB m0.1 hst m1.2 h0 h1 es et,hB'.ends,round_one,round_neg_one,add_comm]

theorem inv_cayley {ζ : ℂ} (hζ : ζ ∈ QuantumZipper.H) : cayleyInv (cayley ζ) = ζ := by
  refine cayleyInv_cayley fun h => ?_
  have h1 : 0 < ζ.im := hζ
  have h2 := congrArg Complex.im h
  simp at h2
  linarith

theorem local_round (hq : q.ofChord c) {ζ : ℂ} (hζ : ζ ∈ QuantumZipper.H) :
    cayleyInv (roundChart q (cayley ζ)) = localCoord q.chart ζ := by
  rw [round_eq hq (cayley_mem_ball hζ)]
  change cayleyInv (cayley (localCoord q.chart (cayleyInv (cayley ζ)))) = _
  rw [inv_cayley hζ,inv_cayley ((N4_5J.pocket_facts hq).2.1 hζ)]

/-- **The two orders give the same total derivative argument on a gap.** -/
theorem gap_args (D : Duo c y σ) (hp : p.ofChord c) (hs : p.side = σ)
    (hq : q.ofChord (p.branch y)) (hqs : q.side = σ.opp) (hp' : p'.ofChord y)
    (hs' : p'.side = σ.opp) (hq' : q'.ofChord (p'.branch c))
    (hE : EqOn (p'.chart ∘ q'.chart) (p.chart ∘ q.chart) (closure half)) {ζ : ℂ}
    (hζ : ζ ∈ QuantumZipper.H) :
    p.arg (localCoord q.chart ζ) + q.arg ζ = p'.arg (localCoord q'.chart ζ) + q'.arg ζ := by
  have hy := D.symm.good
  obtain ⟨B,hB⟩ := exists_pocketLift hp
  obtain ⟨C,hC⟩ := exists_pocketLift hq
  obtain ⟨B',hB'⟩ := exists_pocketLift hp'
  obtain ⟨C',hC'⟩ := exists_pocketLift hq'
  obtain ⟨a,ha⟩ := exists_chordLift D.good
  obtain ⟨a',ha'⟩ := exists_chordLift hy
  have k0 := gap_marks D.fwd hp hs hq hqs (Or.inl rfl)
  have k1 := gap_marks D.fwd hp hs hq hqs (Or.inr rfl)
  have f0 : q.chart (pt 0) = (p.branch y).run q.first := chart_zero hq
  have f1 : q.chart pole = (p.branch y).run q.last := chart_pole hq
  obtain ⟨⟨s,hs₁,es⟩,⟨v,hv,ev⟩⟩ := k0
  obtain ⟨⟨t,ht₁,et⟩,⟨u,hu,eu⟩⟩ := k1
  have hvu := branch_clock D.fwd hp hs (time_mem hq).1 (time_mem hq).2 hv hu ev.symm eu.symm hq.2.1
  have hst : s < t := by
    rcases lt_trichotomy s t with h|h|h
    · exact h
    · subst h
      exact (hvu.ne (hy.1 hv hu (ev.trans (es.symm.trans (et.trans eu.symm))))).elim
    · exact (lt_asymm hvu (common_order D.good D.fwd ht₁ hs₁ hu hv (et.trans eu.symm)
        (es.trans ev.symm) h)).elim
  have E1 := gap_end_sum D.good hp hq ha hB hC hs₁ ht₁ hst (by rw [f0,es]) (by rw [f1,et])
  have E2 := gap_end_sum hy hp' hq' ha' hB' hC' hv hu hvu
    ((hE zero_half).trans (by change p.chart (q.chart _) = _; rw [f0,ev]))
    ((hE N17_2Chart.pole_mem).trans (by change p.chart (q.chart _) = _; rw [f1,eu]))
  have E3 : a (s,t) = a' (v,u) := by
    refine N5_3LiftOrder.secant_lifts_agree_of_common_order (roundRun_cont D.good) (roundRun_cont hy)
      (roundRun_inj D.good) (roundRun_inj hy) (roundRun_zero D.good) (roundRun_zero hy)
      (roundRun_one D.good) (roundRun_one hy) (fun t _ => roundRun_norm D.good t)
      (fun t _ => roundRun_norm hy t) ha.cont ha'.cont ha.arg ha'.arg ha.ends ha'.ends ?_
      ⟨hs₁.1,hst,ht₁.2⟩ ⟨hv.1,hvu,hu.2⟩ (congrArg toRound (es.trans ev.symm))
      (congrArg toRound (et.trans eu.symm))
    intro u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ e₁ e₂ hlt
    exact common_order D.good D.fwd hu₁ hv₁ hu₂ hv₂
      (injOn_toRound (run_mem_half D.good _) (run_mem_half hy _) e₁)
      (injOn_toRound (run_mem_half D.good _) (run_mem_half hy _) e₂) hlt
  have key := N5_3LiftComposition.composed_derivative_lifts_eq (convex_ball (0:ℂ) 1) isOpen_ball
    (convex_ball (0:ℂ) 1) isOpen_ball (convex_ball (0:ℂ) 1) isOpen_ball
    (round_diff hq) (round_diff hq') (round_diff hp) (round_diff hp') (round_cont hq) (round_cont hq')
    (round_cont hp) (round_cont hp') (round_inj hq) (round_inj hq') (round_inj hp) (round_inj hp')
    (round_ball hq) (round_ball hq') (round_maps hq) (round_maps hq')
    (fun z hz => by
      have hz' := subset_closure hz
      change roundChart p (roundChart q z) = roundChart p' (roundChart q' z)
      rw [round_comp hq hz',round_comp hq' hz']
      exact congrArg toRound (hE (ofRound_mem (mem_closure_unit.1 hz'))).symm)
    hC.cont hC'.cont hB.cont hB'.cont hC.arg hC'.arg hB.arg hB'.arg
    (x := -1) (y := 1) (mem_closure_unit.2 (by simp)) (mem_closure_unit.2 (by simp))
    (by norm_num) (E1.trans (E3.trans E2.symm)) (cayley ζ) (cayley_mem_ball hζ)
  rw [hB.diag _ (round_ball hq (cayley_mem_ball hζ)),hB'.diag _ (round_ball hq' (cayley_mem_ball hζ)),
    hC.diag _ (cayley_mem_ball hζ),hC'.diag _ (cayley_mem_ball hζ),local_round hq hζ,
    local_round hq' hζ,inv_cayley hζ] at key
  have hloc : localCoord p.chart (localCoord q.chart ζ) = localCoord p'.chart (localCoord q'.chart ζ) := by
    have e := hE (subset_closure (N4_5.pt_mem_half hζ))
    change value (p.chart (pt (value (q.chart (pt ζ))))) = value (p'.chart (pt (value (q'.chart (pt ζ)))))
    rw [N17_2Chart.pt_value (upper_finite hq hζ),N17_2Chart.pt_value (upper_finite hq' hζ)]
    exact congrArg value e.symm
  rw [hloc] at key
  linarith

end IGBlueprint.Lib.N5_3Fin
