import IGBlueprint.Lib.N65_3FinTal

/-!
# Node 65.3: `TailStep`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (run_cont)
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 Seen exists_seen)
open IGBlueprint.Lib.N61_4Fin (Arm)

local notation "I" => unitInterval

/-- **What is used about the front of an available comparison.** -/
def FrontOk (c : Candidate) (K : ℝ) (w : Word) (g : HField) : Prop := ∀ s : Side,
  N42_1Fin.Path (dual K) ((c.slit K w g).stepMean (dual K)) [foreverTurn s.θ s] (c.slit K w g).state.h ∧
    N47_2Fin.Slit (c.slit K w g) (c.walks K w g) ∧
    Arm (c.outward ∘ (c.slit K w g).state.chart) (c.walks K w g s)

theorem front_ok {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.branching K) {c : Candidate} (hc : c.valid K w) :
    ∀ᵐ g ∂w.field K, c.available K w g → FrontOk c K w g := by
  have hk := N47_2Fin.dual_flowing hK
  filter_upwards [N47_2Fin.slitStep K w c hK hw hc, N47_2Fin.slit_ae hK hw hc (N47_2Fin.slit_state hK hw hc),
    N47_2Fin.slit_ae hK hw hc (N47_2Fin.slit_path hK hw hc .left), N47_2Fin.slit_ae hK hw hc (N47_2Fin.slit_path hK hw hc .right)]
    with g h2 h4 h5 h6 ha s
  have hl := N47_2Fin.live_of_available (K := K) (w := w) h4 ha
  have hS := h2 ha
  have hP : N42_1Fin.Path (dual K) ((c.slit K w g).stepMean (dual K)) [foreverTurn s.θ s] (c.slit K w g).state.h := by
    cases s
    · exact h5 hl
    · exact h6 hl
  obtain ⟨a1, a2, a3, a4⟩ := N61_4Fin.walk_done hk hP
  exact ⟨hP, hS, N61_4Fin.arm_of hS.geo (N47_2Fin.turn_frame hc.1 hc.2.1) (N47_2Fin.frame_pole hc.1 hc.2.1) a1 a2 a3 a4 (hS.off s)⟩

/-- A point of the walk which is seen in the open half-plane is in the open half-plane, or the starting point. -/
theorem walk_half {K : ℝ} {w : Word} {c : Candidate} {g : HField} (hc : c.valid K w) (h : FrontOk c K w g) {s : Side} {p : Sph}
    (hp : p ∈ (c.walks K w g s).trace) (h0 : p ≠ pt 0) (hin : (c.outward ∘ (c.slit K w g).state.chart) p ∈ half) : p ∈ half := by
  obtain ⟨-, hS, hA⟩ := h s
  have hT := N47_2Fin.turn_frame hc.1 hc.2.1
  rcases N7_3Fin.closed_cases (hA.sub hp) with h1 | h1 | ⟨x, h1⟩
  · exact h1
  · rw [h1, hA.pol] at hin; exact absurd hin N42_1Fin.pole_not_half
  · subst h1
    exfalso
    have hx : x ≠ 0 := fun e => h0 (by rw [e, N7_3Fin.realPt_zero])
    obtain ⟨s', hs'⟩ := N42_1Fin.exists_side hx
    rcases hS.geo.bd s' x hs' with h2 | ⟨y, -, h2⟩
    · exact hS.off s x hx hp h2
    · have h3 : exchange (c.frame (realPt y)) ∈ half := by rw [← h2]; exact hin
      rw [← N47_2Fin.turn_exchange.image] at h3
      obtain ⟨p, hp', e⟩ := h3
      rw [← hT.image] at hp'
      obtain ⟨p', hp', rfl⟩ := hp'
      have h4 := hT.inj (N47_2Fin.turn_exchange.inj e)
      exact N7_3Fin.realPt_not_half y (h4 ▸ hp')

theorem tailStep : TailStep := by
  intro h47 K w u hK hw hu
  obtain ⟨hfam, -⟩ := N60_1Fin.family_ae h47 hK hw hu
  filter_upwards [(ae_ball_iff hfam.1).2 fun c hc => front_ok hK.1 hw (hfam.2.1 c hc)] with g hok d hg hfit hhalf e r hr
  obtain ⟨r1, hr1, hinj⟩ := (hfit e).inj
  have hu' : d.u ∈ H := hu
  have hΦ : ContinuousOn (coverOut d.u) (rest d e).trace := fun p hp =>
    (N59_2Fin.continuousAt_coverOut hu' fun e' => (hfit e).off' (e' ▸ hp)).continuousWithinAt
  obtain ⟨r2, hr2, h2⟩ : ∃ r2 > 0, ∀ z ∈ Icc 0 r2, z ≤ 1 → coverOut d.u ((rest d e).run z) ∈ half := by
    have h1 : ContinuousOn (fun z => coverOut d.u ((rest d e).run z)) I := hΦ.comp (run_cont _).continuousOn fun z hz => ⟨z, hz, rfl⟩
    have h3 : (fun z => coverOut d.u ((rest d e).run z)) 0 ∈ half := by
      show coverOut d.u (rest d e).start ∈ half
      rw [(hfit e).start]; exact hhalf e
    obtain ⟨ε, hε, h4⟩ := Metric.mem_nhdsWithin_iff.1 ((h1 0 mem0).preimage_mem_nhdsWithin (N17_2Far.isOpen_half.mem_nhds h3))
    refine ⟨ε / 2, half_pos hε, fun z hz h5 => h4 ⟨?_, hz.1, h5⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hz.1]; linarith [hz.2]
  set ρ := min r (min r1 r2) with hρ
  have ρ0 : 0 < ρ := lt_min hr.1 (lt_min hr1.1 hr2)
  have ρ1 : ρ < 1 := (min_le_left _ _).trans_lt hr.2
  have ρr1 : ρ ≤ r1 := (min_le_right _ _).trans (min_le_left _ _)
  have ρr2 : ρ ≤ r2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨c, hc, hb, hword⟩ := rest_word hu' hg e (hfit e).simple (t := ρ / 2) ⟨by linarith, by linarith⟩
  have hv := hfam.2.1 c hc
  obtain ⟨T, hT, hrep⟩ := id hb
  have hav : c.available K w g := hrep.1
  have hF := hok c hc hav
  set s := col d e with hs
  obtain ⟨hP, hS, hA⟩ := hF s
  set Ψ := c.outward ∘ (c.slit K w g).state.chart with hΨ
  set P := c.walks K w g s with hPd
  have hfr : c.front d.K d.w d.g s = P.map Ψ := rfl
  have hFs : (P.map Ψ).Simple := N61_4Fin.map_simple hA.sub hA.cont hA.inj hA.simple
  obtain ⟨p, hp, hpe⟩ := hword (by rw [hfr]; exact hFs)
  obtain ⟨σ, hσ⟩ := exists_seen (c := P) (Φ := Ψ) (hA.cont.mono hA.sub) hA.inj
  obtain ⟨x, y, hx, hxy, hy, hin, hback⟩ := clocks (W := rest d e) (t := ρ / 2) (r := ρ) (by linarith) (by linarith) ρ1 hp hΦ
    (hinj.mono (Icc_subset_Icc (by linarith) ρr1)) (fun z hz => h2 z ⟨by linarith [hz.1], hz.2.trans ρr2⟩ (hz.2.trans ρ1.le)) hFs hpe hσ
  have hPh : ∀ z ∈ Icc x y, P.run z ∈ half := fun z hz => by
    have hzI : z ∈ I := ⟨hx.le.trans hz.1, hz.2.trans hy.le⟩
    refine walk_half hv hF (s := s) ⟨z, hzI, rfl⟩ (fun e' => ?_) (hin z hz)
    have := hA.simple hzI mem0 (e'.trans hA.start.symm)
    linarith [hz.1]
  obtain ⟨m, x', y', h3, h4, h5, m1, m2, m3, m4⟩ := stage_piece (N47_2Fin.dual_flowing hK.1) hP hx.le hxy hy.le hPh
  obtain ⟨a, b, h6, h7, h8, h9⟩ := hback x' y' h3 h4 h5
  refine ⟨a, b, h6, h7, h8.trans (min_le_left _ _), c, hc, hv, hb, m, m1, m2, m3, ?_, ?_⟩
  · show ((((rest d e).part a b).map (coverOut d.u))).subarc _
    rw [h9, hfr]
    exact map_sub (hA.cont.mono hA.sub) (hx.le.trans h3) h4.le (h5.trans hy.le)
  · show ((((rest d e).part a b).map (coverOut d.u))).subarc _
    rw [h9]
    obtain ⟨q, hq, q', hq', e'⟩ := m4
    have e'' : (P.part x' y') = _ := e'.symm
    rw [e'']
    refine map_sub (hA.cont.mono ?_) hq.1 hq'.1 hq'.2
    refine (N10_9Fin.aft_trace (N47_3Fin.run_pre (N47_2Fin.dual_flowing hK.1) hP m.le_succ)).trans (hP.st (m+1)).tame.sub

end IGBlueprint.Lib.N65_3Fin
