import IGBlueprint.Lib.N72_8FinStnDefs
import IGBlueprint.Lib.N72_7FinAbtFin
import IGBlueprint.Lib.N72_7FinAcvCut
import IGBlueprint.Lib.N72_7FinAcnNear
import IGBlueprint.Lib.N23_1FrontierInjective

/-!
# Node 72.8, `StartRaw`: the constant is `0` at the start of the lap, above the critical weight

`startRaw_of : AbsBankN → StartRaw`. The walk is the one of `aboveStep_of_near`. New is only the clause on `d.embed '' half`: `not_ins`: a real point of the chart lies over the boundary of the
domain at the time `v` of the cut, and `d.embed '' half` lies over the domain at the collision, which is smaller.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Stn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin (Fit T Good real_cl)
open IGBlueprint.Lib.N72_5Fin (passageField Calibrated mE)
open IGBlueprint.Lib.N72_7Fin
open IGBlueprint.Lib.N72_7Fin.Abf (mu mu_real)

variable {p : ConeProfile} {x : DiskPair} {d : IGBlueprint.ConeCollision} {v : ℝ≥0} {y ρ : ℝ} {f : SphereMap}

/-- `d.embed '' half` lies over the domain at the collision. -/
theorem ins_dom (hg : Good p x.1) (hd : d.record p x) {z : Sph} (hz : z ∈ d.embed '' half) : ∃ w ∈ radialDomain x.1.W (T p x.1), coneProjection z = pt w := by
  obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hz
  refine ⟨_, (N72_3Fin.Lap.em_bij hg.sound.gen).mapsTo hw, ?_⟩
  rw [Fnr.emb_pt hg hd (le_of_lt hw), N72_3Fin.Lap.cone_dn]

/-- **A real point of the chart near the centre is not over the open disk of the collision.** -/
theorem not_ins (hg : Good p x.1) (hd : d.record p x) (hv : v ≤ T p x.1) (hN : Near p x v y ρ f) {s : ℝ} (hs : |s| < 1 / 2) : f (realPt s) ∉ d.embed '' half := fun hz => by
  obtain ⟨w, hw, e⟩ := ins_dom hg hd hz
  have hA := hg.sound.gen
  rw [hN.cov _ (real_cl s)] at e
  have e1 := OnePoint.coe_injective e
  have h1 : Complex.exp (Complex.I * ((y : ℂ) + ρ * mE (realPt s))) ∈ circle := by
    have h2 : (mE (realPt s)).im = 0 := (mu_real hs).1
    have h3 : ((y : ℂ) + ρ * mE (realPt s)).im = 0 := by simp [h2]
    show _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_exp]
    simp [h2]
  have h4 := N23_1.radialInv_circle_mem_frontier hA.cont (hA.gen0 v) h1
  have h5 : IsOpen (radialDomain x.1.W v) := RadGen.isOpen_radialDomain (RadSew.contW hA.cont v)
  have h6 := N23_1.radialDomain_mono_of_generated (hA.gen0 _) (hA.gen0 _) hv hw
  rw [← e1] at h6
  rw [h5.frontier_eq] at h4
  exact h4.2 h6

/-- A point of the half-plane near `0`, or a real point near `0`. -/
theorem small_cases {z : Sph} (hz : z ∈ closure half) (hb : z ∈ pt '' Metric.ball (0 : ℂ) (1 / 4)) : z ∈ half ∨ ∃ s : ℝ, |s| < 1 / 2 ∧ z = realPt s := by
  obtain ⟨w, hw, rfl⟩ := hb
  rw [mem_ball_zero_iff] at hw
  by_cases h : 0 < w.im
  · exact .inl ⟨w, h, rfl⟩
  · have h0 : 0 ≤ w.im := by
      rcases N5_3Fin.closed_half_cases hz with e | ⟨w', h', e⟩
      · exact absurd e (OnePoint.coe_ne_infty w)
      · rw [OnePoint.coe_injective e]; exact h'
    refine .inr ⟨w.re, (Complex.abs_re_le_norm w).trans_lt (by linarith), congrArg pt (Complex.ext (by simp) ?_)⟩
    rw [Complex.ofReal_im]; linarith

/-- **`StartRaw` from the side of the walk.** -/
theorem startRaw_of_side (h2 : AbvSideN) : StartRaw := by
  intro p hp hc S hS
  obtain ⟨A, hA, h2'⟩ := h2 p hp hc
  have hS' := hS (flat p) lft (flat_valid p) lft_valid (flat_permits hp hc)
  filter_upwards [abvField p hp hc (A ∩ S (flat p) lft) (hA.and hS'), h2' S hS, abvTurnN p hp hc S hS, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp)]
    with x a1 a2 a3 hg hf hs d hd t ht e
  have hG : Good p x.1 := hg hf
  obtain ⟨v₀, hv₀, a4⟩ := a3 hf hs d hd t ht e
  obtain ⟨v, y, ρ, f, hv1, hv, hN, hl, h4⟩ := a2 hf hs d hd t ht e v₀ hv₀
  obtain ⟨a, ha, hb, h5⟩ := a4 v y ρ f hv1 hv hN hl
  obtain ⟨G, hG', hGe⟩ := a1 v y ρ f a hv hN ha hb
  obtain ⟨hR, hRc, l, hl, r, hr, q, w, hq, hqw, hw, k1, k2⟩ := h4 a ha hb G hG'.1 hGe
  refine ⟨l, hl, r, hr, f '' half, f, a, flat p, lft, pt '' Metric.ball 0 (1 / 4), cap, G, hN.chart, hN.sub, hN.inj, subset_univ _, ha, flat_valid p, lft_valid,
    flat_permits hp hc, OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball, subset_univ _, cap_ball, hG'.2, ?_, 0, by simp [lft], fun i hi => ?_, 0, ⟨le_rfl, zero_le_one⟩, q,
    ⟨hq, hqw.le.trans hw⟩, w, ⟨hqw.le, hw⟩, ?_, k1, k2, fun u hu hi => ?_, h5 _ hR hRc l hl r hr q w hq hqw hw k2⟩
  · rw [N21_2Fin.shift_zero]; exact hGe
  · have h6 : i = foreverTurn Side.left.θ .left := List.mem_singleton.1 hi
    rw [h6]; show Side.left.θ = Side.left.θ + π - π; ring
  · exact (part_const hRc.1).trans (take_zero p G).symm
  · have hu' : u ∈ unitInterval := ⟨hq.trans hu.1, hu.2.trans hw⟩
    have k3 : (wlk p G).run u ∈ pt '' Metric.ball (0 : ℂ) (1 / 4) := k1 (by
      rw [N15_1.trace_part _ hq hqw.le hw]; exact ⟨u, hu, rfl⟩)
    have k4 : (wlk p G).run u ∈ closure half := hRc.2.2 ⟨u, hu', rfl⟩
    rcases small_cases k4 k3 with h | ⟨s, hs, h⟩
    · exact h
    · refine absurd hi ?_
      show f ((wlk p G).run u) ∉ d.embed '' half
      rw [h]; exact not_ins hG hd.rcd hv.le hN hs

/-- **`StartRaw` from the open part `AbsBankN` of 72.7.** -/
theorem startRaw_of (h : AbsBankN) : StartRaw := startRaw_of_side (abvSideN_of absCut absNear h)

end IGBlueprint.Lib.N72_8Fin.Stn
