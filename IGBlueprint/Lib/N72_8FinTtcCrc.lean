import IGBlueprint.Lib.N72_8FinTtcSlt
import IGBlueprint.Lib.N72_7FinCcpAsm
import IGBlueprint.Lib.N42_1FinCum
import IGBlueprint.Lib.N44_1FinOrd

/-!
# Node 72.8, `TurnCone`: the heights at the circle

`hgts p`: the heights which the word of the rest of the strand can have at a point which goes to the line; a countable set which depends on the profile only. `real_of`: a point of the base ahead
which goes to the line goes to the line in the chart of the cut too, and it is no change. `circ`: near it the word has no mark and one height, of `hgts p`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ttc

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.R16 (IsRealBoundaryConformal)
open QuantumZipper (Hbar)

/-- The heights at the points which go to the circle. -/
def hgts (p : ConeProfile) : Set ℝ := (fun z : ℝ × ℤ => z.1 - chi (dual p.K) * (z.2 * (2 * π)) + (Side.right.θ + π - π) * chi (dual p.K)) '' (range p.coverHeight ×ˢ univ)

theorem hgts_countable (p : ConeProfile) : (hgts p).Countable := ((N72_7Fin.heights_countable p).prod countable_univ).image _

variable {D : Dat}

theorem line_of {y : Sph} (h1 : y ∈ closure half) (h2 : y ∉ half) (h3 : y ≠ pole) : ∃ c : ℝ, y = realPt c := by
  rcases N44_1Fin.OrdAux.closure_half_im h1 with h | ⟨z, hz, rfl⟩
  · exact absurd h h3
  · have h4 : z.im = 0 := le_antisymm (not_lt.1 fun h => h2 ⟨z, h, rfl⟩) hz
    exact ⟨z.re, congrArg pt (Complex.ext rfl (by simpa using h4))⟩

/-- **The argument of the chart of the cut at a point of the line**: a full number of turns. -/
theorem Dat.Ok.turns (h : D.Ok) {c : ℝ} (hO : realPt c ∈ D.O) (h0 : D.f (realPt c) ≠ pt 0) (h1 : D.f (realPt c) ≠ pole) (hc : c ∉ D.b.changes) :
    ∃ t : ℝ, ∃ n : ℤ, D.b.value c = D.p.coverHeight t - chi (dual D.p.K) * (n * (2 * π)) := by
  have h2 := h.bdr c hO
  rw [N1_2.isRegion_half.1.frontier_eq] at h2
  obtain ⟨t, ht⟩ := line_of h2.1 h2.2 h1
  obtain ⟨a1, a2⟩ := h.hts c hc t ht fun hm => hc (h.mks c t ht hm)
  obtain ⟨δ, hδ, hR, -⟩ := h.rbc_f hO h0 h1
  obtain ⟨n, hn⟩ := arg_base (φ := localCoord D.f) (a := D.a) (S := {c}) isPreconnected_singleton fun x hx => by
    rw [mem_singleton_iff.1 hx]
    exact ⟨δ, hδ, hR, h.lift.1.mono inter_subset_left, fun z hz => h.lift.2 z hz.1⟩
  have := N59_1Fin.neBot_real c
  refine ⟨t, n, ?_⟩
  rw [a2, tendsto_nhds_unique a1 (hn c rfl)]

namespace Geo

variable {r₁ : ℝ} {m : ℤ} {Γ : ℂ → ℂ} {n : ℝ → ℝ}

/-- **A point of the base ahead which goes to the line.** -/
theorem real_of (g : Geo D r₁ m Γ n) (h : D.Ok) {x y : ℝ} (hx : x ∈ Ioo (-r₁) 0) (e : Γ x = (y : ℂ)) :
    ∃ c : ℝ, D.Z (realPt y) = realPt c ∧ D.A.run (n x) = realPt c ∧ c ∉ D.b.changes ∧ realPt c ∈ D.O ∧ realPt c ∉ (D.A.part 0 D.v).trace := by
  have hx' : x ∈ Ioo (-r₁) r₁ := ⟨hx.1, hx.2.trans g.rad⟩
  have hn := g.nmaps (Ioo_subset_Icc_self hx')
  have hnv : D.v < n x := by rw [← g.nzero]; exact g.nanti (Ioo_subset_Icc_self hx') ⟨by linarith [g.rad], g.rad.le⟩ hx.2
  have e1 : D.Z (realPt y) = D.A.run (n x) := by rw [← g.base x hx', e]; rfl
  have hp := h.past_off hnv (hn.2.le.trans h.hw₀)
  obtain ⟨w1, w2, w3⟩ := h.walk_mem hn
  have hcl : realPt y ∈ closure half := (N4_5B.realPt_mem_frontier y).1
  have hnh : D.A.run (n x) ∉ half := fun hh => N77_3Fin.Sup.ext_out h.rest.chart.1 hcl (N4_5B.realPt_mem_frontier y).2
    (h.comp_mem hcl (by rw [e1]; exact hh) (by rw [e1]; exact hp))
  obtain ⟨c, hc⟩ := line_of w1 hnh w3
  exact ⟨c, e1.trans hc, hc, fun h1 => h.rest.miss (n x) ⟨hnv, hn.2.trans_le h.hs₁.1⟩ c h1 hc, by rw [← hc]; exact w2, by rw [← hc]; exact hp⟩

/-- **The heights at the points which go to the circle.** -/
theorem circ (g : Geo D r₁ m Γ n) (h : D.Ok) {x y : ℝ} (hx : x ∈ Ioo (-r₁) 0) (e : Γ x = (y : ℂ)) :
    ∃ δ > 0, ∃ η ∈ hgts D.p, ∀ y' ∈ Ioo (y - δ) (y + δ), y' ∉ D.w₁.marks ∧ D.w₁.heights (dual D.p.K) y' = η := by
  obtain ⟨c, c1, c2, c3, c4, c5⟩ := g.real_of h hx e
  obtain ⟨a1, a2, -⟩ := h.rest.circ y c c1 c3 c5
  have hx' : x ∈ Icc (-r₁) r₁ := ⟨hx.1.le, (hx.2.trans g.rad).le⟩
  have hne := h.fb_ne g.lt g.nB hx'
  rw [c2] at hne
  obtain ⟨t, N, ht⟩ := h.turns c4 hne.1 hne.2 c3
  have h1 : ∀ᶠ z in 𝓝 y, z ∉ D.w₁.marks := by
    rw [← N7_1H.coe_marksF]
    exact (Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds (by rw [N7_1H.coe_marksF]; exact a1)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (N42_1Fin.heights_near (dual D.p.K) D.w₁ a1))
  refine ⟨δ, hδ, _, ⟨(D.p.coverHeight t, N), ⟨⟨t, rfl⟩, mem_univ _⟩, rfl⟩, fun y' hy' => ?_⟩
  rw [← Real.ball_eq_Ioo] at hy'
  obtain ⟨b1, b2⟩ := hb y' hy'
  refine ⟨b1, ?_⟩
  rw [b2, a2, ht]; rfl

end Geo

end IGBlueprint.Lib.N72_8Fin.Ttc
