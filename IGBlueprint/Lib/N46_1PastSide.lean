import IGBlueprint.Lib.N46_1ArmSimple
import IGBlueprint.Lib.N46_1Band
import IGBlueprint.Lib.N15_3G1Cut

/-! 46.1, the side of the two arms on which the past lies: it does not contain the far end of the chord. The past
lies in the closed packed strip, of which the far end is a corner, so it is not inside the open Jordan disk; and the
two arms do not pass through it. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

private def diamond : Set ℂ := {z | |z.re| + |z.im| ≤ 1}

private theorem packed_mem (z : ℂ) : ∃ w, w ∈ diamond ∧ packed z = pt w ∧ -1 < w.re := by
  have h1 : ∀ x : ℝ, |squeeze x| < 1 := by
    intro x
    unfold squeeze
    rw [abs_div, abs_of_pos Real.pi_pos, div_lt_one Real.pi_pos, abs_mul, abs_of_pos two_pos]
    have := Real.arctan_lt_pi_div_two x
    have := Real.neg_pi_div_two_lt_arctan x
    have : |Real.arctan x| < π / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith
  refine ⟨_, ?_, rfl, ?_⟩
  · have h2 := h1 z.re
    have h3 := h1 z.im
    have h4 : 0 ≤ 1 - |squeeze z.re| := by linarith
    have h5 := mul_le_mul_of_nonneg_left h3.le h4
    simp only [diamond, mem_setOf_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero, Complex.add_im, Complex.mul_I_im, zero_add, abs_mul, abs_of_nonneg h4]
    linarith
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
    exact (abs_lt.1 (h1 z.re)).1

private theorem isClosed_diamond : IsClosed (pt '' diamond) := by
  have hc : IsCompact diamond := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact isClosed_le ((continuous_abs.comp Complex.continuous_re).add
        (continuous_abs.comp Complex.continuous_im)) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0:ℂ)) (r := 1)).subset fun z hz => ?_
      rw [mem_closedBall_zero_iff]
      exact (Complex.norm_le_abs_re_add_abs_im z).trans hz
  exact (hc.image OnePoint.continuous_coe).isClosed

/-- A lens room lies in the closed diamond. -/
private theorem room_sub (l : Lens) : closure l.room ⊆ pt '' diamond := by
  refine closure_minimal ?_ isClosed_diamond
  rintro y ⟨z, -, rfl⟩
  obtain ⟨w, hw, he, -⟩ := packed_mem z
  exact ⟨w, hw, he.symm⟩

/-- An open set in the closed diamond misses its left corner. -/
private theorem corner_not_mem {G : Set Sph} (hG : IsOpen G) (h : G ⊆ pt '' diamond) : pt (-1) ∉ G := by
  intro hm
  have h1 : ∀ᶠ δ : ℝ in 𝓝 0, pt (-1 - δ) ∈ G := by
    have hc : Continuous fun δ : ℝ => pt (-1 - δ) :=
      OnePoint.continuous_coe.comp (continuous_const.sub Complex.continuous_ofReal)
    exact hc.tendsto' 0 (pt (-1)) (by simp) |>.eventually (hG.mem_nhds hm)
  obtain ⟨δ, hδG, hδ⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0))).exists
  obtain ⟨w, hw, he⟩ := h hδG
  have he' : w = -1 - (δ:ℂ) := OnePoint.coe_eq_coe.1 he
  rw [he'] at hw
  have h2 : |(-1 - (δ:ℂ)).re| = 1 + δ := by
    rw [show (-1 - (δ:ℂ)).re = -(1 + δ) by simp; ring, abs_neg, abs_of_pos (by linarith [hδ])]
  have h3 : (-1 - (δ:ℂ)).im = 0 := by simp
  change |(-1 - (δ:ℂ)).re| + |(-1 - (δ:ℂ)).im| ≤ 1 at hw
  rw [h2, h3, abs_zero, add_zero] at hw
  linarith [hδ]

/-- The past of the strip chord lies in the closed room, if the chord in the half plane stays in its closure. -/
private theorem prefix_sub (c : Curve) (l : Lens) (hl : l.valid) (hc : c.trace ⊆ closure half) (A : Set Sph) :
    ((c.map (l.chart ∘ exchange)).through A).trace ⊆ closure l.room := by
  obtain ⟨hFc, -, hroom, -⟩ := push_disk l hl
  have hrun : MapsTo c.run unitInterval (closure half) := fun t ht => hc (mem_image_of_mem _ ht)
  have hmap : (c.map (l.chart ∘ exchange)).trace = (l.chart ∘ exchange) '' c.trace := by
    show (Curve.ofFun ((l.chart ∘ exchange) ∘ c.run)).trace = _
    rw [IGBlueprint.Lib.N30_2Trace.trace_ofFun (hFc.comp (N1_2.continuousOn_run c) hrun), image_comp]
    rfl
  have h1 : ((c.map (l.chart ∘ exchange)).through A).trace ⊆ (c.map (l.chart ∘ exchange)).trace := by
    refine (N15_3G1Cut.trace_through_subset _ A).trans (image_mono fun t ht => ⟨ht.1, ht.2.trans ?_⟩)
    refine csInf_le ⟨0, ?_⟩ (mem_insert _ _)
    rintro x (rfl | hx)
    exacts [zero_le_one, hx.1.1]
  refine h1.trans ?_
  rw [hmap, ← hroom]
  exact (image_mono hc).trans hFc.image_closure

/-- Piece 12 of the readout root, from the band and from the fullness of the chord in the half plane (the first
part of `chart_arms`). The past does not contain the far end of the chord. -/
theorem past_side_of (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (harm : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (regularArms p x.rep u).1.toInfinity ∧ (regularArms p x.rep u).2.toInfinity ∧
        (regularArms p x.rep u).1.u 0 = u ∧ (regularArms p x.rep u).2.u 0 = u)
    (hband : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      ∃ G : Region, JordanDisk G ∧ (stripPrefix K p u x.rep).trace = closure G ∧
        frontier G = (regularArms p x.rep u).1.packedArc.trace ∪
          (regularArms p x.rep u).2.packedArc.trace)
    (hshape : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p x.rep))
    (hfull : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (graphPath K (criticalPair K)
        (signedIn (dual K) (shift ((occupiedStrip p (sectorWalls p x.rep)).field p 0 x.rep)
          (π * chi (dual K))))).trace = closure half) :
    ∀ᵐ x ∂wpField p.r, stripInside p u x.rep → pt (-1) ∉ (stripPrefix K p u x.rep).trace := by
  filter_upwards [harm, hband, hshape, hfull, ae_arms_simple K p hK hp u] with x ha hb hs hf hsim hin
  obtain ⟨hi1, hi2, -, -⟩ := ha hin
  obtain ⟨G, hG, htr, hfr⟩ := hb hin
  have hGo : IsOpen G := (disk_rim G hG).1
  have hval : (occupiedStrip p (sectorWalls p x.rep)).valid := by
    obtain ⟨-, -, hne, -, hlens, h8, -⟩ := hs
    have hconn := (h8 hK).2
    have hcomp : IsComp (sectorInterior p (sectorWalls p x.rep)) (sectorInterior p (sectorWalls p x.rep)) := by
      obtain ⟨a, ha⟩ := hne
      exact ⟨a, ha, (hconn.isPreconnected.connectedComponentIn ha).symm⟩
    have hex : ∃ l : Lens, l.occupied p (sectorWalls p x.rep) ∧ l.scaled := by
      obtain ⟨l, h1, h2, -⟩ := hlens _ hcomp
      exact ⟨l, h1, h2⟩
    have hsp : (occupiedStrip p (sectorWalls p x.rep)).occupied p (sectorWalls p x.rep) ∧
        (occupiedStrip p (sectorWalls p x.rep)).scaled := Classical.epsilon_spec hex
    exact hsp.1.1.1
  have hsub : (stripPrefix K p u x.rep).trace ⊆ closure (occupiedStrip p (sectorWalls p x.rep)).room :=
    prefix_sub _ _ hval (hf hin).subset _
  have hGsub : G ⊆ pt '' diamond := subset_closure.trans (htr ▸ hsub.trans (room_sub _))
  have harc : ∀ a : OffRay, Continuous a.u → a.toInfinity → pt (-1) ∉ a.packedArc.trace := by
    intro a hc hi hm
    rcases arc_trace a hc hi hm with h | ⟨z, -, hz⟩
    · have h1 : (-1:ℂ) = 1 := OnePoint.coe_eq_coe.1 h
      norm_num at h1
    · obtain ⟨w, -, he, hw⟩ := packed_mem z
      have h1 : w = -1 := OnePoint.coe_eq_coe.1 (he.symm.trans hz)
      rw [h1] at hw
      simp at hw
  rw [htr, closure_eq_self_union_frontier, hfr]
  rintro (h | h | h)
  · exact corner_not_mem hGo hGsub h
  · exact harc _ hsim.1.1 hi1 h
  · exact harc _ hsim.2.1 hi2 h

end IGBlueprint.Lib.N46_1
