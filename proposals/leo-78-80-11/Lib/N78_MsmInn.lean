import IGBlueprint.Lib.N78_MsmCut
import IGBlueprint.Lib.N78_MscSde
import IGBlueprint.Lib.N78_MofKer
import IGBlueprint.Lib.N56_7FinNull
import IGBlueprint.Lib.N14_2Null
import IGBlueprint.S43Landing

/-!
# Node 78.1, `success_merged`: `InnerStep`

`innerStep`: the boundary line has a null set of real points, its image under the chart of a pocket is null (`N56_7Fin.null_pull`), and the ray of the pocket does not end
in a given null set of the bank (node 43.2).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Msm
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N5_2Fin (pst pst_valid)

attribute [-instance] curveTopology

/-- A point of the bank is a point of the line, and not the pole. -/
theorem bank_point {X : Curve} {𝔭 : Pocket} (hp : 𝔭.ofChord X) {y : ℝ} (hy : y ∈ 𝔭.side.opp.ray) :
    ∃ t ∈ Ioo (0:ℝ) 1, 𝔭.chart (realPt y) = X.run t := by
  obtain ⟨h0, h1, h2, -, -, -, -, h7, h8, -⟩ := hp
  have hb : 𝔭.chart (realPt y) ∈ bank 𝔭.chart 𝔭.side.opp := ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  rw [h7] at hb
  obtain ⟨r, hr, hr'⟩ := hb
  have hF : ContinuousOn (fun u : ℝ => X.run (𝔭.first + (𝔭.last - 𝔭.first) * u)) (Icc 0 1) :=
    ((N17_2Window.continuous_run X).comp (by fun_prop)).continuousOn
  have h9 : (𝔭.arc X).run r ∈ (X.part 𝔭.first 𝔭.last).trace := ⟨r, ⟨hr.1.le, hr.2.le⟩, rfl⟩
  rw [N15_1.trace_part X h0 h1.le h2] at h9
  obtain ⟨t, ht, e⟩ := h9
  -- the ends of the arc are not inner points of it
  have hS : (𝔭.arc X).run 0 = X.run 𝔭.first := N1_1J.part_start X _ _
  have hE : (𝔭.arc X).run 1 = X.run 𝔭.last := N1_1J.part_finish X _ _
  have h3 : t ≠ 𝔭.first := fun h => by
    rw [h, ← hS] at e
    exact hr.1.ne (h8 ⟨le_rfl, zero_le_one⟩ ⟨hr.1.le, hr.2.le⟩ e)
  have h4 : t ≠ 𝔭.last := fun h => by
    rw [h, ← hE] at e
    exact hr.2.ne' (h8 ⟨zero_le_one, le_rfl⟩ ⟨hr.1.le, hr.2.le⟩ e)
  exact ⟨t, ⟨h0.trans_lt (lt_of_le_of_ne ht.1 h3.symm), (lt_of_le_of_ne ht.2 h4).trans_le h2⟩, by rw [e]; exact hr'.symm⟩

/-- The sign of the bank. -/
theorem bank_side {X : Curve} {z : ℂ} {n : Bool} (he : ∃ 𝔭, pocketAt X z 𝔭) (hs : onRight X z ↔ n = true) {y : ℝ}
    (hy : if (!n) = true then 0 < y else y < 0) : y ∈ (pocketOf X z).side.opp.ray := by
  have h1 : pocketAt X z (pocketOf X z) := Classical.epsilon_spec he
  have h2 := (Msc.onRight_iff h1).symm.trans hs
  cases n
  · have h3 : (pocketOf X z).side = .left := by cases h : (pocketOf X z).side <;> simp_all
    rw [h3]
    show 0 < Side.right.sign * y
    have : 0 < y := by simpa using hy
    simpa [Side.sign] using this
  · rw [h2.2 rfl]
    show 0 < Side.left.sign * y
    have : y < 0 := by simpa using hy
    simpa [Side.sign] using this

/-- **`InnerStep`.** -/
theorem innerStep : InnerStep := by
  intro p hp j n z hz κ hκ hν hc
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hw := N78_Mpk.moving_legal hp j
  filter_upwards [hc, N78_Mof.ae_chord hp j, N14_2.ordinary_null ⟨hp.1.1, hp.1.2.le⟩ hw] with X ⟨_, a1⟩ a2 a3
  by_cases hof : (pocketOf X z).ofChord X
  swap
  · exact ae_of_all _ fun h h1 => absurd h1 hof
  by_cases he : ∃ 𝔭, pocketAt X z 𝔭
  swap
  · exact ae_of_all _ fun h _ h1 => absurd h1 he
  obtain ⟨-, hu, -⟩ := N78_Mpk.at_spec he
  obtain ⟨hm, hl⟩ := N79_1Cov.law_pocket hof (movingWord p j) (a1.1 _ ⟨hof, Or.inr (Or.inl hw)⟩)
  have hb := pst_valid hof (movingWord p j) p.q
  have hU : onSphere (pocketOf X z).dom ⊆ half := by
    refine image_mono ?_
    obtain ⟨z₀, -, h2⟩ := hof.2.2.2.1
    rw [h2]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hT := hof.2.2.2.2.1
  set A : Set ℝ := {t : ℝ | ∃ x ∈ X.realTrace, (pocketOf X z).chart (realPt t) = realPt x} ∩ (pocketOf X z).side.opp.ray with hA
  have hA0 : volume A = 0 := measure_mono_null inter_subset_left (N56_7Fin.null_pull hT hU a3)
  have hAc : Disjoint A ((pst hof (movingWord p j) p.q).changes : Set ℝ) := by
    rw [Set.disjoint_left]
    rintro t ⟨-, h1⟩ h2
    rw [show ((pst hof (movingWord p j) p.q).changes : Set ℝ) = (pocketOf X z).changes (movingWord p j) from (N4_5J.changes_finite hof _).coe_toFinset] at h2
    have h1' : 0 < (pocketOf X z).side.opp.sign * t := h1
    rcases h2 with h2 | ⟨h2, -⟩
    · rw [h2, mul_zero] at h1'; exact lt_irrefl _ h1'
    · have h2' : 0 < (pocketOf X z).side.sign * t := h2
      cases h : (pocketOf X z).side <;> rw [h] at h1' h2' <;> simp [Side.opp, Side.sign] at h1' h2' <;> linarith
  obtain ⟨-, -, h3, -⟩ := n43_2 p.q 0 (pst hof (movingWord p j) p.q) (pocketSeed X z) hk hb hu
  have h4 := (h3 _ _ _ _ hT).2 A hAc hA0
  have h5 := N43_2Fin.ae_fine_half (θ := 0) hk hb hu
  rw [← hl] at h4 h5
  filter_upwards [ae_of_ae_map hm.aemeasurable h4, ae_of_ae_map hm.aemeasurable h5] with h b1 b2 _ _ hs y hy hland
  have hyo := bank_side he hs hy
  obtain ⟨t, ht, e⟩ := bank_point hof hyo
  by_contra hcon
  have hfr : realPt y ∈ frontier half := by rw [N17_2Far.isOpen_half.frontier_eq]; exact N4_5B.realPt_mem_frontier y
  have hfin := (N43_2Fin.closeStep (pocketSeed X z) _ (realPt y) hu b2 hfr hland).2.1
  -- the point is real
  have hX : X.run t ∈ closure half := a2.2.2.2 ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  have hpl : X.run t ≠ pole := fun h1 => ht.2.ne (a2.1 ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h1.trans a2.2.2.1.symm))
  have hfx : X.run t ∈ frontier half := by
    rw [N17_2Far.isOpen_half.frontier_eq]; exact ⟨hX, by rw [← e]; exact hcon⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, X.run t = realPt x := by
    rcases N17_2Far.frontier_half_cases hfx with h1 | ⟨x, h1⟩
    · exact absurd h1 hpl
    · exact ⟨x, h1⟩
  refine b1 ?_
  rw [show (halfPath p.q 0 (pst hof (movingWord p j) p.q) (pocketSeed X z) ((pocketOf X z).inPocket p.q h)).finish = realPt y from hfin]
  exact ⟨_, ⟨y, ⟨⟨x, ⟨t, ⟨ht.1.le, ht.2.le⟩, hx⟩, e.trans hx⟩, hyo⟩, rfl⟩, rfl⟩

end IGBlueprint.Lib.N78_Msm
