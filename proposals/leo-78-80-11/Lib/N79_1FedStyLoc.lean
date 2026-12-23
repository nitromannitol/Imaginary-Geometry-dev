import IGBlueprint.Lib.N79_1FedStyTrn
import IGBlueprint.Lib.N79_1FedStyLin
import IGBlueprint.Lib.N79_1PosInsRef

/-!
# `follows_edge` of node 79.1, the parts `Stays`: a line of the edge is locally a ray

`LineLoc`: near each interior time in the open strip the line of the edge runs along a ray of the strip, in a small disc of the half disc.
`ae_lineLoc`: this holds for almost every field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1PosSta (edgeWord edgeSteps_spec)
open IGBlueprint.Lib.N79_1Edge (rot halfD)
open IGBlueprint.Lib.N79_1Pos (discRay ae_cover small_ball subarc_cut)
open IGBlueprint.Lib.N79_1Clo (lineIn InHalf lineIn_spec ae_lineIn half_mem line_geom moved_law)
open IGBlueprint.Lib.N62_6Fin (mvf chd line_chd)

attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {c ε y : ℝ}

/-- The exit from the half disc is the exit from the open disc. -/
theorem through_open {L : Curve} (hh : L.trace ⊆ closure half) (c ε : ℝ) :
    L.through (halfD c ε)ᶜ = L.through (pt '' ball (-(c : ℂ)) ε)ᶜ := by
  refine N80_3Fin.through_congr fun x hx => not_congr ?_
  constructor
  · rintro ⟨w, ⟨-, h2⟩, h3⟩
    exact ⟨w, by rw [mem_ball_iff_norm, sub_neg_eq_add]; exact h2, h3⟩
  · rintro ⟨w, h2, h3⟩
    obtain ⟨z, h4, hz⟩ := half_mem (hh hx) (by rw [← h3]; exact OnePoint.coe_ne_infty _)
    obtain rfl := OnePoint.coe_injective (h3.trans h4)
    exact ⟨w, ⟨hz, by rwa [mem_ball_iff_norm, sub_neg_eq_add] at h2⟩, h3⟩

/-- **The line runs along rays of the strip**: near each interior time in the open strip. -/
def LineLoc (p : PairParameters) (I : AnnularCut) (c ε y : ℝ) (z : ℕ → ℂ) (K : Fld (halfDisc c ε)) : Prop :=
  ∀ s ∈ Ioo (0:ℝ) 1, ∀ v : ℂ, 0 < v.re → ((lineIn p I false c ε y K).map rot).run s = pt v →
    ∃ (i : ℕ) (c₁ : ℂ) (δ η ε₁ : ℚ) (a b : ℝ), ratPoint c₁ ∧ z i ∈ ball c₁ (δ:ℝ) ∧ (δ:ℝ) < η ∧ (η:ℝ) < ε₁ ∧ 2 * (ε₁:ℝ) < π ∧
      closedBall c₁ (ε₁:ℝ) ⊆ stripHalf c ε ∧ 0 ≤ a ∧ a < s ∧ s < b ∧ b ≤ 1 ∧
        (((lineIn p I false c ε y K).map rot).part a b).subarc (rayIn p c₁ (z i) δ η ε₁ K)

theorem ae_lineLoc (hp : p.good) (hy : |y - c| < ε) (hW : (edgeWord p I false c ε y).ready) {z : ℕ → ℂ} (hz : denseList rightW z) :
    ∀ᵐ g ∂(I.edgeSteps p c ε).law, LineLoc p I c ε y z (restrictField (halfDisc c ε) g) := by
  have hq : flowing p.q := hp.1
  have hb := (edgeSteps_spec p I c ε).1
  set b := I.edgeSteps p c ε with hbd
  set θ := pathAngle p false with hθ
  have hl := N14_1.pathOf_graphPath hq.1 hW.1 (moved_law hq hb hW)
  have h1 := ae_cover hq hW (turn_ext (-y)) (turn_lift (-y)) right_adm right_ne hz
  have hl2 := hl.2
  rw [show paired p.q (edgeWord p I false c ε y) = _ from hl2.symm] at h1
  have h2 := ae_of_ae_map hl.1 h1
  filter_upwards [h2, line_geom hq hb hW, (lineIn_spec hp hy hW).2, ae_lineIn hp hy hW] with g g1 g2 g3 g4
  obtain ⟨g5, g6, g7⟩ := g2
  set L := b.line p.q (-y) θ g with hL
  set K₀ := L.map rot with hK₀
  -- the chord, turned
  have e1 : (chd b p.q (-y) θ g).map (turnF (-y)) = K₀ := by
    rw [hK₀, hL, line_chd, turnF_eq]
    exact (N61_1.map_comp_curve (N5_2.continuous_translate _) N79_1Edge.continuous_rot _).symm
  have hKs : K₀.Simple := N79_1Edge.rot_simple g5
  have hcov := g1 (show ((chd b p.q (-y) θ g).map (turnF (-y))).Simple from e1 ▸ hKs)
  -- the stopped line, turned
  set F : Set Sph := (pt '' ball (-(c : ℂ)) ε)ᶜ with hF
  have hFc : IsClosed F := (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).isClosed_compl
  have e2 : (lineIn p I false c ε y (restrictField (halfDisc c ε) g)).map rot = K₀.through (rot '' F) := by
    rw [g3, through_open g7, N4_1.through_map_injective N79_1Edge.continuous_rot N79_1Edge.injective_rot hFc]
  intro u hu v hv huv
  have hsim : ((lineIn p I false c ε y (restrictField (halfDisc c ε) g)).map rot).Simple := N79_1Edge.rot_simple g4.simple
  rw [e2] at huv hsim ⊢
  set σ := K₀.firstTime (rot '' F) with hσ
  have hσI : σ ∈ Icc (0:ℝ) 1 := N15_3G1Cut.firstTime_mem K₀ _
  have hrun : (K₀.part 0 σ).run u = K₀.run (σ * u) := N1_1.part_run K₀ hσI ⟨hu.1.le, hu.2.le⟩
  have hσ0 : 0 < σ := by
    rcases hσI.1.eq_or_lt with h0 | h0
    · exfalso
      have h5 : ∀ s ∈ unitInterval, (K₀.through (rot '' F)).run s = K₀.run 0 := fun s hs => by
        refine (N1_1.part_run K₀ hσI hs).trans ?_
        rw [← h0, zero_mul]
      exact zero_ne_one (hsim ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        ((h5 0 ⟨le_rfl, zero_le_one⟩).trans (h5 1 ⟨zero_le_one, le_rfl⟩).symm))
    · exact h0
  have huv' : K₀.run (σ * u) = pt v := hrun.symm.trans huv
  have hlt : σ * u < σ := by nlinarith [hu.2]
  have h0 : 0 < σ * u := mul_pos hσ0 hu.1
  have hvD : v ∈ stripHalf c ε := by
    refine ⟨hv, ?_⟩
    by_contra h
    refine absurd (N15_3G1Cut.firstTime_le ⟨h0.le, hlt.le.trans hσI.2⟩ (?_ : K₀.run (σ * u) ∈ rot '' F)) (not_le.2 hlt)
    refine ⟨pt (Complex.I * v), ?_, by rw [N79_1Edge.rot_pt, turn_back, huv']⟩
    rintro ⟨w, hw, e⟩
    have e' : w = Complex.I * v := OnePoint.coe_injective e
    rw [mem_ball_iff_norm, e', sub_neg_eq_add, show Complex.I * v + c = Complex.I * (v - c * Complex.I) by
      rw [mul_sub, mul_left_comm, Complex.I_mul_I]; ring, norm_mul, Complex.norm_I, one_mul] at hw
    exact h hw
  have hright : stripHalf c ε ⊆ {w : ℂ | 0 < w.re} := fun w hw => hw.1
  obtain ⟨i, c₁, δ, η, ε₁, a1, a2, a3, a4, a5, a, b', b1, b2, b3, b4, b5⟩ := hcov (σ * u) ⟨h0, hlt.trans_le hσI.2⟩
    (stripHalf c ε ∩ ball v 1) ((isOpen_stripHalf c ε).inter isOpen_ball) (fun w hw => by rw [points_right]; exact hright hw.1) v
    ⟨hvD, mem_ball_self one_pos⟩ (by rw [← huv', ← e1]; rfl)
  have hε₁ : (0:ℝ) < ε₁ := ((pos_of_mem_ball a2).trans a3).trans a4
  have hb1 : ball c₁ (η:ℝ) ⊆ stripHalf c ε := (((ball_subset_ball a4.le).trans ball_subset_closedBall).trans a5).trans inter_subset_left
  refine ⟨i, c₁, δ, η, ε₁, ?_⟩
  obtain ⟨a', b'', d1, d2, d3, d4, d5⟩ := subarc_cut hσ0 hσI.2 b1 b2 b3 b4 hu.2 (K := K₀) (by rw [← e1]; exact b5)
  refine ⟨a', b'', a1, a2, a3, a4, small_ball hε₁ (a5.trans inter_subset_right), a5.trans inter_subset_left, d1, d2, d3, d4, ?_⟩
  rw [rayIn_restrict hb1, ← rayIn_disc (-y) (hb1.trans hright)]
  exact d5

end IGBlueprint.Lib.N79_1Fed
