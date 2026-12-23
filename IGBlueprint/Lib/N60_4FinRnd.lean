import IGBlueprint.Lib.N60_4FinAsm
import IGBlueprint.Lib.N60_3Fin

/-!
# Node 60.4: the random facts (`good_ae`)

As `N60_3Fin.randomStep`, for the comparisons of a countable list `L` together with the radial ones, with the starting point of the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N60_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_1Fin (shore_ae family_ae exists_dense)
open IGBlueprint.Lib.N51_1Fin.Tre (cut_ae)
open IGBlueprint.Lib.N47_2Fin (Slit)

/-- **The random facts.** -/
theorem good_ae (h35 : Open35_3) (h47 : N47_2Fin.Statement) {K : ℝ} {w : Word} {u : ℂ} {L : Set Candidate} (hK : narrow K) (hw : w.branching K)
    (hu : u ∈ H) (hc : L.Countable) (hl : ∀ c ∈ L, c.valid K w) : ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
      Good d ∧ ∀ c ∈ L ∪ radialComparisons K w u, ∀ t < Fusion.time d, represents c K w u g t → N60_3Fin.Late d c t := by
  obtain ⟨hfam, hae⟩ := family_ae h47 hK hw hu
  set B := L ∪ radialComparisons K w u with hB
  have hBc : B.Countable := hc.union hfam.1
  have hBv : ∀ c ∈ B, c.valid K w := fun c h => h.elim (hl c) (hfam.2.1 c)
  have hcmp : ∀ᵐ g ∂w.field K, ∀ c ∈ B, c.available K w g → comparison c K w u g := by
    obtain ⟨z, hz⟩ := exists_dense
    obtain ⟨-, B', -, h2⟩ := h47 K w u z B hK.1 hw hu hz hBc hBv
    filter_upwards [h2.2] with g h c h1 ha using (h c (Or.inl h1) ha).1
  have hsl : ∀ᵐ g ∂w.field K, ∀ c ∈ B, c.available K w g → Slit (c.slit K w g) (c.walks K w g) :=
    (ae_ball_iff hBc).2 fun c h => N47_2Fin.slitStep K w c hK.1 hw (hBv c h)
  filter_upwards [shore_ae h35 h47 hK hw hu, cut_ae h35 hK hw hu, hae, hsl, hfam.2.2, hcmp, N60_2Fin.n60_2 K w u hK hw hu,
      N60_2Fin.pathStep (N51_1Fin.diskLaw h35) K w hK hw u hu]
    with g ⟨hM, hsub, _, _, _⟩ ⟨hR, hV, _⟩ ⟨hun, _⟩ hslg hcm hcmg hturn ⟨_, h0⟩
  set d := fusedAt K w g u with hd
  have hn := N49_3Fin.norm_tip hR.gen
  have hF' : N60_3Fin.Fused d := ⟨hu, hM, hR.whole, hsub, hn, N60_3Fin.turn_run hR⟩
  have hF : Fused d := ⟨hu, hR.whole, (N49_3Fin.tip_zero hR.gen).trans (congrArg cis h0), hn, fun t e => by
    have h1 : (radialDomain (Fusion.r d).W t).Nonempty := ⟨_, (hR.gen.gen0 t).2.2.1.mapsTo (show (0 : ℂ) ∈ D from Metric.mem_ball_self one_pos)⟩
    rw [show radialDomain (Fusion.r d).W t = _ from (hR.gen.gen0 t).2.2.2.2.2] at h1
    exact (connectedComponentIn_nonempty_iff.1 h1).2 ⟨t, ⟨zero_le, le_rfl⟩, e⟩, hV.1, N60_3Fin.turn_run hR⟩
  have hbf : ∀ t < Fusion.time d, (radialTarget K w u g).beforeFusion (w.circular K u) t := fun t ht s hs h =>
    absurd (hV.2.1.2 h) (not_le.2 (hs.trans_lt ht))
  have hlate : ∀ c ∈ B, ∀ t < Fusion.time d, represents c K w u g t → N60_3Fin.Late d c t := fun c h t ht hrep =>
    ⟨hBv c h, ht, hrep, hcmg c h hrep.1, hslg c h hrep.1, N47_2Fin.offStep _ _ t hR.whole (hun t (hbf t ht))⟩
  refine ⟨⟨hK, hF, hF', hturn, fun a b hab hb => ?_⟩, hlate⟩
  obtain ⟨m, h1, h2⟩ := exists_between hab
  obtain ⟨v, hv, c, h3, hrep⟩ := hcm a m h1 (hbf m (h2.trans_le hb))
  have hvb := hv.2.trans h2
  exact ⟨v, ⟨hv.1, hvb⟩, c, hrep, hlate c (Or.inr h3) v (hvb.trans_le hb) hrep⟩

/-- **60.4 from 35.3, 47.2 and 60.3.** -/
theorem statement_of (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h60 : Open60_3) : Statement := by
  intro K w u L hK hw hu hc hl
  filter_upwards [good_ae h35 h47 hK hw hu hc hl, h60 K w u hK hw hu] with g ⟨hG, hL⟩ ⟨s, T, h⟩
  exact statement_det hG h hL

end IGBlueprint.Lib.N60_4Fin
