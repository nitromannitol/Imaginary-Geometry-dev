import IGBlueprint.Lib.N18_1FinStepB
import IGBlueprint.Lib.N18_1FinSid
import IGBlueprint.Lib.N18_1FinPrb
import IGBlueprint.Lib.N18_1FinPrbA
import IGBlueprint.Lib.N18_1FinCou
import IGBlueprint.Lib.N18_1FinKap
import IGBlueprint.Lib.N18_1FinBigApprox
import IGBlueprint.Lib.N18_1FinBigPath
import IGBlueprint.Lib.N18_1FinChrFacts
import IGBlueprint.Lib.N35_4Fin

/-!
# Node 18.1: the assembly

`sideStable_path`: the path of a good stage is a Fréchet limit of middle chords, and its winding side is the
left pocket of every close middle chord. `sideChance_of`: the side probabilities from a strip coupling; a
fixed point is missed by node 35.4. `assembly`: the frozen statement from `MeanLimit` and `MeanFlip`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint
open IGBlueprint.Lib.StrongMarkov (GoodSt)

attribute [local instance] CurveBorel.sphMetric

/-- The path of a good stage is a chord of the half-plane. -/
theorem half_path {a : Stage} (ha : a ∈ GoodSt) : halfChord a.path :=
  ⟨N4_3Start.path_start ha.1, StrongMarkov.path_finish' ha.1 ha.2.1, N4_1.trace_path_subset ha.1⟩

/-- **The path of a good stage has stable sides.** -/
theorem sideStable_path {a : Stage} (ha : a ∈ GoodSt) : sideStable a.path := by
  refine ⟨fun ε hε => ?_, fun z hz hn => ?_⟩
  · obtain ⟨g, hg, hd⟩ := bigApprox a ha ε hε
    exact ⟨gPath g, (bigFlip g hg).1, by rw [IGBlueprint.Lib.fd_comm]; exact hd⟩
  · obtain ⟨r, hr, h⟩ := side_near (half_path ha) hz hn
    refine ⟨r, hr, fun y hy hd => ?_⟩
    obtain ⟨-, h2, h3⟩ := h y hy.1 (show y.fd a.path < r by rw [IGBlueprint.Lib.fd_comm]; exact hd) z
      (Metric.mem_ball_self hr)
    exact h3.trans (sideIndex y hy z hz h2)

/-- Almost every chord with two equal weights above minus two is the path of a good stage. -/
theorem ae_good {q w : ℝ} (hq : 0 < q) (hw : -2 < w) :
    ∀ᵐ c ∂adjLaw q w w, ∃ a ∈ GoodSt, a.path = c := by
  have ho : (Word.adjacent w w).ordered := N3_2.ordered_adj w w
  have hs : -2 < ∑ i, min ((Word.adjacent w w).ρL i) 0 := by
    show -2 < ∑ i : Fin 1, min ((Word.adjacent w w).ρL i) 0
    rw [Fin.sum_univ_one]
    exact lt_min hw (by norm_num)
  obtain ⟨G, hGm, -, hmap, hp⟩ := exists_line_reader hq ho hs hs
  filter_upwards [hp, ae_of_ae_map hGm.aemeasurable (hmap.symm ▸ ae_fine hq ho hs hs)] with c h1 h2
  exact ⟨G c, h2.2.1, h1⟩

/-- **The side probabilities** of a law with a strip coupling. -/
theorem sideChance_of {q w a b : ℝ} {cf : Bool} (hq : 0 < q) (hq8 : q < 8) (hw : -2 < w) (hb : b ≠ 0)
    (hC : HasStripCoupling q w a b cf) {p : ℂ → ℝ} (hp : ∀ z, p z = 1 / 2 + a / b * z.re) :
    SideChance (adjLaw q w w) p := by
  have hoff : ∀ z ∈ points Vstrip, ∀ᵐ c ∂adjLaw q w w, pt (stripToH z) ∉ c.trace := fun z hz =>
    ((N35_4Fin.n35_4 q hq hq8).1 _ (N3_2.ordered_adj w w)).1 _ (N9_5Fin.toH_mem hz)
  have hg := ae_good hq hw
  refine ⟨?_, fun z hz => ⟨hoff z hz, ?_⟩⟩
  · filter_upwards [hg] with c ⟨a, ha, he⟩
    exact he ▸ sideStable_path ha
  · rw [hp]
    refine sideProb q w a b cf hq (N3_2.ordered_adj w w) hb hC ?_ hoff z hz
    filter_upwards [hg] with c ⟨a, ha, he⟩
    exact he ▸ half_path ha

theorem lam_pos {k : ℝ} (hk : 0 < k) : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)

/-- The ratio of the two heights. -/
theorem lp_ratio {K : ℝ} (hK : 0 < K) : lp (dual K) = dual K / 4 * lam (dual K) := by
  unfold lp
  rw [dual_dual hK]
  exact N17_1Fin.lam_eq hK

/-- **The frozen statement** from the convergence of the means and their change under reversal. -/
theorem assembly : Assembly := by
  intro hM K hK k
  have hK0 : 0 < K := by linarith [hK.1]
  have hk0 : 0 < k := div_pos (by norm_num) hK0
  have hk4 : k < 4 := by
    show 16 / K < 4
    rw [div_lt_iff₀ hK0]; linarith [hK.1]
  have hC1 := strip_coupling_dual K hK
  have hC2 := critCoupling K hK (hM K hK).1 (hM K hK).2
  have hl : lam k ≠ 0 := (lam_pos hk0).ne'
  have hlp : lp k ≠ 0 := (lam_pos (div_pos (by norm_num) hk0)).ne'
  refine ⟨?_, ?_, hC1, hC2⟩
  · refine sideChance_of hk0 (by linarith) (by unfold avoid; linarith) (by simpa using hlp) hC1 fun z => ?_
    show (1 - z.re) / 2 = 1 / 2 + lp k / (-2 * lp k) * z.re
    field_simp
    ring
  · refine sideChance_of hK0 hK.2 (by unfold crit; linarith [hK.1]) (by simpa using hl) hC2 fun z => ?_
    have e : lp k = k / 4 * lam k := lp_ratio hK0
    show 1 / 2 + (k / 4 - 1 / 2) * z.re = 1 / 2 + (2 * lp k - lam k) / (2 * lam k) * z.re
    rw [e]
    field_simp

end IGBlueprint.Lib.N18_1Fin
