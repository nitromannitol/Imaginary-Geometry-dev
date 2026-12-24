import IGBlueprint.Lib.N46_3FinDefs
import IGBlueprint.Lib.N46_2Fin

/-!
# Node 46.3: the statement from the steps

The test and the mean at a visit come from the proof of node 46.2 (`testStep`, `meanStep_of`), applied to the record `sight`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_3Fin

open scoped IGBlueprint.Lib.N46_2Fin

open IGBlueprint
open IGBlueprint.Lib.N46_2Fin (Split)
open IGBlueprint.Lib.N34_5Fin (Open34_2)

/-- A dense list off the pole. -/
theorem exists_labels : ∃ z, Labels z := by
  have hd : Dense ({0}ᶜ : Set ℂ) := dense_compl_singleton 0
  obtain ⟨s, hs, hc, hsd⟩ := hd.exists_countable_dense_subset
  have hne : s.Nonempty := hsd.nonempty
  obtain ⟨z, hz⟩ := hc.exists_eq_range hne
  exact ⟨z, by rw [DenseRange, ← hz]; exact hsd, fun i h => hs (hz ▸ mem_range_self i : z i ∈ s) h⟩

theorem lam_pos {k : ℝ} (hk : 0 < k) : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)

/-- The exterior seed. -/
theorem ext_r {K : ℝ} {p : Seed} (hp : p.sector K) : (p.exteriorSeed K).r = p.r := by
  have hl : lam K ≠ 0 := (lam_pos (by linarith [hp.1])).ne'
  show (p.r / lam K - 2 + 2) * lam K = p.r
  field_simp
  ring

theorem r_pos {K : ℝ} {p : Seed} (hp : p.sector K) : 0 < p.r := by
  have h1 : 0 < p.q := hp.2.2.1.1
  have h2 := hp.2.2.1.2
  have : 0 < lam p.q := lam_pos h1
  exact mul_pos (by linarith) this

theorem ext_good {K : ℝ} {p : Seed} (hp : p.sector K) : (p.exteriorSeed K).good := by
  have hK := hp.1
  have hl : 0 < lam K := lam_pos (by linarith)
  exact ⟨by show 0 < K; linarith, by show -2 < p.r / lam K - 2; have := div_pos (r_pos hp) hl; linarith⟩

theorem ext_P {K : ℝ} {p : Seed} (hp : p.sector K) : (p.exteriorSeed K).P / 2 ≤ (p.exteriorSeed K).r := by
  rw [ext_r hp]
  show period (dual K) / 2 ≤ p.r
  rw [← hp.2.1]
  exact hp.2.2.2

/-- **Node 46.3 from the steps.** -/
theorem n46_3_of_steps (h34 : Open34_2) (h42 : N42_4Fin.Stm42_4) (hs : Split) (s1 : GeoStep) (s2 : MeasStep) (s3 : GoodStep)
    (s4 : ReadStep) (s5 : PackStep) (s6 : EndStep) (s7 : RangeStep) : Stm46_3 := by
  intro K p hK hp
  refine ⟨?_, s7 h42 K p hK hp⟩
  obtain ⟨z, hz⟩ := exists_labels
  have g1 := s1 K p z hK hp hz
  have g2 := s2 K p hK hp
  have g3 := s3 K p z hK hp hz g1 g2
  obtain ⟨hv, ht⟩ := s5 K p z hK hp hz g1 g2 g3 fun i => by
    obtain ⟨M, hM, hG⟩ := N46_2Fin.meanStep_of hs p hp.2.2.1 _ g3 i
    exact ⟨M, hM, s4 K p z hK hp hz g1 g2 g3 i M hM hG⟩
  obtain ⟨-, X, hX, hXi⟩ := h34 (wpField p.r) (ext_good hp) (by show 4 < K; exact hp.1) (ext_P hp) (srv K p z) hv ht
  exact s6 K p z hK hp g2 g1 X hX hXi

end IGBlueprint.Lib.N46_3Fin
