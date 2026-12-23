import IGBlueprint.Lib.N17_3FinLine
import IGBlueprint.Lib.N3_2Closed

/-!
# Node 17.3: the joint law of two flow lines from one root is invariant under the reversed reflection
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N17_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N3_2 (starPath measurable_starPath)
open IGBlueprint.Lib.N5_3Fin (Good Thin legal_good)
open IGBlueprint.Lib.N6_5Fin

/-- An equivariant kernel over an invariant law. -/
theorem pair_inv {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {S : X → X} (hS : Measurable S)
    (hμ : μ.map S = μ) (κ : Kernel X X) [IsMarkovKernel κ] (h : ∀ᵐ c ∂μ, (κ c).map S = κ (S c)) :
    (μ ⊗ₘ κ).map (Prod.map S S) = μ ⊗ₘ κ := by
  have : IsProbabilityMeasure ((μ ⊗ₘ κ).map (Prod.map S S)) :=
    (Measure.isProbabilityMeasure_map_iff (hS.prodMap hS).aemeasurable).2 inferInstance
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.map_apply (hS.prodMap hS) (hA.prod hB), Measure.compProd_apply_prod hA hB]
  have e : Prod.map S S ⁻¹' (A ×ˢ B) = (S ⁻¹' A) ×ˢ (S ⁻¹' B) := rfl
  rw [e, Measure.compProd_apply_prod (hS hA) (hS hB)]
  conv_rhs => rw [← hμ]
  rw [setLIntegral_map hA (Kernel.measurable_coe κ hB) hS]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h] with c hc
  rw [← hc, Measure.map_apply hS hB]

theorem star_eq (c : Curve) : starPath c = ExtYu.mc (changeEnds c) := by
  have h : ExtYu.mc (changeEnds c) = (c.rev.map exchange).map mirror := (N1_1.map_eq_cmap N1_1.iso_mirror _).symm
  rw [h, N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) N17_2Rev.continuous_exchange.continuousOn
    (mapsTo_univ _ _) N3_2.continuous_mirror.continuousOn]
  rfl

/-- **The law beside a chord under the reversed reflection.** -/
theorem sample_star {k b ρ σ : ℝ} (hk : flowing k) (hb : -2 < b) (hρ : -2 < ρ) (hσ : -2 < σ) {c : Curve}
    (hc : Good c) (ht : Thin .right ∅ c) (ht' : Thin .left ∅ (changeEnds c)) (hS : Good (starPath c)) :
    (sample k (.adjacent ρ σ) b .right c).map starPath = sample k (.adjacent ρ σ) b .right (starPath c) := by
  have hl := N7_1.legal_adj hρ hσ
  have hl' := N7_1.legal_adj hσ hρ
  have h32 : H32 := fun k a b hk ha hb => N3_2.Closed.n3_2 k a b hk ha hb
  have h1 := flip_none h32 hk hb hl (σ := .right) (fun m hm => by
    have : m = (0, σ) := by simpa [Word.atSide, Side.select, Word.adjacent] using hm
    rw [this]) hc ht ht'
  have hce : Measurable changeEnds := N17_2Rev.measurable_changeEnds
  have hmc : Measurable ExtYu.mc := ExtYu.mcEquiv.measurable
  have e : starPath = ExtYu.mc ∘ changeEnds := funext star_eq
  have hw : (Word.adjacent ρ σ).check.swap = .adjacent ρ σ := by
    rw [N7_1.check_adj]
    simp [Word.swap, Word.adjacent]
  have hc' := good_changeEnds hc
  have h2 : HolderLaw k (Word.adjacent ρ σ).check .left b (changeEnds c)
      (sample k (Word.adjacent ρ σ).check b .left (changeEnds c)) :=
    sample_holder ⟨hk.1, hk.2.le⟩ hc' (N7_1K.legal_check hl) hb ht'
  have h3 := ExtYu.flip_holder hk.1 h2
  rw [hw, ← star_eq] at h3
  rw [e, ← Measure.map_map hmc hce, h1, ← e]
  show _ = sample k _ b .right (starPath c)
  rw [sample_eq hS]
  exact N5_3Fin.holder_unique ⟨hk.1, hk.2.le⟩ hS hl hb h3

theorem adj_star {k ρ σ : ℝ} (hk : flowing k) (hρ : -2 < ρ) (hσ : -2 < σ) :
    (adjLaw k ρ σ).map starPath = adjLaw k ρ σ := by
  rw [N3_2.star_map]
  exact (N3_2.Closed.n3_2 k ρ σ hk hρ hσ).2.2

/-- **The joint law of a chord and a holder law beside it.** -/
theorem pair_star {k ρ σ ρ' σ' b : ℝ} (hk : flowing k) (hρ : -2 < ρ) (hσ : -2 < σ) (hρ' : -2 < ρ') (hσ' : -2 < σ')
    (hb : -2 < b) {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {L R : Ω → Curve} {G : Ω → Y} (hL : HasLawOn P L (adjLaw k ρ σ))
    (h : Conditional P L (fun ω => (R ω, G ω)) fun c μ => HolderLaw k (.adjacent ρ' σ') .right b c (μ.map Prod.fst)) :
    (P.map fun ω => (L ω, R ω)).map (Prod.map starPath starPath) = P.map fun ω => (L ω, R ω) := by
  obtain ⟨K, hG, hR⟩ := h
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have : Nonempty Y := ⟨G (Classical.arbitrary Ω)⟩
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  have hS := measurable_starPath
  have hl := N7_1.legal_adj hρ hσ
  obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hG
  have hP := N3_2.prob_adj hk.1 ρ σ
  have h1 : P.map (fun ω => (L ω, R ω)) = adjLaw k ρ σ ⊗ₘ (κ.map Prod.fst) := by
    have e : P.map (fun ω => (L ω, R ω)) = (P.map fun ω => (L ω, (R ω, G ω))).map (Prod.map id Prod.fst) := by
      rw [AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap measurable_fst).aemeasurable (hG.1.prodMk hG.2.1)]
      rfl
    rw [e, hlaw, hL.2, Measure.compProd_map measurable_fst]
  have hM : IsMarkovKernel (κ.map (Prod.fst : Curve × Y → Curve)) := Kernel.IsMarkovKernel.map _ measurable_fst
  rw [hL.2] at hκK hR
  have hs : ∀ᵐ c ∂adjLaw k ρ σ, κ.map Prod.fst c = sample k (.adjacent ρ' σ') b .right c := by
    filter_upwards [hκK, hR, legal_good hko hl] with c h2 h3 h4
    rw [Kernel.map_apply _ measurable_fst, h2, sample_eq h4]
    exact N5_3Fin.holder_unique hko h4 (N7_1.legal_adj hρ' hσ') hb h3
  rw [h1]
  refine pair_inv hS (adj_star hk hρ hσ) _ ?_
  have h2 := hs
  rw [← adj_star hk hρ hσ] at h2
  have h3 := ae_of_ae_map hS.aemeasurable h2
  filter_upwards [hs, h3, ae_fine hko hl .bare, ae_fine hko hl (flipMarks .bare)] with c h4 h5 h6 h7
  rw [h4, h5]
  exact sample_star hk hb hρ' hσ' h6.good (h6.thin _) (h7.changeEnds.thin _)
    ⟨N3_2.star_simple h6.good.1, N3_2.star_half h6.good.2⟩

end IGBlueprint.Lib.N17_3Fin
