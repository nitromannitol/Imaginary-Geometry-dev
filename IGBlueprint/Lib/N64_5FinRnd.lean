import IGBlueprint.Lib.N64_5FinLft
import IGBlueprint.Lib.N65_2Fin

/-!
# Node 64.5: the facts on the fusion (`BaseStep`) and the old words (`WordStep`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib

/-- **The intrinsic band**, from 57.2. -/
theorem inn_ae (h35 : Open35_3) (h57 : N57_2Fin.Statement) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (intrinsic (fusedAt K w g u)).encloses (liftY (fusedAt K w g u)) := by
  refine N57_2Fin.avg_ae h35 hK hw hu (R := fun s h => (N57_2Fin.rootBanks K s Complex.I h).encloses
    (fullLift K (s.rootWord K) Complex.I (rootSigned K 0 h))) fun s => ?_
  obtain ⟨hE, hL, -⟩ := ((h57 K hK).1 s Complex.I N65_2Fin.I_mem).1
  have h5 : ∀ᵐ g ∂(s.rootLaw K).map (rootSigned K 0),
      N57_2Fin.properShape K (s.rootWord K) (-Complex.I⁻¹) g (N57_2Fin.geometricBanks K (s.rootWord K) (-Complex.I⁻¹) g) := by
    rw [hL.2]; exact hE.1.2.2.mono fun g hg => hg.1
  filter_upwards [ae_of_ae_map hL.1 h5] with h hh
  have h1 := hh.2.2.2.2.1
  unfold N57_2Fin.rootBanks
  rw [N65_2Fin.I_inv] at h1 ⊢
  exact h1

/-- **`BaseStep`.** -/
theorem baseStep : BaseStep := by
  intro h35 _ h57 h60 h64 K w u hK hw hu
  filter_upwards [N65_2Fin.good_ae h35 hK hw hu, h60 K w u ∅ hK hw hu countable_empty (fun _ h => absurd h (notMem_empty _)), h64 K w u hK hw hu,
    root_ae h35 hK hw hu, inn_ae h35 h57 hK hw hu] with g ⟨_, hside, hgood⟩ ⟨⟨s, J, T, hlap⟩, _⟩ hfoot ⟨_, _, _, _, y1, y2⟩ hinn
  obtain rfl := hside s J T hlap
  exact ⟨hgood hlap.2.1.2.2.1, hfoot, ⟨J, T, hlap⟩, hinn, y1, y2⟩

/-- **The old words** from the old sheets of 65.2. -/
theorem words_of {d : Fusion} (hZ : oldShape d (oldBanks d)) (hs : N65_2Fin.oldNativeSheets d) : oldWords d := by
  intro s t ht
  obtain ⟨c, hc, hb, h1, -⟩ := hs s t ht
  refine ⟨c, hc, hb, ?_⟩
  have hex : Continuous exchange := N17_2Rev.continuous_exchange
  have hin : ContinuousOn (coverIn d.u) ((oldBanks d s).part t 1).trace := hZ.2.2.2.mono fun x hx =>
    Or.inr (N57_2Fin.rim_of (N65_2Fin.suffix_sub ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩ hx))
  have hout : ContinuousOn (coverOut d.u) ((oldBanks d s).part t 1).trace := (hex.comp_continuousOn hin).congr fun x _ => rfl
  have h2 := N65_2Fin.suffix_on (f := exchange) hex.continuousOn (fun x _ y _ e => by
    rw [← N3_2.exchange_exchange x, e, N3_2.exchange_exchange]) h1
  rw [N60_4Fin.map_comp hout hex.continuousOn] at h2
  have e1 : ((oldBanks d s).part t 1).map (exchange ∘ coverOut d.u) = ((oldBanks d s).part t 1).map (coverIn d.u) :=
    N60_4Fin.map_congr fun x _ => N3_2.exchange_exchange (coverIn d.u x)
  have e2 : (c.front d.K d.w d.g s).map exchange = c.originalArm d.K d.w d.g s := rfl
  rwa [e1, e2] at h2

/-- **`WordStep`.** -/
theorem wordStep : WordStep := by
  intro h35 h47 K w u hK hw hu
  filter_upwards [N65_2Fin.good_ae h35 hK hw hu, N60_4Fin.good_ae h35 h47 (L := ∅) hK hw hu countable_empty (fun _ h => absurd h (notMem_empty _)),
    (N60_1Fin.family_ae h47 hK hw hu).1.2.2] with g ⟨hbf, _, _⟩ ⟨hG, hlate⟩ hcm d hB
  obtain ⟨J, T, hlap⟩ := hB.lap
  refine words_of hlap.1 (N65_2Fin.old_sheets hB.good hG hlap.1 fun a ha => ?_).1
  obtain ⟨b, hb, hb'⟩ := exists_between ha
  obtain ⟨v, hv, c, hc, hrep⟩ := hcm a b hb (hbf b hb')
  exact ⟨v, ⟨hv.1, hv.2.trans hb'⟩, c, hc, hrep, hlate c (Or.inr hc) v (hv.2.trans hb') hrep⟩

end IGBlueprint.Lib.N64_5Fin
