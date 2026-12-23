import IGBlueprint.Lib.N64_3FinDefs
import IGBlueprint.Lib.N51_1FinLst
import IGBlueprint.Lib.N43_4FinFib

/-!
# Node 64.3: the conditional laws given the cut (`fibreStep`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N51_1Fin.Tre (Ck kk KK GG Gg)
open IGBlueprint.Lib.N51_1Fin.Krn (tt ldW Mks mks_ae Tgt tgt_ae cod_det)

variable {K : ℝ} {w : Word} {u : ℂ} {g g' : HField}

/-- **Two fields with the same past** have the same chart and lift. -/
theorem same_of (h : Tgt K w u g) (h' : Tgt K w u g') (m : Mks (w.circular K u) (N33_1Rep.radialTarget K w u g))
    (m' : Mks (w.circular K u) (N33_1Rep.radialTarget K w u g')) (e : Fusion.past (fusedAt K w g u) = Fusion.past (fusedAt K w g' u))
    (es : Fusion.side (fusedAt K w g u) = Fusion.side (fusedAt K w g' u)) : Same (fusedAt K w g u) (fusedAt K w g' u) := by
  obtain ⟨e1, e2, -⟩ := cod_det h h' m m' e
  have hi : radialInv (N33_1Rep.radialTarget K w u g).W (Fusion.time (fusedAt K w g u)) =
      radialInv (N33_1Rep.radialTarget K w u g').W (Fusion.time (fusedAt K w g u)) := N23_1.radialInv_eq_of_prefix fun s hs => e2 s hs
  have hW := e2 _ le_rfl
  have k1 : Fusion.chart (fusedAt K w g u) = Fusion.chart (fusedAt K w g' u) := by
    show KK u (N33_1Rep.radialTarget K w u g).W (Fusion.time (fusedAt K w g u)) =
      KK u (N33_1Rep.radialTarget K w u g').W (Fusion.time (fusedAt K w g' u))
    rw [← e1]; unfold KK GG; rw [hi, hW]
  have k2 : tt (N33_1Rep.radialTarget K w u g).W (Fusion.time (fusedAt K w g u)) =
      tt (N33_1Rep.radialTarget K w u g').W (Fusion.time (fusedAt K w g' u)) := by
    rw [← e1]; funext z; unfold tt ldW Gg N51_1Fin.Tre.ang; rw [hi, hW]
  refine ⟨h.ck, h'.ck, e, es, k1, funext fun z => ?_⟩
  show tt (N33_1Rep.radialTarget K w u g).W _ z + 2 * (value ((exchange ∘ Fusion.chart (fusedAt K w g u)) (pt z))).arg =
    tt (N33_1Rep.radialTarget K w u g').W _ z + 2 * (value ((exchange ∘ Fusion.chart (fusedAt K w g' u)) (pt z))).arg
  rw [k1, k2]

/-- **The cut is held fixed.** -/
theorem fibreStep : FibreStep := by
  intro h35 K w hK hw u hu E p hE hp hfix
  have hP : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨Z, _, _, ζ, σ, D, hσ, hG, hD, hd⟩ := N51_1Fin.lawStep h35 K w hK hw u hu
  have hQ : Given (w.field K) ζ id (condDistrib id ζ (w.field K)) :=
    (N21_2Fin.givenL_of_map_eq hG.1 aemeasurable_id (compProd_map_condDistrib hG.1 aemeasurable_id).symm).given
  refine N43_4Fin.ae_back hQ hp ?_
  have h1 : ∀ᵐ s ∂(w.field K).map ζ, ∀ᵐ h ∂(condDistrib id ζ (w.field K)) s, hG.1.mk _ h = s := by
    have hS : MeasurableSet {q : Z × HField | hG.1.mk _ q.2 = q.1} :=
      measurableSet_eq_fun (hG.1.measurable_mk.comp measurable_snd) measurable_fst
    exact N5_2Fin.ae_kernel_of_ae hQ hS (hG.1.ae_eq_mk.mono fun h hh => hh.symm)
  have h2 := N43_1Fin.given_all hQ hG.1.ae_eq_mk
  have h3 := N43_1Fin.given_all hQ ((hE.and hD).and ((tgt_ae h35 hK hw hu).and (mks_ae h35 hK hw hu)))
  have h4 := N43_1Fin.given_all hQ hG.2.1.ae_eq_mk
  have h5 := N43_1Fin.given_all hQ (N43_4Fin.law_back hQ hG.2.1.measurable_mk hG.2.1.ae_eq_mk hG)
  filter_upwards [h1, h2, h3, h4, h5, hQ.2.2.2.1] with s g1 g2 g3 g4 g5 g6
  have e : ∀ᵐ h ∂(condDistrib id ζ (w.field K)) s, ζ h = s := by
    filter_upwards [g1, g2] with h a1 a2 using a2.trans a1
  obtain ⟨g₀, ⟨⟨c1, c2⟩, c3, c4⟩, c5, c6⟩ := (g3.and (e.and g5)).exists
  have hL : HasLawOn ((condDistrib id ζ (w.field K)) s) (fun g => Fusion.unsigned (fusedAt K w g u)) ((σ s).rootLaw K) := by
    refine ⟨hG.2.1.measurable_mk.aemeasurable.congr (g4.mono fun h hh => hh.symm), ?_⟩
    rw [Measure.map_congr g4, ← c5]; rw [c5]; rw [c5] at c6; exact c6
  have hs : σ s = Fusion.side (fusedAt K w g₀ u) := by rw [← c5]; exact (hd g₀ c2).1
  have h7 := hfix g₀ c1
  rw [← hs, ← hL.2] at h7
  filter_upwards [ae_of_ae_map hL.1 h7, g3, e] with g a1 ⟨⟨b1, b2⟩, b3, b4⟩ a3
  obtain ⟨d1, d2⟩ := hd g₀ c2
  have hpast := (d2 g b2 (c5.trans a3.symm)).1
  refine a1 g b1 (same_of c3 b3 c4 b4 hpast ?_) rfl
  rw [← hs, ← (hd g b2).1, a3]

end IGBlueprint.Lib.N64_3Fin
