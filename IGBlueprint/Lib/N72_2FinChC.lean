import IGBlueprint.Lib.N72_2FinChA
import IGBlueprint.Lib.N47_2Fin

/-!
# Node 72.2, `ChordStep`: the law of the pieces, first part

`outStep`: from the tip to the disc (`N47_2FinLawOut`, `N47_2FinLawFin`), for legal words at the target `∞`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_2Fin.Ch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin.Pie IGBlueprint.Lib.N47_2FinLaw

variable {K : ℝ} {w : Word} {d : Candidate} {u : ℂ}

/-- **From the tip to the disc** (deterministic, for the samples with the almost sure property `p`). -/
def OutStep : Prop := Open42_2L → ∀ (K : ℝ) (w : Word) (u : ℂ) (d : Candidate), 4 < K → Leg d w → u ∈ H → d.valid K w →
  ∃ p : HField → Prop, (∀ᵐ g ∂w.field K, p g) ∧ ∀ g₀, d.available K w g₀ → p g₀ →
    ∀ ν : Measure HField, IsProbabilityMeasure ν → (∀ᵐ g ∂ν, p g ∧ Near d K w g₀ g) →
      AEMeasurable (fun g => (d.slit K w g).state.h) ν →
      GoodAt K ((d.slit K w g₀).state.w, (d.slit K w g₀).state.last) (d.walks K w g₀ .left) (d.walks K w g₀ .right)
        (ν.map fun g => (d.slit K w g).state.h) →
      N47_2Fin.componentGraphs K w u (d.banks K w u g₀) (N47_2Fin.cut d K w u) ν

/-- **From the tip to the disc.** -/
theorem outStep : OutStep := by
  intro h42 K w u d hK hw hu hd
  have hK0 : 0 < K := by linarith
  have hk := dual_flowing hK
  have hb := moved_valid (profile_valid d K w) d.x
  have h1 := ae_imp_of_ae_restrict (use42 h42 K w disc _ _ d.e (roundIn u) d.x d.plan hK hw.1 (strip_roundIn hu) hd.1 hd.2.1
    hw.2 hd.2.2.1 hd.2.2.2).2.1
  have h4 : ∀ᵐ g ∂w.field K, 8 ≤ K → d.available K w g → ∀ C : Chamber,
      C.gap (d.walks K w g .left) (d.walks K w g .right) → closure C.U ⊆ ((tipChord (d.slit K w g) K).map exchange).trace := by
    by_cases h8 : 8 ≤ K
    · filter_upwards [fillStep h42 K w d h8 hw hd] with g hg _ using hg
    · exact ae_of_all _ fun g h => absurd h h8
  have h5 := slit_ae hK hw hd (ae_path hk hb hd.2.2.1.1 (profile_permits hK hw hd (plan_angles hd)))
  have h6 := slit_ae hK hw hd (slit_state hK hw hd)
  refine ⟨fun g => d.available K w g → Slit (d.slit K w g) (d.walks K w g) ∧
    cut d K w u g = (tipChord (d.slit K w g) K).map (d.place u ∘ (d.slit K w g).state.chart ∘ exchange) ∧
    (tipChord (d.slit K w g) K).start = pt 0 ∧ (tipChord (d.slit K w g) K).finish = pole ∧
    (tipChord (d.slit K w g) K).trace ⊆ closure half ∧
    frontierOrder (d.walks K w g .left) (d.walks K w g .right) ((tipChord (d.slit K w g) K).map exchange) ∧
    (8 ≤ K → ∀ C : Chamber, C.gap (d.walks K w g .left) (d.walks K w g .right) →
      closure C.U ⊆ ((tipChord (d.slit K w g) K).map exchange).trace) ∧
    NormAt (dual K) (d.slit K w g) (slitField d K g) ∧
    ∃ E : Finset ℝ, ∀ t : ℝ, t ≠ 0 → t ∉ E → ∀ y, (d.slit K w g).state.chart (realPt t) = realPt y →
      realPt y ∉ (d.slit K w g).state.past.trace →
      (tipB K ((d.slit K w g).state.w, (d.slit K w g).state.last)).value t = (w.outerSteps K).value (y + root d), ?_, ?_⟩
  · filter_upwards [h1, slitStep K w d hK hw hd, walkStep h42 K w d hK hw hd, h4, h5, h6] with g h1 h2 h3 h4 h5 h6 ha
    have h1 : firstAt (d.slit K w g) K (d.place u) (boundary d K w u g) := h1 ha
    have h2 := h2 ha
    obtain ⟨c1, c2, c3⟩ := h3 ha
    have htip : ((d.slit K w g).state.past.map (d.place u)).finish = d.tip K w u g :=
      (N59_2Fin.map_facts' compact_chalf h2.geo.sub (placeStep d u hu hd.1 hd.2.1).1).2.1
    have hcut : cut d K w u g = (tipChord (d.slit K w g) K).map (d.place u ∘ (d.slit K w g).state.chart ∘ exchange) := by
      rw [← h1.2.2.2.1, htip]; rfl
    have hc4 : (tipChord (d.slit K w g) K).trace ⊆ closure half := by
      have e0 : ((tipChord (d.slit K w g) K).map exchange).start = pole ∧ ((tipChord (d.slit K w g) K).map exchange).finish = pt 0 ∧
          ((tipChord (d.slit K w g) K).map exchange).trace = exchange '' (tipChord (d.slit K w g) K).trace := by
        obtain ⟨σ, hσ⟩ := exists_seen (c := tipChord (d.slit K w g) K) N17_2Rev.continuous_exchange.continuousOn N7_1C.exchange_injective.injOn
        exact ⟨by rw [hσ.start, c1, N59_2Fin.exchange_zero], by rw [hσ.finish, c2, N59_2Fin.exchange_pole], hσ.trace⟩
      have hpre := band_pre c3 e0.1 e0.2.1
      intro x hx
      have h7 := trace_closed hpre (e0.2.2 ▸ mem_image_of_mem exchange hx)
      have h8 : exchange x ∈ closure half := by
        rcases (closed_eq hpre ▸ band_seen c3 h2.off) h7 with h | h | h | ⟨s, t, -, h, -⟩
        · exact subset_closure h
        · rw [h]; exact N17_2Chart.pole_mem
        · rw [h]; exact N17_2Chart.pt_zero_mem
        · rw [h]; exact N47_2Fin.real_cl t
      have h9 := N17_2Raw.mapsTo_exchange h8
      rwa [N3_2.exchange_exchange] at h9
    have hN : NormAt (dual K) (d.slit K w g) (slitField d K g) := by
      rw [slit_eq, result_eq hk hd.2.2.1.1.2.2 h5]
      exact norm_path h5 _
    have hl := live_of_available (K := K) (w := w) h6 ha
    exact ⟨h2, hcut, c1, c2, hc4, c3, fun h8 => h4 h8 ha, hN, inh_of hK0 hw.1.1 hd.1 hd.2.1 (h6.live hl).1⟩
  · intro g₀ ha₀ hp₀ ν hν hae hm hG
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, ⟨ch, a8, a9, a10⟩, a11⟩ := hp₀ ha₀
    have hfar : Far (localCoord (d.slit K w g₀).state.chart) fun z => -ch.2.2 (ch.2.1 z) := (far_of a8).congr a9
    -- the data for a sample
    have mk : ∀ T : Curve, T.start = pt 0 → T.finish = pole → frontierOrder (d.walks K w g₀ .left) (d.walks K w g₀ .right) (T.map exchange) →
        Stp d u (d.slit K w g₀).state.chart (d.slit K w g₀).state.past (d.walks K w g₀) (T.map exchange) fun z => -ch.2.2 (ch.2.1 z) :=
      fun T h1 h2 h3 => by
        obtain ⟨σ, hσ⟩ := exists_seen (c := T) N17_2Rev.continuous_exchange.continuousOn N7_1C.exchange_injective.injOn
        exact ⟨hu, hd.1, hd.2.1, a1.geo, a1.hol, a1.tip, a1.off, h3, by rw [hσ.start, h1, N59_2Fin.exchange_zero],
          by rw [hσ.finish, h2, N59_2Fin.exchange_pole], hfar⟩
    have hE : Env d u (d.slit K w g₀).state.chart (d.slit K w g₀).state.past (d.walks K w g₀) (fun z => -ch.2.2 (ch.2.1 z)) K
        ((d.slit K w g₀).state.w, (d.slit K w g₀).state.last) w ν (fun g => (d.slit K w g).state.h) (cut d K w u) := by
      refine ⟨hν, hm, hG, ?_, a11⟩
      filter_upwards [hae] with g ⟨hp, hN⟩
      obtain ⟨-, b2, b3, b4, b5, b6, b7, ⟨ch', b8, b9, b10⟩, -⟩ := hp hN.av
      have hout : out K ((d.slit K w g₀).state.w, (d.slit K w g₀).state.last) (d.slit K w g).state.h = (tipChord (d.slit K w g) K).map exchange := by
        show (jointGraph ((K, (tipSteps (dual K) (d.slit K w g₀).state.w (d.slit K w g₀).state.last).innerWord K), _)).map exchange = _
        rw [← hN.wd, ← hN.l]; rfl
      rw [hN.z] at b6 b7
      rw [hout]
      refine ⟨mk _ b3 b4 b6, ?_, fun h8 D hD => b7 h8 D hD, ch'.2.1, _, far_of b8, fun z hz => ?_, b10⟩
      · rw [b2, hN.f]
        exact (N17_2Chart.map_map compact_chalf compact_chalf b5 N17_2Rev.continuous_exchange.continuousOn N17_2Raw.mapsTo_exchange
          ((placeStep d u hu hd.1 hd.2.1).1.comp a1.geo.cont a1.geo.maps)).symm
      · rw [← b9 z hz, hN.f]
    exact hE.cells (mk _ a3 a4 a6) hK

end IGBlueprint.Lib.N72_2Fin.Ch
