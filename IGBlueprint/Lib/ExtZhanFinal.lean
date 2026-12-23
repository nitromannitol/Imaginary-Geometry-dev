import IGBlueprint.Lib.ExtZhanStage
import IGBlueprint.Lib.N16_2
import IGBlueprint.Lib.N3_2FreeLaw
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N5_2S
import IGBlueprint.Boundary
import IGBlueprint.Lib.N5_1Full
import IGBlueprint.Lib.N5_3Complete
import IGBlueprint.Lib.N5_2Complete
import IGBlueprint.Lib.N5_4CorridorLaw
import IGBlueprint.Lib.N4_1ExperimentEquivActual

/-! # Reversibility of the chord with one force point next to its start -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper.RS (CPath)
open IGBlueprint.Lib.N3_2

namespace IGBlueprint.Lib.ExtZhan

theorem ordered_one (s : Side) (ρ : ℝ) : (Word.one s 0 ρ).ordered := by
  rw [N7_1K.ordered_iff]
  cases s <;> simp [Word.one, Side.select]

theorem one_eq_adj {k : ℝ} (hk : 0 < k) (s : Side) (ρ : ℝ) :
    adjLaw k (s.select ρ 0) (s.select 0 ρ) = chordal k (Word.one s 0 ρ) := by
  apply N14_1.chordal_eq_of_cum hk (ordered_adj _ _) (ordered_one s ρ)
  intro t x hx
  rw [cum_adjacent_side _ _ _ hx]
  symm
  cases t <;> cases s
  · show (∑ _ : Fin 1, if |(0 : ℝ)| ≤ x then ρ else 0) = ρ
    simp [hx]
  · exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
  · exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
  · show (∑ _ : Fin 1, if |(0 : ℝ)| ≤ x then ρ else 0) = ρ
    simp [hx]

/-- The chord avoids the open positive ray at the supercritical weights. -/
theorem ae_free {k ρ : ℝ} (hk : 0 < k) (hk4 : k < 4) (hρ : (k - 4) / 2 ≤ ρ) :
    ∀ᵐ c ∂adjLaw k 0 ρ, Free c := by
  have hρ' : -2 < ρ := by linarith
  have hl : (Word.adjacent 0 ρ).legal := by
    refine ⟨ordered_adj 0 ρ, fun s r hr => ?_⟩
    rw [cum_adjacent_side _ _ _ hr]
    cases s
    · show (-2 : ℝ) < 0; norm_num
    · exact hρ'
  have hI : OpenReading (Word.adjacent 0 ρ) .right (Ioi 0) ρ :=
    ⟨isOpen_Ioi, isConnected_Ioi, fun y hy => real_mem.2 hy, fun y _ => by
      rw [cum_adjacent_side _ _ _ (abs_nonneg y)]; rfl⟩
  have h1 := IGBlueprint.Lib.N5_1Full.n5_1_full k (Word.adjacent 0 ρ) .right (Ioi 0) ρ ⟨hk, hk4.le⟩ (N5_2.ready_of_legal hl) hI
    (by unfold avoid; linarith)
  filter_upwards [good_adjacent ⟨hk, hk4.le⟩ (by norm_num : (-2 : ℝ) < 0) hρ', h1] with c h2 h3
  refine ⟨h2.1, h2.2, ?_⟩
  rw [Set.disjoint_left] at h3 ⊢
  exact fun x hx hr => h3 hx (real_mem.1 hr)

theorem star_right {k ρ : ℝ} (hk : 0 < k) (hk4 : k < 4) (hρ : (k - 4) / 2 ≤ ρ) :
    (chordal k (Word.one .right 0 ρ)).map starPath = chordal k (Word.one .right 0 ρ) := by
  have hfree : ∀ᵐ c ∂chordal k (Word.one .right 0 ρ), Free c :=
    one_eq_adj hk .right ρ ▸ ae_free hk hk4 hρ
  set l := ρ / k with hl
  have hρl : ρ = k * l := by rw [hl]; field_simp
  have hlc : lc k ≤ l := by
    rw [hl, le_div_iff₀ hk, lc]
    calc (1 / 2 - 2 / k) * k = (k - 4) / 2 := by field_simp; ring
      _ ≤ ρ := hρ
  have hap := PathMeasurable.aemeasurable_path hk (ordered_one .right ρ)
  obtain ⟨e, X, hR, hXa, hlaw⟩ : IsStageLaw k (Word.one .right 0 ρ) (stageLaw k (Word.one .right 0 ρ)) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk (ordered_one .right ρ))
  set P := chordal k (Word.one .right 0 ρ) with hP
  haveI : IsProbabilityMeasure P := StageLaw.isProbabilityMeasure_chordal hk (ordered_one .right ρ)
  have hap' : AEMeasurable Stage.path (e.law.map X) := by rw [hlaw]; exact hap
  have hC : AEMeasurable (fun ω => (X ω).path) e.law := hap'.comp_aemeasurable hXa
  have hPm : e.law.map (fun ω => (X ω).path) = P := by
    rw [hP, chordal, ← hlaw, AEMeasurable.map_map_of_aemeasurable hap' hXa]; rfl
  rw [hρl] at hR
  haveI : IsProbabilityMeasure e.law := by
    obtain ⟨-, ⟨F, B, h, -⟩, -⟩ := hR; exact h
  obtain ⟨r, p, hpm, hr, hae⟩ := stage_driver hk hlc hR
  have hfl := hr.flip_law hk hk4 hlc
  have hgm := hr.measurable_Gv hk hlc
  have hfr : ∀ᵐ ω ∂e.law, Free (X ω).path := ae_of_ae_map hC (by rw [hPm]; exact hfree)
  have e1 : (fun ω => Jc (X ω).path) =ᵐ[e.law]
      fun ω => Tr (Gv (WP k l (r (p ω))) (hr.good (p ω)).alive) := by
    filter_upwards [hae, hfr] with ω h h1
    exact (stage_code hr h.2.1 h.2.2.1 h.2.2.2 h1).1
  have e2 : (fun ω => Jc (starPath (X ω).path)) =ᵐ[e.law]
      fun ω => Tr (flipG (Gv (WP k l (r (p ω))) (hr.good (p ω)).alive)) := by
    filter_upwards [hae, hfr] with ω h h1
    exact (stage_code hr h.2.1 h.2.2.1 h.2.2.2 h1).2
  have a1 : P.map Jc = ((e.law.map p).map fun c => Gv (WP k l (r c)) (hr.good c).alive).map Tr := by
    rw [← hPm, AEMeasurable.map_map_of_aemeasurable measurable_Jc.aemeasurable hC,
      Measure.map_map hgm hpm, Measure.map_map measurable_Tr (hgm.comp hpm)]
    exact Measure.map_congr e1
  have a2 : P.map (Jc ∘ starPath) =
      (((e.law.map p).map fun c => Gv (WP k l (r c)) (hr.good c).alive).map flipG).map Tr := by
    rw [← hPm, AEMeasurable.map_map_of_aemeasurable (measurable_Jc.comp measurable_starPath).aemeasurable hC,
      Measure.map_map hgm hpm, Measure.map_map measurable_flipG (hgm.comp hpm),
      Measure.map_map measurable_Tr (measurable_flipG.comp (hgm.comp hpm))]
    exact Measure.map_congr e2
  obtain ⟨D, hD, hDJ⟩ := exists_code_decode
  have a3 : P.map starPath = (P.map (Jc ∘ starPath)).map D := by
    rw [Measure.map_map hD (measurable_Jc.comp measurable_starPath)]
    refine Measure.map_congr ?_
    filter_upwards [hfree] with c hc
    exact (hDJ _ hc.star).symm
  have a4 : (P.map Jc).map D = P := by
    rw [Measure.map_map hD measurable_Jc]
    refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
    filter_upwards [hfree] with c hc
    exact hDJ _ hc
  rw [a3, a2, hfl, ← a1, a4]

/-- Reflection commutes with the reversal of a chord. -/
theorem star_mirror (c : Curve) : starPath (c.map mirror) = (starPath c).map mirror := by
  have hK : IsCompact (univ : Set Sph) := isCompact_univ
  have hm := continuous_mirror.continuousOn (s := univ)
  have ha := continuous_antiExchange.continuousOn (s := univ)
  unfold starPath
  rw [rev_map hK (subset_univ _) hm, N17_2Chart.map_map hK hK (subset_univ _) hm (mapsTo_univ _ _) ha,
    N17_2Chart.map_map hK hK (subset_univ _) ha (mapsTo_univ _ _) hm]
  congr 1
  funext x
  show mirror (exchange (mirror x)) = mirror (mirror (exchange x))
  rw [N16_2.exchange_mirror]

/-- **Reversibility of the chord with one force point next to its start**, for every weight at which
the chord does not touch the ray of the force point. -/
theorem reversal_one_force (k ρ : ℝ) (hk : 0 < k) (hk4 : k < 4) (hρ : (k - 4) / 2 ≤ ρ) (σ : Side) :
    inChart antiExchange ((chordal k (Word.one σ 0 ρ)).map Curve.rev) = chordal k (Word.one σ 0 ρ) := by
  rw [← star_map]
  have hR := star_right hk hk4 hρ
  cases σ
  · have h1 : chordal k (Word.one .left 0 ρ) = inChart mirror (chordal k (Word.one .right 0 ρ)) := by
      rw [← one_eq_adj hk .left ρ, ← one_eq_adj hk .right ρ]
      exact (adj_mirror k ρ 0 hk).symm
    have hm : Measurable fun c : Curve => c.map mirror :=
      (N17_2Chart.continuous_mapCurve continuous_mirror).measurable
    rw [h1, inChart, Measure.map_map measurable_starPath hm]
    conv_rhs => rw [← hR, Measure.map_map hm measurable_starPath]
    congr 1
    funext c
    exact star_mirror c
  · exact hR

end IGBlueprint.Lib.ExtZhan
