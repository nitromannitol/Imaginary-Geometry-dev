import IGBlueprint.Lib.N53_3FinPul
import IGBlueprint.Lib.N53_3FinAsm
import IGBlueprint.Lib.N34_5FinReaL
import IGBlueprint.Lib.N42_4FinSec
import IGBlueprint.Lib.N20_0RecordWord

/-!
# Node 53.3: the conditional law in the disk

`disk_ae`: the view is a normalized disk of the target. `lawStep : LawStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_3Fin

open scoped IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (rec_ac rec_map rec_congr)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)

variable {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList} {i : ℕ} {o : WPField p.r → OuterView} {M : WPField p.r → PlaneField}

theorem seen_ae (E : Env K G p z) (i : ℕ) : ∀ᵐ h ∂(lowVisits K G p z).event (wpField p.r) i, h ∈ (lowVisits K G p z).visited i :=
  ae_restrict_mem₀ (visited_null E i)

/-- The facts of 53.1 at the marked cut. -/
theorem cut_ae (E : Env K G p z) (i : ℕ) : ∀ᵐ h ∂(lowVisits K G p z).event (wpField p.r) i,
    N53_1Fin.valid G (cutAt K G p z i h) ∧ N53_1Fin.passed G (cutAt K G p z i h) = (lowVisits K G p z).past h i ∧
      dom G (cutAt K G p z i h) = (lowVisits K G p z).target h i := by
  filter_upwards [seen_ae E i, ae_restrict_of_ae E.cone] with h h1 h2
  obtain ⟨-, -, -, h3⟩ := h2.2 ((lowVisits K G p z).pin h i)
  obtain ⟨a1, a2, a3, -⟩ := h3 i h1
  exact ⟨a1, a2, a3⟩

/-- **The view is a normalized disk of the target.** -/
theorem disk_ae (E : Env K G p z) (ho : IsView K G p z i o) : ∀ᵐ h ∂(lowVisits K G p z).event (wpField p.r) i,
    normalizedDisk ((lowVisits K G p z).target h i) (o h).time (o h).f := by
  filter_upwards [cut_ae E i, ho] with h h1 h2
  rw [← h1.2.2]; exact h2.2.2.1

/-- The domain is read from the record. -/
theorem read_target {X : Type} [MeasurableSpace X] {Z : WPField p.r → X} (hM : IsMean K G p z Z i M) :
    Recovers ((lowVisits K G p z).event (wpField p.r) i) Z fun h => (lowVisits K G p z).target h i := by
  have h1 := hM.read
  exact Recovers.trans h1 (rec_map (N34_5Fin.Recovers.meas h1) (measurable_fst.comp measurable_snd))

/-- The chart and its coordinate term are read from the record. -/
theorem read_chart (E : Env K G p z) (ho : IsView K G p z i o) {X : Type} [MeasurableSpace X] {Z : WPField p.r → X} (hM : IsMean K G p z Z i M)
    {ζ : ℂ} (hζ : ζ ∈ D) : Recovers ((lowVisits K G p z).event (wpField p.r) i) Z fun h => (localCoord (o h).f ζ, tw (o h) p ζ) := by
  obtain ⟨H, hH, h⟩ := N46_3Fin.exists_reads ζ hζ
  have h1 := read_target hM
  have h2 : Measurable fun U : Window => ((H U).2.1, p.A * (H U).2.2.1.im + p.b * (H U).2.2.1.re + p.σ * (H U).2.2.2.im) := by fun_prop
  refine rec_congr (Recovers.trans h1 (rec_map (N34_5Fin.Recovers.meas h1) h2)) (ae_of_all _ fun _ => rfl) ?_
  filter_upwards [disk_ae E ho] with g hg
  rw [h _ _ _ hg]
  rfl

/-- The word of the two marks. -/
theorem read_word (E : Env K G p z) {X : Type} [MeasurableSpace X] {Z : WPField p.r → X}
    (h : Recovers ((lowVisits K G p z).event (wpField p.r) i) Z (OuterView.data ∘ o)) :
    Recovers ((lowVisits K G p z).event (wpField p.r) i) Z fun h => CircleWord.reciprocal (o h).w (o h).v (p.exteriorSeed K).ρ := by
  have h1 : Measurable fun x : ℝ × ℝ × ℝ × (Sph → Sph) => CircleWord.reciprocal x.2.1 x.2.2.1 (p.exteriorSeed K).ρ :=
    (N20_0.measurable_reciprocalWord _).comp ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  exact Recovers.trans h (rec_map (N34_5Fin.Recovers.meas h) h1)

/-- **The conditional law in the disk.** -/
theorem lawStep : LawStep := by
  intro K G p z E i o M ho hM hd hr
  have := N42_4Fin.prob_wp E.sector
  set Q := (lowVisits K G p z).event (wpField p.r) i with hQ
  have hfQ : IsFiniteMeasure Q := by rw [hQ]; unfold ConeVisits.event; infer_instance
  have hMm : AEMeasurable M Q := hM.green.1
  have hZm : AEMeasurable (record' (lowVisits K G p z) i) Q := hM.read.1
  have hZ : AEMeasurable (fun g => (record' (lowVisits K G p z) i g, M g)) Q := hZm.prodMk hMm
  have hf1 : Recovers Q (fun g => (record' (lowVisits K G p z) i g, M g)) (record' (lowVisits K G p z) i) := rec_map hZ measurable_fst
  have hs := Recovers.pair (rec_map hZm measurable_id) (read_word E hd)
  by_cases h0 : Q univ = 0
  · have hz : Q = 0 := Measure.measure_univ_eq_zero.1 h0
    rw [hz]
    refine ⟨aemeasurable_zero_measure, aemeasurable_zero_measure, by rw [Measure.map_zero]; exact aemeasurable_zero_measure,
      by rw [Measure.map_zero]; exact ae_zero.symm ▸ Filter.eventually_bot, fun A B _ _ => by simp⟩
  have hc : (Q univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  have hc' : (Q univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 h0
  have hP : IsProbabilityMeasure ((Q univ)⁻¹ • Q) := ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]⟩
  have hac : (Q univ)⁻¹ • Q ≪ Q := Measure.smul_absolutelyContinuous
  have hrc {ζ : ℂ} (hζ : ζ ∈ D) := rec_ac (Recovers.trans hf1 (read_chart E ho hM hζ)) hac
  have hK0 : 0 < K := by linarith [E.inp.narrow.1]
  have key := N46_3Fin.given_disk (P := (Q univ)⁻¹ • Q) (D₀ := (lowVisits K G p z).realField i) (M := M) (hM.fld.mono_ac hac) (hZ.mono_ac hac)
    (A := fun h => (lowVisits K G p z).target h i) (F := fun h => localCoord (o h).f) (β := fun h => tw (o h) p)
    (s := fun h => (record' (lowVisits K G p z) i h, CircleWord.reciprocal (o h).w (o h).v (p.exteriorSeed K).ρ)) (a := fun y => y.2) (q := K)
    (C := (p.exteriorSeed K).C + (p.exteriorSeed K).P) (ρ := (p.exteriorSeed K).ρ)
    ((N46_3Fin.ae_smul hc _).2 ((disk_ae E ho).mono fun g h => N46_3Fin.chart_adm h)) (N46_3Fin.green_smul hc hc' hM.fld hM.green)
    ((N46_3Fin.ae_smul hc _).2 (hM.grow.mono fun g h => h.1))
    ((N46_3Fin.ae_smul hc _).2 ((disk_ae E ho).mono fun g h => ⟨N46_3Fin.chart_conf h, tw_cont h⟩))
    (fun ζ hζ => Recovers.trans (hrc hζ) (rec_map (N34_5Fin.Recovers.meas (hrc hζ)) measurable_fst))
    (fun ζ hζ => Recovers.trans (hrc hζ) (rec_map (N34_5Fin.Recovers.meas (hrc hζ)) measurable_snd))
    (rec_ac (Recovers.trans hf1 hs) hac) measurable_snd hK0
    ((N46_3Fin.ae_smul hc _).2 (ho.mono fun g h => N34_5Fin.mem_rcp h.2.2.2.2.2.1))
    ((N46_3Fin.ae_smul hc _).2 (by
      filter_upwards [disk_ae E ho, hM.grow, hr] with h a1 a2 a3
      exact (read_iff a1 a2.1 (mean_cont _)).1 a3))
  have h1 := N36_2Fin.given_smul key (Q univ)
  rw [smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_smul] at h1
  exact h1

end IGBlueprint.Lib.N53_3Fin
