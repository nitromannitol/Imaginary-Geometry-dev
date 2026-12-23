import IGBlueprint.Lib.N48_4FinMes
import IGBlueprint.Lib.N40_4FinTlt
import IGBlueprint.Lib.N40_4FinWid
import IGBlueprint.Lib.N48_1FinGiv
import IGBlueprint.Lib.N42_4FinBox
import IGBlueprint.Lib.N47_2FinSliLaw

/-!
# Node 48.4: the clause `occupiedLow`

`law_signed`: the signed field of a gap is the field of the critical pair. `occ_low`: `occupiedLow` from the sheet of the strip path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N40_4Fin (walls GapLaw)

variable {K : ℝ}

/-- The signed field, from the field of a gap. -/
def sgn (K : ℝ) (f : HField) : HField := signedIn (dual K) (shift f (π * chi (dual K)))

theorem meas_sgn (K : ℝ) : Measurable (sgn K) := (N48_1Fin.meas_in _).comp (N25_2.measurable_add_fld _)

/-- **The law of the signed field of a gap.** -/
theorem law_signed (hK : narrow K) : (gapHeights (dual K)).law.map (sgn K) = (criticalPair K).field K := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hk := N36_2Fin.flw hK.1
  obtain ⟨a1, a2⟩ := N47_2Fin.gff_of_law (N40_4Fin.heights_valid (dual K))
  have h1 : (gapHeights (dual K)).law.map (fun f => shift f (π * chi (dual K))) = (plainHeights (dual (dual K))).law := by
    have hv : (plainHeights (dual (dual K))).valid := fun x hx => by
      have hx0 : x ≠ 0 := by simpa [plainHeights] using hx
      rcases lt_or_gt_of_ne hx0 with h | h
      · filter_upwards [gt_mem_nhds h] with z hz; simp [plainHeights, h, hz]
      · filter_upwards [lt_mem_nhds h] with z hz; simp [plainHeights, not_lt.2 h.le, not_lt.2 (le_of_lt hz)]
    refine ExtMillerWu.map_field hk hv (InteractingSLE.WangWu.isGFFWithBoundaryData_congr (fun x _ => ?_) (N14_1.gff_boundary_shift a2 _))
    show (if x < 0 then IGBlueprint.lp (dual K) else -IGBlueprint.lp (dual K)) - π * chi (dual K) + π * chi (dual K) = if x < 0 then lam _ else -lam _
    rw [sub_add_cancel]; rfl
  have h2 := N48_1Fin.law_outPair (G := fun _ => (default : Curve)) hK0 measurable_const
  have h3 := congrArg (Measure.map Prod.fst) h2
  have h5 : Measurable fun g : HField => (g, N48_1Fin.pairG K (fun _ => (default : Curve)) g) :=
    measurable_id.prodMk (N48_1Fin.meas_pairG measurable_const)
  rw [Measure.map_map measurable_fst (N48_1Fin.meas_outPair measurable_const), Measure.map_map measurable_fst h5] at h3
  have h4 : (Prod.fst ∘ fun g : HField => (g, N48_1Fin.pairG K (fun _ => (default : Curve)) g)) = id := rfl
  rw [h4, Measure.map_id] at h3
  have h6 : Measurable fun f : HField => shift f (π * chi (dual K)) := N25_2.measurable_add_fld _
  rw [← h3, ← h1, Measure.map_map (measurable_fst.comp (N48_1Fin.meas_outPair measurable_const)) h6]
  rfl

theorem wide_turn (hK : narrow K) : π * (sd (dual K)).σ < (sd (dual K)).r := by
  have hk := N36_2Fin.flw hK.1
  rw [← N36_2Fin.per hk]
  show π * chi (dual K) < period (dual K)
  have h1 : 0 < chi (dual K) := chi_pos' hk
  have := mul_pos Real.pi_pos h1
  unfold period; linarith

/-- **The kernels of the occupied gaps.** -/
theorem occ_ker (hK : narrow K) {d : Walls} {J : Measure PlaneField} (h : GapLaw (sd (dual K)) d J)
    (h' : ∀ᵐ h ∂J, sectorWalls (sd (dual K)) h = d ∧ concatenates K (sd (dual K)) h (lowStrip K (sd (dual K)) h)) :
    occupiedKernels K (sd (dual K)) d J := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hw : (criticalPair K).ordered := N3_2.ordered_adj _ _
  have hm : Measurable fun f : HField => (graphPath K (criticalPair K) (sgn K f), sgn K f) :=
    ((N15_6.fieldGraph_graphPath hK0 hw).1.comp (meas_sgn K)).prodMk (meas_sgn K)
  refine ⟨fun n l hl hi => ?_, fun l hl => ?_, h'⟩
  · exact (h.1 n l (fun i => (hl i).1) hi).comp (fun _ f => (graphPath K (criticalPair K) (sgn K f), sgn K f)) fun _ => hm
  · obtain ⟨h1, h2⟩ := h.2 l hl.1
    refine ⟨hm.comp_aemeasurable h1, ?_⟩
    have h3 : J.map (l.gapGraph K (sd (dual K))) = (J.map (l.field (sd (dual K)) 0)).map
        fun f => (graphPath K (criticalPair K) (sgn K f), sgn K f) := (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable h1).symm
    have hF := N15_6.fieldGraph_graphPath hK0 hw
    have hm2 : Measurable fun g : HField => (graphPath K (criticalPair K) g, g) := hF.1.prodMk measurable_id
    have h4 : (gapHeights (sd (dual K)).q).law.map (fun f => (graphPath K (criticalPair K) (sgn K f), sgn K f)) =
        ((criticalPair K).field K).map fun g => (graphPath K (criticalPair K) g, g) := by
      rw [← law_signed hK, Measure.map_map hm2 (meas_sgn K)]; rfl
    rw [h3, h2, h4, ← N4_1.paired_snd' hK0 hw, Measure.map_map hm2 measurable_snd]
    refine (Measure.map_congr (hF.2.mono fun x hx => ?_)).trans Measure.map_id
    exact Prod.ext hx rfl

/-- **`occupiedLow`** from the sheet of the strip path. -/
theorem occ_low (hK : narrow K) {X : WPField (sd (dual K)).r → PlaneRay} (hX : AEMeasurable X (wpField (sd (dual K)).r))
    (hF : ∀ᵐ h ∂wpField (sd (dual K)).r, Fac (X h)) (hL : ∀ᵐ h ∂wpField (sd (dual K)).r, ∃ n, Low K h (X h) n) :
    occupiedLow K (sd (dual K)) := by
  have hp := sector_flow hK
  have hr := N21_2.seed_r_pos hp.2.2.1
  have := N40_4Fin.prob_wp hp
  obtain ⟨κ, h1, h2⟩ := N40_4Fin.field_wide hp (wide_turn hK)
  refine ⟨⟨κ, h1, ?_⟩, ?_, ?_⟩
  · have h3 : ∀ᵐ h ∂wpField (sd (dual K)).r, sectorWalls (sd (dual K)) (sectorField (sd (dual K)) h) = walls (sd (dual K)) h ∧
        concatenates K (sd (dual K)) (sectorField (sd (dual K)) h) (lowStrip K (sd (dual K)) (sectorField (sd (dual K)) h)) := by
      filter_upwards [hL] with h ⟨n, a1⟩
      obtain ⟨m, hm⟩ := N40_4Fin.sector_shift (sd (dual K)) h
      refine ⟨rfl, ?_⟩
      rw [hm, a1.eq m]; exact (a1 m).1
    have h4 := N40_4Fin.trans_ae h1 (N40_4Fin.stdAe_wp hr) (N40_4Fin.std_walls hp h1.1)
      (q := fun d h => sectorWalls (sd (dual K)) h = d ∧ concatenates K (sd (dual K)) h (lowStrip K (sd (dual K)) h)) h3
    filter_upwards [h2, h4] with d a1 a2 using occ_ker hK a1 a2
  · have h3 := low_meas hK hX hF hL
    exact ⟨aemeasurable_id, h3.mk _, h3.measurable_mk, h3.ae_eq_mk.mono fun _ h => h.symm⟩
  · filter_upwards [hL, hF] with h ⟨n, a1⟩ F j
    refine ⟨?_, ?_, ?_⟩
    · show concatenates K (sd (dual K)) (shift h.rep (j * (sd (dual K)).r)) (lowStrip K (sd (dual K)) (shift h.rep (j * (sd (dual K)).r)))
      rw [a1.eq j]; exact (a1 j).1
    · intro Y hY
      show Y = lowStrip K (sd (dual K)) (shift h.rep (j * (sd (dual K)).r))
      rw [a1.eq j]; exact (a1 j).2 Y hY
    · show (lowStrip K (sd (dual K)) (shift h.rep (j * (sd (dual K)).r))).map expPacked = _
      rw [a1.eq j, a1.eq0]
      have h5 := fun n => strip_phys F.cont F.lo F.hi F.exp n continuous_id
      exact (h5 (n + j)).trans (h5 n).symm

end IGBlueprint.Lib.N48_4Fin
