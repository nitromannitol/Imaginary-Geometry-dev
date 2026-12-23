import IGBlueprint.Lib.N48_6FinRea

/-!
# Node 48.6: the clause `occupiedLow`

`occ_ker`: given the walls, the signed fields of the lenses with their chords are independent critical pairs. `kerStep`: the conditional law of
the field given the walls, and the sections.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N48_6Fin

open IGBlueprint IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N40_4Fin (walls GapLaw sector_shift)

variable {K : ℝ} {p : Seed} {l : Lens} {g : PlaneField} {S : ℝ → ℂ}

/-- **The kernels of the occupied gaps.** -/
theorem occ_ker (hK : narrow K) (hq : p.q = dual K) {d : Walls} {J : Measure PlaneField} (h : GapLaw p d J)
    (h' : ∀ᵐ h ∂J, sectorWalls p h = d ∧ concatenates K p h (lowStrip K p h)) : occupiedKernels K p d J := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hw : (criticalPair K).ordered := N3_2.ordered_adj _ _
  have hm : Measurable fun f : HField => (graphPath K (criticalPair K) (sgn K f), sgn K f) :=
    ((N15_6.fieldGraph_graphPath hK0 hw).1.comp (meas_sgn K)).prodMk (meas_sgn K)
  have hgp : ∀ l : Lens, l.gapGraph K p = fun h => (graphPath K (criticalPair K) (sgn K (l.field p 0 h)), sgn K (l.field p 0 h)) := fun l => by
    funext h
    unfold Lens.gapGraph Lens.signedGap sgn
    rw [hq]
  refine ⟨fun n l hl hi => ?_, fun l hl => ?_, h'⟩
  · have := (h.1 n l (fun i => (hl i).1) hi).comp (fun _ f => (graphPath K (criticalPair K) (sgn K f), sgn K f)) fun _ => hm
    simp only [hgp]
    exact this
  · obtain ⟨h1, h2⟩ := h.2 l hl.1
    refine ⟨by rw [hgp]; exact hm.comp_aemeasurable h1, ?_⟩
    have h3 : J.map (l.gapGraph K p) = (J.map (l.field p 0)).map
        fun f => (graphPath K (criticalPair K) (sgn K f), sgn K f) := by
      rw [hgp]; exact (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable h1).symm
    have hF := N15_6.fieldGraph_graphPath hK0 hw
    have hm2 : Measurable fun g : HField => (graphPath K (criticalPair K) g, g) := hF.1.prodMk measurable_id
    have h4 : (gapHeights p.q).law.map (fun f => (graphPath K (criticalPair K) (sgn K f), sgn K f)) =
        ((criticalPair K).field K).map fun g => (graphPath K (criticalPair K) g, g) := by
      rw [hq, ← law_signed hK, Measure.map_map hm2 (meas_sgn K)]; rfl
    rw [h3, h2, h4, ← N4_1.paired_snd' hK0 hw, Measure.map_map hm2 measurable_snd]
    refine (Measure.map_congr (hF.2.mono fun x hx => ?_)).trans Measure.map_id
    exact Prod.ext hx rfl

/-- The canonical concatenation in the sections. -/
theorem Stg.eq (H : Stg K p g S) (j : ℤ) : lowStrip K p (shift g (j * p.r)) = strip fun s => deck j (S s) :=
  (H.low j).2 _ (Classical.epsilon_spec ⟨_, (H.low j).1⟩)

theorem Stg.eq0 (H : Stg K p g S) : lowStrip K p g = strip S := by
  have := H.eq 0
  rw [Int.cast_zero, zero_mul, N25_2Pin.shift_zero] at this
  rw [this]
  congr 1
  funext s; simp [deck]

/-- The physical image of the strip path. -/
theorem strip_exp (cS : Continuous S) (top : Tendsto (Complex.re ∘ S) atBot atTop) (bot : Tendsto (Complex.re ∘ S) atTop atBot) :
    (strip S).map expPacked = Curve.ofFun (estp S) :=
  N62_7Fin.map_ofFun (OnePoint.continuous_coe.comp_continuousOn (stp_cont cS top bot)) (estp_cont cS top bot)

theorem Stg.sheet (H : Stg K p g S) (j : ℤ) : Continuous (fun s => deck j (S s)) ∧ Tendsto (Complex.re ∘ fun s => deck j (S s)) atBot atTop ∧
    Tendsto (Complex.re ∘ fun s => deck j (S s)) atTop atBot := by
  have hre : Complex.re ∘ (fun s => deck j (S s)) = Complex.re ∘ S := funext fun s => deck_reE j _
  exact ⟨(deck_cont j).comp H.cont, hre ▸ H.top, hre ▸ H.bot⟩

/-- The physical image does not depend on the section. -/
theorem Stg.phys (H : Stg K p g S) (j : ℤ) : (lowStrip K p (shift g (j * p.r))).map expPacked = (lowStrip K p g).map expPacked := by
  obtain ⟨h1, h2, h3⟩ := H.sheet j
  rw [H.eq j, H.eq0, strip_exp h1 h2 h3, strip_exp H.cont H.top H.bot]
  refine N1_2.ofFun_congr fun t ht => ?_
  rcases N29_5Fin.Icc_cases ht with rfl | rfl | h
  · rw [estp_zero, estp_zero]
  · rw [estp_one, estp_one]
  · rw [estp_mid _ h, estp_mid _ h, N29_1.exp_deck]

/-- **The conditional law and the sections.** -/
theorem kerStep : KerStep := by
  intro K p hK hp hS hM
  have hr := N21_2.seed_r_pos hp.2.2.1
  have := N40_4Fin.prob_wp hp
  obtain ⟨κ, h1, h2⟩ := N40_4Fin.fieldStep K p hp
  refine ⟨⟨κ, h1, ?_⟩, ⟨aemeasurable_id, hM.mk _, hM.measurable_mk, hM.ae_eq_mk.mono fun _ h => h.symm⟩, ?_⟩
  · have h3 : ∀ᵐ h ∂wpField p.r, sectorWalls p (sectorField p h) = walls p h ∧
        concatenates K p (sectorField p h) (lowStrip K p (sectorField p h)) := by
      filter_upwards [hS] with h ⟨S, a1⟩
      obtain ⟨m, hm⟩ := sector_shift p h
      refine ⟨rfl, ?_⟩
      rw [hm, a1.eq m]; exact (a1.low m).1
    have h4 := N40_4Fin.trans_ae h1 (N40_4Fin.stdAe_wp hr) (N40_4Fin.std_walls hp h1.1)
      (q := fun d h => sectorWalls p h = d ∧ concatenates K p h (lowStrip K p h)) h3
    filter_upwards [h2, h4] with d a1 a2 using occ_ker hK hp.2.1 a1 a2
  · filter_upwards [hS] with h ⟨S, a1⟩ j
    refine ⟨?_, ?_, a1.phys j⟩
    · show concatenates K p (shift h.rep (j * p.r)) (lowStrip K p (shift h.rep (j * p.r)))
      rw [a1.eq j]; exact (a1.low j).1
    · intro Y hY
      show Y = lowStrip K p (shift h.rep (j * p.r))
      rw [a1.eq j]; exact (a1.low j).2 Y hY

end IGBlueprint.Lib.N48_6Fin
