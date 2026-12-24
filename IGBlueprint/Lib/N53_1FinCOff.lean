import IGBlueprint.Lib.N53_1FinEOnc
import IGBlueprint.Lib.N35_4FinCho
import IGBlueprint.Lib.N10_9MsFin

/-!
# Node 53.1, `CutStep`: a label is off the chord of its cell

`off_crit`: the critical chord does not visit a prescribed point of the half-plane. `off_cells`: a label of the plane is not on the chord of its cell, in
whichever cell it is, in every section of the field.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N36_2Fin (dl dk scaled_dl)
open IGBlueprint.Lib.N48_3Fin (JJ)
open IGBlueprint.Lib.N42_4Fin (Gd ae_gd ae_walls aem_walls aem_sector lens_back)
open IGBlueprint.Lib.N40_4Fin (walls sector_shift)

variable {K : ℝ} {G : HGraph} {p : Seed} {l : Lens}

theorem off_crit (hK : narrow K) {w : ℂ} (hw : w ∈ H) : ∀ᵐ g ∂JJ K, pt w ∉ (graphPath K (criticalPair K) g).trace := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hw' : (criticalPair K).ordered := N3_2.ordered_adj _ _
  have h2 := N35_4FinCho.ae_notMem_chordal (z := w) hK0 (by linarith [hK.2]) hw' (ne_of_gt hw)
  rw [show chordal K (criticalPair K) = (paired K (criticalPair K)).map Prod.fst from (N15_6.paired_fst hK0 hw').symm] at h2
  have hF := N15_6.fieldGraph_graphPath hK0 hw'
  have h5 : (paired K (criticalPair K)).map Prod.fst = ((criticalPair K).field K).map (graphPath K (criticalPair K)) := by
    rw [← N4_1.paired_snd' hK0 hw', Measure.map_map hF.1 measurable_snd]
    exact Measure.map_congr (hF.2.mono fun x h => h.symm)
  rw [h5] at h2
  exact ae_of_ae_map hF.1.aemeasurable h2

theorem crd_sgn (g : PlaneField) (l : Lens) : crd K p g l = graphPath K (criticalPair K) (sgn K (l.field p 0 g)) := rfl

/-- **A label is off the chord of its cell**, in the section of the lower wall. -/
theorem off_low (hK : narrow K) (hp : p.sector K) (v : ℂ) : ∀ᵐ x ∂wpField p.r, ∀ l : Lens,
    l.occupied p (walls p x) → l.scaled → ∀ w ∈ H, Complex.exp (l.liftMap w) = v → pt (-w⁻¹) ∉ (crd K p (sectorField p x) l).trace := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨J, hJ, hR⟩ := N40_4Fin.fieldStep K p hp
  have hF := N15_6.fieldGraph_graphPath hK0 (N3_2.ordered_adj (crit K) (crit K))
  have hB : MeasurableSet {q : (ℂ × ℂ) × HField × Unit | Complex.exp q.1.2 = v ∧ pt (-(q.1.1)⁻¹) ∈ (graphPath K (criticalPair K) (sgn K q.2.1)).trace} := by
    refine (measurableSet_eq_fun (Complex.measurable_exp.comp (measurable_snd.comp measurable_fst)) measurable_const).inter ?_
    have h1 : Measurable fun q : (ℂ × ℂ) × HField × Unit => (pt (-(q.1.1)⁻¹), graphPath K (criticalPair K) (sgn K q.2.1)) :=
      (OnePoint.continuous_coe.measurable.comp (measurable_fst.comp measurable_fst).inv.neg).prodMk
        ((hF.1.comp (meas_sgn K)).comp (measurable_fst.comp measurable_snd))
    exact h1 N10_9Fin.measurableSet_on
  have h1 := lens_back hp hJ (T := Unit) (z := fun _ => ()) aemeasurable_const hB (by
    filter_upwards [hR, ae_gd hp] with d hd hg l hl _
    obtain ⟨h2, h3⟩ := hd.2 l hl
    by_cases hw : ∃ w ∈ H, Complex.exp (l.liftMap w) = v
    · obtain ⟨w, hw, e⟩ := hw
      have h4 : ∀ᵐ f ∂(gapHeights p.q).law, pt (-w⁻¹) ∉ (graphPath K (criticalPair K) (sgn K f)).trace := by
        rw [hp.2.1]
        have h2 : ∀ᵐ g ∂(gapHeights (dual K)).law.map (sgn K), pt (-w⁻¹) ∉ (graphPath K (criticalPair K) g).trace := by
          rw [law_signed hK]; exact off_crit hK (exch_H hw).1
        exact ae_of_ae_map (meas_sgn K).aemeasurable h2
      rw [← h3] at h4
      filter_upwards [ae_of_ae_map h2 h4] with y hy w' hw' h5
      have h6 : w' = w := (N40_4Fin.project_conf hl.1 hg.inj).2.1 hw' hw (h5.1.trans e.symm)
      exact hy (h6 ▸ h5.2)
    · exact ae_of_all _ fun y w hw' h5 => hw ⟨w, hw', h5.1⟩)
  filter_upwards [h1] with x hx l hl hs w hw e hn
  exact hx l hl hs w hw ⟨e, hn⟩

/-- **A label is off the chord of its cell**, in every section of the field. -/
theorem off_cells (hK : narrow K) (hp : p.sector K) (v : ℂ) : ∀ᵐ x ∂wpField p.r, ∀ n : ℤ, ∀ l : Lens,
    l.occupied p (sectorWalls p (shift x.rep (n * p.r))) → l.scaled → ∀ w ∈ H, Complex.exp (l.liftMap w) = v →
      pt (-w⁻¹) ∉ (crd K p (shift x.rep (n * p.r)) l).trace := by
  filter_upwards [N48_6Fin.realStep K p hK hp, off_low hK hp v] with x a1 a2 n l hl hs w hw e
  obtain ⟨m, hm⟩ := sector_shift p x
  obtain ⟨b1, b2⟩ := a1.shf n
  obtain ⟨c1, c2⟩ := a1.shf m
  have hsn : sectorShape K p (sectorWalls p (shift x.rep (n * p.r))) := shape_shf a1.shape b1 b2
  have h0 : (dl l (-n)).occupied p (sectorWalls p x.rep) := occ_shf hsn b1.symm b2.symm hl
  have h3 : (dl (dl l (-n)) m).occupied p (walls p x) := by
    show (dl (dl l (-n)) m).occupied p (sectorWalls p (sectorField p x)); rw [hm]; exact occ_shf a1.shape c1 c2 h0
  have ok : ∀ {d : Walls} {l : Lens}, sectorShape K p d → l.occupied p d → N29_7Fin.LiftOK l := fun hs hl =>
    (N29_7Fin.exists_walls (line_iff.1 hs.1).2 (line_iff.1 hs.2.1).2 hl.1.1 hl.1.2.2).1
  have h4 := a2 _ h3 (scaled_dl.2 (scaled_dl.2 hs)) w hw (by
    rw [N36_2Fin.liftMap_dl (ok a1.shape h0) (N36_2Fin.H_sub hw), exp_deck', N36_2Fin.liftMap_dl (ok hsn hl) (N36_2Fin.H_sub hw), exp_deck']; exact e)
  rw [hm, N48_6Fin.crd_shf a1.shape h0 m] at h4
  have h5 := N48_6Fin.crd_shf (K := K) a1.shape h0 n x.rep
  rw [dl_neg'] at h5
  rwa [h5]

end IGBlueprint.Lib.N53_1Fin
