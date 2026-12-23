import IGBlueprint.Lib.N40_4FinQNic

/-!
# Node 40.4: `ReadStep`

`fb_ae`: almost every fibre of the entry history has the properties `Fb`. `readStep`: the own tests read the changes of the ray in a gap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_4Fin (aem_sector ae_fib crs_of prob_wp)

variable {p : Seed} {u : StrictPlan} {K : ℝ} {l : Lens} {d : Walls}

theorem measurable_cg : Measurable cg := by
  have h : Measurable fun y : ℝ × ℤ × PlaneRay × Instructions × (ℝ → N40_2Rep.WL) => (y.2.1, N40_2Rep.cd (y.1, y.2.2)) :=
    measurable_snd.fst.prodMk (N40_2Rep.measurable_cd.comp (measurable_fst.prodMk measurable_snd.snd))
  exact N34_5Fin.meas_opt h

/-- The fibres of the entry history. -/
theorem fb_of {μ : Measure PlaneField} [IsProbabilityMeasure μ] {b : Option (ℝ × ℤ × PlaneRay × Instructions × (ℝ → N40_2Rep.WL))}
    (hu : u.valid) (hk : flowing p.q) (hv : l.valid) (h1 : HasLawOn μ (l.field p 0) (gapHeights p.q).law) (h2 : Bm u p μ)
    (h3 : ∀ᵐ h ∂μ, Nic u p d l h ∧ Dcd u p h) (h4 : ∀ᵐ h ∂μ, cg (beforeGap u p l h) = cg b) : ∃ n, Fb u p d l μ n := by
  obtain ⟨h₀, ⟨N₀, D₀⟩, c₀⟩ := (h3.and h4).exists
  have h5 : ∀ᵐ h ∂μ, beforeGap u p l h = beforeGap u p l h₀ := by
    filter_upwards [h3, h4] with h a1 a2
    exact before_dec a1.2 D₀ (a2.trans c₀.symm)
  have hB : ∀ {h}, Nic u p d l h → Btw u p d h ∧ l.crosses (line u p h).packedLine := fun N => by
    have a := N.btw u.changes.length
    have b := N.crs u.changes.length
    rw [cut_full u le_rfl] at a b
    exact ⟨a, b⟩
  refine ⟨before u p l h₀, hu, hk, hv, h1, h2, h3.mono fun _ h => h.1, ⟨_, h5⟩, ?_⟩
  filter_upwards [h3, h5] with h a1 a2
  obtain ⟨B, X⟩ := hB a1.1
  obtain ⟨B₀, X₀⟩ := hB N₀
  obtain ⟨S, S', C⟩ := crs_of hv B.hb X
  obtain ⟨S₁, S₁', C₀⟩ := crs_of hv B₀.hb X₀
  exact (entry_same B₀ B C₀ C a2.symm).2.1

/-- **The own tests read the changes of the ray in a gap.** -/
theorem readStep : ReadStep := by
  intro K p u hp hu
  have := prob_wp hp
  have h403 := N40_3Fin.n40_3_rep
  have hk : flowing p.q := by rw [show p.q = dual K from hp.2.1]; exact N19_1Cor.dual_flow hp.1
  obtain ⟨J, hJ, hent⟩ := entryStep h403 K p u hp hu
  refine ⟨J, hJ, ?_⟩
  have hbm := Bm.fib (bm_law h403 hp hu) (κ := J) (Q := (wpField p.r).map (walls p)) fun q hq =>
    ae_fib hp hJ (q := fun _ y => q y) (ae_of_ae_map (aem_sector hp) hq)
  have hnic := ae_fib hp hJ (q := fun d y => (∀ l : Lens, l.occupied p d → Nic u p d l y) ∧ Dcd u p y) (nic_ae h403 hp hu)
  filter_upwards [hent, hbm, hnic, hJ.2.2.2.1] with d a1 a2 a3 a4 l hl
  obtain ⟨κ, hκ, b1⟩ := a1 l hl
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [b1, Bm.fib a2 (κ := κ) (Q := (J d).map (beforeGap u p l)) fun q hq => fib_ae hκ hq,
    fib_ae hκ (a3.mono fun y hy => (⟨hy.1 l hl, hy.2⟩ : Nic u p d l y ∧ Dcd u p y)), fib_code hκ measurable_cg, hκ.2.2.2.1] with b c1 c2 c3 c4 c5
  obtain ⟨n, F⟩ := fb_of hu hk hl.1.1 c1 c2 c3 c4
  exact F.tests

end IGBlueprint.Lib.N40_4Fin
