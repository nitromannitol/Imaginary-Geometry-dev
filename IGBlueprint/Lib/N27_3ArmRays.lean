import IGBlueprint.Lib.N27_3PanelRays
import IGBlueprint.Lib.N27_5BankDomain

/-!
# Geometry and nondegenerate rational cuts of the stored stages (node 27.3, own arm)
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open IGBlueprint.Lib.N27_1.Q025 IGBlueprint.Lib.N27_1.Q025.Items
  IGBlueprint.Lib.N27_1.Q025.Items.Versions
open IGBlueprint.Lib.N27_5 (GoodRay ae_rayGood maximal_good_sources)

variable {k : ℝ} {Ω : Type} [MeasurableSpace Ω]

/-- A stage cut out of a good plane ray keeps the angle inside `(0, 2π)` at rational times. -/
theorem arm_cut_of_source {e : PlaneRay} (h : GoodRay e) (j : ℤ) (W : Window) (s : ℚ)
    (hs : (s : ℝ) ≤ ((e.addIndex j).exitRay W).exitTime W) :
    ((e.addIndex j).exitRay W).X s ∈ Ioo 0 (2 * π) := by
  have hη : Continuous (e.addIndex j).η := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact (h.generated (t + 1)).2.2.1.continuousAt (Iic_mem_nhds (by linarith))
  have hT : ((e.addIndex j).exitRay W).exitTime W = (e.addIndex j).exitTime W :=
    N30_2Cpl.exitTime_absolute_self hη _
  rw [hT] at hs
  change ((e.addIndex j).absolute ((e.addIndex j).exitTime W)).X s ∈ _
  rw [N27_1.StopAgree.absolute_X_of_le hs]
  exact h.cut s

/-- Piece 4a (rays): every stopped coordinate has geometry up to its exit, and rational cuts
before the exit separate the force from the driver. -/
theorem arm_rays (d : Background) (P : Measure Ω) [IsProbabilityMeasure P]
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray)
    (hF : OrdinaryFamily d k P z θ h γ) :
    ∀ᵐ x ∂P, ∀ i m,
      (γ x i m).geometricTo (Ray.endTime (around d.U (z i)) (γ x i) m) ∧
      ∀ s : ℚ, (s : ℝ) ≤ Ray.endTime (around d.U (z i)) (γ x i) m →
        (γ x i m).X s ∈ Ioo 0 (2 * π) := by
  have hgeo := rayGeometry d P hF
  have hcut : ∀ᵐ x ∂P, ∀ (i : Fin 2) (m : ℕ), ∀ s : ℚ,
      (s : ℝ) ≤ Ray.endTime (around d.U (z i)) (γ x i) m → (γ x i m).X s ∈ Ioo 0 (2 * π) := by
    refine ae_all_iff.2 fun i => ?_
    obtain ⟨hk, hfits, _, _, hSam, _⟩ := hF
    set p : Seed := .flow k 0 0 with hpd
    have hp : p.good := ⟨hk.1, by
      simp [p, Seed.flow]
      linarith [hk.2]⟩
    have hq4 : p.q < 4 := hk.2
    by_cases htop : d.U = ⊤
    · have hS := hSam i
      simp only [RaySample, htop, ↓reduceIte] at hS
      obtain ⟨_, _, e, heLaw, hseq⟩ := hS
      have hfst : HasLawOn P e p.rayLaw := by
        refine ⟨heLaw.1.fst, ?_⟩
        have h := congrArg (fun m => m.map Prod.fst) heLaw.2
        rw [N24_5.map_fst_entrance hp,
          AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable heLaw.1] at h
        exact h
      have har : around d.U (z i) = ⊤ := by simp [around, htop]
      rw [har]
      have h3 : ∀ᵐ x ∂P, (e x).generated ∧ e x ∈ N20_0.planeCont :=
        ae_of_ae_map (p := fun a : PlaneRay => a.generated ∧ a ∈ N20_0.planeCont) hfst.1
          (hfst.2.symm ▸ (N24_5.planeLaw_rayLaw hp).2.1.mono fun a ha => by
            have hl : Continuous a.U := by
              refine continuous_iff_continuousAt.2 fun t => ?_
              exact (ha.1 (t + 1)).2.1.continuousAt (Iic_mem_nhds (by linarith))
            exact ⟨ha.1, ⟨hl, by
              exact continuous_iff_continuousAt.2 fun t =>
                (ha.1 (t + 1)).2.2.1.continuousAt (Iic_mem_nhds (by linarith))⟩, ha.2.1⟩)
      have h4 : ∀ᵐ x ∂P, GoodRay (e x) :=
        ae_of_ae_map hfst.1 (hfst.2.symm ▸ ae_rayGood hp hq4)
      filter_upwards [h3, h4, hseq] with x hx hg hs m
      obtain ⟨j, _, hγx⟩ := hs
      change γ x i = _ at hγx
      have hc := hx.2
      have he : γ x i = turnedRay j (e x) := by
        rw [hγx]
        funext m
        show ((e x).addIndex j).exitRay (exhauster ⊤ m)
          = (N20_0.planeContinuous ((e x).addIndex j)).exitRay (exhauster ⊤ m)
        rw [N25_1.planeContinuous_eq_of_cont (turned_cont hc j)]
      have hb : turnedRay j (e x) m = ((e x).addIndex j).exitRay (exhauster ⊤ m) := by
        show (N20_0.planeContinuous ((e x).addIndex j)).exitRay (exhauster ⊤ m) = _
        rw [N25_1.planeContinuous_eq_of_cont (turned_cont hc j)]
      intro s hs
      change (s : ℝ) ≤ (γ x i m).exitTime (exhauster ⊤ m) at hs
      rw [he, hb] at hs ⊢
      exact arm_cut_of_source hg j _ s hs
    · have hsample := hSam i
      obtain ⟨hzU, -, hs⟩ := hsample
      dsimp only at hs
      rw [if_neg htop] at hs
      set V := around d.U (z i) with hVdef
      set mV : ℂ → ℝ := fun w => d.m (w + z i) + θ i * p.σ with hmV
      have hlaw : HasLawOn P (fun x => (γ x i, moveField V (z i) (θ i * p.σ) (h x)))
          (maximal p V mV) := hs
      obtain ⟨hprop, hEx, hMax, -⟩ := N26_3.proper_sample hk hfits htop (hSam i)
      have hsrc := maximal_good_sources hp hq4 hprop hEx hMax
      rw [← hlaw.2] at hsrc
      filter_upwards [ae_of_ae_map hlaw.1 hsrc] with x hx m s hsm
      obtain ⟨e, hg, j, he⟩ := hx m
      change γ x i m = _ at he
      change (s : ℝ) ≤ (γ x i m).exitTime (exhauster V m) at hsm
      rw [he] at hsm ⊢
      exact arm_cut_of_source hg j _ s hsm
  filter_upwards [hgeo, hcut] with x h1 h2 i m
  exact ⟨h1 i m, h2 i m⟩

end IGBlueprint.Lib.N27_3
