import IGBlueprint.Lib.N29_7FinLaw

/-! All based lenses of a clean ray: the pulled fields have the law of the cone and are independent
across distinct components. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_2Fin LQGMetric

variable {p : Seed} {e : PlaneRay} {θ θ' : ℝ} {J : Measure PlaneField}

theorem Clean.phys_ne (h : Clean e) {l : Lens}
    (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1)) : l.physical.Nonempty := by
  obtain ⟨-, hb, -, -⟩ := h.chart hl
  exact ⟨_, hb.mapsTo (show Complex.I ∈ H by show 0 < Complex.I.im; simp)⟩

theorem Clean.slit_ne (h : Clean e) {l : Lens}
    (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1)) : (slit e).Nonempty :=
  (h.phys_ne hl).mono (h.chart hl).2.2.1

/-- **The fields read through all based lenses.** -/
theorem Clean.lensFields [IsProbabilityMeasure J] (h : Clean e) (hp : p.good) (hbk : ∀ k : ℕ, e.hasBanks p k)
    (hJ : ∀ W : Set ℂ, IsOpen W → W.Nonempty → W ⊆ slit e →
      TendstoLocallyUniformlyOn (fun (k : ℕ) z => e.mean p k z) (mlim p e) atTop W →
      GaussOn J (slit e) W fun z => mlim p e z + -(θ * p.σ)) (θ' : ℝ) :
    LensFields p θ θ' e.sequence J := by
  refine ⟨fun l hl => ?_, fun n l hl hinj => ?_⟩
  · obtain ⟨-, -, hsub, ho⟩ := h.chart hl.1
    exact h.field_law hp hl (pit_slit h.nice h.fine (h.slit_ne hl.1))
      (hJ _ ho (h.phys_ne hl.1) hsub (h.uniform hp hl)) θ'
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
  · rw [iIndepFun_iff_iIndep]; exact iIndep.of_subsingleton
  set W : Set ℂ := ⋃ i, (l i).physical with hW
  have hWo : IsOpen W := isOpen_iUnion fun i => physical_open (l i)
  have hWs : W ⊆ slit e := iUnion_subset fun i => (h.chart (hl i).1).2.2.1
  have hu : TendstoLocallyUniformlyOn (fun (k : ℕ) z => e.mean p k z) (mlim p e) atTop W :=
    tendstoLocallyUniformlyOn_iUnion (fun i => physical_open (l i)) fun i => h.uniform hp (hl i)
  have hWn : W.Nonempty := (h.phys_ne (hl i₀).1).mono (subset_iUnion (fun i => (l i).physical) i₀)
  have hS := pit_slit h.nice h.fine (h.slit_ne (hl i₀).1)
  have hG := hJ W hWo hWn hWs hu
  have hmc : ContinuousOn (fun z => mlim p e z + -(θ * p.σ)) W := by
    refine ContinuousOn.add (hu.continuousOn (Frequently.of_forall fun k z hz => ?_)) continuousOn_const
    exact ((hbk k).1 z (slit_sub _ (hWs hz))).1.continuousAt.continuousWithinAt
  choose P h1 h2 h3 h4 using fun i => h.rule (hl i).1 θ'
  have hind := cen_indep hS hWo hmc hG (fun i => (l i).physical) (fun i => h.comp (hl i).1)
    (fun i => (h.chart (hl i).1).2.2.1) (fun i => subset_iUnion (fun i => (l i).physical) i)
    (fun i j hij => h.disj (hl i).1 (hl j).1 fun he => hij (hinj he)) P h2
  rw [iIndepFun_iff_iIndep] at hind ⊢
  convert hind using 1
  funext i
  show MeasurableSpace.comap _ (MeasurableSpace.comap (fun (T : HField) (φ : HTest) => T φ)
    MeasurableSpace.pi) = _
  rw [MeasurableSpace.comap_comp]
  have e1 : ((fun (T : HField) (φ : HTest) => T φ) ∘ fun g : PlaneField => (l i).field p θ' g) =
      fun g φ => cen (fun z => mlim p e z + -(θ * p.σ)) (P i φ) g +
        ((∫ z, (mlim p e z + -(θ * p.σ)) * P i φ z) + ∫ z, corr p (l i) θ' z * φ z) := by
    funext g φ
    show (l i).field p θ' g φ = _
    rw [h3]; unfold cen; ring
  rw [e1, N4_5J.comap_shift (fun g φ => cen (fun z => mlim p e z + -(θ * p.σ)) (P i φ) g)]

end IGBlueprint.Lib.N29_7Fin
