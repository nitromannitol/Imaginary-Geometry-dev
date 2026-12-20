import IGBlueprint.Lib.N4_1AmbientDiscrepancy

/-! Joint adapted slabs and deterministic time support give the actual
bounded discrepancy on the product and each spatial section, with the
Borel reads needed for the measurable sample exhaustion. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {g : Ω × ℂ → ℝ → ℝ} {T : ℝ≥0}

theorem ambient_spatial_clip_data
    (hz : ∀ ω z u, (T:ℝ)<u → g (ω,z) u=0)
    (hm : ∀ t : ℝ≥0, @Measurable (ℝ × (Ω × ℂ)) ℝ
      ((borel ℝ).prod (WholeField.prodFiltration F (⊤ : Filtration ℝ≥0 (borel ℂ)) t)) _
      (fun p => g p.2 (min p.1 (t:ℝ)))) {L : ℝ} (hL : 0≤L) :
    let b (p : Ω × ℂ) (u : ℝ) := ambientClip L (g p u)
    IsIntegrand (WholeField.prodFiltration F (⊤ : Filtration ℝ≥0 (borel ℂ))) b (L^2*(T:ℝ)) ∧
    (∀ z, IsIntegrand F (fun ω => b (ω,z)) (L^2*(T:ℝ))) ∧
    (∀ ω, Measurable (fun p : ℝ × ℂ => b (ω,p.2) p.1)) ∧
    (∀ t z, @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (F t)) _
      (fun p => b (p.2,z) (min p.1 (t:ℝ)))) ∧
    Measurable (fun p : Ω × (ℂ × ℝ) => g (p.1,p.2.1) p.2.2) := by
  intro b
  let G := WholeField.prodFiltration F (⊤ : Filtration ℝ≥0 (borel ℂ))
  have hbp : IsIntegrand G b (L^2*(T:ℝ)) :=
    ambient_clipped_integrand hL (fun p u => hz p.1 p.2 u) hm
  have hzslab (z : ℂ) (t : ℝ≥0) :
      @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (F t)) _ (fun p => g (p.2,z) (min p.1 (t:ℝ))) := by
    letI : MeasurableSpace Ω := F t
    exact (hm t).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hj : Measurable (fun p : ℝ × (Ω × ℂ) => g p.2 p.1) := by
    have h := (hm T).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (G.le T))) le_rfl
    have he : (fun p : ℝ × (Ω × ℂ) => g p.2 p.1)=
        fun p => if p.1≤(T:ℝ) then g p.2 (min p.1 (T:ℝ)) else 0 := by
      funext p
      by_cases hp : p.1≤(T:ℝ)
      · simp [hp,min_eq_left hp]
      · simp [hp,hz p.2.1 p.2.2 _ (lt_of_not_ge hp)]
    rw [he]
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const) h measurable_const
  refine ⟨hbp,fun z => ambient_clipped_integrand hL (fun ω u => hz ω z u) (hzslab z),
    fun ω => ?_,fun t z => (ambientClip_continuous L).measurable.comp (hzslab z t),?_⟩
  · exact (ambientClip_continuous L).measurable.comp
      (hj.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  · exact hj.comp (measurable_snd.snd.prodMk (measurable_fst.prodMk measurable_snd.fst))

end IGBlueprint.Lib.N4_1
