import IGBlueprint.Lib.N29_9FinFib
import IGBlueprint.Lib.N29_9FinBack

/-!
# Node 29.9: the data in the fibres over the first ray

`fibre_fields`: for a sample of two rays which is disintegrated over the code of the first ray, the fields of the lenses
have in almost every fibre the laws of 29.7. `fibre_tuples`: `fibre_law` in the form which `all_tuples` needs.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_9Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_8Plane
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode RayPath StdAe ae_map_of_ae' measurable_rayDecode measurable_rayCode)

section
variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 2 → Ray} {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ}

/-- **The fields of the lenses in almost every fibre.** -/
theorem fibre_fields
    (h29_5 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ → θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        logPartition (a 0) (b 0) (a 1))
    (S : Smp P p θ h γ e j) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) {Y : Type} [MeasurableSpace Y] {ν : Measure RayPath}
    [IsProbabilityMeasure ν] {κ : Kernel RayPath Y} [IsMarkovKernel κ] {Z : Ω → RayPath × Y} (hZ : Measurable Z)
    (hdis : P.map Z = ν ⊗ₘ κ) {g : Y → PlaneField} (hg : Measurable g)
    (hread : ∀ᵐ x ∂P, (Z x).1 = rayCode (e x 0) ∧ rayDecode (Z x).1 = e x 0 ∧ g (Z x).2 = gr p h j x)
    (hP : StdAe P) :
    ∀ᵐ a ∂ν, Clean (rayDecode a) ∧ LensFields p (θ 0) (θ 1) (rayDecode a).sequence ((κ a).map g) := by
  have hp := S.good
  have hk := S.lt
  have hPp := S.prob
  have hν : P.map (fun x => (Z x).1) = ν := by
    have h2 : (P.map Z).map Prod.fst = P.map fun x => (Z x).1 := Measure.map_map measurable_fst hZ
    rw [← h2, hdis]; exact Measure.fst_compProd ν κ
  have htr1 : ∀ {q : RayPath → Prop}, (∀ᵐ x ∂P, q (Z x).1) → ∀ᵐ a ∂ν, q a := fun {q} hq => by
    rw [← hν]
    exact ae_map_of_ae' (measurable_fst.comp hZ) hP (N24_2Fin.stdAe_std _) hq
  have h3 : P.map (fun x => e x 0) = p.rayLaw := by
    rw [← N24_5.Closed.map_fst_entrance hp, ← (S.law 0).2,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (S.law 0).1]
    rfl
  have hclean : ∀ᵐ a ∂ν, Clean (rayDecode a) := by
    refine htr1 ?_
    have h2 := ae_clean h29_5 hp hk S.fam hd
    rw [← h3] at h2
    filter_upwards [hread, ae_of_ae_map (S.meas_e 0) h2] with x h4 h5
    rw [h4.2.1]; exact h5
  refine hclean.and ?_
  obtain ⟨K, hK, hKf⟩ := conditional_fields h29_5 hp hk S.fam hd
  have h1 := N73_1Fin.given_map_right (given_of_disint hZ hdis) hg
  obtain ⟨dec, hdm, hdec⟩ := exists_dec hp hk
  set T : PlaneRay → Ray := (aem_sequence hp).mk _ with hT
  have hTm : Measurable T := (aem_sequence hp).measurable_mk
  have hTe : ∀ᵐ e ∂p.rayLaw, T e = e.sequence := (aem_sequence hp).ae_eq_mk.mono fun _ h => h.symm
  have h2 : ∀ᵐ x ∂P, T (e x 0) = (e x 0).sequence := ae_of_ae_map (S.meas_e 0) (h3.symm ▸ hTe)
  have h4 : ∀ᵐ x ∂P, dec (e x 0).sequence = e x 0 := ae_of_ae_map (S.meas_e 0) (h3.symm ▸ hdec)
  have hκm : Measurable fun a => (κ a).map g := (Measure.measurable_map _ hg).comp κ.measurable
  have h5 : Given P (fun x => (γ x 0).ground) (g ∘ fun x => (Z x).2) fun s => (κ (rayCode (dec s))).map g := by
    refine N73_1Fin.given_push h1 (hTm.comp measurable_rayDecode) ?_
      (hκm.comp (measurable_rayCode.comp hdm)) (fun s => (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance) ?_
    · filter_upwards [S.frozen, hread, h2] with x h6 h7 h8
      show (γ x 0).ground = T (rayDecode (Z x).1)
      rw [h7.2.1, h8, h6.1]
    · filter_upwards [hread, h2, h4] with x h6 h8 h9
      show (κ (rayCode (dec (T (rayDecode (Z x).1))))).map _ = (κ (Z x).1).map _
      rw [h6.2.1, h8, h9, h6.1]
  have h6 : Given P (fun x => (γ x 0).ground) (g ∘ fun x => (Z x).2) K := by
    refine RMk.given_congr hK (EventuallyEq.refl _ _) ?_
    filter_upwards [S.frozen, hread] with x h7 h8
    show (γ x 0).groundField p (h x) = g (Z x).2
    rw [h8.2.2, h7.2.2]
  refine htr1 (q := fun a => LensFields p (θ 0) (θ 1) (rayDecode a).sequence ((κ a).map g)) ?_
  filter_upwards [N27_1Fin.given_unique h6 h5 (N24_2Fin.stdAe_std _), ae_of_ae_map hK.1 hKf, S.frozen, hread, h4]
    with x h7 h8 h9 h10 h12
  rw [h9.1] at h7 h8
  rw [h7, h12] at h8
  rw [h10.2.1, h10.1]
  exact h8

end

variable {p : Seed} {θ φ : ℝ}

/-- **The fields and the crossings in a fibre.** -/
theorem fibre_tuples {κ₂ : Kernel RayPath RayPath} [IsMarkovKernel κ₂] {Kf : Kernel (RayPath × RayPath) PlaneField}
    [IsMarkovKernel Kf] {a : RayPath} (F : Fibre p θ φ (rayDecode a) ((κ₂ ⊗ₖ Kf) a)) (hp : p.good)
    {Q : Kernel Curve HField} [IsMarkovKernel Q]
    (hQ : (coneHeights p ((φ - θ) * p.σ)).law.map (fun g => (path₃ p ((φ - θ) * p.σ) g, g)) =
        (coneHeights p ((φ - θ) * p.σ)).law.map (path₃ p ((φ - θ) * p.σ)) ⊗ₘ Q)
    {S : Set Curve}
    (hS1 : ∀ᵐ c ∂(coneHeights p ((φ - θ) * p.σ)).law.map (path₃ p ((φ - θ) * p.σ)), c ∈ S)
    {N : ℕ} (l : Fin N → Lens) (hl : ∀ i, (l i).based p θ (rayDecode a).sequence ∧ (l i).scaled)
    (hinj : Function.Injective (Lens.dom ∘ l)) : ∀ᵐ b ∂κ₂ a, Tuples p φ Kf Q S (a, b) l := by
  have hdis : (κ₂ ⊗ₖ Kf) a = κ₂ a ⊗ₘ Kf.sectR a := Kernel.compProd_apply_eq_compProd_sectR _ _ _
  have h1 := fibre_law F hdis hp hQ l hl hinj
  have h2 : ∀ᵐ b ∂κ₂ a, ∀ i, (l i).transit p φ (rayDecode b).sequence ∈ S := by
    refine ae_all_iff.2 fun i => ?_
    have h3 : ∀ᵐ y ∂(κ₂ ⊗ₖ Kf) a, (l i).transit p φ (rayDecode y.1).sequence ∈ S := by
      have h4 := F.field.1 (l i) (hl i).1
      have hm := measurable_path₃ hp ((φ - θ) * p.σ)
      have h5 : ∀ᵐ g ∂(coneHeights p ((φ - θ) * p.σ)).law, path₃ p ((φ - θ) * p.σ) g ∈ S :=
        ae_of_ae_map hm.aemeasurable hS1
      rw [← h4.2] at h5
      filter_upwards [F.graph, ae_of_ae_map measurable_snd.aemeasurable (ae_of_ae_map h4.1 h5)] with y h6 h7
      rw [h6 _ (hl i).1 (hl i).2]; exact h7
    rw [hdis] at h3
    filter_upwards [Measure.ae_ae_of_ae_compProd h3] with b hb
    exact hb.exists.choose_spec
  filter_upwards [h1, h2] with b h3 h4
  exact ⟨h3, h4⟩

end IGBlueprint.Lib.N29_9Fin
