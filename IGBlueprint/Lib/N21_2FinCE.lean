import IGBlueprint.Lib.N21_2FinGiven
import IGBlueprint.Lib.N21_2FinKnown
import IGBlueprint.Lib.N21_2FinMod

/-! # Node 21.2: conditional means as integral identities, and their fibres

`CE P H f g` says that `g ∘ H` is a conditional mean of `f` given `H`. `CE.fiber`: a conditional
mean over a kernel is one over almost every fibre. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

section CE

variable {Ω X Y Z : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- `g ∘ H` is the conditional mean of `f` given `H`. -/
def CE (P : Measure Ω) (H : Ω → X) (f : Ω → ℂ) (g : X → ℂ) : Prop :=
  ∀ A, MeasurableSet A → ∫ x in H ⁻¹' A, f x ∂P = ∫ x in H ⁻¹' A, g (H x) ∂P

theorem CE.congr {P : Measure Ω} {H H' : Ω → X} {f f' : Ω → ℂ} {g : X → ℂ} (h : CE P H f g)
    (hH : H =ᵐ[P] H') (hf : f =ᵐ[P] f') : CE P H' f' g := fun A hA => by
  have hs : H ⁻¹' A =ᵐ[P] H' ⁻¹' A := hH.mono fun x hx => by
    show (H x ∈ A) = (H' x ∈ A); rw [hx]
  rw [← setIntegral_congr_set hs, ← setIntegral_congr_set hs,
    ← integral_congr_ae (ae_restrict_of_ae hf), h A hA]
  exact integral_congr_ae (ae_restrict_of_ae (hH.mono fun x hx => by
    show g (H x) = g (H' x); rw [hx]))

theorem CE.congr_right {P : Measure Ω} {H : Ω → X} {f : Ω → ℂ} {g g' : X → ℂ} (h : CE P H f g)
    (hg : ∀ᵐ x ∂P, g (H x) = g' (H x)) : CE P H f g' := fun A hA =>
  (h A hA).trans (integral_congr_ae (ae_restrict_of_ae hg))

/-- Reading through a map of the observation which loses nothing. -/
theorem CE.recode {P : Measure Ω} {H : Ω → X} {f : Ω → ℂ} {g : X → ℂ} (h : CE P H f g)
    {D : X → Y} {S : Y → X} (hD : Measurable D) (hS : ∀ᵐ x ∂P, S (D (H x)) = H x) :
    CE P (fun x => D (H x)) f fun y => g (S y) := fun A hA =>
  (h (D ⁻¹' A) (hD hA)).trans (integral_congr_ae (ae_restrict_of_ae (hS.mono fun x hx => by
    show g (H x) = g (S (D (H x))); rw [hx])))

theorem exists_CE {P : Measure Ω} [IsFiniteMeasure P] {H : Ω → X} (hH : AEMeasurable H P)
    {f : Ω → ℂ} (hf : AEMeasurable f P) (hb : ∀ᵐ x ∂P, ‖f x‖ ≤ 1) :
    ∃ g : X → ℂ, Measurable g ∧ (∀ x, ‖g x‖ ≤ 1) ∧ CE P H f g := by
  let κ : Kernel X ℂ := condDistrib f H P
  have hκ : IsMarkovKernel κ := by show IsMarkovKernel (condDistrib _ _ _); infer_instance
  have hG : GivenL P H f κ := givenL_of_map_eq hH hf (compProd_map_condDistrib (X := H) (Y := f) (μ := P) hH hf).symm
  let T : ℂ → ℂ := fun u => if ‖u‖ ≤ 1 then u else 0
  have hT : Measurable T := Measurable.ite (measurableSet_le measurable_norm measurable_const)
    measurable_id measurable_const
  have hTb : ∀ u, ‖T u‖ ≤ 1 := fun u => by
    show ‖if ‖u‖ ≤ 1 then u else 0‖ ≤ 1
    split_ifs with h
    · exact h
    · simp
  refine ⟨fun x => ∫ u, T u ∂κ x, ?_, fun x => ?_, fun A hA => ?_⟩
  · exact ((hT.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
      (f := fun x : X × ℂ => T x.2) (κ := κ)).measurable
  · refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hTb)).trans ?_
    simp
  · have h1 := hG.setIntegral (f := fun x => T x.2) (hT.comp measurable_snd) (fun x => hTb _) hA
    refine Eq.trans ?_ h1
    refine integral_congr_ae (ae_restrict_of_ae (hb.mono fun x hx => ?_))
    exact (ite_eq_left hx).symm

theorem CE.unique {P : Measure Ω} [IsFiniteMeasure P] {H : Ω → X} (hH : AEMeasurable H P)
    {f : Ω → ℂ} {g g' : X → ℂ} (hg : Measurable g) (hg' : Measurable g') (hb : ∀ x, ‖g x‖ ≤ 1)
    (hb' : ∀ᵐ x ∂P, ‖g' (H x)‖ ≤ 1) (h : CE P H f g) (h' : CE P H f g') :
    ∀ᵐ x ∂P, g (H x) = g' (H x) := by
  have hb2 : ∀ᵐ x ∂P.map H, ‖g' x‖ ≤ 1 :=
    (ae_map_iff hH (measurableSet_le hg'.norm measurable_const)).2 hb'
  have : ∀ᵐ x ∂P.map H, g x = g' x := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
      (Integrable.of_bound hg.aestronglyMeasurable 1 (Eventually.of_forall hb))
      (Integrable.of_bound hg'.aestronglyMeasurable 1 hb2) fun A hA _ => ?_
    rw [setIntegral_map hA hg.aestronglyMeasurable hH, setIntegral_map hA hg'.aestronglyMeasurable hH,
      ← h A hA, h' A hA]
  exact ae_of_ae_map hH this

/-- A countable pi-system which generates. -/
theorem exists_countable_pi (X : Type) [mX : MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] :
    ∃ C : Set (Set X), C.Countable ∧ IsPiSystem C ∧ univ ∈ C ∧ (∀ s ∈ C, MeasurableSet s) ∧
      mX = MeasurableSpace.generateFrom C := by
  let S := MeasurableSpace.countableGeneratingSet X
  have hS : Countable S := (MeasurableSpace.countable_countableGeneratingSet (α := X)).to_subtype
  let C : Set (Set X) := range fun F : Finset S => ⋂ s ∈ F, (s : Set X)
  have hm : ∀ s ∈ C, MeasurableSet s := by
    rintro _ ⟨F, rfl⟩
    exact Finset.measurableSet_biInter _ fun s _ => MeasurableSpace.measurableSet_countableGeneratingSet s.2
  refine ⟨C, countable_range _, ?_, ⟨∅, by simp⟩, hm, le_antisymm ?_ ?_⟩
  · rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ -
    refine ⟨F ∪ G, ?_⟩
    ext x
    simp only [mem_iInter, Finset.mem_union, mem_inter_iff]
    exact ⟨fun h => ⟨fun s hs => h s (Or.inl hs), fun s hs => h s (Or.inr hs)⟩,
      fun h s hs => hs.elim (h.1 s) (h.2 s)⟩
  · conv_lhs => rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := X)]
    refine MeasurableSpace.generateFrom_mono fun s hs => ⟨{⟨s, hs⟩}, by simp⟩
  · exact MeasurableSpace.generateFrom_le hm

/-- **A conditional mean over a kernel is one over almost every fibre.** -/
theorem CE.fiber [MeasurableSpace.CountablyGenerated X] {ν : Measure Z} [IsProbabilityMeasure ν]
    {κ : Kernel Z Y} [IsMarkovKernel κ] {R : Z × Y → X} (hR : Measurable R) {f : Z × Y → ℂ}
    (hf : Measurable f) (hfb : ∀ x, ‖f x‖ ≤ 1) {g : Z × X → ℂ} (hg : Measurable g) (hgb : ∀ x, ‖g x‖ ≤ 1)
    (h : CE (ν ⊗ₘ κ) (fun x => (x.1, R x)) f g) :
    ∀ᵐ z ∂ν, CE (κ z) (fun y => R (z, y)) (fun y => f (z, y)) fun x => g (z, x) := by
  obtain ⟨C, hC, hpi, huniv, hCm, hgen⟩ := exists_countable_pi X
  have hgR : Measurable fun x : Z × Y => g (x.1, R x) := hg.comp (measurable_fst.prodMk hR)
  have hi1 : Integrable f (ν ⊗ₘ κ) := Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hfb)
  have hi2 : Integrable (fun x : Z × Y => g (x.1, R x)) (ν ⊗ₘ κ) :=
    Integrable.of_bound hgR.aestronglyMeasurable 1 (Eventually.of_forall fun x => hgb _)
  have hfz : ∀ z, Integrable (fun y => f (z, y)) (κ z) := fun z =>
    Integrable.of_bound (hf.comp measurable_prodMk_left).aestronglyMeasurable 1 (Eventually.of_forall fun y => hfb _)
  have hgz : ∀ z, Integrable (fun y => g (z, R (z, y))) (κ z) := fun z =>
    Integrable.of_bound (hgR.comp measurable_prodMk_left).aestronglyMeasurable 1
      (Eventually.of_forall fun y => hgb _)
  have key : ∀ B ∈ C, ∀ᵐ z ∂ν, ∫ y in (fun y => R (z, y)) ⁻¹' B, f (z, y) ∂κ z =
      ∫ y in (fun y => R (z, y)) ⁻¹' B, g (z, R (z, y)) ∂κ z := fun B hB => by
    have hBm := hCm B hB
    let F1 : Z × Y → ℂ := (R ⁻¹' B).indicator f
    let F2 : Z × Y → ℂ := (R ⁻¹' B).indicator fun x => g (x.1, R x)
    have hF1 : Integrable F1 (ν ⊗ₘ κ) := hi1.indicator (hR hBm)
    have hF2 : Integrable F2 (ν ⊗ₘ κ) := hi2.indicator (hR hBm)
    have e1 : ∀ z, ∫ y, F1 (z, y) ∂κ z = ∫ y in (fun y => R (z, y)) ⁻¹' B, f (z, y) ∂κ z := fun z =>
      integral_indicator (f := fun y => f (z, y)) ((hR.comp measurable_prodMk_left) hBm)
    have e2 : ∀ z, ∫ y, F2 (z, y) ∂κ z = ∫ y in (fun y => R (z, y)) ⁻¹' B, g (z, R (z, y)) ∂κ z := fun z =>
      integral_indicator (f := fun y => g (z, R (z, y))) ((hR.comp measurable_prodMk_left) hBm)
    have hint : ∀ F : Z × Y → ℂ, Integrable F (ν ⊗ₘ κ) → Integrable (fun z => ∫ y, F (z, y) ∂κ z) ν :=
      fun F hF => by
        have h1 := (Measure.integrable_compProd_iff hF.aestronglyMeasurable).1 hF
        refine h1.2.mono' ?_ (Eventually.of_forall fun z => norm_integral_le_integral_norm _)
        exact hF.aestronglyMeasurable.integral_kernel_compProd
    simp only [← e1, ← e2]
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hint F1 hF1) (hint F2 hF2)
      fun A hA _ => ?_
    have e3 : ∀ (F : Z × Y → ℂ), Integrable F (ν ⊗ₘ κ) → ∫ z in A, ∫ y, F (z, y) ∂κ z ∂ν =
        ∫ x in A ×ˢ univ, F x ∂(ν ⊗ₘ κ) := fun F hF => by
      rw [Measure.setIntegral_compProd hA MeasurableSet.univ hF.integrableOn]
      simp only [Measure.restrict_univ]
    rw [e3 F1 hF1, e3 F2 hF2, setIntegral_indicator (hR hBm), setIntegral_indicator (hR hBm)]
    have e4 : A ×ˢ (univ : Set Y) ∩ R ⁻¹' B = (fun x : Z × Y => (x.1, R x)) ⁻¹' (A ×ˢ B) := by
      ext x; simp
    rw [e4]
    exact h (A ×ˢ B) (hA.prod hBm)
  filter_upwards [(ae_ball_iff hC).2 key] with z hz
  intro A hA
  exact setIntegral_eq_of_pi (hR.comp measurable_prodMk_left) (hR.comp measurable_prodMk_left)
    (hfz z) (hgz z) hpi hgen (by simpa using hz univ huniv) hz hA

/-- Conditional means given a completed observation, as integral identities. -/
theorem CE.of_condExp {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → Y} (hF : AEMeasurable F P)
    {D : Y → X} (hD : Measurable D) {H : Ω → X} (hH : ∀ᵐ x ∂P, H x = D (F x)) {f : Ω → ℂ}
    (hf : Integrable f P) {γ : Ω → ℂ} (h : condExp (readSigma P F) P f =ᵐ[P] γ) {g : X → ℂ}
    (hg : ∀ᵐ x ∂P, γ x = g (H x)) : CE P H f g := by
  refine CE.congr (H := fun x => D (hF.mk F x)) (f := f) ?_ ?_ (Eventually.of_forall fun _ => rfl)
  · intro A hA
    have hs : MeasurableSet[readSigma P F] ((fun x => D (hF.mk F x)) ⁻¹' A) :=
      N21_2FinK.mem_readSigma.2 ⟨(hD.comp hF.measurable_mk) hA, D ⁻¹' A, hD hA,
        hF.ae_eq_mk.mono fun x hx => by
          show D (hF.mk F x) ∈ A ↔ D (F x) ∈ A
          rw [hx]⟩
    rw [← setIntegral_condExp (N21_3.readSigma_le P F) hf hs]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [h, hg, hH, hF.ae_eq_mk] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  · filter_upwards [hH, hF.ae_eq_mk] with x h1 h2
    rw [h1, h2]

/-- Integral identities give conditional means given the completed observation. -/
theorem CE.condExp {P : Measure Ω} [IsFiniteMeasure P] {H : Ω → X} (hH : AEMeasurable H P)
    {f : Ω → ℂ} (hf : Integrable f P) {g : X → ℂ} (hg : Measurable g)
    (hgi : Integrable (fun x => g (H x)) P) (h : CE P H f g) :
    MeasureTheory.condExp (readSigma P H) P f =ᵐ[P] fun x => g (H x) := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (N21_3.readSigma_le P H) hf
    (fun s _ _ => hgi.integrableOn) (fun s hs _ => ?_) ?_).symm
  · obtain ⟨-, C, hC, hsC⟩ := N21_2FinK.mem_readSigma.1 hs
    have hs' : s =ᵐ[P] H ⁻¹' C := hsC.mono fun x hx => propext hx
    rw [setIntegral_congr_set hs', setIntegral_congr_set hs', h C hC]
  · refine ⟨fun x => g (hH.mk H x), ?_, hH.ae_eq_mk.mono fun x hx => by simp only [hx]⟩
    refine Measurable.stronglyMeasurable fun B hB => ?_
    refine N21_2FinK.mem_readSigma.2 ⟨(hg.comp hH.measurable_mk) hB, g ⁻¹' B, hg hB, ?_⟩
    filter_upwards [hH.ae_eq_mk] with y hy
    show g (hH.mk H y) ∈ B ↔ g (H y) ∈ B
    rw [hy]

/-- Bounded limits of conditional means. -/
theorem CE.lim {P : Measure Ω} [IsFiniteMeasure P] {H : Ω → X} {f : ℕ → Ω → ℂ} {f₀ : Ω → ℂ}
    {g : ℕ → X → ℂ} {g₀ : X → ℂ} (hf : ∀ n, AEStronglyMeasurable (f n) P) (hg : ∀ n, AEStronglyMeasurable (fun x => g n (H x)) P)
    (hfb : ∀ n, ∀ᵐ x ∂P, ‖f n x‖ ≤ 1) (hgb : ∀ n, ∀ᵐ x ∂P, ‖g n (H x)‖ ≤ 1)
    (hfl : ∀ᵐ x ∂P, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x)))
    (hgl : ∀ᵐ x ∂P, Tendsto (fun n => g n (H x)) atTop (𝓝 (g₀ (H x))))
    (h : ∀ n, CE P H (f n) (g n)) : CE P H f₀ g₀ := fun A hA => by
  have h1 := tendsto_integral_of_dominated_convergence (μ := P.restrict (H ⁻¹' A)) (fun _ => (1 : ℝ))
    (fun n => (hf n).restrict) (integrable_const _) (fun n => ae_restrict_of_ae (hfb n)) (ae_restrict_of_ae hfl)
  have h2 := tendsto_integral_of_dominated_convergence (μ := P.restrict (H ⁻¹' A)) (fun _ => (1 : ℝ))
    (fun n => (hg n).restrict) (integrable_const _) (fun n => ae_restrict_of_ae (hgb n)) (ae_restrict_of_ae hgl)
  exact tendsto_nhds_unique h1 (h2.congr fun n => (h n A hA).symm)

end CE

end IGBlueprint.Lib.N21_2Fin
