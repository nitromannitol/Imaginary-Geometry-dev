import IGBlueprint.Lib.N78_MocPth
import IGBlueprint.Lib.N43_5FinInD
import IGBlueprint.Lib.N42_1FinPart
import IGBlueprint.Lib.N42_1FinSkel

/-!
# Node 78.1, the continuation: the characters in one fibre

`fib_char`: under a law `κ` the field is free on `D ∪ U '' H`, and seen through the chart `U` (with the additive term `m`) it is the field of a ready
word `v`. Then given the boundary line `r` of the field in the chart, or a curve `C` with the same information, the field is free on
`D ∪ U '' (H \ r)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Moc

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Conf GaussOn Reads gc char_part char_add_const condExp_readSigma integrable_cis gaussOn_of_map)

variable {κ : Measure HField} {k : ℝ} {U : ℂ → ℂ} {m : ℂ → ℝ} {v : Word}

theorem reads_chart (cU : Conf U) (cm : ContinuousOn m H) : Reads κ (U '' H) id fun h => pullAdd hWin U m h := by
  have key : ∀ (φ : HTest) (h : HField), pullAdd hWin U m h φ = h (cU.push φ) + ∫ z, m z * φ z := fun φ h => cU.pull cm h φ
  refine ⟨fun ψ hψ => ?_, fun ψ' => ⟨cU.push ψ', _, cU.push_sub ψ', Eventually.of_forall (key ψ')⟩⟩
  obtain ⟨φ, rfl⟩ := cU.push_surj ψ hψ
  refine ⟨φ, -∫ z, m z * φ z, Eventually.of_forall fun h => ?_⟩
  rw [key φ h]
  show h (cU.push φ) = _
  ring

theorem open_off (c : Curve) : IsOpen (H \ c.finiteTrace) := QuantumZipper.isOpen_H.sdiff (ChartChoice.isClosed_finiteTrace c)

/-- **The characters in one fibre**, given the line in the chart. -/
theorem fib_char_path [IsProbabilityMeasure κ] (hk : flowing k) (cU : Conf U) (cm : ContinuousOn m H) (hv : v.ready)
    (hlaw : κ.map (fun h => pullAdd hWin U m h) = v.field k) {D : Set ℂ} (hG : GaussOn κ (D ∪ U '' H) id) (hD : IsOpen D) (hd : Disjoint D (U '' H))
    (hDH : D ⊆ H) (φ : HTest) :
    κ[fun h : HField => cis (h φ) | observed fun h => graphPath k v (pullAdd hWin U m h)] =ᵐ[κ]
      fun h => charGaussian (κ[fun h : HField => h φ | observed fun h => graphPath k v (pullAdd hWin U m h)] h)
        (greenCov (D ∪ U '' (H \ (graphPath k v (pullAdd hWin U m h)).finiteTrace)) φ φ) := by
  set Y : HField → HField := fun h => pullAdd hWin U m h
  have hY : Measurable Y := cU.meas_pull cm
  have hg := (N47_3Fin.graph_spec hk.1 (ready_ordered hv)).1
  have hobs : (observed fun h => graphPath k v (Y h)) ≤ MeasurableSpace.comap Y inferInstance := by
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨_, hg hB, rfl⟩
  have hUH : U '' H ⊆ H := image_subset_iff.2 cU.maps
  refine char_part (𝓡 := observed fun h => graphPath k v (Y h)) (κ := κ) (h := id) (Y := Y) (D := D) (U := U '' H)
    (W := fun h => U '' (H \ (graphPath k v (Y h)).finiteTrace)) hG measurable_id hY hD (cU.isOpen QuantumZipper.isOpen_H subset_rfl) hd
    (union_subset hDH hUH) (reads_chart cU cm) hobs (Eventually.of_forall fun h => cU.isOpen (open_off _) sdiff_subset)
    (Eventually.of_forall fun h => image_mono sdiff_subset) ?_ φ
  intro ψ hψ
  obtain ⟨χ, rfl⟩ := cU.push_surj ψ hψ
  have h2 := path_char hk hv hY hlaw χ
  have hi2 : Integrable (fun h => Y h χ) κ :=
    ((gaussOn_of_map hY hlaw).memLp hY QuantumZipper.isOpen_H subset_rfl χ).integrable one_le_two
  have key : ∀ h : HField, h (cU.push χ) = Y h χ + -(∫ z, m z * χ z) := fun h => by
    show _ = pullAdd hWin U m h χ + _
    rw [cU.pull cm]
    ring
  have h3 := char_add_const (hobs.trans hY.comap_le) hi2 (-(∫ z, m z * χ z)) h2
  simp only [← key] at h3
  refine EventuallyEq.trans h3 (Eventually.of_forall fun h => ?_)
  have e : gc (U '' (H \ (graphPath k v (Y h)).finiteTrace)) (cU.push χ) (cU.push χ) = gc (H \ (graphPath k v (Y h)).finiteTrace) χ χ :=
    cU.push_cov (open_off _) sdiff_subset χ χ
  show _ = charGaussian _ (gc (U '' (H \ (graphPath k v (Y h)).finiteTrace)) (cU.push χ) (cU.push χ))
  rw [e]; rfl

/-- **The characters in one fibre**, given a curve with the same information. -/
theorem fib_char [IsProbabilityMeasure κ] (hk : flowing k) (cU : Conf U) (cm : ContinuousOn m H) (hv : v.ready)
    (hlaw : κ.map (fun h => pullAdd hWin U m h) = v.field k) {D : Set ℂ} (hG : GaussOn κ (D ∪ U '' H) id) (hD : IsOpen D) (hd : Disjoint D (U '' H))
    (hDH : D ⊆ H) {C : HField → Curve} (hC : Measurable C) (hs : readSigma κ C = readSigma κ fun h => graphPath k v (pullAdd hWin U m h)) (φ : HTest) :
    κ[fun h : HField => cis (h φ) | observed C] =ᵐ[κ] fun h => charGaussian (κ[fun h : HField => h φ | observed C] h)
      (greenCov (D ∪ U '' (H \ (graphPath k v (pullAdd hWin U m h)).finiteTrace)) φ φ) := by
  have hr : Measurable fun h => graphPath k v (pullAdd hWin U m h) := (N47_3Fin.graph_spec hk.1 (ready_ordered hv)).1.comp (cU.meas_pull cm)
  have hint : Integrable (fun h : HField => h φ) κ := (hG.memLp measurable_id (hD.union (cU.isOpen QuantumZipper.isOpen_H subset_rfl))
    (union_subset hDH (image_subset_iff.2 cU.maps)) φ).integrable one_le_two
  have hint' : Integrable (fun h : HField => cis (h φ)) κ := integrable_cis (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable
  have a1 := condExp_readSigma hC hint'
  have a2 := condExp_readSigma hr hint'
  have a3 := condExp_readSigma hC hint
  have a4 := condExp_readSigma hr hint
  rw [hs] at a1 a3
  filter_upwards [fib_char_path hk cU cm hv hlaw hG hD hd hDH φ, a1, a2, a3, a4] with h b1 b2 b3 b4 b5
  rw [← b2, b3, ← b4, b5]
  exact b1

/-- Two records of which each is a function of the other. -/
theorem sig_eq [IsProbabilityMeasure κ] {A B : Type} [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSpace B] [StandardBorelSpace B] {F : HField → A} {G : HField → B}
    (hF : Measurable F) (hG : Measurable G) {Φ : B → A} {Φ' : A → B} (h1 : ∀ᵐ h ∂κ, F h = Φ (G h)) (h2 : ∀ᵐ h ∂κ, G h = Φ' (F h)) :
    readSigma κ F = readSigma κ G := le_antisymm (N43_5Fin.sig_fun hG h1) (N43_5Fin.sig_fun hF h2)

end IGBlueprint.Lib.N78_Moc
