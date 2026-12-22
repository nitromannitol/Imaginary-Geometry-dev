import IGBlueprint.Lib.N5_3FinPair
import IGBlueprint.Lib.N6_5FinDens

/-!
# Node 6.5: pairs of curves with given words, and the disintegration of a weighted pair law

* `exists_pair`: the pair of two flow lines with prescribed words, from the pair statement of 5.3;
* `tilt_kernel`: if one pair law is a weighted version of another, the weight depending on the
  second coordinate only, then the conditional laws are multiples of the weighted ones.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin

theorem exists_pair (H : PairStatement) {k b : ℝ} (hk : flowing k) (hb : -2 < b) {wL wR : Word}
    (hL : wL.legal) (hR : wR.legal)
    (h1 : ∀ r, 0 ≤ r → wR.cum .left r = wL.cum .left r + (b + 2))
    (h2 : ∀ r, 0 ≤ r → wR.cum .right r = wL.cum .right r - (b + 2)) :
    ∃ J, PairLaw k wL wR .right b J := by
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  obtain ⟨u, hu, hul, hur, huc⟩ := exists_strict wL
  have hu' : u.legal := ⟨hu, fun s r hr => by rw [huc]; exact hL.2 s r hr⟩
  have hc : ∀ s r, 0 ≤ r → (YuWays.tildeWord u b).cum s r = wR.cum s r := by
    intro s r hr
    rw [N3_2.cum_add_root _ _ _ hr, huc]
    cases s
    · rw [h1 r hr]; simp [Side.select]; ring
    · rw [h2 r hr]; simp [Side.select]; ring
  have ht : (YuWays.tildeWord u b).legal :=
    ⟨N3_2.ordered_add_root hu b, fun s r hr => by rw [hc s r hr]; exact hR.2 s r hr⟩
  have e1 : chordal k u = chordal k wL :=
    N14_1.chordal_eq_of_cum hk.1 hu hL.1 fun s r _ => huc s r
  have e2 : chordal k (YuWays.tildeWord u b) = chordal k wR :=
    N14_1.chordal_eq_of_cum hk.1 ht.1 hR.1 hc
  have p1 : IsProbabilityMeasure (chordal k wL) := StageLaw.isProbabilityMeasure_chordal hk.1 hL.1
  have p2 : IsProbabilityMeasure (chordal k wR) := StageLaw.isProbabilityMeasure_chordal hk.1 hR.1
  have l1 := exists_holder ho hL ht hb .right
  have l2 := exists_holder ho hR hu' hb .left
  obtain ⟨J, κ, η, hκ, hη, j1, j2, j3, j4⟩ := exists_joint (P := chordal k wL) (Q := chordal k wR)
    (L := fun c => holderDraw k (YuWays.tildeWord u b) .right b c)
    (M := fun y => holderDraw k u .left b y)
    (l1.mono fun _ h => h.1) (l2.mono fun _ h => h.1) (fun A B hA hB => by
      have := H k b hk u hu' hul hur hb ht A B hA hB
      rwa [e1, e2] at this)
  refine ⟨J, ⟨κ, hκ, j1, ?_⟩, ⟨η, hη, j2, ?_⟩⟩
  · filter_upwards [j3, l1] with c h1 h2
    rw [h1]
    exact (holder_congr hc).1 h2
  · filter_upwards [j4, l2] with c h1 h2
    rw [h1]
    exact (holder_congr fun s r _ => huc s r).1 h2

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Disintegration of a weighted pair law.** -/
theorem tilt_kernel [StandardBorelSpace Y] [Nonempty Y] {μ₁ μ₂ : Measure X}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {κ₁ κ₂ : Kernel X Y} [IsMarkovKernel κ₁]
    [IsMarkovKernel κ₂] {g : Y → ℝ≥0∞} (hg : Measurable g) (g0 : ∀ y, g y ≠ 0) (g1 : ∀ y, g y ≠ ∞)
    {K : ℝ≥0∞} (h : μ₁ ⊗ₘ κ₁ = K • (μ₂ ⊗ₘ κ₂).withDensity fun p => g p.2) :
    μ₁ ≪ μ₂ ∧ ∀ᵐ x ∂μ₁, ∃ D : ℝ≥0∞, D ≠ 0 ∧ D ≠ ∞ ∧ κ₁ x = D • (κ₂ x).withDensity g := by
  have mg : Measurable (Function.uncurry fun (_ : X) (y : Y) => g y) := hg.comp measurable_snd
  let ξ : Kernel X Y := κ₂.withDensity fun _ y => g y
  have sξ : IsSFiniteKernel ξ := Kernel.IsSFiniteKernel.withDensity _ fun _ => g1
  have hξ : ∀ x, ξ x = (κ₂ x).withDensity g := fun x => Kernel.withDensity_apply _ mg x
  let W : X → ℝ≥0∞ := fun x => ξ x univ
  have mW : Measurable W := Kernel.measurable_coe _ MeasurableSet.univ
  have h' : μ₁ ⊗ₘ κ₁ = K • (μ₂ ⊗ₘ ξ) := by rw [h, Measure.compProd_withDensity mg]
  have W0 : ∀ x, W x ≠ 0 := fun x h0 => by
    have h1 : (κ₂ x).withDensity g = 0 := by
      rw [← hξ]; exact Measure.measure_univ_eq_zero.1 h0
    have h2 : κ₂ x ≪ (κ₂ x).withDensity g := weight_equiv hg g0
    rw [h1] at h2
    exact IsProbabilityMeasure.ne_zero (κ₂ x) (Measure.absolutelyContinuous_zero_iff.1 h2)
  have hrect : ∀ {A : Set X} {B : Set Y}, MeasurableSet A → MeasurableSet B →
      ∫⁻ x in A, κ₁ x B ∂μ₁ = K * ∫⁻ x in A, ξ x B ∂μ₂ := fun {A B} hA hB => by
    have := congrArg (fun m : Measure (X × Y) => m (A ×ˢ B)) h'
    simpa only [Measure.smul_apply, smul_eq_mul, Measure.compProd_apply_prod hA hB] using this
  have hμ : μ₁ = (K • μ₂).withDensity W := by
    ext A hA
    have := hrect hA MeasurableSet.univ
    simp only [measure_univ, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      one_mul] at this
    rw [this, withDensity_smul_measure, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hA]
  have hW : ∀ᵐ x ∂K • μ₂, W x < ∞ := by
    refine ae_lt_top mW ?_
    have h1 : ((K • μ₂).withDensity W) univ = 1 := by rw [← hμ]; exact measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
    rw [h1]; exact ENNReal.one_ne_top
  have hac : μ₁ ≪ K • μ₂ := by
    rw [hμ]; exact withDensity_absolutelyContinuous _ _
  let F : X → Measure Y := fun x => (W x)⁻¹ • ξ x
  have mF : Measurable F := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    show Measurable fun x => (W x)⁻¹ * ξ x s
    exact mW.inv.mul (Kernel.measurable_coe _ hs)
  have key : ∀ᵐ x ∂μ₁, κ₁ x = F x := by
    let κ₃ : Kernel X Y := ⟨F, mF⟩
    have f3 : IsFiniteKernel κ₃ := ⟨1, ENNReal.one_lt_top, fun x => by
      show (W x)⁻¹ * W x ≤ 1
      exact ENNReal.inv_mul_le_one _⟩
    refine Kernel.ae_eq_of_compProd_eq (η := κ₃) (Measure.ext_prod fun {A B} hA hB => ?_)
    rw [Measure.compProd_apply_prod hA hB, Measure.compProd_apply_prod hA hB, hrect hA hB]
    have e : ∫⁻ x in A, κ₃ x B ∂μ₁ = ∫⁻ x in A, W x * ((W x)⁻¹ * ξ x B) ∂(K • μ₂) := by
      conv_lhs => rw [hμ]
      have m1 : Measurable fun x => (W x)⁻¹ * ξ x B := mW.inv.mul (Kernel.measurable_coe _ hB)
      rw [restrict_withDensity hA]
      exact lintegral_withDensity_eq_lintegral_mul _ mW m1
    rw [e, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    by_cases hK : K = 0
    · simp [hK]
    congr 1
    refine setLIntegral_congr_fun_ae hA ?_
    have hW' : ∀ᵐ x ∂μ₂, W x < ∞ := (Measure.ae_ennreal_smul_measure_iff hK).1 hW
    filter_upwards [hW'] with x hx _
    rw [← mul_assoc, ENNReal.mul_inv_cancel (W0 x) hx.ne, one_mul]
  refine ⟨hac.trans Measure.smul_absolutelyContinuous, ?_⟩
  filter_upwards [key, hac.ae_le hW] with x h1 h2
  have h3 : W x ≠ ∞ := (show W x < ∞ from h2).ne
  refine ⟨(W x)⁻¹, ENNReal.inv_ne_zero.2 h3, ENNReal.inv_ne_top.2 (W0 x), ?_⟩
  rw [h1, ← hξ]

end IGBlueprint.Lib.N6_5Fin
