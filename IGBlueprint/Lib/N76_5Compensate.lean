import IGBlueprint.Lib.N76_5Poisson

/-! The compensation identity for the beads of a wedge: a sum over the beads of a function of the bead
and of the configuration, computed through the Mecke formula. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace IGBlueprint.N765

section SelfIntegral

variable {Y : Type*} [MeasurableSpace Y]

/-- The measures of total mass in `[k, k+1)`, as a kernel on all measures. -/
def finPiece (k : ℕ) : Kernel (Measure Y) Y :=
  Kernel.piecewise (s := {M : Measure Y | (k : ℝ≥0∞) ≤ M univ ∧ M univ < k + 1})
    ((measurableSet_le measurable_const (Measure.measurable_coe .univ)).inter
      (measurableSet_lt (Measure.measurable_coe .univ) measurable_const))
    (⟨fun M => M, measurable_id⟩ : Kernel (Measure Y) Y) 0

theorem finPiece_apply (k : ℕ) (M : Measure Y) :
    finPiece k M = if (k : ℝ≥0∞) ≤ M univ ∧ M univ < k + 1 then M else 0 := by
  unfold finPiece
  refine (Kernel.piecewise_apply M).trans ?_
  by_cases h : (k : ℝ≥0∞) ≤ M univ ∧ M univ < k + 1
  · rw [if_pos h, if_pos (show M ∈ {M : Measure Y | (k : ℝ≥0∞) ≤ M univ ∧ M univ < k + 1} from h)]
    rfl
  · rw [if_neg h, if_neg (show M ∉ {M : Measure Y | (k : ℝ≥0∞) ≤ M univ ∧ M univ < k + 1} from h)]
    rfl

instance isFiniteKernel_finPiece (k : ℕ) : IsFiniteKernel (finPiece (Y := Y) k) := by
  refine ⟨⟨(k : ℝ≥0∞) + 1,
    ENNReal.add_lt_top.2 ⟨ENNReal.natCast_lt_top k, ENNReal.one_lt_top⟩, fun M => ?_⟩⟩
  rw [finPiece_apply]
  split_ifs with h
  · exact h.2.le
  · simp

/-- The identity kernel on the finite measures. -/
def finKernel : Kernel (Measure Y) Y := Kernel.sum fun k : ℕ => finPiece k

instance : IsSFiniteKernel (finKernel (Y := Y)) := by
  unfold finKernel; infer_instance

theorem finKernel_eq {M : Measure Y} (hM : M univ < ⊤) : finKernel M = M := by
  set k₀ := ⌊(M univ).toNNReal⌋₊ with hk₀
  have hx : M univ = ((M univ).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hM.ne).symm
  have h0 : (k₀ : ℝ≥0∞) ≤ M univ ∧ M univ < k₀ + 1 := by
    constructor
    · rw [hx]; exact_mod_cast Nat.floor_le (zero_le : 0 ≤ (M univ).toNNReal)
    · rw [hx]; exact_mod_cast Nat.lt_floor_add_one (M univ).toNNReal
  ext t ht
  unfold finKernel
  rw [Kernel.sum_apply, Measure.sum_apply _ ht, tsum_eq_single k₀, finPiece_apply, if_pos h0]
  intro k hk
  rw [finPiece_apply, if_neg]
  · simp
  intro h
  have h1 : k < k₀ + 1 := by exact_mod_cast lt_of_le_of_lt h.1 h0.2
  have h2 : k₀ < k + 1 := by exact_mod_cast lt_of_le_of_lt h0.1 h.2
  omega

/-- The integral of a function of a point and a measure against that measure has a measurable
version on the finite measures. -/
theorem exists_measurable_selfIntegral {F : Y → Measure Y → ℝ≥0∞}
    (hF : Measurable fun p : Y × Measure Y => F p.1 p.2) :
    ∃ G : Measure Y → ℝ≥0∞, Measurable G ∧ ∀ M : Measure Y, M univ < ⊤ → G M = ∫⁻ x, F x M ∂M := by
  refine ⟨fun M => ∫⁻ x, F x M ∂finKernel M, ?_, fun M hM => ?_⟩
  · have hF' : Measurable fun p : Measure Y × Y => F p.2 p.1 := hF.comp measurable_swap
    exact hF'.lintegral_kernel_prod_right'
  · change ∫⁻ x, F x M ∂finKernel M = _
    rw [finKernel_eq hM]

end SelfIntegral

/-- The integral against the bead configuration is the sum over the beads in `S`. -/
theorem lintegral_beadConfig {S : Set (ℝ × Fld quantumStrip)} (hS : MeasurableSet S)
    {G : ℝ × Fld quantumStrip → ℝ≥0∞} (hG : Measurable G) (D : BeadSequence) :
    ∫⁻ x, G x ∂beadConfig S D = ∑' n, S.indicator G (beadPoint D n) := by
  unfold beadConfig
  rw [← lintegral_indicator hS, lintegral_sum_measure]
  exact tsum_congr fun n => lintegral_dirac' _ (hG.indicator hS)

/-- **Compensation for the beads in a set of finite intensity.** -/
theorem bead_compensation {γ W : ℝ} {P : Measure BeadSequence} (h : quantumWedge γ W P) :
    ∃ N : Measure (Fld quantumStrip), diskHeightLaw γ W N ∧ BeadCounts P N ∧
      ∀ S : Set (ℝ × Fld quantumStrip), MeasurableSet S → (volume.restrict (Ioi 0)).prod N S < ⊤ →
        (∀ᵐ D ∂P, beadConfig S D univ < ⊤) ∧
        ∀ L₀, PoissonUnique (((volume.restrict (Ioi 0)).prod N).restrict S) L₀ →
          MeckeIdentity (((volume.restrict (Ioi 0)).prod N).restrict S) L₀ →
          ∀ F : ℝ × Fld quantumStrip → Measure (ℝ × Fld quantumStrip) → ℝ≥0∞,
            (Measurable fun p : (ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip) => F p.1 p.2) →
            ∫⁻ D, ∑' n, S.indicator (fun x => F x (beadConfig S D)) (beadPoint D n) ∂P =
              ∫⁻ x in S, ∫⁻ D, F x (beadConfig S D + Measure.dirac x) ∂P
                ∂(volume.restrict (Ioi 0)).prod N := by
  obtain ⟨N, hN, hcnt, hl⟩ := beadConfig_law h
  refine ⟨N, hN, hcnt, fun S hS hfin => ⟨(hl S hS hfin).1, fun L₀ hU hM F hF => ?_⟩⟩
  obtain ⟨hfinite, hlaw⟩ := hl S hS hfin
  have hmap : P.map (beadConfig S) = L₀ := hlaw L₀ hU
  have hc : Measurable (beadConfig S) := measurable_beadConfig hS
  obtain ⟨G, hG, hGe⟩ := exists_measurable_selfIntegral hF
  have hGae : (fun M => ∫⁻ x, F x M ∂M) =ᵐ[L₀] G := by
    have hu : Measurable fun M : Measure (ℝ × Fld quantumStrip) => M univ :=
      Measure.measurable_coe .univ
    have : ∀ᵐ M ∂L₀, M univ < ⊤ := by
      rw [← hmap]
      exact (ae_map_iff hc.aemeasurable (measurableSet_lt hu measurable_const)).2 hfinite
    filter_upwards [this] with M h'
    exact (hGe M h').symm
  calc ∫⁻ D, ∑' n, S.indicator (fun x => F x (beadConfig S D)) (beadPoint D n) ∂P
      = ∫⁻ D, G (beadConfig S D) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hfinite] with D hD
        rw [hGe _ hD, lintegral_beadConfig hS (G := fun x => F x (beadConfig S D))
          (hF.comp (measurable_id.prodMk measurable_const))]
    _ = ∫⁻ M, G M ∂L₀ := by rw [← hmap, lintegral_map hG hc]
    _ = ∫⁻ M, ∫⁻ x, F x M ∂M ∂L₀ := (lintegral_congr_ae hGae).symm
    _ = ∫⁻ x in S, ∫⁻ M, F x (M + Measure.dirac x) ∂L₀ ∂(volume.restrict (Ioi 0)).prod N := hM F hF
    _ = _ := by
        refine lintegral_congr fun x => ?_
        have hm : Measurable fun M : Measure (ℝ × Fld quantumStrip) => F x (M + Measure.dirac x) := by
          exact hF.comp (measurable_const.prodMk (Measure.measurable_of_measurable_coe (fun M => M + Measure.dirac x)
            fun s hs => (Measure.measurable_coe hs).add measurable_const))
        rw [← hmap, lintegral_map hm hc]

end IGBlueprint.N765
