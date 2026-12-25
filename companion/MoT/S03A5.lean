import MoT.S03A5L
import MoT.S03A2

/-!
# A5.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A5

open MoT.Anc MoT.Sk03

/-- **A5, moments of small balls** (05-field 253-285): `E M(B_r)^q ≤ C r^{d q + (b/2) q (1-q)}` for `0 < q < q₀`, with one `q₀ > 1`,
for the measure and for the approximants at every scale at most `r`, uniformly for the centre in a compact set; area and length. -/
theorem moments : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2), ∃ q₀ : ℝ, 1 < q₀ ∧ ∀ q ∈ Ioo 0 q₀,
    (∀ (U : Window) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)), Cont2 g (points U) → IsGaussField U (bulkKer g) μ → LocGFF U μ →
      ∀ K ⊆ points U, IsCompact K → ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ z ∈ K, ∀ r ∈ Ioo 0 r₀,
        (∀ s, Real.exp (-s) ≤ r → ∫⁻ h, (∫⁻ w in Metric.ball z r, ENNReal.ofReal (areaDens γ h s w)) ^ q ∂μ ≤
          ENNReal.ofReal (C * r ^ areaExp γ q)) ∧
        ∫⁻ h, qArea γ h (Metric.ball z r) ^ q ∂μ ≤ ENNReal.ofReal (C * r ^ areaExp γ q)) ∧
    ∀ (U : Window) (J : Set ℝ) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)), FlatEdge U J → Cont2 g (points U ∪ onLine J) →
      IsGaussField U (edgeKer g) μ → LocGFFEdge U J μ → ∀ K ⊆ J, IsCompact K → ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ K, ∀ r ∈ Ioo 0 r₀,
        (∀ s, Real.exp (-s) ≤ r → ∫⁻ h, (∫⁻ y in Ioo (x - r) (x + r), ENNReal.ofReal (edgeDens γ h s y)) ^ q ∂μ ≤
          ENNReal.ofReal (C * r ^ lenExp γ q)) ∧
        ∫⁻ h, edgeLen γ J h (Ioo (x - r) (x + r)) ^ q ∂μ ≤ ENNReal.ofReal (C * r ^ lenExp γ q) := by
  intro γ hγ
  have h1 : 1 < qmax (γ ^ 2) 2 := by
    unfold qmax
    have : 0 < min 1 ((2 * 2 - γ ^ 2) / (γ ^ 2 + 1)) := lt_min one_pos (div_pos (by nlinarith [hγ.1, hγ.2]) (by positivity))
    linarith
  have h2 : 1 < qmax (γ ^ 2 / 2) 1 := by
    unfold qmax
    have : 0 < min 1 ((2 * 1 - γ ^ 2 / 2) / (γ ^ 2 / 2 + 1)) := lt_min one_pos (div_pos (by nlinarith [hγ.1, hγ.2]) (by positivity))
    linarith
  refine ⟨min (qmax (γ ^ 2) 2) (qmax (γ ^ 2 / 2) 1), lt_min h1 h2, fun q hq => ⟨?_, ?_⟩⟩
  · intro U g μ hg H hl K hKU hK
    obtain ⟨C, r₀, -, hr₀, hB⟩ := (kit_area hγ hg H).balls dens_area_meas dens_area_nonneg
      ⟨hq.1, hq.2.trans_le (min_le_left _ _)⟩ hKU hK
    refine ⟨C, r₀, hr₀, fun z hz r hr => ?_⟩
    obtain ⟨-, b1, b2⟩ := hB z hz r hr
    exact ⟨b1, b2 _ (lim_area ((S03A2.area_class hγ U μ hl).mono fun h H => H.self))⟩
  · intro U J g μ hJ hg H hl K hKJ hK
    obtain ⟨C, r₀, -, hr₀, hB⟩ := (kit_edge hγ hJ hg H).balls dens_edge_meas dens_edge_nonneg
      ⟨hq.1, hq.2.trans_le (min_le_right _ _)⟩ hKJ hK
    refine ⟨C, r₀, hr₀, fun x hx r hr => ?_⟩
    obtain ⟨-, b1, b2⟩ := hB x hx r hr
    have e : lenExp γ q = expo (γ ^ 2 / 2) 1 q := by unfold lenExp expo; ring
    rw [← Real.ball_eq_Ioo, e]
    exact ⟨b1, b2 _ (lim_edge ((S03A2.edge_class hγ U J μ hJ hl).mono fun h H => H.self))⟩

/-- **A5, the mean** (05-field 201-204, 285-287): `e^{λ² R/2}` times Lebesgue measure, `R(z) = g(z,z)`; area and length. -/
theorem mean : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2),
    (∀ (U : Window) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)), Cont2 g (points U) → IsGaussField U (bulkKer g) μ → LocGFF U μ →
      ∀ B ⊆ points U, MeasurableSet B →
        ∫⁻ h, qArea γ h B ∂μ = ∫⁻ z in B, ENNReal.ofReal (Real.exp (γ ^ 2 * g z z / 2))) ∧
    ∀ (U : Window) (J : Set ℝ) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)), FlatEdge U J → Cont2 g (points U ∪ onLine J) →
      IsGaussField U (edgeKer g) μ → LocGFFEdge U J μ → ∀ B ⊆ J, MeasurableSet B →
        ∫⁻ h, edgeLen γ J h B ∂μ = ∫⁻ x in B, ENNReal.ofReal (Real.exp ((γ / 2) ^ 2 * g x x / 2)) := by
  intro γ hγ
  refine ⟨fun U g μ hg H hl B hB hBm => ?_, fun U J g μ hJ hg H hl B hB hBm => ?_⟩
  · have hc : ContinuousOn (fun z => g z z) (points U) :=
      ContinuousOn.comp (g := fun p : ℂ × ℂ => g p.1 p.2) hg (f := fun z => (z, z)) (by fun_prop) fun z hz => ⟨hz, hz⟩
    exact (kit_area hγ hg H).mean_eq dens_area_meas dens_area_nonneg ((continuousOn_const.mul hc).div_const 2).rexp
      (lim_area ((S03A2.area_class hγ U μ hl).mono fun h H => H.self)) ((S03A2M.choice_borel γ).1 U).1.aemeasurable hB hBm
  · have hc : ContinuousOn (fun x : ℝ => g x x) J :=
      ContinuousOn.comp (g := fun p : ℂ × ℂ => g p.1 p.2) hg (f := fun x : ℝ => ((x : ℂ), (x : ℂ))) (by fun_prop)
        fun x hx => ⟨Or.inr (mem_image_of_mem _ hx), Or.inr (mem_image_of_mem _ hx)⟩
    exact (kit_edge hγ hJ hg H).mean_eq dens_edge_meas dens_edge_nonneg ((continuousOn_const.mul hc).div_const 2).rexp
      (lim_edge ((S03A2.edge_class hγ U J μ hJ hl).mono fun h H => H.self)) ((S03A2M.choice_borel γ).2 U J hJ).1.aemeasurable hB hBm

/-- **A5, no atoms and full support** (05-field 203, 288-297), for every field which is locally a GFF plus a continuous function. -/
theorem diffuse_support : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2),
    (∀ (U : Window) (μ : Measure (Fld U)), LocGFF U μ → ∀ᵐ h ∂μ, diffuseSupport (points U) (qArea γ h)) ∧
    ∀ (U : Window) (J : Set ℝ) (μ : Measure (Fld U)), FlatEdge U J → LocGFFEdge U J μ → ∀ᵐ h ∂μ, diffuseSupport J (edgeLen γ J h) := by
  intro γ hγ
  constructor
  · intro U μ hμ
    have hc := S03A2.area_class hγ U μ hμ
    obtain ⟨z, r, hz, hcov, hd⟩ := hμ
    have hW : ∀ i, ballW (z i) (r i) ≤ U := fun i => Metric.ball_subset_closedBall.trans (hz i)
    have h1 : ∀ i, ∀ᵐ h ∂μ, GA γ (restrictField (ballW (z i) (r i)) h) := fun i =>
      ae_of_ae_map (Lib.N2_3R.measurable_restrictField (hW i)).aemeasurable (cell_area hγ (hd i))
    filter_upwards [ae_all_iff.2 h1, hc] with h hh hg
    have loc := fun i => (S03A2.area_local (hW i) hg.self).2
    have sub : ∀ i, ∀ B ⊆ points (ballW (z i) (r i)), qArea γ (restrictField (ballW (z i) (r i)) h) B = qArea γ h B := fun i B hB => by
      rw [loc i, Measure.restrict_eq_self _ hB]
    refine ⟨fun x => ?_, fun B hBU hBo ⟨x, hx⟩ => ?_⟩
    · by_cases hx : x ∈ points U
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
        rw [← sub i {x} (singleton_subset_iff.2 hi)]
        exact (hh i).2.1.noAtom (ballW (z i) (r i)).isOpen (TopologicalSpace.denseRange_denseSeq ℂ) hi
      · exact measure_mono_null (singleton_subset_iff.2 hx) hg.self.lim.1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (hBU hx))
      have h2 := (hh i).2.2 (B ∩ points (ballW (z i) (r i))) inter_subset_right (hBo.inter (ballW (z i) (r i)).isOpen) ⟨x, hx, hi⟩
      rw [sub i _ inter_subset_right] at h2
      exact h2.trans_le (measure_mono inter_subset_left)
  · intro U J μ hJ hμ
    have hc := S03A2.edge_class hγ U J μ hJ hμ
    obtain ⟨x₀, r, hW, hcov, hd⟩ := hμ
    have h1 : ∀ i, ∀ᵐ h ∂μ, GE γ (Ioo (x₀ i - r i) (x₀ i + r i)) (restrictField (halfBallW (x₀ i) (r i)) h) := fun i =>
      ae_of_ae_map (Lib.N2_3R.measurable_restrictField (hW i)).aemeasurable (cell_edge hγ (hd i))
    filter_upwards [ae_all_iff.2 h1, hc] with h hh hg
    -- the length on the part of the cell which lies in `J`
    have key : ∀ i, ∀ B ⊆ J ∩ Ioo (x₀ i - r i) (x₀ i + r i),
        edgeLen γ (Ioo (x₀ i - r i) (x₀ i + r i)) (restrictField (halfBallW (x₀ i) (r i)) h) B = edgeLen γ J h B := fun i B hB => by
      have hf := S03A2.flat_half (x₀ i) (r i)
      have hI : FlatEdge (halfBallW (x₀ i) (r i)) (J ∩ Ioo (x₀ i - r i) (x₀ i + r i)) := ⟨hJ.1.inter isOpen_Ioo, fun t ht => hf.2 t ht.2⟩
      have a1 := (S03A2.edge_local (hW i) hI inter_subset_left hg.self).2
      have a2 := (S03A2.edge_local le_rfl hI inter_subset_right (hh i).1).2
      rw [S03S2.rest_rest le_rfl (hW i) h] at a2
      have a3 := congrArg (fun m : Measure ℝ => m B) (a2.symm.trans a1)
      simp only [Measure.restrict_eq_self _ hB] at a3
      exact a3
    refine ⟨fun x => ?_, fun B hBJ hBo ⟨x, hx⟩ => ?_⟩
    · by_cases hx : x ∈ J
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
        rw [← key i {x} (singleton_subset_iff.2 ⟨hx, hi⟩)]
        exact (hh i).2.1.noAtom isOpen_Ioo (TopologicalSpace.denseRange_denseSeq ℝ) hi
      · exact measure_mono_null (singleton_subset_iff.2 hx) hg.self.lim.1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (hBJ hx))
      have h2 := (hh i).2.2 (B ∩ Ioo (x₀ i - r i) (x₀ i + r i)) inter_subset_right (hBo.inter isOpen_Ioo) ⟨x, hx, hi⟩
      rw [key i _ (inter_subset_inter_left _ hBJ)] at h2
      exact h2.trans_le (measure_mono inter_subset_left)

end MoT.S03A5
