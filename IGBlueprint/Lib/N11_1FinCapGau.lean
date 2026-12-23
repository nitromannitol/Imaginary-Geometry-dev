import IGBlueprint.Lib.N11_1FinCapMv
import IGBlueprint.Lib.N11_1FinCapEn
import IGBlueprint.Lib.N11_1FinCapWt
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N11_1FinObs

/-! # Node 11.1, `CapDensity`: the Gaussian part

The pairings of the field of a word with tests of a domain `D`, moved to the half-plane. Their limits, and
the splitting of the characteristic function when the remainder is orthogonal to the tests in `V`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace Function
open LQGMetric QuantumZipper QuantumZipper.K3
open InteractingSLE (upperHalfPlaneOpens)
open QuantumZipper.Thm11Asm (covVec)
open InteractingSLE.LocalSets
open IGBlueprint.Lib.N11_1FinDefs (Row slab)
open scoped RealInnerProductSpace ENNReal NNReal

namespace IGBlueprint.Lib.N11_1FinCap

open IGBlueprint

/-! ### The families of pairings -/

theorem reads_field : Reads (fun (φ : HTest) (h : HField) => h φ) where
  gen := rfl
  lin := fun J u => ⟨∑ i ∈ J, u i • i, fun x => by simp [map_sum]⟩

theorem reads_row (n : ℕ) : Reads (fun (c : Fin n → Test slab) (y : Row n) => ∑ i, y i (c i)) where
  gen := by
    classical
    refine le_antisymm ?_ ?_
    · refine iSup_le fun i => ?_
      show MeasurableSpace.comap (fun y : Row n => y i) (MeasurableSpace.comap
        (fun (h : Fld slab) (φ : Test slab) => h φ) MeasurableSpace.pi) ≤ _
      rw [MeasurableSpace.comap_comp]
      have e : ((fun (h : Fld slab) (φ : Test slab) => h φ) ∘ fun y : Row n => y i) =
          (fun (f : (Fin n → Test slab) → ℝ) (φ : Test slab) => f (Pi.single i φ)) ∘
            fun (y : Row n) (c : Fin n → Test slab) => ∑ i, y i (c i) := by
        funext y φ
        show y i φ = ∑ j, y j ((Pi.single i φ : Fin n → Test slab) j)
        rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero])
          (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
      rw [e, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (measurable_pi_iff.2 fun φ => measurable_pi_apply (Pi.single i φ)).comap_le
    · refine measurable_iff_comap_le.1 (measurable_pi_iff.2 fun c => ?_)
      exact Finset.measurable_sum _ fun i _ => (N25_2.measurable_eval (c i)).comp (measurable_pi_apply i)
  lin := fun J u => ⟨fun i => ∑ c ∈ J, u c • c i, fun y => by
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm⟩

/-! ### One domain -/

variable {D V : Set ℂ} {N : ℂ → ℂ} {k : ℝ} {w : Word}

/-- The chart of a domain of the half-plane. -/
structure Cht (D : Set ℂ) (N : ℂ → ℂ) : Prop where
  op : IsOpen D
  sub : D ⊆ IGBlueprint.H
  diff : DifferentiableOn ℂ N D
  inj : InjOn N D
  img : N '' D = IGBlueprint.H

theorem Cht.exists (h : Cht D N) {ρ : HTest} (hρ : tsupport ρ ⊆ D) : ∃ ρ', Mv N D ρ ρ' :=
  mv_exists h.op h.diff h.inj (fun _ hz => h.img ▸ mem_image_of_mem N hz) hρ

theorem isProb_field (w : Word) (k : ℝ) : IsProbabilityMeasure (w.field k) :=
  N25_2.isProbabilityMeasure_gffLaw N4_1.hWin_adm' (N4_1.locInt_mean' k w)

theorem gff_field (w : Word) (k : ℝ) : GFF (w.field k) id (w.mean k) :=
  N25_2.gff_gffLaw N4_1.hWin_adm' (N4_1.locInt_mean' k w)

theorem Cht.green (h : Cht D N) {ρ ρ' : HTest} (hm : Mv N D ρ ρ') :
    greenCov (points hWin) ρ' ρ' = ‖covVec D ρ‖ ^ 2 := by
  have h1 := hm.cov h.op h.diff h.inj hm
  rw [h.img, zeroGFFTestCov_eq_inner_covVec h.op h.sub, real_inner_self_eq_norm_sq] at h1
  exact h1

/-- The characteristic function of one pairing. -/
theorem Cht.char (h : Cht D N) {ρ ρ' : HTest} (hm : Mv N D ρ ρ') :
    ∫ u, Complex.exp (Complex.I * ((u ρ' : ℝ) : ℂ)) ∂w.field k =
      Complex.exp (Complex.I * ((∫ z, w.mean k z * ρ' z : ℝ) : ℂ)) *
        Complex.exp (-(‖covVec D ρ‖ ^ 2 / 2 : ℝ)) := by
  have h1 := N26_1Fin.gff_char N4_1.hWin_adm' (gff_field w k) ρ'
  simp only [N26_1Fin.cis_eq_exp, id] at h1
  have e : ∀ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) = Complex.exp (x * Complex.I) := fun x => by
    rw [mul_comm]
  simp_rw [e]
  rw [h1, h.green hm]
  unfold charGaussian
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The centered pairing. -/
def cen (w : Word) (k : ℝ) (ρ' : HTest) (u : HField) : ℝ := u ρ' - ∫ z, w.mean k z * ρ' z

theorem measurable_cen (ρ' : HTest) : Measurable (cen w k ρ') :=
  (N25_2.measurable_eval ρ').sub_const _

theorem int_mean (w : Word) (k : ℝ) (ρ' : HTest) : Integrable fun z => w.mean k z * ρ' z := by
  have h1 := (N4_1.mean_spec' k w).1
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun z => ?_)
    ρ'.hasCompactSupport.mul_left
  by_cases hz : z ∈ tsupport ρ'
  · exact (h1 z (ρ'.tsupport_subset hz)).1.continuousAt.mul ρ'.contDiff.continuous.continuousAt
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with v hv
    rw [hv, Pi.zero_apply, mul_zero]

theorem cen_sub (ρ ρ' : HTest) (u : HField) : cen w k (ρ - ρ') u = cen w k ρ u - cen w k ρ' u := by
  have h1 : ∫ z, w.mean k z * (ρ - ρ') z = (∫ z, w.mean k z * ρ z) - ∫ z, w.mean k z * ρ' z := by
    rw [← integral_sub (int_mean w k ρ) (int_mean w k ρ')]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show _ * (ρ z - ρ' z) = _
    ring
  rw [cen, cen, cen, h1, map_sub]
  ring

theorem Cht.law (h : Cht D N) {ρ ρ' : HTest} (hm : Mv N D ρ ρ') :
    (w.field k).map (cen w k ρ') = gaussianReal 0 (‖covVec D ρ‖ ^ 2).toNNReal := by
  have h1 := N26_1Fin.gff_law (gff_field w k) ρ'
  rw [h.green hm] at h1
  have e : cen w k ρ' = (fun x => x + -∫ z, w.mean k z * ρ' z) ∘ fun u : HField => u ρ' := by
    funext u; simp [cen, sub_eq_add_neg]
  rw [e, ← Measure.map_map (measurable_add_const _) (N25_2.measurable_eval ρ')]
  have h2 : (w.field k).map (fun u : HField => u ρ') = gaussianReal (∫ z, w.mean k z * ρ' z)
    (‖covVec D ρ‖ ^ 2).toNNReal := h1
  rw [h2, gaussianReal_map_add_const, add_neg_cancel]

theorem Cht.memLp (h : Cht D N) {ρ ρ' : HTest} (hm : Mv N D ρ ρ') :
    MemLp (cen w k ρ') 2 (w.field k) := by
  have h1 : MemLp id 2 ((w.field k).map (cen w k ρ')) := by
    rw [h.law hm]; exact memLp_id_gaussianReal 2
  exact h1.comp_of_map (measurable_cen ρ').aemeasurable

theorem Cht.norm (h : Cht D N) {ρ ρ' : HTest} (hm : Mv N D ρ ρ') :
    ‖(h.memLp (w := w) (k := k) hm).toLp‖ = ‖covVec D ρ‖ := by
  have h2 : ∫ u, cen w k ρ' u ^ 2 ∂w.field k = ‖covVec D ρ‖ ^ 2 := by
    have h3 := integral_map (μ := w.field k) (measurable_cen (w := w) (k := k) ρ').aemeasurable
      (f := fun x : ℝ => x ^ 2) (by fun_prop)
    rw [← h3, h.law hm]
    have h4 := variance_id_gaussianReal (μ := 0) (v := (‖covVec D ρ‖ ^ 2).toNNReal)
    rw [variance_eq_integral (by fun_prop)] at h4
    simp only [id, integral_id_gaussianReal, sub_zero] at h4
    rw [h4, Real.coe_toNNReal _ (sq_nonneg _)]
  have h5 : ‖(h.memLp (w := w) (k := k) hm).toLp‖ ^ 2 = ‖covVec D ρ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← h2]
    refine integral_congr_ae ?_
    filter_upwards [(h.memLp (w := w) (k := k) hm).coeFn_toLp] with u hu
    rw [hu, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h5

/-- The pairings with a convergent sequence of vectors converge. -/
theorem Cht.lim (h : Cht D N) {ρ ρ' : ℕ → HTest} (hm : ∀ m, Mv N D (ρ m) (ρ' m)) {r : GradSpace D}
    (hr : Tendsto (fun m => covVec D (ρ m)) atTop (𝓝 r)) :
    ∃ Z : HField → ℝ, Measurable Z ∧ TendstoInMeasure (w.field k) (fun m => cen w k (ρ' m)) atTop Z := by
  have := isProb_field w k
  set L : ℕ → Lp ℝ 2 (w.field k) := fun m => (h.memLp (w := w) (k := k) (hm m)).toLp with hL
  have h1 : ∀ m l, dist (L m) (L l) = dist (covVec D (ρ m)) (covVec D (ρ l)) := fun m l => by
    rw [dist_eq_norm, dist_eq_norm, ← covVec_sub h.op h.sub, ← h.norm (w := w) (k := k) ((hm m).sub (hm l)),
      hL, ← MemLp.toLp_sub]
    congr 1
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun u => ?_)
    rw [cen_sub, Pi.sub_apply]
  have h2 : CauchySeq L := by
    have h3 := hr.cauchySeq
    rw [Metric.cauchySeq_iff] at h3 ⊢
    simpa only [h1] using h3
  obtain ⟨Z, hZ⟩ := cauchySeq_tendsto_of_complete h2
  refine ⟨Z, (Lp.stronglyMeasurable Z).measurable, ?_⟩
  refine (tendstoInMeasure_of_tendsto_Lp hZ).congr' (Eventually.of_forall fun m => ?_) EventuallyEq.rfl
  exact (h.memLp (w := w) (k := k) (hm m)).coeFn_toLp

/-- The characteristic function splits in the limit. -/
theorem Cht.split (h : Cht D N) {ρ ρ' : ℕ → HTest} (hm : ∀ m, Mv N D (ρ m) (ρ' m)) {r : GradSpace D}
    (hr : Tendsto (fun m => covVec D (ρ m)) atTop (𝓝 r)) {ψ ψ' : HTest} (hψ : Mv N D ψ ψ')
    (h0 : ⟪r, covVec D ψ⟫ = 0) (s β : ℝ) :
    Tendsto (fun m => ∫ u, Complex.exp (Complex.I * ((s * cen w k (ρ' m) u + (u ψ' + β) : ℝ) : ℂ))
      ∂w.field k) atTop (𝓝 (Complex.exp (-(s ^ 2 * ‖r‖ ^ 2 / 2 : ℝ)) *
        ∫ u, Complex.exp (Complex.I * ((u ψ' + β : ℝ) : ℂ)) ∂w.field k)) := by
  set c : ℝ := ∫ z, w.mean k z * ψ' z with hc
  have h1 : ∀ m, ∫ u, Complex.exp (Complex.I * ((s * cen w k (ρ' m) u + (u ψ' + β) : ℝ) : ℂ)) ∂w.field k =
      Complex.exp (Complex.I * ((c + β : ℝ) : ℂ)) *
        Complex.exp (-(‖s • covVec D (ρ m) + covVec D ψ‖ ^ 2 / 2 : ℝ)) := fun m => by
    have hM := (hm m).comb hψ s
    have h2 := h.char (w := w) (k := k) hM
    have h3 : ∫ z, w.mean k z * (s • ρ' m + ψ') z = s * (∫ z, w.mean k z * ρ' m z) + c := by
      rw [hc, ← integral_const_mul, ← integral_add ((int_mean w k _).const_mul s) (int_mean w k _)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show _ * (s * ρ' m z + ψ' z) = _
      ring
    rw [h3, covVec_add h.op h.sub, covVec_smul h.op h.sub] at h2
    have h4 : ∀ u : HField, Complex.exp (Complex.I * ((s * cen w k (ρ' m) u + (u ψ' + β) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((β - s * ∫ z, w.mean k z * ρ' m z : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((u (s • ρ' m + ψ') : ℝ) : ℂ)) := fun u => by
      rw [← Complex.exp_add, map_add, map_smul, cen, smul_eq_mul]
      congr 1
      push_cast
      ring
    simp_rw [h4]
    rw [integral_const_mul, h2, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [h1]
  have h5 : ∫ u, Complex.exp (Complex.I * ((u ψ' + β : ℝ) : ℂ)) ∂w.field k =
      Complex.exp (Complex.I * ((c + β : ℝ) : ℂ)) * Complex.exp (-(‖covVec D ψ‖ ^ 2 / 2 : ℝ)) := by
    have h6 : ∀ u : HField, Complex.exp (Complex.I * ((u ψ' + β : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((β : ℝ) : ℂ)) * Complex.exp (Complex.I * ((u ψ' : ℝ) : ℂ)) := fun u => by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [h6]
    rw [integral_const_mul, h.char hψ, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h7 : ‖s • r + covVec D ψ‖ ^ 2 = s ^ 2 * ‖r‖ ^ 2 + ‖covVec D ψ‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, h0, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h8 : Tendsto (fun m => Complex.exp (Complex.I * ((c + β : ℝ) : ℂ)) *
      Complex.exp (-(‖s • covVec D (ρ m) + covVec D ψ‖ ^ 2 / 2 : ℝ))) atTop
      (𝓝 (Complex.exp (Complex.I * ((c + β : ℝ) : ℂ)) *
        Complex.exp (-(‖s • r + covVec D ψ‖ ^ 2 / 2 : ℝ)))) := by
    have h9 : Continuous fun x : GradSpace D => Complex.exp (Complex.I * ((c + β : ℝ) : ℂ)) *
        Complex.exp (-(‖s • x + covVec D ψ‖ ^ 2 / 2 : ℝ)) := by fun_prop
    exact (h9.tendsto r).comp hr
  convert h8 using 2
  rw [h5, h7, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

end IGBlueprint.Lib.N11_1FinCap
