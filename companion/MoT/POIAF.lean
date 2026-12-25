import MoT.POIAE

/-!
# Mecke's formula

For `D` of finite intensity and `G ≥ 0`, `E N(D) G(N) = ∫_D E G(N + δ_x) M(dx)`: both sides are finite measures in `G` with the same Laplace
functional, by the tilt and the first moment. Then rectangles, then sums over a partition.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.POIA

variable {Ω S : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S] {N : Ω → Measure S} {M : Measure S} {P : Measure Ω}

theorem measurable_add_pt : Measurable fun p : S × Measure S => p.2 + Measure.dirac p.1 := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [Measure.add_apply]
  exact ((Measure.measurable_coe hA).comp measurable_snd).add ((Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp measurable_fst))

/-- `E N(D) e^{-N(f)} = ∫_D E e^{-N(f)-f(x)} M(dx)`. -/
theorem mecke_exp [SigmaFinite M] (h : IsPoisson N M P) {D : Set S} (hD : MeasurableSet D) (hM : M D ≠ ⊤) {f : S → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω, N ω D * nexp (∫⁻ x, f x ∂N ω) ∂P = (∫⁻ x in D, nexp (f x) ∂M) * ∫⁻ ω, nexp (∫⁻ x, f x ∂N ω) ∂P := by
  have hd : AEMeasurable (fun ω => nexp (∫⁻ x, f x ∂N ω)) P := measurable_nexp.comp_aemeasurable (aemeasurable_int h hf)
  have hND := (h.law D hD hM).aemeasurable
  set Z := ∫⁻ ω, nexp (∫⁻ x, f x ∂N ω) ∂P with hZ
  by_cases hfin : ∫⁻ x, (1 - nexp (f x)) ∂M = ⊤
  · have hZ0 : Z = 0 := by rw [hZ, lap h hf, hfin, nexp_top]
    have h0 := (lintegral_eq_zero_iff' hd).1 (hZ.symm.trans hZ0)
    rw [hZ0, mul_zero, lintegral_congr_ae (g := fun _ => 0)]
    · simp
    · filter_upwards [h0] with ω hω
      simp only [Pi.zero_apply] at hω
      rw [hω, mul_zero]
  · have hZ0 : Z ≠ 0 := by
      rw [hZ, lap h hf]
      exact fun h0 => hfin (nexp_eq_zero.1 h0)
    have hZt : Z ≠ ⊤ := by
      rw [hZ, lap h hf]
      exact nexp_ne_top _
    have ht := tilt h hf hfin
    have hDf : (M.withDensity fun x => nexp (f x)) D = ∫⁻ x in D, nexp (f x) ∂M := withDensity_apply _ hD
    have hDt : (M.withDensity fun x => nexp (f x)) D ≠ ⊤ := by
      rw [hDf]
      refine ne_top_of_le_ne_top hM ?_
      simpa using lintegral_mono (μ := M.restrict D) fun x => nexp_le_one (f x)
    have h1 := mean_set ht hD hDt
    rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul₀ hd hND, hDf, smul_eq_mul, ← hZ] at h1
    rw [← h1]
    have h2 : ∫⁻ ω, N ω D * nexp (∫⁻ x, f x ∂N ω) ∂P = ∫⁻ ω, ((fun ω => nexp (∫⁻ x, f x ∂N ω)) * fun ω => N ω D) ω ∂P :=
      lintegral_congr fun ω => mul_comm _ _
    rw [h2, mul_right_comm, ENNReal.inv_mul_cancel hZ0 hZt, one_mul]

/-- `E N(D) G(N) = ∫_D E G(N + δ_x) M(dx)`. -/
theorem mecke_rect [SigmaFinite M] (h : IsPoisson N M P) (hN : AEMeasurable N P) {D : Set S} (hD : MeasurableSet D) (hM : M D ≠ ⊤)
    {G : Measure S → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, N ω D * G (N ω) ∂P = ∫⁻ x in D, ∫⁻ ω, G (N ω + Measure.dirac x) ∂P ∂M := by
  have := prob h
  have hND := (h.law D hD hM).aemeasurable
  have : IsFiniteMeasure (M.restrict D) := ⟨by rw [Measure.restrict_apply_univ]; exact hM.lt_top⟩
  have : IsFiniteMeasure (P.withDensity fun ω => N ω D) :=
    isFiniteMeasure_withDensity (by rw [mean_set h hD hM]; exact hM)
  have hac : AEMeasurable N (P.withDensity fun ω => N ω D) := hN.mono_ac (withDensity_absolutelyContinuous _ _)
  have hadd : AEMeasurable (fun p : S × Ω => N p.2 + Measure.dirac p.1) ((M.restrict D).prod P) :=
    measurable_add_pt.comp_aemeasurable (measurable_fst.aemeasurable.prodMk hN.comp_snd)
  have := Measure.isFiniteMeasure_map (P.withDensity fun ω => N ω D) N
  have := Measure.isFiniteMeasure_map ((M.restrict D).prod P) fun p : S × Ω => N p.2 + Measure.dirac p.1
  have hL : ∀ {G : Measure S → ℝ≥0∞}, Measurable G → ∫⁻ n, G n ∂(P.withDensity fun ω => N ω D).map N = ∫⁻ ω, N ω D * G (N ω) ∂P := by
    intro G hG
    have hGN : AEMeasurable (fun ω => G (N ω)) P := hG.comp_aemeasurable hN
    rw [lintegral_map' hG.aemeasurable hac, lintegral_withDensity_eq_lintegral_mul₀ hND hGN]
    rfl
  have hR : ∀ {G : Measure S → ℝ≥0∞}, Measurable G → ∫⁻ n, G n ∂((M.restrict D).prod P).map (fun p => N p.2 + Measure.dirac p.1) =
      ∫⁻ x in D, ∫⁻ ω, G (N ω + Measure.dirac x) ∂P ∂M := by
    intro G hG
    have hGa : AEMeasurable (fun p : S × Ω => G (N p.2 + Measure.dirac p.1)) ((M.restrict D).prod P) := hG.comp_aemeasurable hadd
    rw [lintegral_map' hG.aemeasurable hadd, lintegral_prod _ hGa]
  have key : (P.withDensity fun ω => N ω D).map N = ((M.restrict D).prod P).map fun p : S × Ω => N p.2 + Measure.dirac p.1 := by
    refine ext_measure fun f hf => ?_
    rw [hL (measurable_nexp_int hf), hR (measurable_nexp_int hf), mecke_exp h hD hM hf]
    have hd : AEMeasurable (fun ω => nexp (∫⁻ x, f x ∂N ω)) P := measurable_nexp.comp_aemeasurable (aemeasurable_int h hf)
    simp_rw [lintegral_add_measure, lintegral_dirac' _ hf, nexp_add]
    simp_rw [lintegral_mul_const'' _ hd]
    rw [lintegral_const_mul _ (f := fun x => nexp (f x)) (measurable_nexp.comp hf), mul_comm]
  rw [← hL hG, ← hR hG, key]

/-- The normalized restriction to `B`, a sub-Markov kernel on the space of measures. -/
def nrm (B : Set S) (hB : MeasurableSet B) : Kernel (Measure S) S where
  toFun n := (n B)⁻¹ • n.restrict B
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA]
    exact (Measure.measurable_coe hB).inv.mul (Measure.measurable_coe (hA.inter hB))

theorem nrm_apply {B : Set S} (hB : MeasurableSet B) (n : Measure S) : nrm B hB n = (n B)⁻¹ • n.restrict B := rfl

instance {B : Set S} (hB : MeasurableSet B) : IsFiniteKernel (nrm B hB) := by
  refine ⟨⟨1, ENNReal.one_lt_top, fun n => ?_⟩⟩
  rw [nrm_apply, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_le_one _

theorem lintegral_nrm {B : Set S} (hB : MeasurableSet B) {n : Measure S} (hn : n B ≠ ⊤) (u : S → ℝ≥0∞) :
    n B * ∫⁻ x, u x ∂nrm B hB n = ∫⁻ x in B, u x ∂n := by
  rw [nrm_apply, lintegral_smul_measure, smul_eq_mul]
  by_cases h0 : n B = 0
  · rw [h0, zero_mul, Measure.restrict_eq_zero.2 h0, lintegral_zero_measure]
  · rw [← mul_assoc, ENNReal.mul_inv_cancel h0 hn, one_mul]

/-- `n ↦ n(B) ∫ F(x,n) κ(n,dx)`, equal to `∫_B F(x,n) n(dx)` for finite `n(B)`, is measurable. -/
theorem measurable_nrm {B : Set S} (hB : MeasurableSet B) {F : S → Measure S → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    Measurable fun n : Measure S => n B * ∫⁻ x, F x n ∂nrm B hB n :=
  (Measure.measurable_coe hB).mul (Measurable.lintegral_kernel_prod_right' (κ := nrm B hB)
    (f := fun p : Measure S × S => F p.2 p.1) (hF.comp measurable_swap))

/-- Mecke's formula with `x` in a set of finite intensity. -/
theorem mecke_fin [SigmaFinite M] (h : IsPoisson N M P) (hN : AEMeasurable N P) {B : Set S} (hB : MeasurableSet B) (hM : M B ≠ ⊤)
    {F : S → Measure S → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ ω, ∫⁻ x in B, F x (N ω) ∂N ω ∂P = ∫⁻ x in B, ∫⁻ ω, F x (N ω + Measure.dirac x) ∂P ∂M := by
  have := prob h
  have hfinB : ∀ᵐ ω ∂P, N ω B ≠ ⊤ := by
    filter_upwards [natCast_aux h hB hM] with ω ⟨k, hk⟩
    rw [hk]
    exact ENNReal.natCast_ne_top k
  let L := P.map N
  have hLB : ∫⁻ n, n B ∂L = M B := by
    rw [lintegral_map' (Measure.measurable_coe hB).aemeasurable hN, mean_set h hB hM]
  have : IsProbabilityMeasure L := (Measure.isProbabilityMeasure_map_iff hN).2 inferInstance
  have : IsFiniteMeasure (L.withDensity fun n => n B) := isFiniteMeasure_withDensity (by rw [hLB]; exact hM)
  have : IsFiniteMeasure (M.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hM.lt_top⟩
  let μ₁ : Measure (S × Measure S) := ((L.withDensity fun n => n B) ⊗ₘ nrm B hB).map Prod.swap
  have hadd : AEMeasurable (fun p : S × Ω => (p.1, N p.2 + Measure.dirac p.1)) ((M.restrict B).prod P) :=
    measurable_fst.aemeasurable.prodMk (measurable_add_pt.comp_aemeasurable (measurable_fst.aemeasurable.prodMk hN.comp_snd))
  let μ₂ : Measure (S × Measure S) := ((M.restrict B).prod P).map fun p => (p.1, N p.2 + Measure.dirac p.1)
  have : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure μ₂ := Measure.isFiniteMeasure_map _ _
  have h1 : ∀ {F : S → Measure S → ℝ≥0∞}, Measurable (Function.uncurry F) →
      ∫⁻ p, Function.uncurry F p ∂μ₁ = ∫⁻ ω, ∫⁻ x in B, F x (N ω) ∂N ω ∂P := by
    intro F hF
    have hm : Measurable fun n : Measure S => ∫⁻ x, F x n ∂nrm B hB n :=
      Measurable.lintegral_kernel_prod_right' (κ := nrm B hB) (f := fun p : Measure S × S => F p.2 p.1) (hF.comp measurable_swap)
    rw [lintegral_map hF measurable_swap, Measure.lintegral_compProd (f := fun p => Function.uncurry F p.swap) (hF.comp measurable_swap)]
    change ∫⁻ n, ∫⁻ x, F x n ∂nrm B hB n ∂(L.withDensity fun n => n B) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_coe hB) (g := fun n => ∫⁻ x, F x n ∂nrm B hB n) hm]
    simp only [Pi.mul_apply]
    rw [lintegral_map' (measurable_nrm hB hF).aemeasurable hN]
    refine lintegral_congr_ae ?_
    filter_upwards [hfinB] with ω hω
    exact lintegral_nrm hB hω _
  have h2 : ∀ {F : S → Measure S → ℝ≥0∞}, Measurable (Function.uncurry F) →
      ∫⁻ p, Function.uncurry F p ∂μ₂ = ∫⁻ x in B, ∫⁻ ω, F x (N ω + Measure.dirac x) ∂P ∂M := by
    intro F hF
    have hFa : AEMeasurable (fun p : S × Ω => F p.1 (N p.2 + Measure.dirac p.1)) ((M.restrict B).prod P) := hF.comp_aemeasurable hadd
    rw [lintegral_map' hF.aemeasurable hadd]
    exact lintegral_prod _ hFa
  have key : μ₁ = μ₂ := by
    refine Measure.ext_prod fun {C E} hC hE => ?_
    have hCE : Measurable (Function.uncurry fun (x : S) (n : Measure S) => C.indicator (1 : S → ℝ≥0∞) x * E.indicator 1 n) :=
      ((measurable_one.indicator hC).comp measurable_fst).mul ((measurable_one.indicator hE).comp measurable_snd)
    have hind : ∀ p : S × Measure S, (C ×ˢ E).indicator (1 : S × Measure S → ℝ≥0∞) p =
        Function.uncurry (fun (x : S) (n : Measure S) => C.indicator (1 : S → ℝ≥0∞) x * E.indicator 1 n) p := by
      rintro ⟨x, n⟩
      by_cases hx : x ∈ C <;> by_cases hn : n ∈ E <;> simp [hx, hn]
    rw [← lintegral_indicator_one (hC.prod hE), ← lintegral_indicator_one (hC.prod hE)]
    simp_rw [hind]
    rw [h1 hCE, h2 hCE]
    have h3 := mecke_rect h hN (hC.inter hB) (ne_top_of_le_ne_top hM (measure_mono inter_subset_right))
      (G := E.indicator 1) (measurable_one.indicator hE)
    have h4 : ∀ ω, ∫⁻ x in B, C.indicator 1 x * E.indicator 1 (N ω) ∂N ω = N ω (C ∩ B) * E.indicator 1 (N ω) := fun ω => by
      rw [lintegral_mul_const _ (measurable_one.indicator hC), lintegral_indicator_one hC, Measure.restrict_apply hC]
    simp_rw [h4]
    have h5 : ∀ x, ∫⁻ ω, C.indicator (1 : S → ℝ≥0∞) x * E.indicator 1 (N ω + Measure.dirac x) ∂P =
        C.indicator (fun x => ∫⁻ ω, E.indicator 1 (N ω + Measure.dirac x) ∂P) x := by
      intro x
      by_cases hx : x ∈ C <;> simp [hx]
    simp_rw [h5]
    rw [h3, lintegral_indicator hC, Measure.restrict_restrict hC]
  rw [← h1 hF, ← h2 hF, key]

/-- A partition of `S` into sets of finite intensity. -/
abbrev bl (M : Measure S) [SigmaFinite M] (j : ℕ) : Set S := disjointed (spanningSets M) j

theorem measurableSet_bl [SigmaFinite M] (j : ℕ) : MeasurableSet (bl M j) := .disjointed (measurableSet_spanningSets M) j

theorem bl_ne_top [SigmaFinite M] (j : ℕ) : M (bl M j) ≠ ⊤ :=
  ne_top_of_le_ne_top (measure_spanningSets_lt_top M j).ne (measure_mono (disjointed_subset _ j))

theorem lintegral_bl [SigmaFinite M] (ν : Measure S) (u : S → ℝ≥0∞) : ∫⁻ x, u x ∂ν = ∑' j, ∫⁻ x in bl M j, u x ∂ν := by
  rw [← lintegral_iUnion measurableSet_bl (disjoint_disjointed _), iUnion_disjointed, iUnion_spanningSets, Measure.restrict_univ]

/-- Mecke's formula, with the point added. -/
theorem mecke_add [SigmaFinite M] (h : IsPoisson N M P) (hN : AEMeasurable N P) {F : S → Measure S → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ ω, ∫⁻ x, F x (N ω) ∂N ω ∂P = ∫⁻ x, ∫⁻ ω, F x (N ω + Measure.dirac x) ∂P ∂M := by
  rw [lintegral_bl (M := M) M]
  simp_rw [← mecke_fin h hN (measurableSet_bl (M := M) _) (bl_ne_top _) hF]
  rw [← lintegral_tsum]
  · exact lintegral_congr fun ω => lintegral_bl (M := M) (N ω) _
  · intro j
    refine ((measurable_nrm (measurableSet_bl (M := M) j) hF).comp_aemeasurable hN).congr ?_
    filter_upwards [natCast_aux h (measurableSet_bl (M := M) j) (bl_ne_top j)] with ω ⟨k, hk⟩
    exact lintegral_nrm _ (by rw [hk]; exact ENNReal.natCast_ne_top k) _

/-! ## The form with the point removed -/

section Sub

open scoped Classical

variable [MeasurableSpace.CountablyGenerated S] [MeasurableSpace.SeparatesPoints S]

theorem measurableSet_diag : MeasurableSet {p : S × S | p.1 = p.2} := by
  have h1 : {p : S × S | p.1 = p.2} = ⋂ i, {p : S × S | MeasurableSpace.mapNatBool S p.1 i = MeasurableSpace.mapNatBool S p.2 i} := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i => by rw [h], fun h => MeasurableSpace.injective_mapNatBool S (funext h)⟩
  rw [h1]
  have hm : ∀ i, Measurable fun x : S => MeasurableSpace.mapNatBool S x i := fun i =>
    (measurable_pi_apply i).comp (MeasurableSpace.measurable_mapNatBool S)
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun ((hm i).comp measurable_fst) ((hm i).comp measurable_snd)

/-- The pairs `(x,n)` such that `n` has an atom of mass at least one at `x`, and finite mass on the piece of `x`. -/
def atomSet (M : Measure S) [SigmaFinite M] : Set (S × Measure S) :=
  ⋃ j, {p | p.1 ∈ bl M j ∧ p.2 (bl M j) < ⊤ ∧ 1 ≤ p.2 (bl M j) * ∫⁻ y, (if y = p.1 then 1 else 0) ∂nrm (bl M j) (measurableSet_bl j) p.2}

theorem measurableSet_atomSet [SigmaFinite M] : MeasurableSet (atomSet M) := by
  refine MeasurableSet.iUnion fun j => ?_
  have hB : Measurable fun p : S × Measure S => p.2 (bl M j) := (Measure.measurable_coe (measurableSet_bl j)).comp measurable_snd
  have hI : Measurable fun q : (S × Measure S) × S => (if q.2 = q.1.1 then 1 else 0 : ℝ≥0∞) :=
    Measurable.ite (measurableSet_diag.preimage (measurable_snd.prodMk (measurable_fst.comp measurable_fst))) measurable_const measurable_const
  have hK : Measurable fun p : S × Measure S => ∫⁻ y, (if y = p.1 then 1 else 0) ∂nrm (bl M j) (measurableSet_bl j) p.2 :=
    Measurable.lintegral_kernel_prod_right' (κ := (nrm (bl M j) (measurableSet_bl j)).comap Prod.snd measurable_snd) hI
  exact (measurable_fst (measurableSet_bl j)).inter
    ((measurableSet_lt hB measurable_const).inter (measurableSet_le measurable_const (hB.mul hK)))

theorem singleton_meas (x : S) : MeasurableSet ({x} : Set S) := by
  have h1 : ({x} : Set S) = (fun y => (y, x)) ⁻¹' {p : S × S | p.1 = p.2} := by
    ext y
    simp
  rw [h1]
  exact measurableSet_diag.preimage (measurable_id.prodMk measurable_const)

theorem atom_eq [SigmaFinite M] {j : ℕ} {n : Measure S} {x : S} (hx : x ∈ bl M j) (hn : n (bl M j) < ⊤) :
    n (bl M j) * ∫⁻ y, (if y = x then 1 else 0) ∂nrm (bl M j) (measurableSet_bl j) n = n {x} := by
  rw [lintegral_nrm _ hn.ne]
  have h1 : ∀ y, (if y = x then 1 else 0 : ℝ≥0∞) = ({x} : Set S).indicator 1 y := fun y => by
    by_cases h : y = x <;> simp [h]
  simp_rw [h1]
  rw [lintegral_indicator_one (singleton_meas x), Measure.restrict_apply (singleton_meas x),
    inter_eq_left.2 (singleton_subset_iff.2 hx)]

theorem dirac_le_of_mem [SigmaFinite M] {p : S × Measure S} (hp : p ∈ atomSet M) : Measure.dirac p.1 ≤ p.2 := by
  obtain ⟨j, hx, hn, h1⟩ := mem_iUnion.1 hp
  rw [atom_eq hx hn] at h1
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.dirac_apply' _ hA]
  by_cases hxA : p.1 ∈ A
  · simpa [hxA] using h1.trans (measure_mono (singleton_subset_iff.2 hxA))
  · simp [hxA]

/-- `n - δ_x` where `n` has an atom at `x`, a measurable map. -/
def rem (M : Measure S) [SigmaFinite M] (p : S × Measure S) : Measure S := if p ∈ atomSet M then p.2 - Measure.dirac p.1 else 0

theorem measurable_rem [SigmaFinite M] : Measurable (rem M) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have h1 : (fun p => rem M p A) = fun p => if p ∈ atomSet M then p.2 A - A.indicator 1 p.1 else 0 := by
    funext p
    by_cases hp : p ∈ atomSet M
    · simp only [rem, hp, ite_true]
      rw [Measure.sub_apply hA (dirac_le_of_mem hp), Measure.dirac_apply' _ hA]
    · simp [rem, hp]
  rw [h1]
  exact Measurable.ite measurableSet_atomSet (((Measure.measurable_coe hA).comp measurable_snd).sub
    ((measurable_one.indicator hA).comp measurable_fst)) measurable_const

/-- Mecke's formula, with the point removed. -/
theorem mecke_rem [SigmaFinite M] (h : IsPoisson N M P) {H : S → Measure S → ℝ≥0∞} (hH : Measurable (Function.uncurry H)) :
    ∫⁻ ω, ∫⁻ x, H x (N ω - Measure.dirac x) ∂N ω ∂P = ∫⁻ x, ∫⁻ ω, H x (N ω) ∂P ∂M := by
  have hN := aem h
  -- with the point added there is an atom
  have hgood : ∀ᵐ ω ∂P, ∀ x, (x, N ω + Measure.dirac x) ∈ atomSet M := by
    have h1 : ∀ᵐ ω ∂P, ∀ j, N ω (bl M j) < ⊤ := ae_all_iff.2 fun j => by
      filter_upwards [natCast_aux h (measurableSet_bl (M := M) j) (bl_ne_top j)] with ω ⟨k, hk⟩
      rw [hk]
      exact ENNReal.natCast_lt_top k
    filter_upwards [h1] with ω hω x
    have hx : x ∈ ⋃ j, bl M j := by
      rw [iUnion_disjointed, iUnion_spanningSets]
      trivial
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    have hfin : (N ω + Measure.dirac x) (bl M j) < ⊤ := by
      rw [Measure.add_apply]
      exact ENNReal.add_lt_top.2 ⟨hω j, measure_lt_top _ _⟩
    refine mem_iUnion.2 ⟨j, hj, hfin, ?_⟩
    rw [atom_eq hj hfin, Measure.add_apply, Measure.dirac_apply' _ (singleton_meas x)]
    simp
  -- hence almost every point of `N` is an atom of mass at least one
  have hatom : ∀ᵐ ω ∂P, ∀ᵐ x ∂N ω, (x, N ω) ∈ atomSet M := by
    have hF : Measurable (Function.uncurry fun (x : S) (n : Measure S) => (atomSet M)ᶜ.indicator (1 : S × Measure S → ℝ≥0∞) (x, n)) :=
      measurable_one.indicator measurableSet_atomSet.compl
    have h1 := mecke_add h hN hF
    have h2 : ∫⁻ x, ∫⁻ ω, (atomSet M)ᶜ.indicator (1 : S × Measure S → ℝ≥0∞) (x, N ω + Measure.dirac x) ∂P ∂M = 0 := by
      have h3 : ∀ x, ∫⁻ ω, (atomSet M)ᶜ.indicator (1 : S × Measure S → ℝ≥0∞) (x, N ω + Measure.dirac x) ∂P = 0 := fun x => by
        rw [lintegral_congr_ae (g := fun _ => 0), lintegral_zero]
        filter_upwards [hgood] with ω hω
        simp [hω x]
      simp [h3]
    have hsec : ∀ n : Measure S, MeasurableSet {x | (x, n) ∈ atomSet M} := fun n => measurableSet_atomSet.preimage measurable_prodMk_right
    have h4 : ∀ ω, ∫⁻ x, (atomSet M)ᶜ.indicator (1 : S × Measure S → ℝ≥0∞) (x, N ω) ∂N ω = N ω {x | (x, N ω) ∈ atomSet M}ᶜ := fun ω => by
      rw [← lintegral_indicator_one (hsec _).compl]
      rfl
    rw [h2] at h1
    simp_rw [h4] at h1
    have hm : AEMeasurable (fun ω => N ω {x | (x, N ω) ∈ atomSet M}ᶜ) P := by
      have h5 : ∀ j, AEMeasurable (fun ω => ∫⁻ x in bl M j, (atomSet M)ᶜ.indicator (1 : S × Measure S → ℝ≥0∞) (x, N ω) ∂N ω) P := by
        intro j
        refine ((measurable_nrm (measurableSet_bl (M := M) j) hF).comp_aemeasurable hN).congr ?_
        filter_upwards [natCast_aux h (measurableSet_bl (M := M) j) (bl_ne_top j)] with ω ⟨k, hk⟩
        exact lintegral_nrm _ (by rw [hk]; exact ENNReal.natCast_ne_top k) _
      have h6 : AEMeasurable (fun ω => ∑' j, ∫⁻ x in bl M j, (atomSet M)ᶜ.indicator (1 : S × Measure S → ℝ≥0∞) (x, N ω) ∂N ω) P :=
        AEMeasurable.tsum h5
      refine h6.congr (.of_forall fun ω => ?_)
      exact (lintegral_bl (M := M) (N ω) _).symm.trans (h4 ω)
    filter_upwards [(lintegral_eq_zero_iff' hm).1 h1] with ω hω
    exact hω
  have hF : Measurable (Function.uncurry fun (x : S) (n : Measure S) => H x (rem M (x, n))) :=
    hH.comp (measurable_fst.prodMk measurable_rem)
  have h1 := mecke_add h hN hF
  have h2 : ∫⁻ ω, ∫⁻ x, H x (N ω - Measure.dirac x) ∂N ω ∂P = ∫⁻ ω, ∫⁻ x, H x (rem M (x, N ω)) ∂N ω ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hatom] with ω hω
    refine lintegral_congr_ae ?_
    filter_upwards [hω] with x hx
    simp [rem, hx]
  rw [h2, h1]
  refine lintegral_congr fun x => lintegral_congr_ae ?_
  filter_upwards [hgood] with ω hω
  simp only [rem, hω x, ite_true]
  rw [Measure.add_sub_cancel]

end Sub

end MoT.POIA
