import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.SphereRiemann
import IGBlueprint.Lib.N2_2PTest
import InteractingSLE.Spec.Sobolev.GFFRegularity
import InteractingSLE.GFF.LocalSets.MarkedAvoidance
import InteractingSLE.GFF.LocalSets.IndepCharFun

/-! # Node 4.1, independence of the exterior Markov field (IG.tex 1491-1494)

Let `h₀ = h − m` be the centered field and `h₀ = G h₀ + M` its Markov decomposition along an
open `W ⊆ ℍ` (`G h₀` the zero-boundary field of `W`, `M` harmonic in `W`). The segment of a launch
lies, up to each announcing stop, in a compact set off `W`. Node 2.2 makes the coefficient
`h₀(−Δv/2π)` of a normalized test `v ∈ C_c^∞(W)` independent of the record up to the stops and of
the remainder `h − h₀(−Δv/2π) v`. This file turns that into the independence of `G h₀` from the
pair (record, `M`).

* `markovCompl_ae_rem`: `M(Ψ)` is a.s. a function of the remainder of one test `v ∈ C_c^∞(W)`.
  It is the `L²` limit of `h₀(Ψ − Δ̃f_n)`; the part of the coefficient direction is
  `∫ v (Ψ − Δ̃f_n) = ⟪covVec_W(−Δv/2π), covVec_W Ψ − ∇f_n⟫ → 0`.
* `setIntegral_exp_dir`: for every `u ∈ C_c^∞(W)`, `h₀(−Δu/2π)` is independent of
  (record, `M(Ψ)`), in characteristic-function form. Normalize `u`; if its energy vanishes the
  pairing is a.s. zero.
* `indep_markov_of_dir`: the passage to `G h₀` through `G h₀(Φ) = L²-lim h₀(Δ̃f_n)` (Leo's
  `exists_tendsto_integral_sq_of_isMarkovDecomposition`) and Leo's characteristic-functional
  criterion `indep_comap_sup_of_setIntegral_exp`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped RealInnerProductSpace

namespace IGBlueprint.Lib.N4_1

open IGBlueprint InteractingSLE InteractingSLE.LocalSets LQGMetric LQGMetric.MarkovZB
  QuantumZipper.K3 QuantumZipper.Thm11Asm IGBlueprint.Lib.N2_2Integrand

/-! ### Dirichlet tests -/

theorem dirTest_apply' (v : HTest) (z : ℂ) : dirTest v z = negLap v z := by
  rw [dirTest_eq_lapTest v le_rfl v.tsupport_subset, coe_lapTest le_rfl,
    negLap_eq (v.contDiff.of_le (by norm_cast))]
  rfl

theorem dirTest_smul' (s : ℝ) (u : HTest) : dirTest (s • u) = s • dirTest u := by
  ext z
  rw [dirTest_apply', smul_apply, dirTest_apply', negLap_eq ((s • u).contDiff.of_le (by norm_cast)),
    negLap_eq (u.contDiff.of_le (by norm_cast))]
  have e : ((s • u : HTest) : ℂ → ℝ) = s • (u : ℂ → ℝ) := rfl
  rw [e, InnerProductSpace.laplacian_smul s ((u.contDiff.of_le (by norm_cast)).contDiffAt),
    smul_eq_mul]
  ring

section Generic

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h : Ω → HField} {R : HField} {W : Opens ℂ} {G : HField → HField}

/-- The remainder of one test: `h − h₀(−Δv/2π) v`. -/
def remOne (R : HField) (v : HTest) (T : HField) : HField :=
  T - (T - R) (dirTest v) • regular hWin v

theorem measurable_remOne (R : HField) (v : HTest) : Measurable (remOne R v) := by
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  have e : (fun T : HField => remOne R v T φ) =
      fun T => T φ - (T - R) (dirTest v) * regular hWin v φ := by
    funext T
    simp only [remOne, sub_apply, smul_apply, smul_eq_mul]
  rw [e]
  exact (N25_2.measurable_eval φ).sub
    (((N25_2.measurable_eval _).comp (N25_2.measurable_sub_fld R)).mul_const _)

/-- **The harmonic part is a function of the remainder of one exterior test.** -/
theorem markovCompl_ae_rem (hhm : Measurable h)
    (hh : IsZeroBoundaryGFF hWin (fun ω => h ω - R) P) (hW : W ≤ hWin) (hG : Measurable G)
    (hd : GFF.IsMarkovDecomposition W hWin (fun ω => h ω - R) (fun ω => G (h ω - R)) P)
    {v : HTest} (hv : tsupport (v : ℂ → ℝ) ⊆ W) (Ψ : HTest) :
    ∃ g : Ω → ℝ, Measurable[MeasurableSpace.comap (fun ω => remOne R v (h ω)) inferInstance] g ∧
      (fun ω => markovCompl G (h ω - R) Ψ) =ᵐ[P] g := by
  have hWH : (W : Set ℂ) ⊆ QuantumZipper.H := hW
  obtain ⟨f, hf, hf2⟩ := exists_tendsto_integral_sq_of_isMarkovDecomposition hW hd Ψ
  set c : Ω → ℝ := fun ω => (h ω - R) (dirTest v) with hc
  set β : ℕ → ℝ := fun n => ∫ z, v z * (Ψ - lapTest W (f n)) z with hβ
  set F : ℕ → Ω → ℝ := fun n ω => (remOne R v (h ω) - R) (Ψ - lapTest W (f n)) with hF
  have hQm : Measurable fun ω => remOne R v (h ω) := (measurable_remOne R v).comp hhm
  have hFm : ∀ n, Measurable[MeasurableSpace.comap (fun ω => remOne R v (h ω)) inferInstance]
      (F n) := fun n =>
    ((N25_2.measurable_eval _).comp (N25_2.measurable_sub_fld R)).comp (comap_measurable _)
  have hid : ∀ n ω, markovCompl G (h ω - R) Ψ - F n ω =
      -(G (h ω - R) Ψ - (h ω - R) (lapTest W (f n))) + β n * c ω := by
    intro n ω
    have hreg : regular hWin v (Ψ - lapTest W (f n)) = β n := regular_test v _
    have e1 : F n ω = (h ω - R) (Ψ - lapTest W (f n)) -
        c ω * regular hWin v (Ψ - lapTest W (f n)) := by
      simp only [hF, remOne, hc]
      rw [sub_right_comm, sub_apply, smul_apply, smul_eq_mul]
    rw [e1, hreg]
    simp only [markovCompl, sub_apply, map_sub]
    ring
  have hcL : MemLp c 2 P := (hh.process.gaussian.hasGaussianLaw_eval (dirTest v)).memLp_two
  have hAL : ∀ n, MemLp (fun ω => G (h ω - R) Ψ - (h ω - R) (lapTest W (f n))) 2 P :=
    fun n => memLp_markov_sub_lapTest hW hd Ψ (f n)
  have hdL : ∀ n, MemLp (fun ω => markovCompl G (h ω - R) Ψ - F n ω) 2 P := fun n => by
    have e : (fun ω => markovCompl G (h ω - R) Ψ - F n ω) =
        fun ω => -(G (h ω - R) Ψ - (h ω - R) (lapTest W (f n))) + β n * c ω :=
      funext (hid n)
    rw [e]
    exact (hAL n).neg.add (hcL.const_mul (β n))
  have hβt : Tendsto β atTop (𝓝 0) := by
    have e : ∀ n, β n = ⟪covVec W (dirTest v), covVec W Ψ - gradFeat W (f n).1⟫ := fun n => by
      rw [← covVec_lapTest hW W.isOpen hWH subset_rfl (f n), ← covVec_sub W.isOpen hWH,
        inner_covVec_dirTest_left W.isOpen hWH hv]
    rw [show β = fun n => ⟪covVec W (dirTest v), covVec W Ψ - gradFeat W (f n).1⟫ from funext e]
    have h1 : Tendsto (fun n => covVec W Ψ - gradFeat W (f n).1) atTop
        (𝓝 (covVec W Ψ - covVec W Ψ)) := tendsto_const_nhds.sub hf
    rw [sub_self] at h1
    simpa using (tendsto_const_nhds (x := covVec W (dirTest v))).inner h1
  set K := ∫ ω, c ω ^ 2 ∂P
  have hbound : ∀ n, ∫ ω, (markovCompl G (h ω - R) Ψ - F n ω) ^ 2 ∂P ≤
      2 * ∫ ω, (G (h ω - R) Ψ - (h ω - R) (lapTest W (f n))) ^ 2 ∂P + 2 * β n ^ 2 * K := by
    intro n
    have i1 := (hAL n).integrable_sq
    have i2 := hcL.integrable_sq
    rw [← integral_const_mul, show 2 * β n ^ 2 * K = ∫ ω, 2 * β n ^ 2 * c ω ^ 2 ∂P by
      rw [integral_const_mul], ← integral_add (i1.const_mul 2) (i2.const_mul _)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
      ((i1.const_mul 2).add (i2.const_mul _)) (Eventually.of_forall fun ω => ?_)
    simp only
    rw [hid n ω]
    nlinarith [sq_nonneg ((G (h ω - R) Ψ - (h ω - R) (lapTest W (f n))) + β n * c ω)]
  have hlim : Tendsto (fun n => ∫ ω, (markovCompl G (h ω - R) Ψ - F n ω) ^ 2 ∂P) atTop
      (𝓝 0) := by
    have hr : Tendsto (fun n => 2 * ∫ ω, (G (h ω - R) Ψ - (h ω - R) (lapTest W (f n))) ^ 2 ∂P +
        2 * β n ^ 2 * K) atTop (𝓝 0) := by
      have := (hf2.const_mul 2).add (((hβt.pow 2).const_mul 2).mul_const K)
      simpa using this
    exact squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) hbound hr
  have hMm : Measurable fun ω => markovCompl G (h ω - R) Ψ :=
    (N25_2.measurable_eval Ψ).comp ((measurable_markovCompl hG).comp
      ((N25_2.measurable_sub_fld R).comp hhm))
  exact exists_measurable_ae_eq_of_tendsto_integral_sq hFm hQm.comap_le hMm.aestronglyMeasurable
    (fun n => (hdL n).integrable_sq) hlim

/-- The coefficient of a normalized exterior test is independent of the record `𝓜` and of the
remainder. -/
def DirIndep {Ω' : Type*} (𝓜 : MeasurableSpace Ω') [MeasurableSpace Ω'] (P : Measure Ω')
    (W : Opens ℂ) (h : Ω' → HField) (R : HField) : Prop :=
  ∀ v : HTest, tsupport (v : ℂ → ℝ) ⊆ W → dirPair (points hWin) v v = 1 →
    Indep (MeasurableSpace.comap (fun ω => (h ω - R) (dirTest v)) inferInstance)
      (𝓜 ⊔ MeasurableSpace.comap (fun ω => remOne R v (h ω)) inferInstance) P

end Generic

/-- **One exterior Dirichlet pairing is independent of (record, harmonic part)**. -/
theorem setIntegral_exp_dir {Ω : Type*} {𝓜 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {R : HField} {W : Opens ℂ}
    {G : HField → HField} (hhm : Measurable h)
    (hh : IsZeroBoundaryGFF hWin (fun ω => h ω - R) P) (hW : W ≤ hWin) (hG : Measurable G)
    (hd : GFF.IsMarkovDecomposition W hWin (fun ω => h ω - R) (fun ω => G (h ω - R)) P)
    (h𝓜 : 𝓜 ≤ mΩ) (hind : DirIndep 𝓜 P W h R)
    {u : HTest} (hu : tsupport (u : ℂ → ℝ) ⊆ W) (Ψ : HTest) {m : Set Ω}
    (hm : MeasurableSet[𝓜] m) :
    ∫ ω in m, Complex.exp (Complex.I * ((h ω - R) (dirTest u) : ℂ)) *
        Complex.exp (Complex.I * (markovCompl G (h ω - R) Ψ : ℂ)) ∂P =
      (∫ ω, Complex.exp (Complex.I * ((h ω - R) (dirTest u) : ℂ)) ∂P) *
        ∫ ω in m, Complex.exp (Complex.I * (markovCompl G (h ω - R) Ψ : ℂ)) ∂P := by
  have hWH : (W : Set ℂ) ⊆ QuantumZipper.H := hW
  have hmP : MeasurableSet m := h𝓜 m hm
  have hd0 : dirPair (points hWin) u u = ‖covVec W (dirTest u)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_covVec_dirTest W.isOpen hWH hu hu]
  by_cases hz : dirPair (points hWin) u u = 0
  · have hsq : ∫ ω, ((h ω - R) (dirTest u)) ^ 2 ∂P = 0 := by
      rw [Sobolev.integral_sq_eq_zeroGFFTestCov hh]
      rw [← hz, ← inner_covVec_dirTest QuantumZipper.isOpen_H subset_rfl (hu.trans hWH)
        (hu.trans hWH)]
      exact zeroGFFTestCov_eq_inner_covVec QuantumZipper.isOpen_H subset_rfl _ _
    have hint := (hh.process.gaussian.hasGaussianLaw_eval (dirTest u)).memLp_two.integrable_sq
    have h0 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hint).1 hsq
    have e1 : ∀ᵐ ω ∂P, Complex.exp (Complex.I * ((h ω - R) (dirTest u) : ℂ)) = 1 := by
      filter_upwards [h0] with ω hω
      have : (h ω - R) (dirTest u) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hω
      rw [this]
      simp
    rw [integral_congr_ae e1, integral_congr_ae (ae_restrict_of_ae (e1.mono fun ω hω => by
      rw [hω, one_mul]))]
    simp
  · have hpos : 0 < dirPair (points hWin) u u :=
      lt_of_le_of_ne (by rw [hd0]; positivity) (Ne.symm hz)
    set s := Real.sqrt (dirPair (points hWin) u u) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 hpos
    set v : HTest := s⁻¹ • u with hvdef
    have hdir : dirTest u = s • dirTest v := by
      rw [hvdef, dirTest_smul', smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
    have hvW : tsupport (v : ℂ → ℝ) ⊆ W :=
      (tsupport_smul_subset_right (fun _ => s⁻¹) (u : ℂ → ℝ)).trans hu
    have hv1 : dirPair (points hWin) v v = 1 := by
      have hcv : covVec W ⇑(s⁻¹ • dirTest u) = s⁻¹ • covVec W ⇑(dirTest u) := by
        have := covVec_smul_add W.isOpen hWH s⁻¹ (dirTest u) 0
        rwa [add_zero, covVec_zero _ W.isOpen hWH, add_zero] at this
      rw [← inner_covVec_dirTest W.isOpen hWH hvW hvW, hvdef, dirTest_smul', hcv,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hd0]
      have : s ^ 2 = dirPair (points hWin) u u := Real.sq_sqrt hpos.le
      field_simp
      linarith
    obtain ⟨g, hgm, hge⟩ := markovCompl_ae_rem hhm hh hW hG hd hvW Ψ
    set c : Ω → ℝ := fun ω => (h ω - R) (dirTest v) with hc
    have hcm : Measurable c := (N25_2.measurable_eval _).comp ((N25_2.measurable_sub_fld R).comp hhm)
    have ha : ∀ ω, (h ω - R) (dirTest u) = s * c ω := fun ω => by
      rw [hdir, map_smul, smul_eq_mul]
    set k : Ω → ℂ := m.indicator fun ω => Complex.exp (Complex.I * (g ω : ℂ)) with hk
    have hkm : Measurable[𝓜 ⊔ MeasurableSpace.comap (fun ω => remOne R v (h ω)) inferInstance] k :=
      (@GFF.measurable_exp_I_mul Ω
        (𝓜 ⊔ MeasurableSpace.comap (fun ω => remOne R v (h ω)) inferInstance) g
        (hgm.mono le_sup_right le_rfl)).indicator
        ((le_sup_left : 𝓜 ≤ _) m hm)
    have hle : 𝓜 ⊔ MeasurableSpace.comap (fun ω => remOne R v (h ω)) inferInstance ≤ mΩ :=
      sup_le h𝓜 ((measurable_remOne R v).comp hhm).comap_le
    have hkP : Measurable k := hkm.mono hle le_rfl
    have hindk : IndepFun c k P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_right (hind v hvW hv1) hkm.comap_le
    have hprod := hindk.integral_fun_comp_mul_comp (f := fun x : ℝ =>
        Complex.exp (Complex.I * ((s * x : ℝ) : ℂ))) (g := id) hcm.aemeasurable hkP.aemeasurable
      (GFF.measurable_exp_I_mul (measurable_const.mul measurable_id)).aestronglyMeasurable
      aestronglyMeasurable_id
    have hL : ∫ ω in m, Complex.exp (Complex.I * ((h ω - R) (dirTest u) : ℂ)) *
        Complex.exp (Complex.I * (markovCompl G (h ω - R) Ψ : ℂ)) ∂P =
        ∫ ω, Complex.exp (Complex.I * ((s * c ω : ℝ) : ℂ)) * id (k ω) ∂P := by
      rw [← integral_indicator hmP]
      refine integral_congr_ae ?_
      filter_upwards [hge] with ω hω
      by_cases hωm : ω ∈ m
      · simp only [indicator_of_mem hωm, hk, id, ha, hω]
      · simp only [indicator_of_notMem hωm, hk, id, mul_zero]
    have hK : ∫ ω, id (k ω) ∂P =
        ∫ ω in m, Complex.exp (Complex.I * (markovCompl G (h ω - R) Ψ : ℂ)) ∂P := by
      rw [← integral_indicator hmP]
      refine integral_congr_ae ?_
      filter_upwards [hge] with ω hω
      by_cases hωm : ω ∈ m
      · simp only [indicator_of_mem hωm, hk, id, hω]
      · simp only [indicator_of_notMem hωm, hk, id]
    rw [hL, hprod, hK]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [ha]

/-- `L²` convergence of the phases passes to integrals against a weight bounded by `1`. -/
theorem tendsto_integral_exp_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → Ω → ℝ} {b : Ω → ℝ} {w : Ω → ℂ} (hwm : Measurable w)
    (hwb : ∀ ω, ‖w ω‖ ≤ 1) (ham : ∀ n, Measurable (a n)) (hbm : Measurable b)
    (hL : ∀ n, MemLp (fun ω => b ω - a n ω) 2 P)
    (hlim : Tendsto (fun n => ∫ ω, (b ω - a n ω) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, Complex.exp (Complex.I * (a n ω : ℂ)) * w ω ∂P) atTop
      (𝓝 (∫ ω, Complex.exp (Complex.I * (b ω : ℂ)) * w ω ∂P)) := by
  have hint : ∀ c : Ω → ℝ, Measurable c →
      Integrable (fun ω => Complex.exp (Complex.I * (c ω : ℂ)) * w ω) P := fun c hc =>
    (GFF.integrable_exp_I_mul hc).mul_bdd hwm.aestronglyMeasurable (Eventually.of_forall hwb)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ n, ‖∫ ω, Complex.exp (Complex.I * (a n ω : ℂ)) * w ω ∂P -
      ∫ ω, Complex.exp (Complex.I * (b ω : ℂ)) * w ω ∂P‖ ≤
        Real.sqrt (∫ ω, (b ω - a n ω) ^ 2 ∂P) := by
    intro n
    rw [← integral_sub (hint _ (ham n)) (hint _ hbm)]
    have e : (fun ω => Complex.exp (Complex.I * (a n ω : ℂ)) * w ω -
        Complex.exp (Complex.I * (b ω : ℂ)) * w ω) = fun ω =>
        (Complex.exp (Complex.I * (a n ω : ℂ)) - Complex.exp (Complex.I * (b ω : ℂ))) * w ω := by
      funext ω; ring
    rw [e]
    refine Real.le_sqrt_of_sq_le ((norm_integral_exp_sub_sq_le hwb ?_).trans (le_of_eq ?_))
    · have := (hL n).neg
      refine this.congr_norm ?_ ?_ |>.mono_measure le_rfl
      · exact ((ham n).sub hbm).aestronglyMeasurable
      · exact Eventually.of_forall fun ω => by simp only [Pi.neg_apply, norm_neg]
                                               rw [← norm_neg]; congr 1; ring
    · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only
      ring
  have hsq : Tendsto (fun n => Real.sqrt (∫ ω, (b ω - a n ω) ^ 2 ∂P)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hlim
    rwa [Real.sqrt_zero] at this
  exact squeeze_zero (fun n => norm_nonneg _) hbound hsq

/-- **Independence of the exterior Markov field from (record, harmonic part).** -/
theorem indep_markov_of_dir {Ω : Type*} {𝓜 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {R : HField} {W : Opens ℂ}
    {G : HField → HField} (hhm : Measurable h)
    (hh : IsZeroBoundaryGFF hWin (fun ω => h ω - R) P) (hW : W ≤ hWin) (hG : Measurable G)
    (hd : GFF.IsMarkovDecomposition W hWin (fun ω => h ω - R) (fun ω => G (h ω - R)) P)
    (h𝓜 : 𝓜 ≤ mΩ) (hind : DirIndep 𝓜 P W h R) :
    Indep (MeasurableSpace.comap (fun ω => G (h ω - R)) inferInstance)
      (MeasurableSpace.comap (fun ω => markovCompl G (h ω - R)) inferInstance ⊔ 𝓜) P := by
  have hWH : (W : Set ℂ) ⊆ QuantumZipper.H := hW
  have h0m : Measurable fun ω => h ω - R := (N25_2.measurable_sub_fld R).comp hhm
  refine indep_comap_sup_of_setIntegral_exp (hG.comp h0m) ((measurable_markovCompl hG).comp h0m)
    h𝓜 fun Φ Ψ m hm => ?_
  have hmP : MeasurableSet m := h𝓜 m hm
  obtain ⟨f, -, hf2⟩ := exists_tendsto_integral_sq_of_isMarkovDecomposition hW hd Φ
  set u : ℕ → HTest := fun n => ⟨(f n).1, (f n).2.1, (f n).2.2.1, (f n).2.2.2.trans hWH⟩ with hu
  have hus : ∀ n, tsupport (u n : ℂ → ℝ) ⊆ W := fun n => (f n).2.2.2
  have hLu : ∀ n, lapTest W (f n) = dirTest (u n) := fun n => by
    rw [dirTest_eq_lapTest (u n) hW (hus n)]
    rfl
  set a : ℕ → Ω → ℝ := fun n ω => (h ω - R) (lapTest W (f n)) with ha
  set Y : Ω → ℝ := fun ω => markovCompl G (h ω - R) Ψ with hY
  set X : Ω → ℝ := fun ω => G (h ω - R) Φ with hX
  have hYm : Measurable Y := (N25_2.measurable_eval Ψ).comp ((measurable_markovCompl hG).comp h0m)
  have hXm : Measurable X := (N25_2.measurable_eval Φ).comp (hG.comp h0m)
  have ham : ∀ n, Measurable (a n) := fun n => (N25_2.measurable_eval _).comp h0m
  have hstar : ∀ n, ∫ ω in m, Complex.exp (Complex.I * (a n ω : ℂ)) *
      Complex.exp (Complex.I * (Y ω : ℂ)) ∂P =
      (∫ ω, Complex.exp (Complex.I * (a n ω : ℂ)) ∂P) *
        ∫ ω in m, Complex.exp (Complex.I * (Y ω : ℂ)) ∂P := fun n => by
    simp only [ha, hY, hLu n]
    exact setIntegral_exp_dir hhm hh hW hG hd h𝓜 hind (hus n) Ψ hm
  set w : Ω → ℂ := m.indicator fun ω => Complex.exp (Complex.I * (Y ω : ℂ)) with hw
  have hwm : Measurable w := (GFF.measurable_exp_I_mul hYm).indicator hmP
  have hwb : ∀ ω, ‖w ω‖ ≤ 1 := fun ω => by
    by_cases hωm : ω ∈ m
    · rw [hw, indicator_of_mem hωm, Complex.norm_exp_I_mul_ofReal]
    · rw [hw, indicator_of_notMem hωm, norm_zero]; exact zero_le_one
  have hset : ∀ c : Ω → ℝ, ∫ ω in m, Complex.exp (Complex.I * (c ω : ℂ)) *
      Complex.exp (Complex.I * (Y ω : ℂ)) ∂P =
      ∫ ω, Complex.exp (Complex.I * (c ω : ℂ)) * w ω ∂P := fun c => by
    rw [← integral_indicator hmP]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    by_cases hωm : ω ∈ m
    · simp only [hw, indicator_of_mem hωm]
    · simp only [hw, indicator_of_notMem hωm, mul_zero]
  have hL : ∀ n, MemLp (fun ω => X ω - a n ω) 2 P := fun n => memLp_markov_sub_lapTest hW hd Φ (f n)
  have h1 := tendsto_integral_exp_mul hwm hwb ham hXm hL hf2
  have h2 := (tendsto_integral_exp_mul (w := fun _ => (1 : ℂ)) measurable_const
    (fun _ => by simp) ham hXm hL hf2).mul_const (∫ ω in m, Complex.exp (Complex.I * (Y ω : ℂ)) ∂P)
  simp only [mul_one] at h2
  simp_rw [← hset] at h1
  have e : (fun n => ∫ ω in m, Complex.exp (Complex.I * (a n ω : ℂ)) *
      Complex.exp (Complex.I * (Y ω : ℂ)) ∂P) = fun n =>
      (∫ ω, Complex.exp (Complex.I * (a n ω : ℂ)) ∂P) *
        ∫ ω in m, Complex.exp (Complex.I * (Y ω : ℂ)) ∂P := funext hstar
  rw [e] at h1
  exact tendsto_nhds_unique h1 h2

/-! ### On a completed coupling and under the paired law -/

section Coupling

variable {q : ℝ} {N : Nest} {A : Launch}

/-- **The exterior Markov field is independent of (segment, harmonic part)** on a completed
coupling, for an exterior open `W` off the image of the closed inner cap. -/
theorem indep_markov_coupling (hq : 0 < q) (hN : N.valid) (hA : A.valid N) {e : Experiment}
    {X : e.space → Stage} {h : e.space → HField} (hCC : CompletedCoupling q A.word e.law X h)
    {W : Opens ℂ} (hW : W ≤ hWin) (hWK : Disjoint (W : Set ℂ) (pt ⁻¹' capF N A))
    {G : HField → HField} (hG : Measurable G)
    (hd : GFF.IsMarkovDecomposition W hWin (fun ω => h ω - regular hWin (A.word.mean q))
      (fun ω => G (h ω - regular hWin (A.word.mean q))) e.law) :
    ∃ S : e.space → Curve, Measurable S ∧ (S =ᵐ[e.law] fun ω => A.segment N (X ω).path) ∧
      IndepFun (fun ω => (S ω, markovCompl G (h ω - regular hWin (A.word.mean q))))
        (fun ω => G (h ω - regular hWin (A.word.mean q))) e.law := by
  have hw : A.word.ordered := hA.1.1
  set P := e.law
  set R := regular hWin (A.word.mean q)
  obtain ⟨F, B, hC⟩ := hCC.2.1
  haveI : IsProbabilityMeasure P := hC.1
  have hhm : Measurable h := hC.2.1.2.1
  have hGFF : GFF P h (A.word.mean q) := ⟨hC.1, hhm, hC.2.1.2.2.1 _ (mean_spec' q A.word)⟩
  obtain ⟨-, -, hh⟩ := (N25_2.gff_iff (locInt_mean' q A.word)).1 hGFF
  obtain ⟨-, r, -, hAt⟩ := n2_2 q A.word hq hw P F X B h hC
  obtain ⟨τ, hτ, hτζ, hmono, ⟨S, hSm, hSe⟩, htr, -⟩ := stopRec_of_coupling hq hN hA hCC r
  have hPT : ∀ n, ProjectionTest P (hτ n).measurableSpace h (A.word.mean q)
      (fun ω => H \ (H ∩ (X ω).track (τ n ω).toNNReal)) :=
    fun n => (hAt (τ n) (hτ n) (hτζ n)).2.2.1
  have hGle : ∀ n, (hτ n).measurableSpace ≤ e.sigma := fun n => (hτ n).measurableSpace_le
  have hGm : Monotone fun n => (hτ n).measurableSpace :=
    fun a b hab => (hτ a).measurableSpace_mono (hτ b) (hmono hab)
  have hle : (⨆ n, (hτ n).measurableSpace) ≤ e.sigma := iSup_le hGle
  have hind : DirIndep (⨆ n, (hτ n).measurableSpace) P W h R := by
    intro v hvW hv1
    have h1v : ∀ i : Fin 1, (![v] : Fin 1 → HTest) i = v := fun i => by
      rw [Fin.fin_one_eq_zero i]; rfl
    have hon : OrthonormalTests (![v] : Fin 1 → HTest) := by
      intro i j
      rw [h1v, h1v, Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, if_pos rfl]
      exact hv1
    have hsupp : ∀ n, ∀ᵐ ω ∂P, ∀ i, tsupport ((![v] : Fin 1 → HTest) i : ℂ → ℝ) ⊆
        H \ (H ∩ (X ω).track (τ n ω).toNNReal) := fun n => by
      filter_upwards [htr n] with ω hω i z hz
      rw [h1v] at hz
      exact ⟨hW (hvW hz), fun hzt => Set.disjoint_left.1 hWK (hvW hz) (hω hzt)⟩
    have h1 := indep_coefficients_iSup hGle hGm hhm hPT hon hsupp
    have e1 : observed (remainder (![v] : Fin 1 → HTest) (A.word.mean q) ∘ h) =
        MeasurableSpace.comap (fun ω => remOne R v (h ω)) inferInstance := by
      have : remainder (![v] : Fin 1 → HTest) (A.word.mean q) ∘ h = fun ω => remOne R v (h ω) := by
        funext ω
        simp [remainder, remOne, coefficients, R]
      rw [observed, this]
    rw [← e1]
    refine indep_of_indep_of_le_left h1 (Measurable.comap_le ?_)
    exact Measurable.comp (g := fun x : Fin 1 → ℝ => x 0) (measurable_pi_apply 0)
      (comap_measurable _)
  have hI := indep_markov_of_dir (𝓜 := ⨆ n, (hτ n).measurableSpace) hhm hh hW hG hd hle hind
  refine ⟨S, hSm.mono hle le_rfl, hSe, ?_⟩
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_left hI.symm ?_
  exact ((hSm.mono le_sup_right le_rfl).prodMk
    ((comap_measurable _).mono le_sup_left le_rfl)).comap_le

/-- **The exterior Markov field is independent of (segment, harmonic part)** under the paired
law. -/
theorem indep_markov_paired (hq : 0 < q) (hN : N.valid) (hA : A.valid N)
    {W : Opens ℂ} (hW : W ≤ hWin) (hWK : Disjoint (W : Set ℂ) (pt ⁻¹' capF N A))
    {G : HField → HField} (hG : Measurable G)
    (hGd : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {h : Ω → HField}, IsZeroBoundaryGFF hWin h P →
        GFF.IsMarkovDecomposition W hWin h (fun ω => G (h ω)) P) :
    IndepFun (fun x : Curve × HField =>
        (A.segment N x.1, markovCompl G (x.2 - regular hWin (A.word.mean q))))
      (fun x => G (x.2 - regular hWin (A.word.mean q))) (paired q A.word) := by
  have hw : A.word.ordered := hA.1.1
  set R := regular hWin (A.word.mean q)
  obtain ⟨e, X, h, hCC, hXh, hlaw⟩ := coupled_spec hq hw
  obtain ⟨-, ⟨F, B, hC⟩, -⟩ := id hCC
  have : IsProbabilityMeasure e.law := hC.1
  have hlaw' : HasLawOn e.law (fun ω => ((X ω).path, h ω)) (paired q A.word) := by
    have hpp := aemeasurable_pathPair hq hw
    rw [← hlaw] at hpp
    refine ⟨hpp.comp_aemeasurable hXh, ?_⟩
    unfold paired
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable hpp hXh]
    rfl
  have hGFF : GFF e.law h (A.word.mean q) := ⟨hC.1, hC.2.1.2.1, hC.2.1.2.2.1 _ (mean_spec' q A.word)⟩
  obtain ⟨-, -, hh⟩ := (N25_2.gff_iff (locInt_mean' q A.word)).1 hGFF
  obtain ⟨S, -, hSe, hind⟩ := indep_markov_coupling hq hN hA hCC hW hWK hG (hGd hh)
  haveI := isProbabilityMeasure_paired hq hw
  have h0m : Measurable fun x : Curve × HField => x.2 - R :=
    (N25_2.measurable_sub_fld R).comp measurable_snd
  rw [← hlaw'.2]
  have hseg : AEMeasurable (fun x : Curve × HField => A.segment N x.1) (paired q A.word) :=
    (aemeasurable_segment_curve hq hN hA).comp_measurable measurable_fst
  refine indepFun_of_map hlaw'.1 ?_ ?_ ?_
  · rw [hlaw'.2]
    exact hseg.prodMk ((measurable_markovCompl hG).comp h0m).aemeasurable
  · exact (hG.comp h0m).aemeasurable
  · refine hind.congr ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [hSe] with ω hω
    simp only [Function.comp_apply, hω]
    rfl

end Coupling

/-! ### L3 clause 1 -/

section Graph

variable {q : ℝ} {N : Nest} {A : Launch}

/-- **The graph clause from the harmonic part.** If every value of the harmonic part is a function
of the middle field, and the exterior field is independent of (segment, harmonic part), then the
segment is a Borel function of the middle field. -/
theorem agreement_graph_harm (hq : 0 < q) (hN : N.valid) (hA : A.valid N)
    {G : HField → HField} (hG : Measurable G)
    (hloc : ∀ φ : HTest, ∃ g : Fld N.middle.inside → ℝ, Measurable g ∧ ∀ᵐ x ∂paired q A.word,
      markovCompl G (x.2 - regular hWin (A.word.mean q)) φ = g (A.localField N q x.2))
    (hind : IndepFun (fun x : Curve × HField =>
        (A.segment N x.1, markovCompl G (x.2 - regular hWin (A.word.mean q))))
      (fun x => G (x.2 - regular hWin (A.word.mean q))) (paired q A.word)) :
    ∃ G' : Fld N.middle.inside → Curve, Measurable G' ∧
      ∀ᵐ x ∂paired q A.word, G' (A.localField N q x.2) = A.segment N x.1 := by
  haveI := isProbabilityMeasure_paired hq hA.1.1
  set P := paired q A.word
  set R := regular hWin (A.word.mean q)
  have h0m : Measurable fun x : Curve × HField => x.2 - R :=
    (N25_2.measurable_sub_fld R).comp measurable_snd
  have hsm := aemeasurable_segment_curve hq hN hA
  set S := hsm.mk (A.segment N)
  have hSm : Measurable S := hsm.measurable_mk
  have hSe : ∀ᵐ x ∂P, S x.1 = A.segment N x.1 :=
    MeasureTheory.ae_of_ae_map measurable_fst.aemeasurable hsm.ae_eq_mk.symm
  obtain ⟨F0, hF0m, hF0⟩ := N4_1Stage.exists_fieldGraph hq hA.1.1
  obtain ⟨φ, F₀, hF₀m, hF₀⟩ := exists_seq_factor (hSm.comp hF0m)
  set Mv : Curve × HField → ℕ → ℝ := fun x n => markovCompl G (x.2 - R) (φ n) with hMv
  set Zv : Curve × HField → ℕ → ℝ := fun x n => G (x.2 - R) (φ n) with hZv
  have hMm : Measurable Mv := measurable_pi_iff.2 fun n =>
    (N25_2.measurable_eval _).comp ((measurable_markovCompl hG).comp h0m)
  have hZm : Measurable Zv := measurable_pi_iff.2 fun n =>
    (N25_2.measurable_eval _).comp (hG.comp h0m)
  have hX : Measurable fun x : Curve × HField => S x.1 := hSm.comp measurable_fst
  set F₁ : (ℕ → ℝ) × (ℕ → ℝ) → Curve := fun p => F₀ fun n => R (φ n) + p.2 n + p.1 n
  have hF₁ : Measurable F₁ := hF₀m.comp (measurable_pi_iff.2 fun n =>
    (measurable_const.add ((measurable_pi_apply n).comp measurable_snd)).add
      ((measurable_pi_apply n).comp measurable_fst))
  have hXF : ∀ᵐ x ∂P, S x.1 = F₁ (Mv x, Zv x) := by
    filter_upwards [hF0] with x h1
    have e1 : S x.1 = S (F0 x.2) := by rw [h1]
    rw [e1]
    show (S ∘ F0) x.2 = _
    rw [hF₀ x.2]
    refine congrArg F₀ (funext fun n => ?_)
    simp only [hMv, hZv, markovCompl, sub_apply]
    ring
  have hind' : IndepFun (fun x : Curve × HField => (S x.1, Mv x)) Zv P := by
    have h1 := hind.comp (φ := fun p : Curve × HField => (p.1, fun n => p.2 (φ n)))
      (ψ := fun T : HField => fun n => T (φ n))
      (measurable_fst.prodMk (measurable_pi_iff.2 fun n =>
        (N25_2.measurable_eval _).comp measurable_snd))
      (measurable_pi_iff.2 fun n => N25_2.measurable_eval _)
    refine h1.congr ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [hSe] with x hx
    show (A.segment N x.1, _) = (S x.1, _)
    rw [hx]
  obtain ⟨G₂, hG₂m, hG₂⟩ := exists_graph_of_indepFun hX hMm hZm hF₁ hXF hind'
  choose g hgm hg using fun n => hloc (φ n)
  refine ⟨fun y => G₂ fun n => g n y, hG₂m.comp (measurable_pi_iff.2 hgm), ?_⟩
  filter_upwards [hG₂, hSe, ae_all_iff.2 hg] with x h1 h2 h3
  rw [← h2, h1]
  exact congrArg G₂ (funext fun n => (h3 n).symm)

/-- **L3 clause 1 from a compact enclosure.** Let `K₀` be compact, contain the points of the image
of the closed inner cap, and have an open neighbourhood `U` whose part in `ℍ` lies in the middle
image. Then the segment is a Borel function of the middle field. -/
theorem agreement_graph_cut (hq : 0 < q) (hN : N.valid) (hA : A.valid N)
    {K₀ U : Set ℂ} (hK₀ : IsCompact K₀) (hU : IsOpen U) (hK₀U : K₀ ⊆ U)
    (hUK : U ∩ QuantumZipper.H ⊆ midK N A) (hFK : pt ⁻¹' capF N A ⊆ K₀) :
    ∃ G' : Fld N.middle.inside → Curve, Measurable G' ∧
      ∀ᵐ x ∂paired q A.word, G' (A.localField N q x.2) = A.segment N x.1 := by
  set W := extW K₀ hK₀
  have hW : (W : Set ℂ) ⊆ QuantumZipper.H := diff_subset
  obtain ⟨G, hGm, hGd⟩ := exists_markovMap W hW
  haveI := N25_2.isProbabilityMeasure_gffLaw hWin_adm' (locInt_mean' q A.word)
  have hd := hGd (N25_2.isZeroBoundaryGFF_gffLaw hWin_adm' (locInt_mean' q A.word))
  obtain ⟨θ, hθ, hθ01, hθc, hθU, hθK⟩ := GFF.exists_cutoff_of_isCompact hK₀ hU hK₀U
  have e1 : (fun z => 1 - (1 - θ z)) = θ := funext fun z => by ring
  have hloc : ∀ φ : HTest, ∃ g : Fld N.middle.inside → ℝ, Measurable g ∧
      ∀ᵐ x ∂paired q A.word,
        markovCompl G (x.2 - regular hWin (A.word.mean q)) φ = g (A.localField N q x.2) := by
    intro φ
    refine markovCompl_local hq hN hA hW hd (χ := fun z => 1 - θ z) (contDiff_const.sub hθ)
      (fun z => ⟨by linarith [(hθ01 z).2], by linarith [(hθ01 z).1]⟩)
      (by rw [e1]; exact hθc) ?_ ?_ φ
    · rintro z ⟨hz1, hz2⟩
      exact ⟨hz2, hθK hz1⟩
    · rw [e1]
      rintro z ⟨hz1, hz2⟩
      exact hUK ⟨hθU hz1, hz2⟩
  have hWK : Disjoint (W : Set ℂ) (pt ⁻¹' capF N A) :=
    Set.disjoint_left.2 fun z hz hzF => hz.2 (hFK hzF)
  exact agreement_graph_harm hq hN hA hGm hloc
    (indep_markov_paired hq hN hA hW hWK hGm fun hh => hGd hh)

end Graph

/-! ### The enclosure (IG.tex 1849-1852) -/

section Enclosure

variable {N : Nest} {A : Launch}

/-- **The enclosure of the closed inner cap.** The points of the image of the closed inner cap
form a compact set with an open neighbourhood whose part in `ℍ` lies in the middle image. -/
theorem exists_enclosure (hN : N.valid) (hA : A.valid N) :
    ∃ K₀ U : Set ℂ, IsCompact K₀ ∧ IsOpen U ∧ K₀ ⊆ U ∧ U ∩ QuantumZipper.H ⊆ midK N A ∧
      pt ⁻¹' capF N A ⊆ K₀ := by
  have hM : N.middle.valid := hN.2.1
  have hMo := hN.2.2.2.2
  have hIM := hN.2.2.2.1
  have hMs : onSphere N.middle.inside ⊆ onSphere N.outer.inside := hMo.2.2.1
  have hMf : ∀ x ∈ N.middle.flat, N.outer.l < x ∧ x < N.outer.r := fun x hx =>
    ⟨by linarith [hx.1, hMo.1], by linarith [hx.2, hMo.2.1]⟩
  have hMcl : closure (onSphere N.middle.inside) ⊆ closure (onSphere N.outer.inside) :=
    closure_mono hMs
  have hEsub : N.middle.edge.trace ⊆ closure (onSphere N.outer.inside) := by
    refine Subset.trans ?_ hMcl
    refine Subset.trans ?_ frontier_subset_closure
    rw [frontier_of_valid hM]
    exact subset_union_left
  set E := A.embed '' N.middle.edge.trace with hE
  have hEc : IsClosed E :=
    ((isCompact_trace _).image_of_continuousOn (hA.2.2.1.mono hEsub)).isClosed
  set S : Set Sph := ⋃₀ {V | IsOpen V ∧ V ∩ closure half ⊆ A.embed '' closure (onSphere N.middle.inside)}
  have hSo : IsOpen S := isOpen_sUnion fun V hV => hV.1
  have hSsub : S ∩ closure half ⊆ A.embed '' closure (onSphere N.middle.inside) := by
    rintro q ⟨⟨V, hV, hqV⟩, hq⟩
    exact hV.2 ⟨hqV, hq⟩
  have hFS : capF N A ⊆ S \ E := by
    rintro _ ⟨y, hy, rfl⟩
    have hyM : y ∈ closure (onSphere N.middle.inside) := closure_mono hIM.2.2.1 hy
    have hnE : A.embed y ∉ E := by
      rintro ⟨y', hy', he⟩
      have := hA.2.2.2.1 (hEsub hy') (closure_inner_subset hN hy) he
      rw [this] at hy'
      exact Set.disjoint_left.1 hIM.2.2.2 hy hy'
    obtain ⟨V, hV, hpV, hVsub⟩ := hloc_cap hA hM hMs hMf _ ⟨y, hyM, rfl⟩ hnE
    exact ⟨⟨V, ⟨hV, hVsub⟩, hpV⟩, hnE⟩
  have hpole : pole ∉ capF N A := fun h =>
    hA.2.2.2.2.2.1 (image_mono (closure_inner_subset hN) h)
  refine ⟨pt ⁻¹' capF N A, pt ⁻¹' (S \ E),
    SphereRiemann.isCompact_preimage_pt (isCompact_F hN hA).isClosed hpole,
    (hSo.sdiff hEc).preimage OnePoint.continuous_coe, preimage_mono hFS, ?_, subset_rfl⟩
  rintro z ⟨⟨hzS, hzE⟩, hzH⟩
  have hzi : 0 < z.im := hzH
  obtain ⟨y, hy, hyz⟩ := hSsub ⟨hzS, pt_mem_closure_half hzi.le⟩
  have hyE : y ∉ N.middle.edge.trace := fun h => hzE ⟨y, h, hyz⟩
  rw [closure_eq_self_union_frontier, frontier_of_valid hM] at hy
  rcases hy with hyo | hyE' | ⟨x, hx, rfl⟩
  · obtain ⟨z', hz', rfl⟩ := hyo
    refine ⟨z', hz', ?_⟩
    show value (A.embed (pt z')) = z
    rw [hyz, value_pt]
  · exact absurd hyE' hyE
  · have hxo : x ∈ N.outer.flat := ⟨(hMf x hx).1.le, (hMf x hx).2.le⟩
    have h1 := hA.2.2.2.2.2.2.2.2.2 x hxo
    rw [h1] at hyz
    have h2 : ((A.wall x : ℝ) : ℂ) = z := OnePoint.coe_injective hyz
    rw [← h2, Complex.ofReal_im] at hzi
    exact absurd hzi (lt_irrefl 0)

/-- **L3 clause 1**: the segment of a valid launch is a Borel function of the middle field. -/
theorem agreement_graph_L3 {q : ℝ} (hq : 0 < q) (hN : N.valid) (hA : A.valid N) :
    ∃ G' : Fld N.middle.inside → Curve, Measurable G' ∧
      ∀ᵐ x ∂paired q A.word, G' (A.localField N q x.2) = A.segment N x.1 := by
  obtain ⟨K₀, U, hK₀, hU, hK₀U, hUK, hFK⟩ := exists_enclosure hN hA
  exact agreement_graph_cut hq hN hA hK₀ hU hK₀U hUK hFK

end Enclosure

end IGBlueprint.Lib.N4_1
