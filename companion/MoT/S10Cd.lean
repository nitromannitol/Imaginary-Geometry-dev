import MoT.S10Cb

/-!
# S10, comparison, part d: Gaussian facts of the sample

For `X = smp ∘ G`: laws, independence from orthogonality, `X (dens φ) = G φ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (IsAdmissibleH Hbar neumannH kernelCov FieldSample IsFreeGFFModConstH pairRaw)
open MoT.S03F1 (kerH IsFree)
open scoped NNReal ENNReal Real

namespace MoT.S10

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → HField}

/-- The difference of the values at two measures. -/
def df (G : Ω → HField) (μ ν : Measure ℂ) (ω : Ω) : ℝ := smp (G ω) μ - smp (G ω) ν

omit [MeasurableSpace Ω] in
theorem df_val (μ ν : AdM) (ω : Ω) : df G μ.1 ν.1 ω = val (smp (G ω)) (pt1 μ - pt1 ν) := by
  rw [map_sub, val_pt1, val_pt1, df]

theorem measurable_df (hm : Measurable G) (μ ν : Measure ℂ) : Measurable (df G μ ν) :=
  ((measurable_smp μ).comp hm).sub ((measurable_smp ν).comp hm)

theorem df_law (hG : IsFree hWin kerH P G) (hm : Measurable G) {μ ν : Measure ℂ} (hμ : IsAdmissibleH μ)
    (hν : IsAdmissibleH ν) (h : μ univ = ν univ) :
    0 ≤ kd μ ν μ ν ∧ HasLaw (df G μ ν) (gaussianReal 0 (kd μ ν μ ν).toNNReal) P := by
  have h1 := (gauL_smp hG).law (sub_mem_neu (μ := ⟨μ, hμ⟩) (ν := ⟨ν, hν⟩) h)
  rw [bK_diff] at h1
  refine ⟨h1.1, ⟨(measurable_df hm μ ν).aemeasurable, ?_⟩⟩
  have e : df G μ ν = fun ω => val (smp (G ω)) (pt1 ⟨μ, hμ⟩ - pt1 ⟨ν, hν⟩) :=
    funext fun ω => df_val ⟨μ, hμ⟩ ⟨ν, hν⟩ ω
  rw [e]; exact h1.2

/-- Orthogonal differences are independent. -/
theorem df_indep (hG : IsFree hWin kerH P G) {ι : Type} [Finite ι] {a b : Measure ℂ} (ha : IsAdmissibleH a)
    (hb : IsAdmissibleH b) (hab : a univ = b univ) {c d : ι → Measure ℂ} (hc : ∀ i, IsAdmissibleH (c i))
    (hd : ∀ i, IsAdmissibleH (d i)) (hcd : ∀ i, c i univ = d i univ) (h0 : ∀ i, kd a b (c i) (d i) = 0) :
    IndepFun (df G a b) (fun ω i => df G (c i) (d i) ω) P := by
  have H := gauL_smp hG
  let f : Unit ⊕ ι → AdM →₀ ℝ := Sum.elim (fun _ => pt1 ⟨a, ha⟩ - pt1 ⟨b, hb⟩)
    fun i => pt1 ⟨c i, hc i⟩ - pt1 ⟨d i, hd i⟩
  have hf : ∀ j, f j ∈ neu := by
    rintro (u | i)
    · exact sub_mem_neu hab
    · exact sub_mem_neu (hcd i)
  have hg := H.gaussian f hf
  have hg' : IsGaussianProcess (Sum.elim (fun _ : Unit => df G a b) fun i => df G (c i) (d i)) P := by
    have e : (Sum.elim (fun _ : Unit => df G a b) fun i => df G (c i) (d i)) =
        fun (j : Unit ⊕ ι) (ω : Ω) => val (smp (G ω)) (f j) := by
      funext j
      rcases j with u | i <;> funext ω
      · exact df_val ⟨a, ha⟩ ⟨b, hb⟩ ω
      · exact df_val ⟨c i, hc i⟩ ⟨d i, hd i⟩ ω
    rw [e]; exact hg
  have hme : ∀ (μ ν : Measure ℂ) (hμ : IsAdmissibleH μ) (hν : IsAdmissibleH ν), AEMeasurable (df G μ ν) P := by
    intro μ ν hμ hν
    have h1 := H.meas (pt1 ⟨μ, hμ⟩ - pt1 ⟨ν, hν⟩)
    have e : df G μ ν = fun ω => val (smp (G ω)) (pt1 ⟨μ, hμ⟩ - pt1 ⟨ν, hν⟩) :=
      funext fun ω => df_val ⟨μ, hμ⟩ ⟨ν, hν⟩ ω
    rw [e]; exact h1
  have hi := hg'.indepFun_of_covariance_eq_zero (fun _ => hme a b ha hb) (fun i => hme _ _ (hc i) (hd i))
    fun _ i => by
      have h1 := H.cov (sub_mem_neu (μ := ⟨a, ha⟩) (ν := ⟨b, hb⟩) hab)
        (sub_mem_neu (μ := ⟨c i, hc i⟩) (ν := ⟨d i, hd i⟩) (hcd i))
      rw [bK_diff] at h1
      have e1 : df G a b = fun ω => val (smp (G ω)) (pt1 ⟨a, ha⟩ - pt1 ⟨b, hb⟩) :=
        funext fun ω => df_val ⟨a, ha⟩ ⟨b, hb⟩ ω
      have e2 : df G (c i) (d i) = fun ω => val (smp (G ω)) (pt1 ⟨c i, hc i⟩ - pt1 ⟨d i, hd i⟩) :=
        funext fun ω => df_val ⟨c i, hc i⟩ ⟨d i, hd i⟩ ω
      rw [e1, e2, h1]; exact h0 i
  exact hi.comp (measurable_pi_apply ()) measurable_id

/-- The value at a nonnegative test. -/
theorem smp_dens (hG : IsFree hWin kerH P G) {φ : HTest} (hφ : ∀ z, 0 ≤ φ z) :
    ∀ᵐ ω ∂P, smp (G ω) (dens φ) = G ω φ := by
  have h0 : IsAdmissibleH (0 : Measure ℂ) := by
    have := adm_dens (-φ : HTest); rwa [dens_neg hφ] at this
  have h1 : ∀ᵐ ω ∂P, smp (G ω) (0 : Measure ℂ) = 0 := by
    have hz : pt1 ⟨0, h0⟩ ∈ neu := by rw [neu, LinearMap.mem_ker, mss_pt1]; simp
    have := (gauL_smp hG).ae_zero hz (by rw [bK_pt1]; simp [kernelCov])
    filter_upwards [this] with ω hω
    rwa [val_pt1] at hω
  filter_upwards [h1, smp_pairRaw hG φ] with ω h2 h3
  have e1 : (volume.withDensity fun z => ENNReal.ofReal (-(φ z))) = 0 := dens_neg hφ
  rw [← h3]
  unfold pairRaw
  rw [e1, h2, sub_zero]; rfl

end MoT.S10
