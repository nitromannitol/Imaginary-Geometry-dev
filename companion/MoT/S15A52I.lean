import MoT.S15A52A
import MoT.S15A52D
import MoT.S15A52H
import MoT.S15A6A
import MoT.S15A52G

/-!
# 15.A52, part I: the limit for one piece of the arm at a fixed contact

`Ob r` is what is seen on radius `r`: the field near `0` and the stub of the arm.
* `tv_small`: under `ν ≪ μ` on radius `ρ 0` the laws of `Ob (ρ n)` are close in total variation for large `n` (15.A61).
* `piece_limit`: for a probability law `κ` of good arms whose stub on some radius is absolutely continuous (15.A3) the records have the limit
  of the model (15.A51), by `transfer`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.GermZeroOne (IsTrivialSigma)
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A52

open MoT.Anc MoT.Sk15

variable {γ w x θ L r s C : ℝ}

/-- The field near `0` and the stub of the arm, on radius `r`. -/
def Ob (r : ℝ) (q : HField × Curve) : Fld (ballWin hWin r) × Curve := (near r q.1, q.2.stub r)

theorem measurable_Ob (r : ℝ) : Measurable (Ob r) :=
  ((S11ZG.measurable_near r).comp measurable_fst).prodMk ((Lib.N6_3.measurable_stub r).comp measurable_snd)

/-- The σ-algebra of `Ob r`. -/
@[instance_reducible] def ObS (r : ℝ) : MeasurableSpace (HField × Curve) := MeasurableSpace.comap (Ob r) inferInstance

theorem obS_le (r : ℝ) : ObS r ≤ (inferInstance : MeasurableSpace (HField × Curve)) := (measurable_Ob r).comap_le

theorem obS_mono (hs : 0 < s) (hsr : s ≤ r) : ObS s ≤ ObS r := by
  have h1 : Measurable[ObS r] fun q : HField × Curve => near s q.1 := by
    have h2 : Measurable[MeasurableSpace.comap (near r : HField → Fld (ballWin hWin r)) inferInstance] (near s : HField → Fld (ballWin hWin s)) :=
      fun A hA => S11ZG.comap_near_mono hWin hsr _ ⟨A, hA, rfl⟩
    intro A hA
    obtain ⟨B, hB, e⟩ := h2 hA
    refine ⟨Prod.fst ⁻¹' B, measurable_fst hB, ?_⟩
    ext q
    exact (Set.ext_iff.1 e q.1)
  have h2 : Measurable[ObS r] fun q : HField × Curve => q.2.stub s := by
    intro A hA
    refine ⟨Prod.snd ⁻¹' ((fun c : Curve => c.stub s) ⁻¹' A), measurable_snd (Lib.N6_3.measurable_stub s hA), ?_⟩
    ext q
    show (q.2.stub r).stub s ∈ A ↔ q.2.stub s ∈ A
    rw [Lib.N6_3.stub_stub q.2 hs hsr]
  exact Measurable.comap_le (h1.prodMk h2)

/-- The laws of what is seen on radius `r` are absolutely continuous. -/
theorem ob_ac {M M' : Measure HField} {κ κ' : Measure Curve} [IsProbabilityMeasure M] [IsProbabilityMeasure M'] [IsProbabilityMeasure κ]
    [IsProbabilityMeasure κ'] (h1 : M.map (near r) ≪ M'.map (near r))
    (h2 : ∀ N, MeasurableSet N → κ' {c | c.stub r ∈ N} = 0 → κ {c | c.stub r ∈ N} = 0) :
    ∀ A, MeasurableSet[ObS r] A → (M'.prod κ') A = 0 → (M.prod κ) A = 0 := by
  rintro _ ⟨B, hB, rfl⟩ h0
  have m1 := S11ZG.measurable_near (U := hWin) r
  have m2 := Lib.N6_3.measurable_stub r
  have e : ∀ (P : Measure HField) (Q : Measure Curve) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
      (P.prod Q) (Ob r ⁻¹' B) = ((P.map (near r)).prod (Q.map fun c => c.stub r)) B := fun P Q _ _ => by
    have h := Measure.map_prod_map P Q m1 m2
    rw [h, Measure.map_apply (m1.prodMap m2) hB]; rfl
  rw [e] at h0 ⊢
  have h3 : κ.map (fun c => c.stub r) ≪ κ'.map fun c => c.stub r := Measure.AbsolutelyContinuous.mk fun N hN hN0 => by
    rw [Measure.map_apply m2 hN] at hN0 ⊢
    exact h2 N hN hN0
  exact (h1.prod h3) h0

/-- **15.A61 on a smaller σ-algebra.** -/
theorem tv_small {Ω : Type} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F : ℕ → MeasurableSpace Ω}
    (hle : ∀ n, F n ≤ mΩ) (hanti : Antitone F) (ht : IsTrivialSigma (⨅ n, F n) μ) (hac : ∀ A, MeasurableSet[F 0] A → μ A = 0 → ν A = 0) :
    Tendsto (fun n => ⨆ A : {A : Set Ω // MeasurableSet[F n] A}, |ν.real A.1 - μ.real A.1|) atTop (𝓝 0) := by
  have t : ∀ (P : Measure Ω) (A : Set Ω), MeasurableSet[F 0] A → (P.trim (hle 0)) A = P A := fun P A hA => trim_measurableSet_eq (hle 0) hA
  have p : ∀ (P : Measure Ω), IsProbabilityMeasure P → @IsProbabilityMeasure Ω (F 0) (P.trim (hle 0)) := fun P hP =>
    @IsProbabilityMeasure.mk Ω (F 0) _ ((t P univ (@MeasurableSet.univ Ω (F 0))).trans hP.measure_univ)
  have h := S15A6.density_germ Ω (F 0) (μ.trim (hle 0)) (ν.trim (hle 0)) F (p μ inferInstance) (p ν inferInstance)
    (@Measure.AbsolutelyContinuous.mk Ω (F 0) _ _ fun A hA h0 => by rw [t _ _ hA] at h0 ⊢; exact hac A hA h0) hanti (fun n => hanti n.zero_le)
    fun A hA => by
      have hA0 : MeasurableSet[F 0] A := iInf_le F 0 _ hA
      rw [t _ _ hA0]; exact ht A hA
  refine h.congr fun n => iSup_congr fun A => ?_
  have hA0 : MeasurableSet[F 0] A.1 := hanti n.zero_le _ A.2
  simp only [Measure.real]
  rw [t _ _ hA0, t _ _ hA0]

/-- The radii. -/
def rho (r0 : ℝ) (n : ℕ) : ℝ := r0 / ((n : ℝ) + 1)

theorem rho_pos {r0 : ℝ} (h : 0 < r0) (n : ℕ) : 0 < rho r0 n := by unfold rho; positivity

theorem rho_anti {r0 : ℝ} (h : 0 < r0) : Antitone (rho r0) := fun m n hmn => by
  unfold rho
  exact div_le_div_of_nonneg_left h.le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)

theorem rho_zero (r0 : ℝ) : rho r0 0 = r0 := by simp [rho]

theorem rho_tendsto (r0 : ℝ) : Tendsto (rho r0) atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r0
  rw [mul_zero] at this
  exact this.congr fun n => by unfold rho; ring

theorem germ_rho (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {r0 : ℝ} (h : 0 < r0) :
    IsTrivialSigma (⨅ n, ObS (rho r0 n)) ((modelH 0).prod (S15A51.arm γ w)) := by
  refine (S15A6.joint_germ hγ (w - 2) (γ ^ 2 - w) (by linarith) (by linarith [gsq_pos hγ])).mono (le_iInf fun δ => ?_)
  obtain ⟨n, hn⟩ := ((rho_tendsto r0).eventually (Iic_mem_nhds δ.2)).exists
  exact (iInf_le _ n).trans (obS_mono (rho_pos h n) hn)

/-- The record of the left sector for the field `h + b`, read by a function `f`. -/
def TT (γ L : ℝ) (f : Chain (Bead γ) → ℝ) (q : (HField × Curve) × ℝ) : ℝ := f (record γ L (sector γ 0 (one (shift q.1.1 q.2) q.1.2)))

theorem measurable_sh : Measurable fun q : (HField × Curve) × ℝ => (shift q.1.1 q.2, q.1.2) :=
  (Lib.N25_2.measurable_shiftMap.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk (measurable_snd.comp measurable_fst)

theorem aem_TT (hγ : γ ∈ Ioo 0 2) {f : Chain (Bead γ) → ℝ} (hf : Measurable f) {M : Measure HField} {κ : Measure Curve} [SFinite M] [SFinite κ]
    (hκ : ∀ᵐ c ∂κ, ArmGood c) (H : Measure ℝ) [SFinite H] : AEStronglyMeasurable (TT γ L f) ((M.prod κ).prod H) := by
  obtain ⟨T, hT, hTe⟩ := borel_sector γ hκ
  have h1 : Measurable fun q : (HField × Curve) × ℝ => f (record γ L (T (shift q.1.1 q.2, q.1.2))) :=
    hf.comp ((S15A4.meas_record γ L).comp (hT.comp measurable_sh))
  refine h1.aestronglyMeasurable.congr ?_
  have h2 : ∀ᵐ q ∂(M.prod κ).prod H, ∀ h, T (h, q.1.2) = sector γ 0 (one h q.1.2) :=
    (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst).ae hTe
  filter_upwards [h2] with q hq
  show f _ = f _
  rw [hq]

/-- **The limit for one piece of the arm.** -/
theorem piece_limit (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hx : 0 < x) (hx1 : x < 1) (hL : 0 < L) {f : Chain (Bead γ) → ℝ}
    (hf : Measurable f) (hC : 0 < C) (hfC : ∀ x, |f x| ≤ C) {κ : Measure Curve} [IsProbabilityMeasure κ]
    (hκ : ∀ᵐ c ∂κ, ArmGood c ∧ realPt 1 ∉ c.trace ∧ volume c.realTrace = 0) {r1 : ℝ} (hr1 : 0 < r1)
    (hac : ∀ N, MeasurableSet N → S15A51.arm γ w {c | c.stub r1 ∈ N} = 0 → κ {c | c.stub r1 ∈ N} = 0) :
    Tendsto (fun N => ∫ q, TT γ L f q ∂((Mx γ θ x).prod κ).prod (heightLaw N)) atTop (𝓝 (∫ C, f (record γ L C) ∂auxLaw γ w)) := by
  have pM := prob_Mx (γ := γ) (θ := θ) hx
  have pA := S15A51.prob_arm hγ w
  have hx2 : 0 < 1 - x := by linarith
  set r0 : ℝ := min (min r1 ((1 - x) / 2)) (1 / 2) with hr0d
  have hr0 : 0 < r0 := by positivity
  have hr01 : r0 ≤ r1 := (min_le_left _ _).trans (min_le_left _ _)
  have hr02 : r0 < 1 - x := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hr03 : r0 ≤ 1 / 2 := min_le_right _ _
  have hρ : ∀ n, rho r0 n ≤ 1 / 2 := fun n => ((rho_anti hr0 n.zero_le).trans_eq (rho_zero r0)).trans hr03
  have hex : ∀ n, ∃ (Ψ : ℝ × Fld (ballWin hWin (rho r0 n)) × Curve → Chain (Bead γ)) (S : Set (ℝ × Fld (ballWin hWin (rho r0 n)) × Curve)),
      Measurable Ψ ∧ MeasurableSet S ∧ Rule γ L (rho r0 n) Ψ S := fun n => S15A4.record_local hγ hL (rho_pos hr0 n) ((hρ n).trans (by norm_num))
  choose Ψ S hΨ hS hR using hex
  have m0 : ∀ n, Measurable[(ObS (rho r0 n)).prod (inferInstance : MeasurableSpace ℝ)]
      fun q : (HField × Curve) × ℝ => (q.2, Ob (rho r0 n) q.1) := fun n => by
    have a1 : Measurable[(ObS (rho r0 n)).prod (inferInstance : MeasurableSpace ℝ)] (Prod.snd : (HField × Curve) × ℝ → ℝ) :=
      @measurable_snd _ _ (ObS (rho r0 n)) _
    have a2 : Measurable[(ObS (rho r0 n)).prod (inferInstance : MeasurableSpace ℝ)] fun q : (HField × Curve) × ℝ => Ob (rho r0 n) q.1 :=
      (comap_measurable (Ob (rho r0 n))).comp (@measurable_fst _ _ (ObS (rho r0 n)) _)
    exact a1.prodMk a2
  have hTV := tv_small (μ := (modelH 0).prod (S15A51.arm γ w)) (ν := (Mx γ θ x).prod κ) (F := fun n => ObS (rho r0 n)) (fun n => obS_le _)
    (fun m n h => obS_mono (rho_pos hr0 n) (rho_anti hr0 h)) (germ_rho hγ hw hw' hr0) (by
      rw [rho_zero]
      refine ob_ac (fld_ac hx hr0 hr02) fun N hN h0 => ?_
      have e : {c : Curve | c.stub r0 ∈ N} = {c | c.stub r1 ∈ (fun c : Curve => c.stub r0) ⁻¹' N} := by
        ext c
        show c.stub r0 ∈ N ↔ (c.stub r1).stub r0 ∈ N
        rw [Lib.N6_3.stub_stub c hr0 hr01]
      rw [e] at h0 ⊢
      exact hac _ (Lib.N6_3.measurable_stub r0 hN) h0)
  have hmod := fun n => read_model hγ hw hw' (rho_pos hr0 n) ((hρ n).trans (by norm_num)) (hR n)
  have hgA : ∀ᵐ c ∂S15A51.arm γ w, ArmGood c := (S15A51.ae_arm hγ hw hw').mono fun c hc => hc.1
  have key := transfer (μ := (modelH 0).prod (S15A51.arm γ w)) (ν := (Mx γ θ x).prod κ) (F := fun n => ObS (rho r0 n)) (fun n => obS_le _) hTV
    (T := TT γ L f) hC (fun q => hfC _)
    (fun N hN => by have := height_prob hN; exact aem_TT hγ hf hgA _)
    (fun N hN => by have := height_prob hN; exact aem_TT hγ hf (hκ.mono fun c hc => hc.1) _)
    (R := fun n q => f (Ψ n (q.2, Ob (rho r0 n) q.1))) (S := fun n => (fun q : (HField × Curve) × ℝ => (q.2, Ob (rho r0 n) q.1)) ⁻¹' S n)
    (fun n => (hf.comp (hΨ n)).comp (m0 n)) (fun n q => hfC _) (fun n => m0 n (hS n))
    (fun n => (hmod n).mono fun q hq b hb => congrArg f (hq.1 b hb))
    (fun n => (read_true hγ hx (hρ n) (hR n) hκ).mono fun q hq b hb => congrArg f (hq b hb))
    (fun δ hδ => Eventually.of_forall fun n => by
      have hm : MeasurableSet ((fun q : (HField × Curve) × ℝ => (q.2, Ob (rho r0 n) q.1)) ⁻¹' S n) :=
        (measurable_snd.prodMk ((measurable_Ob _).comp measurable_fst)) (hS n)
      exact (fail_tendsto hm ((hmod n).mono fun q hq => hq.2)).eventually (Iic_mem_nhds hδ))
  have h1 := (S15A51.product_model hγ hw hw').1 L hL f hf ⟨C, hfC⟩
  have h2 := key.add h1
  rw [zero_add] at h2
  refine h2.congr fun N => ?_
  exact sub_add_cancel _ _

end MoT.S15A52
