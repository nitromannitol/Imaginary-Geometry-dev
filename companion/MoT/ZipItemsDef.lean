import MoT.ZipDisk

/-! # Definitions and lemmas for `ZipItems` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Zip

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}
  {F : (e : Side) → Ω → For.Forest γ e.opp}

/-! ## The setting is that of Theorem 28.1 with `ρ₁ = ρ₂ = 0` -/

theorem sq_range (hγ : Range γ) : 0 < γ ∧ 2 < γ ^ 2 ∧ γ ^ 2 < 4 := by
  have h0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  exact ⟨h0, by nlinarith [hγ.1, Real.sqrt_nonneg 2], by nlinarith [hγ.2]⟩

theorem ctr_range (hγ : Range γ) : 4 < ctr γ ∧ ctr γ < 8 := by
  obtain ⟨h0, h1, h2⟩ := sq_range hγ
  unfold ctr dual
  exact ⟨by rw [lt_div_iff₀ (by positivity)]; linarith, by rw [div_lt_iff₀ (by positivity)]; linarith⟩

theorem pIdx_eq (hγ : Range γ) : pIdx γ = ctr γ / 4 ∧ 1 < pIdx γ ∧ pIdx γ < 2 := by
  obtain ⟨h0, h1, h2⟩ := sq_range hγ
  have : pIdx γ = ctr γ / 4 := by unfold pIdx ctr dual; field_simp; norm_num
  have h3 := ctr_range hγ
  exact ⟨this, by rw [this]; linarith, by rw [this]; linarith⟩

theorem topW_eq (γ : ℝ) : For.sideW γ 0 + For.midW γ + For.sideW γ 0 = topW γ := by
  unfold For.sideW For.midW topW; ring

theorem measurable_one : Measurable one :=
  measurable_pi_iff.2 fun n => by
    by_cases hn : n = 0
    · subst hn
      have : (fun x : HField × Curve => one x 0) = fun x => some ((0 : ℝ), (x.1, fun _ : Fin 1 => x.2)) := by
        funext x; simp [one, RawChain.single]
      rw [this]
      exact measurable_some.comp (measurable_const.prodMk (measurable_fst.prodMk (measurable_pi_iff.2 fun _ => measurable_snd)))
    · have : (fun x : HField × Curve => one x n) = fun _ => none := by funext x; simp [one, RawChain.single, hn]
      rw [this]; exact measurable_const

theorem isProb_chord {K : ℝ} (hK : 0 < K) : IsProbabilityMeasure (adjLaw K 0 0) := by
  have hw : (Word.adjacent 0 0).legal := Lib.N7_1.legal_adj (by norm_num) (by norm_num)
  obtain ⟨hm, hl⟩ := Lib.N9_4Fin.field_chord hK hw.1
  unfold adjLaw
  rw [← hl]
  have := Lib.N15_8Fin.isProb_field K (.adjacent 0 0)
  infer_instance

theorem measurable_attach {U : Window} {n : ℕ} : Measurable (attach (U := U) (n := n)) := by
  refine measurable_pi_iff.2 fun i => ?_
  let f : Option (ℝ × Fld U) × (Fin n → Curve) → Option (ℝ × Dec U n) := fun q => q.1.map fun r => (r.1, r.2, q.2)
  have hf : Measurable f := by
    intro A hA
    have hs : MeasurableEmbedding (some : ℝ × Fld U → Option (ℝ × Fld U)) :=
      ⟨Option.some_injective _, measurable_some, fun {B} hB => MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨B, hB, rfl⟩)⟩
    have h1 : MeasurableSet ((Prod.map some id : (ℝ × Fld U) × (Fin n → Curve) → _) ''
        ((fun q : (ℝ × Fld U) × (Fin n → Curve) => (some (q.1.1, q.1.2, q.2) : Option (ℝ × Dec U n))) ⁻¹' A)) :=
      (hs.prodMap MeasurableEmbedding.id).measurableSet_image.2
        ((measurable_some.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))) hA)
    have h2 : MeasurableSet ({q : Option (ℝ × Fld U) × (Fin n → Curve) | q.1 ∉ range some ∧ none ∈ A}) := by
      by_cases hn : (none : Option (ℝ × Dec U n)) ∈ A
      · simp only [hn, and_true]; exact measurable_fst hs.measurableSet_range.compl
      · simp [hn]
    convert h1.union h2 using 1
    ext ⟨o, y⟩
    cases o <;> simp [f]
  have h3 : Measurable fun p : RawChain (Fld U) × (ℕ → Fin n → Curve) => (p.1 i, p.2 i) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  exact hf.comp h3

theorem decorate_single (μ : Measure HField) (ν : Measure Curve) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure (oneCurve ν)] :
    ((μ.map RawChain.single).prod (Measure.infinitePi fun _ : ℕ => oneCurve ν)).map attach = (μ.prod ν).map one := by
  have hc : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have h0 : (Measure.infinitePi fun _ : ℕ => oneCurve ν).map (fun k => k 0) = oneCurve ν :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ => oneCurve ν) 0
  have l1 : (μ.map RawChain.single).prod (Measure.infinitePi fun _ : ℕ => oneCurve ν) =
      (μ.prod (Measure.infinitePi fun _ : ℕ => oneCurve ν)).map (Prod.map RawChain.single id) := by
    rw [← Measure.map_prod_map _ _ RawChain.measurable_single measurable_id, Measure.map_id]
  have l2 : (μ.prod (Measure.infinitePi fun _ : ℕ => oneCurve ν)).map (Prod.map id fun k => k 0) = μ.prod (oneCurve ν) := by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply 0), Measure.map_id, h0]
  have l3 : (μ.prod ν).map (Prod.map id fun (c : Curve) (_ : Fin 1) => c) = μ.prod (oneCurve ν) := by
    rw [← Measure.map_prod_map _ _ measurable_id hc, Measure.map_id]; rfl
  have hat : attach ∘ Prod.map (RawChain.single : HField → _) (id : (ℕ → Fin 1 → Curve) → _) =
      (RawChain.single : Dec hWin 1 → _) ∘ Prod.map id fun k => k 0 := by
    funext ⟨g, k⟩; funext n
    by_cases hn : n = 0 <;> simp [attach, RawChain.single, hn]
  have e1 : (μ.prod ν).map one = (μ.prod (oneCurve ν)).map (RawChain.single : Dec hWin 1 → _) := by
    rw [← l3, Measure.map_map RawChain.measurable_single (measurable_id.prodMap hc)]; rfl
  rw [l1, Measure.map_map measurable_attach (RawChain.measurable_single.prodMap measurable_id), hat,
    e1, ← l2]
  exact (Measure.map_map RawChain.measurable_single (measurable_id.prodMap (measurable_pi_apply 0))).symm

/-- **Test.** The wedge with its chord, as a chain with one bead, is the decorated wedge of Theorem 28.1 and DMS 1.16 with
`ρ₁ = ρ₂ = 0`. So every statement on `counterWedge γ 0 0` is one on the setting. -/
theorem one_law (hγ : Range γ) (H : Setting γ P h c) : HasLawOn P (fun ω => one (h ω, c ω)) (For.counterWedge γ 0 0) := by
  obtain ⟨h0, h1, h2⟩ := sq_range hγ
  have := isProb_chord (show 0 < ctr γ by linarith [(ctr_range hγ).1])
  have hQ : IsProbabilityMeasure (oneCurve (adjLaw (ctr γ) 0 0)) := by unfold oneCurve; infer_instance
  refine ⟨measurable_one.comp_aemeasurable H.law.1, ?_⟩
  have e1 : P.map (fun ω => one (h ω, c ω)) = ((thickField γ (topW γ)).prod (adjLaw (ctr γ) 0 0)).map one := by
    rw [← H.law.2]; exact (AEMeasurable.map_map_of_aemeasurable measurable_one.aemeasurable H.law.1).symm
  have e2 : rawWedge γ (topW γ) = (thickField γ (topW γ)).map RawChain.single :=
    ite_eq_left (show γ ^ 2 / 2 ≤ topW γ by unfold topW; linarith)
  have e3 : asProb (oneCurve (adjLaw (ctr γ) 0 0)) = oneCurve (adjLaw (ctr γ) 0 0) := ite_eq_left hQ
  rw [e1, ← decorate_single]
  show _ = rawDecorated γ (For.sideW γ 0 + For.midW γ + For.sideW γ 0) (oneCurve (adjLaw (ctr γ) 0 0))
  rw [topW_eq]
  unfold rawDecorated
  rw [e2, e3]

theorem HasLawOn.trans' {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : Ω → X} {μ : Measure X} {g : X → Y} {ν : Measure Y}
    (hf : HasLawOn P f μ) (hg : HasLawOn μ g ν) : HasLawOn P (fun ω => g (f ω)) ν := by
  have h1 : AEMeasurable g (P.map f) := hf.2 ▸ hg.1
  exact ⟨h1.comp_aemeasurable hf.1, by rw [← hg.2, ← hf.2]; exact (AEMeasurable.map_map_of_aemeasurable h1 hf.1).symm⟩

theorem HasLawOn.ae {X : Type} [MeasurableSpace X] {f : Ω → X} {μ : Measure X} (hf : HasLawOn P f μ) {p : X → Prop}
    (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ ω ∂P, p (f ω) := ae_of_ae_map hf.1 (hf.2.symm ▸ hp)

end MoT.Zip
