import IGBlueprint.Lib.N10_7FinCker
import IGBlueprint.Lib.N8_2FinCpl

/-!
# Node 10.7: fresh samples for the first piece away from the tested end

`far_ker`: the piece launched at the cursor `m` is coupled with a sample of a fixed chordal law, which is
fresh given the past, such that both have the same part up to the first exit from a selected ball.
`ker_joint`: the conditional law of a sample on joint events.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.N8_2Fin (outB isClosed_outB far_tv)
open IGBlueprint.Lib.N6_1 (massTot)

/-- The conditional law on joint events. -/
theorem ker_joint {Ω Z C : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace C]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Ω → Z} (hF : AEMeasurable F μ) {θ : Kernel Ω C}
    [IsFiniteKernel θ] {κ : Kernel Z C} [IsFiniteKernel κ]
    (h : ∀ (A : Set Z) (B : Set C), MeasurableSet A → MeasurableSet B →
      ∫⁻ ω in F ⁻¹' A, θ ω B ∂μ = ∫⁻ ω in F ⁻¹' A, κ (F ω) B ∂μ) {U : Set (Z × C)}
    (hU : MeasurableSet U) :
    ∫⁻ ω, θ ω {c | (F ω, c) ∈ U} ∂μ = ∫⁻ ω, κ (F ω) {c | (F ω, c) ∈ U} ∂μ := by
  set F' := hF.mk F with hF'
  have hFe : ∀ᵐ ω ∂μ, F ω = F' ω := hF.ae_eq_mk
  have hm : Measurable F' := hF.measurable_mk
  have hg : Measurable fun p : Ω × C => (F' p.1, p.2) := (hm.comp measurable_fst).prodMk measurable_snd
  have key : (μ ⊗ₘ θ).map (fun p : Ω × C => (F' p.1, p.2)) = (μ.map F') ⊗ₘ κ := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply hg (hA.prod hB), Measure.compProd_apply_prod hA hB,
      show (fun p : Ω × C => (F' p.1, p.2)) ⁻¹' A ×ˢ B = (F' ⁻¹' A) ×ˢ B from rfl,
      Measure.compProd_apply_prod (hm hA) hB, setLIntegral_map hA (Kernel.measurable_coe κ hB) hm]
    have hs : (F ⁻¹' A : Set Ω) =ᵐ[μ] F' ⁻¹' A := by
      filter_upwards [hFe] with ω h
      show (F ω ∈ A) = (F' ω ∈ A)
      rw [h]
    rw [← setLIntegral_congr hs, ← setLIntegral_congr hs, h A B hA hB]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hFe] with ω h
    rw [h]
  have h1 := congrArg (fun ν => ν U) key
  simp only [Measure.map_apply hg hU, Measure.compProd_apply (hg hU), Measure.compProd_apply hU] at h1
  rw [lintegral_map (Kernel.measurable_kernel_prodMk_left hU) hm] at h1
  refine Eq.trans (lintegral_congr_ae ?_) (h1.trans (lintegral_congr_ae ?_))
  · filter_upwards [hFe] with ω h
    show θ ω {c | (F ω, c) ∈ U} = θ ω {c | (F' ω, c) ∈ U}
    rw [h]
  · filter_upwards [hFe] with ω h
    show κ (F' ω) {c | (F' ω, c) ∈ U} = κ (F ω) {c | (F ω, c) ∈ U}
    rw [h]

/-- The path of a stage, as a measurable function. -/
def PM (a : Stage) : Curve := Curve.ofRaw (PathMeasurable.raw a)

theorem measurable_PM : Measurable PM := PathMeasurable.measurable_path'

/-- The chordal law as an image of the stage law. -/
theorem chordal_PM {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    (stageLaw k w).map PM = chordal k w := by
  refine Measure.map_congr ?_
  filter_upwards [ae_Gd hk hw] with a ha
  exact (Gd.path ha).symm

theorem sqrt_exp_le {δ k : ℝ} (hk : 0 < k) (hδ : 0 ≤ δ) (h : 2 * δ ^ 2 ≤ k) :
    √(Real.exp (2 * δ ^ 2 / k) - 1) ≤ 2 * δ / √k := by
  set x := 2 * δ ^ 2 / k with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := (div_le_one hk).2 h
  have h1 : Real.exp x - 1 ≤ 2 * x := by
    have h2 := Real.abs_exp_sub_one_sub_id_le (x := x) (by rwa [abs_of_nonneg hx0])
    have h3 := (le_abs_self _).trans h2
    nlinarith
  have hsk : 0 < √k := Real.sqrt_pos.2 hk
  refine Real.sqrt_le_iff.2 ⟨by positivity, h1.trans (le_of_eq ?_)⟩
  rw [div_pow, Real.sq_sqrt hk.le, hx]
  ring

/-- The part up to the exit from the selected ball. -/
def thr {X₀ : Type} (A : Set (Ob X₀)) (sel : Ob X₀ → ℕ) (z : Ob X₀ × Curve) : Curve :=
  if z.1 ∈ A then z.2.through (outB (bs (sel z.1))) else .const (pt 0)

theorem measurable_thr {X₀ : Type} [MeasurableSpace X₀] {A : Set (Ob X₀)} (hA : MeasurableSet A)
    {sel : Ob X₀ → ℕ} (hsel : Measurable sel) : Measurable (thr A sel) :=
  Measurable.ite (measurable_fst hA) (measurable_sel (f := fun n (c : Curve) => c.through (outB (bs n)))
    (fun _ => N6_1C.measurable_through (isClosed_outB _)) hsel) measurable_const

/-- **A fresh sample with the same first part.** -/
theorem far_ker {k : ℝ} (hk : ordinary k) {Ω X₀ : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace X₀] {P : Measure Ω} [IsProbabilityMeasure P] {s : Side} {prior : Ω → X₀}
    {F : Ω → Pass} (hF : Pass.fresh P k prior F) (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s)
    (m : ℕ) {v₀ : Word} (hv : v₀.ready) {δ : ℝ} (hδ : 0 ≤ δ) (hδk : 2 * δ ^ 2 ≤ k)
    {sel : Ob X₀ → ℕ} (hsel : Measurable sel) {A : Set (Ob X₀)} (hA : MeasurableSet A)
    (hae : ∀ᵐ ω ∂P, Act (F ω) m → ob prior F m ω ∈ A → ∃ X, 10 * bs (sel (ob prior F m ω)) ≤ X ∧
      |massTot ((F ω).cursor m).w v₀ * bs (sel (ob prior F m ω)) / X| ≤ δ ∧
      ∀ s r, 0 ≤ r → r < X → ((F ω).cursor m).w.cum s r = v₀.cum s r) :
    ∃ θ : Kernel Ω Curve, IsMarkovKernel θ ∧
      (∀ (A' : Set (Ob X₀)) (B : Set Curve), MeasurableSet A' → MeasurableSet B →
        ∫⁻ ω in ob prior F m ⁻¹' A', θ ω B ∂P.restrict {ω | Act (F ω) m} =
          ∫⁻ ω in ob prior F m ⁻¹' A', chordal k v₀ B ∂P.restrict {ω | Act (F ω) m}) ∧
      ∫⁻ ω, θ ω {c | ob prior F m ω ∈ A ∧ c.through (outB (bs (sel (ob prior F m ω)))) ≠
        (pth (F ω) m).through (outB (bs (sel (ob prior F m ω))))} ∂P.restrict {ω | Act (F ω) m} ≤
        ENNReal.ofReal (2 * δ / √k) := by
  have hAct := null_act hk hF hFk hFs m
  have hZ := ae_ob_act hF hFk m
  have hob : AEMeasurable (ob prior F m) (P.restrict {ω | Act (F ω) m}) := measurable_fst.comp_aemeasurable hZ
  have hTm := measurable_thr hA hsel
  have hvP : IsProbabilityMeasure (chordal k v₀) := StageLaw.isProbabilityMeasure_chordal hk.1 hv.1
  have hYm : Measurable fun z : Ob X₀ × Stage => thr A sel (z.1, PM z.2) :=
    hTm.comp (measurable_fst.prodMk (measurable_PM.comp measurable_snd))
  obtain ⟨θ, h0, h1, h2⟩ := exists_ker (μ := P.restrict {ω | Act (F ω) m}) (F := ob prior F m) hob
    (Y := fun ω => thr A sel (ob prior F m ω, PM (stg (F ω) m))) (hYm.comp_aemeasurable hZ)
    (κ := fun _ => chordal k v₀) measurable_const (Eventually.of_forall fun _ => hvP)
    (T' := thr A sel) hTm (e := ENNReal.ofReal (2 * δ / √k)) (by
      intro S hS
      have hUm : MeasurableSet {z : Ob X₀ × Stage | (z.1, thr A sel (z.1, PM z.2)) ∈ S} :=
        (measurable_fst.prodMk hYm) hS
      have e1 : (P.restrict {ω | Act (F ω) m}) {ω | (ob prior F m ω, thr A sel (ob prior F m ω,
          PM (stg (F ω) m))) ∈ S} = P {ω | Act (F ω) m ∧ (ob prior F m ω, stg (F ω) m) ∈
            {z : Ob X₀ × Stage | (z.1, thr A sel (z.1, PM z.2)) ∈ S}} := by
        rw [Measure.restrict_apply₀' hAct]
        congr 1
        ext ω; exact and_comm
      rw [e1, stage_prob hk hF hFk hFs m hUm]
      have hstep : ∀ᵐ ω ∂P.restrict {ω | Act (F ω) m}, stageLaw k ((F ω).cursor m).w
          {a | (ob prior F m ω, a) ∈ {z : Ob X₀ × Stage | (z.1, thr A sel (z.1, PM z.2)) ∈ S}} ≤
          chordal k v₀ {c | (ob prior F m ω, thr A sel (ob prior F m ω, c)) ∈ S} +
            ENNReal.ofReal (2 * δ / √k) := by
        refine (ae_restrict_iff'₀ hAct).2 (hae.mono fun ω hω hA' => ?_)
        have hSm : MeasurableSet {c : Curve | (ob prior F m ω, thr A sel (ob prior F m ω, c)) ∈ S} :=
          (measurable_const.prodMk (hTm.comp (measurable_const.prodMk measurable_id))) hS
        have e2 : stageLaw k ((F ω).cursor m).w
            {a | (ob prior F m ω, a) ∈ {z : Ob X₀ × Stage | (z.1, thr A sel (z.1, PM z.2)) ∈ S}} =
            chordal k ((F ω).cursor m).w {c | (ob prior F m ω, thr A sel (ob prior F m ω, c)) ∈ S} := by
          rw [← chordal_PM hk.1 hA'.2.1, Measure.map_apply measurable_PM hSm]
          rfl
        rw [e2]
        by_cases hz : ob prior F m ω ∈ A
        · obtain ⟨X, hX, hM, hcum⟩ := hω hA' hz
          have hD : MeasurableSet {d : Curve | (ob prior F m ω, d) ∈ S} := measurable_prodMk_left hS
          have e3 : {c | (ob prior F m ω, thr A sel (ob prior F m ω, c)) ∈ S} =
              (fun c : Curve => c.through (outB (bs (sel (ob prior F m ω))))) ⁻¹'
                {d | (ob prior F m ω, d) ∈ S} := by
            ext c
            show (_, thr A sel (_, c)) ∈ S ↔ _
            rw [thr, ite_eq_left hz]; rfl
          rw [e3]
          refine (far_tv hk.1 hA'.2 hv (bs_pos _) hX hcum hD).trans
            (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
          refine le_trans (Real.sqrt_le_sqrt (sub_le_sub_right (Real.exp_le_exp.2 ?_) _))
            (sqrt_exp_le hk.1 hδ hδk)
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ two_pos.le) hk.1.le
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hM 2
        · have hwP : IsProbabilityMeasure (chordal k ((F ω).cursor m).w) :=
            StageLaw.isProbabilityMeasure_chordal hk.1 hA'.2.1
          by_cases h3 : (ob prior F m ω, Curve.const (pt 0)) ∈ S
          · rw [show {c | (ob prior F m ω, thr A sel (ob prior F m ω, c)) ∈ S} = univ from
              eq_univ_of_forall fun c => by
                show (_, thr A sel (_, c)) ∈ S
                rw [thr, ite_eq_right hz]; exact h3, measure_univ, measure_univ]
            exact le_self_add
          · rw [show {c | (ob prior F m ω, thr A sel (ob prior F m ω, c)) ∈ S} = ∅ from
              eq_empty_of_forall_notMem fun c hc => h3 (by
                change (_, thr A sel (_, c)) ∈ S at hc
                rwa [thr, ite_eq_right hz] at hc), measure_empty]
            exact bot_le
      refine (lintegral_mono_ae hstep).trans ?_
      rw [lintegral_add_right _ measurable_const]
      refine add_le_add le_rfl ?_
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact (mul_le_mul_right prob_le_one _).trans (mul_one _).le)
  refine ⟨θ, h0, h1, le_trans (lintegral_mono_ae ?_) h2⟩
  have hGd : ∀ᵐ ω ∂P.restrict {ω | Act (F ω) m}, stg (F ω) m ∈ Gd := by
    have h3 : P {ω | Act (F ω) m ∧ (ob prior F m ω, stg (F ω) m) ∈ {z : Ob X₀ × Stage | z.2 ∉ Gd}} ≤ 0 :=
      stage_le hk hF hFk hFs m (measurable_snd measurableSet_Gd.compl)
        (Eventually.of_forall fun ω hA' => le_of_eq (ae_iff.1 (ae_Gd hk.1 hA'.2.1)))
    refine (ae_restrict_iff'₀ hAct).2 (ae_iff.2 (le_antisymm (le_trans (measure_mono ?_) h3) bot_le))
    intro ω hω
    simpa only [mem_ofPred_eq, Classical.not_imp] using hω
  filter_upwards [hGd] with ω hω
  refine measure_mono fun c hc => ?_
  obtain ⟨h3, h4⟩ := hc
  show thr A sel (_, c) ≠ thr A sel (_, PM (stg (F ω) m))
  rw [thr, thr, ite_eq_left h3, ite_eq_left h3, show PM (stg (F ω) m) = pth (F ω) m from (Gd.path hω).symm]
  exact h4

end IGBlueprint.Lib.N10_7Fin
