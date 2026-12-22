import IGBlueprint.Lib.N10_7FinPce
import IGBlueprint.Lib.N10_7FinCoup
import IGBlueprint.Lib.N10_7FinIn

/-!
# Node 10.7: fresh samples for a piece toward the tested end

`cut_ker`: at the balanced cut of the piece launched at the cursor `m` there is a sample which has, given the
past and the cut, the law of the chord with two marks at the gaps, and which is the rest of the piece up to a
small probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.N7_3Fin (Regular)

section Sel

variable {X₀ : Type} [MeasurableSpace X₀]

/-- The cut at the selected scale. -/
def cc (sel : Ob X₀ → ℕ) (ε R : ℝ) (j : ℕ) (z : Ob X₀ × Stage) : Curve :=
  cutM (gst (bs (sel z.1)) ε R j) z.2

/-- The rest after the cut at the selected scale. -/
def rr (sel : Ob X₀ → ℕ) (ε R : ℝ) (j : ℕ) (z : Ob X₀ × Stage) : Curve :=
  rpathAt W0 (Tm (gst (bs (sel z.1)) ε R j)) z.2

/-- The stages with a cut at the selected scale. -/
def EE (A : Set (Ob X₀)) (sel : Ob X₀ → ℕ) (ε R : ℝ) (j : ℕ) : Set (Ob X₀ × Stage) :=
  {z | z.1 ∈ A ∧ z.2 ∈ ES (gst (bs (sel z.1)) ε R j)}

theorem measurable_sel {S T : Type} [MeasurableSpace S] [MeasurableSpace T] {f : ℕ → S → T}
    (hf : ∀ n, Measurable (f n)) {sel : Ob X₀ → ℕ} (hs : Measurable sel) :
    Measurable fun z : Ob X₀ × S => f (sel z.1) z.2 :=
  (measurable_from_prod_countable_right (f := fun p : ℕ × S => f p.1 p.2) hf).comp
    ((hs.comp measurable_fst).prodMk measurable_snd)

variable {sel : Ob X₀ → ℕ} (hsel : Measurable sel) (ε R : ℝ) (j : ℕ)

include hsel

theorem measurable_cc : Measurable (cc sel ε R j) :=
  measurable_sel (f := fun n a => cutM (gst (bs n) ε R j) a)
    (fun n => measurable_cutM (gst_valid (bs n) ε R j)) hsel

theorem measurable_rr : Measurable (rr sel ε R j) :=
  measurable_sel (f := fun n a => rpathAt W0 (Tm (gst (bs n) ε R j)) a)
    (fun n => measurable_rpathAt W0 (measurable_Tm (gst_valid (bs n) ε R j))) hsel

theorem measurableSet_EE {A : Set (Ob X₀)} (hA : MeasurableSet A) :
    MeasurableSet (EE A sel ε R j) := by
  refine (measurable_fst hA).inter ?_
  have h := measurable_sel (f := fun n (a : Stage) => a ∈ ES (gst (bs n) ε R j))
    (fun n => measurableSet_setOfPred.1 (measurableSet_ES (gst_valid (bs n) ε R j))) hsel
  exact measurableSet_setOfPred.2 h

end Sel

/-- **A fresh sample at the balanced cut.** -/
theorem cut_ker {k : ℝ} (hk : ordinary k) {G : Set (List ℝ)} (hG : G.Finite) {a₁ a₂ ε : ℝ}
    (h1 : -2 < a₁) (h2 : -2 < a₂) (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {Ω X₀ : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X₀] {P : Measure Ω}
      [IsProbabilityMeasure P] {s : Side} {prior : Ω → X₀} {F : Ω → Pass}, Pass.fresh P k prior F →
      (∀ ω, (F ω).k = k) → (∀ ω, (F ω).side = s) → ∀ (m j : ℕ) {R : ℝ}, 2 ≤ R →
      ∀ {sel : Ob X₀ → ℕ}, Measurable sel → ∀ {A : Set (Ob X₀)}, MeasurableSet A →
      (∀ᵐ ω ∂P, Act (F ω) m → ob prior F m ω ∈ A →
        (∃ l ∈ G, ∃ r ∈ G, ((F ω).cursor m).w.hasWeights l r) ∧ ((F ω).cursor m).w.total .left = a₁ ∧
          ((F ω).cursor m).w.total .right = a₂ ∧
          ∀ x ∈ ((F ω).cursor m).w.marks, |x| ≤ bs (sel (ob prior F m ω))) →
      ∀ {Γ : ℕ → Curve → ℝ × ℝ}, (∀ n, Measurable (Γ n)) →
      (∀ n, ∀ a ∈ ES (gst (bs n) ε R j), Γ n (cutM (gst (bs n) ε R j) a) =
        (sI W0 (bs n) (Tm (gst (bs n) ε R j) a) a).2) →
      NullMeasurableSet {ω | Act (F ω) m ∧ (ob prior F m ω, stg (F ω) m) ∈ EE A sel ε R j} P ∧
      ∃ θ : Kernel Ω Curve, IsMarkovKernel θ ∧
        (∀ (A' : Set (Ob X₀ × Curve)) (B : Set Curve), MeasurableSet A' → MeasurableSet B →
          ∫⁻ ω in (fun ω => (ob prior F m ω, cc sel ε R j (ob prior F m ω, stg (F ω) m))) ⁻¹' A',
            θ ω B ∂P.restrict {ω | Act (F ω) m ∧ (ob prior F m ω, stg (F ω) m) ∈ EE A sel ε R j} =
          ∫⁻ ω in (fun ω => (ob prior F m ω, cc sel ε R j (ob prior F m ω, stg (F ω) m))) ⁻¹' A',
            K2 k a₁ a₂ (Γ (sel (ob prior F m ω)) (cc sel ε R j (ob prior F m ω, stg (F ω) m))) B
              ∂P.restrict {ω | Act (F ω) m ∧ (ob prior F m ω, stg (F ω) m) ∈ EE A sel ε R j}) ∧
        ∫⁻ ω, θ ω {c | c ≠ rr sel ε R j (ob prior F m ω, stg (F ω) m)}
          ∂P.restrict {ω | Act (F ω) m ∧ (ob prior F m ω, stg (F ω) m) ∈ EE A sel ε R j} ≤
          ENNReal.ofReal (C * R ^ (-c)) := by
  -- constants for finitely many lists
  obtain ⟨C, c, hC, hc, hcmp⟩ := unif_const (J := List ℝ × List ℝ) (hG.prod hG)
    (Q := fun p C c => 0 < C ∧ (p.1.sum = a₁ → p.2.sum = a₂ → ∀ w : Word, w.hasWeights p.1 p.2 → w.ordered →
      ∀ b R : ℝ, 0 < b → (∀ x ∈ w.marks, |x| ≤ b) → 2 ≤ R → ∀ S : PrefixStop, S.Valid →
      (∀ a ∈ ES S, 0 < Tm S a ∧ (sI W0 b (Tm S a) a).2 ∈ GP ε (b * Real.sqrt R) (R * b / 2)) →
      ∀ Γ : Curve → ℝ × ℝ, (∀ a ∈ ES S, Γ (cutM S a) = (sI W0 b (Tm S a) a).2) →
      ∀ D : Set (Curve × Curve), MeasurableSet D →
        stageLaw k w {a | a ∈ ES S ∧ (cutM S a, rpathAt W0 (Tm S) a) ∈ D} ≤
          ∫⁻ a in ES S, K2 k a₁ a₂ (Γ (cutM S a)) (Prod.mk (cutM S a) ⁻¹' D) ∂stageLaw k w +
            ENNReal.ofReal (C * R ^ (-c))))
    (fun p C C' c c' h hCC _ hcc => ⟨h.1.trans_le hCC, fun e1 e2 w hw hwo b R hb hm hR S hS hg Γ hΓ D hD => by
      refine (h.2 e1 e2 w hw hwo b R hb hm hR S hS hg Γ hΓ D hD).trans (add_le_add le_rfl
        (ENNReal.ofReal_le_ofReal ?_))
      have h3 : R ^ (-c) ≤ R ^ (-c') := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h5 : 0 ≤ R ^ (-c') := Real.rpow_nonneg (by linarith) _
      exact (mul_le_mul_of_nonneg_left h3 h.1.le).trans (mul_le_mul_of_nonneg_right hCC h5)⟩)
    (fun p => by
      by_cases h : p.1.sum = a₁ ∧ p.2.sum = a₂
      · obtain ⟨C, c, hC, hc, h3⟩ := cut_compare hk (l := p.1) (r := p.2) (by rw [h.1]; exact h1)
          (by rw [h.2]; exact h2) hε
        refine ⟨C, c, hC, hc, hC, fun _ _ => ?_⟩
        rw [h.1, h.2] at h3
        exact h3
      · exact ⟨1, 1, one_pos, one_pos, one_pos, fun e1 e2 => absurd ⟨e1, e2⟩ h⟩)
  refine ⟨C, c, hC, hc, ?_⟩
  intro Ω X₀ _ _ _ P _ s prior F hF hFk hFs m j R hR sel hsel A hA hae Γ hΓm hΓ
  have hEm := measurableSet_EE hsel ε R j hA
  have hcm := measurable_cc hsel ε R j
  have hrm := measurable_rr hsel ε R j
  have hAct := null_act hk hF hFk hFs m
  have hZ := ae_ob_act hF hFk m
  set E : Set Ω := {ω | Act (F ω) m ∧ (ob prior F m ω, stg (F ω) m) ∈ EE A sel ε R j} with hE
  have hEn : NullMeasurableSet E P := by
    have h3 := (nullMeasurableSet_restrict hAct).1 (hZ.nullMeasurableSet_preimage hEm)
    rwa [show (fun ω => (ob prior F m ω, stg (F ω) m)) ⁻¹' EE A sel ε R j ∩ {ω | Act (F ω) m} = E by
      ext ω; exact and_comm] at h3
  have hEA : P.restrict E ≤ P.restrict {ω | Act (F ω) m} := Measure.restrict_mono (fun _ h => h.1) le_rfl
  have hZE := hZ.mono_measure hEA
  have hresE : (P.restrict {ω | Act (F ω) m}).restrict
      ((fun ω => (ob prior F m ω, stg (F ω) m)) ⁻¹' EE A sel ε R j) = P.restrict E := by
    rw [Measure.restrict_restrict₀ (hZ.nullMeasurableSet_preimage hEm)]
    congr 1
    ext ω; exact and_comm
  refine ⟨hEn, ?_⟩
  -- the reference kernel
  have hκm : Measurable fun z : Ob X₀ × Curve => K2 k a₁ a₂ (Γ (sel z.1) z.2) :=
    (measurable_K2 hk.1 a₁ a₂).comp (measurable_sel (f := Γ) hΓm hsel)
  set κ : Kernel (Ob X₀ × Curve) Curve := ⟨_, hκm⟩ with hκ
  have hκf : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun z => Kw_univ_le _ _ _⟩⟩
  have hgood : ∀ n, ∀ a ∈ ES (gst (bs n) ε R j), 0 < Tm (gst (bs n) ε R j) a ∧
      (sI W0 (bs n) (Tm (gst (bs n) ε R j) a) a).2 ∈ GP ε (bs n * Real.sqrt R) (R * bs n / 2) :=
    fun n a ha => gst_good ha
  have hF1 : Measurable fun z : Ob X₀ × Stage => (z.1, cc sel ε R j z) := measurable_fst.prodMk hcm
  refine exists_ker (μ := P.restrict E) (F := fun ω => (ob prior F m ω, cc sel ε R j (ob prior F m ω, stg (F ω) m)))
    (hF1.comp_aemeasurable hZE) (Y := fun ω => rr sel ε R j (ob prior F m ω, stg (F ω) m))
    (hrm.comp_aemeasurable hZE) hκm ?_ (T' := Prod.snd) measurable_snd ?_
  · refine (ae_restrict_iff'₀ hEn).2 (Eventually.of_forall fun ω hω => ?_)
    obtain ⟨-, -, hω⟩ := hω
    have hbs : 0 < bs (sel (ob prior F m ω)) * Real.sqrt R :=
      mul_pos (bs_pos _) (Real.sqrt_pos.2 (by linarith))
    obtain ⟨hg1, hg2, -, -⟩ := gaps_cut hε hbs (hgood _ _ hω).2
    have e1 := hΓ _ _ hω
    show IsProbabilityMeasure (K2 k a₁ a₂ (Γ (sel (ob prior F m ω)) (cc sel ε R j (ob prior F m ω, stg (F ω) m))))
    rw [show cc sel ε R j (ob prior F m ω, stg (F ω) m) =
      cutM (gst (bs (sel (ob prior F m ω))) ε R j) (stg (F ω) m) from rfl, e1, K2_eq hk.1 _ _ hg1 hg2]
    exact StageLaw.isProbabilityMeasure_chordal hk.1 (two_ordered hg1 hg2)
  · intro S hS
    have hUm : MeasurableSet (EE A sel ε R j ∩ {z | ((z.1, cc sel ε R j z), rr sel ε R j z) ∈ S}) :=
      hEm.inter ((hF1.prodMk hrm) hS)
    have hg : Measurable ((EE A sel ε R j).indicator fun z : Ob X₀ × Stage =>
        κ (z.1, cc sel ε R j z) (Prod.mk (z.1, cc sel ε R j z) ⁻¹' S)) :=
      ((Kernel.measurable_kernel_prodMk_left hS).comp hF1).indicator hEm
    have e1 : (P.restrict E) {ω | ((ob prior F m ω, cc sel ε R j (ob prior F m ω, stg (F ω) m)),
        rr sel ε R j (ob prior F m ω, stg (F ω) m)) ∈ S} = P {ω | Act (F ω) m ∧
          (ob prior F m ω, stg (F ω) m) ∈ EE A sel ε R j ∩ {z | ((z.1, cc sel ε R j z), rr sel ε R j z) ∈ S}} := by
      rw [Measure.restrict_apply₀' hEn]
      congr 1
      ext ω
      constructor
      · exact fun h => ⟨h.2.1, h.2.2, h.1⟩
      · exact fun h => ⟨h.2.2, h.1, h.2.1⟩
    have e2 : ∫⁻ ω, K2 k a₁ a₂ (Γ (sel (ob prior F m ω)) (cc sel ε R j (ob prior F m ω, stg (F ω) m)))
        {c | ((ob prior F m ω, cc sel ε R j (ob prior F m ω, stg (F ω) m)), c) ∈ S} ∂P.restrict E =
        ∫⁻ ω in {ω | Act (F ω) m}, (EE A sel ε R j).indicator (fun z : Ob X₀ × Stage =>
          κ (z.1, cc sel ε R j z) (Prod.mk (z.1, cc sel ε R j z) ⁻¹' S)) (ob prior F m ω, stg (F ω) m) ∂P := by
      rw [← hresE, ← lintegral_indicator₀ (hZ.nullMeasurableSet_preimage hEm)]
      rfl
    refine le_trans (le_of_eq e1) ?_
    show _ ≤ ∫⁻ ω, K2 k a₁ a₂ (Γ (sel (ob prior F m ω)) (cc sel ε R j (ob prior F m ω, stg (F ω) m)))
        {c | ((ob prior F m ω, cc sel ε R j (ob prior F m ω, stg (F ω) m)), c) ∈ S} ∂P.restrict E + _
    rw [e2, stage_prob hk hF hFk hFs m hUm, stage_lint hk hF hFk hFs m hg]
    have hstep : ∀ᵐ ω ∂P.restrict {ω | Act (F ω) m}, stageLaw k ((F ω).cursor m).w
        {a | (ob prior F m ω, a) ∈ EE A sel ε R j ∩ {z | ((z.1, cc sel ε R j z), rr sel ε R j z) ∈ S}} ≤
        ∫⁻ a, (EE A sel ε R j).indicator (fun z : Ob X₀ × Stage =>
          κ (z.1, cc sel ε R j z) (Prod.mk (z.1, cc sel ε R j z) ⁻¹' S)) (ob prior F m ω, a)
            ∂stageLaw k ((F ω).cursor m).w + ENNReal.ofReal (C * R ^ (-c)) := by
      refine (ae_restrict_iff'₀ hAct).2 (hae.mono fun ω hω hA' => ?_)
      by_cases hz : ob prior F m ω ∈ A
      · obtain ⟨⟨l, hl, r, hr, hw⟩, ht1, ht2, hmk⟩ := hω hA' hz
        have hD : MeasurableSet {p : Curve × Curve | ((ob prior F m ω, p.1), p.2) ∈ S} :=
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hS
        have h3 := (hcmp (l, r) ⟨hl, hr⟩).2 ((total_left hw).symm.trans ht1) ((total_right hw).symm.trans ht2)
          _ hw hA'.2.1 (bs (sel (ob prior F m ω))) R (bs_pos _) hmk hR _
          (gst_valid (bs (sel (ob prior F m ω))) ε R j) (hgood _) _ (hΓ _) _ hD
        refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
        · congr 1
          ext a
          constructor
          · exact fun h => ⟨h.1.2, h.2⟩
          · exact fun h => ⟨⟨hz, h.1⟩, h.2⟩
        · congr 1
          rw [← lintegral_indicator (measurableSet_ES (gst_valid _ ε R j))]
          refine lintegral_congr fun a => ?_
          by_cases ha : a ∈ ES (gst (bs (sel (ob prior F m ω))) ε R j)
          · rw [indicator_of_mem ha, indicator_of_mem (show (ob prior F m ω, a) ∈ EE A sel ε R j from ⟨hz, ha⟩)]
            rfl
          · rw [indicator_of_notMem ha, indicator_of_notMem
              (show (ob prior F m ω, a) ∉ EE A sel ε R j from fun h => ha h.2)]
      · rw [show {a | (ob prior F m ω, a) ∈ EE A sel ε R j ∩ {z | ((z.1, cc sel ε R j z), rr sel ε R j z) ∈ S}} = ∅
          from eq_empty_of_forall_notMem fun a h => hz h.1.1, measure_empty]
        exact bot_le
    refine (lintegral_mono_ae hstep).trans ?_
    rw [lintegral_add_right _ measurable_const]
    refine add_le_add le_rfl ?_
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact (mul_le_mul_right prob_le_one _).trans (mul_one _).le

end IGBlueprint.Lib.N10_7Fin
