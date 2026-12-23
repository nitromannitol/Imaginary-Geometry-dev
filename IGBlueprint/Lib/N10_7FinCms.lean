import IGBlueprint.Lib.N10_7FinCker

/-!
# Node 10.7: the balanced cut is rarely missed

`cut_miss`: a complete piece launched at the cursor `m` has a balanced cut, up to a small probability, once
the grid is fine.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N10_6Fin

/-- The complete stages without a balanced scale at the selected scale. -/
def NG {X₀ : Type} (A : Set (Ob X₀)) (sel : Ob X₀ → ℕ) (ε R : ℝ) : Set (Ob X₀ × Stage) :=
  {z | z.1 ∈ A ∧ z.2.life = ⊤ ∧
    z.2 ∉ someGood W0 (bs (sel z.1)) ε (bs (sel z.1) * Real.sqrt R) (R * bs (sel z.1) / 2)}

theorem measurableSet_NG {X₀ : Type} [MeasurableSpace X₀] {A : Set (Ob X₀)} (hA : MeasurableSet A)
    {sel : Ob X₀ → ℕ} (hsel : Measurable sel) (ε R : ℝ) : MeasurableSet (NG A sel ε R) := by
  refine (measurable_fst hA).inter ((measurable_snd (PathMeasurable.measurable_life
    (measurableSet_singleton _))).inter ?_)
  have h := measurable_sel (f := fun n (a : Stage) =>
    a ∉ someGood W0 (bs n) ε (bs n * Real.sqrt R) (R * bs n / 2))
    (fun n => measurableSet_setOfPred.1 (measurableSet_someGood W0 (bs n) ε _ _).compl) hsel
  exact measurableSet_setOfPred.2 h

/-- **The balanced cut is rarely missed.** -/
theorem cut_miss {k : ℝ} (hk : ordinary k) {G : Set (List ℝ)} (hG : G.Finite) {a₁ a₂ : ℝ}
    (h1 : -2 < a₁) (h2 : -2 < a₂) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε ≤ ε₀,
    ∀ {Ω X₀ : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X₀] {P : Measure Ω}
      [IsProbabilityMeasure P] {s : Side} {prior : Ω → X₀} {F : Ω → Pass}, Pass.fresh P k prior F →
      (∀ ω, (F ω).k = k) → (∀ ω, (F ω).side = s) → ∀ (m : ℕ) {R : ℝ}, 2 ≤ R →
      ∀ {sel : Ob X₀ → ℕ}, Measurable sel → ∀ {A : Set (Ob X₀)}, MeasurableSet A →
      (∀ᵐ ω ∂P, Act (F ω) m → ob prior F m ω ∈ A →
        (∃ l ∈ G, ∃ r ∈ G, ((F ω).cursor m).w.hasWeights l r) ∧ ((F ω).cursor m).w.total .left = a₁ ∧
          ((F ω).cursor m).w.total .right = a₂ ∧
          ∀ x ∈ ((F ω).cursor m).w.marks, |x| ≤ bs (sel (ob prior F m ω))) →
      ∀ {η : ℝ≥0∞}, 0 < η → ∀ᶠ j : ℕ in atTop,
        P {ω | Act (F ω) m ∧ ob prior F m ω ∈ A ∧ (stg (F ω) m).life = ⊤ ∧
          (ob prior F m ω, stg (F ω) m) ∉ EE A sel ε R j} ≤
          ENNReal.ofReal (C * R ^ (-(1 / 4 : ℝ))) + η := by
  obtain ⟨C, ε₀, hC, hε₀, hcmp⟩ := unif_const (J := List ℝ × List ℝ) (hG.prod hG)
    (Q := fun p C ε₀ => p.1.sum = a₁ → p.2.sum = a₂ → ∀ ε ≤ ε₀, ∀ w : Word, w.hasWeights p.1 p.2 →
      w.ordered → ∀ b R : ℝ, 0 < b → (∀ x ∈ w.marks, |x| ≤ b) → 2 ≤ R →
        stageLaw k w ({a | a.life = ⊤} ∩ (someGood W0 b ε (b * Real.sqrt R) (R * b / 2))ᶜ) ≤
          ENNReal.ofReal (C * R ^ (-(1 / 4 : ℝ))))
    (fun p C C' c c' h hCC _ hcc e1 e2 ε hε w hw hwo b R hb hm hR =>
      (h e1 e2 ε (hε.trans hcc) w hw hwo b R hb hm hR).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg (by linarith) _))))
    (fun p => by
      by_cases h : p.1.sum = a₁ ∧ p.2.sum = a₂
      · obtain ⟨ε₀, C, hε₀, hC, h3⟩ := grid_miss hk.1 (l := p.1) (r := p.2) (by rw [h.1]; exact h1)
          (by rw [h.2]; exact h2)
        exact ⟨C, ε₀, hC, hε₀, fun _ _ => h3⟩
      · exact ⟨1, 1, one_pos, one_pos, fun e1 e2 => absurd ⟨e1, e2⟩ h⟩)
  refine ⟨C, ε₀, hC, hε₀, fun ε hε => ?_⟩
  intro Ω X₀ _ _ _ P _ s prior F hF hFk hFs m R hR sel hsel A hA hae η hη
  have hNG := measurableSet_NG hA hsel ε R
  have hAct := null_act hk hF hFk hFs m
  have hZ := ae_ob_act hF hFk m
  -- no balanced scale
  have hP1 : P {ω | Act (F ω) m ∧ (ob prior F m ω, stg (F ω) m) ∈ NG A sel ε R} ≤
      ENNReal.ofReal (C * R ^ (-(1 / 4 : ℝ))) := by
    refine stage_le hk hF hFk hFs m hNG (hae.mono fun ω hω hA' => ?_)
    by_cases hz : ob prior F m ω ∈ A
    · obtain ⟨⟨l, hl, r, hr, hw⟩, ht1, ht2, hmk⟩ := hω hA' hz
      have h3 := hcmp (l, r) ⟨hl, hr⟩ ((total_left hw).symm.trans ht1) ((total_right hw).symm.trans ht2)
        ε hε _ hw hA'.2.1 (bs (sel (ob prior F m ω))) R (bs_pos _) hmk hR
      refine le_trans (measure_mono ?_) h3
      exact fun a ha => ⟨ha.2.1, ha.2.2⟩
    · rw [show {a | (ob prior F m ω, a) ∈ NG A sel ε R} = ∅ from
        eq_empty_of_forall_notMem fun a h => hz h.1, measure_empty]
      exact bot_le
  -- irregular stages
  have hP2 : P {ω | Act (F ω) m ∧ (ob prior F m ω, stg (F ω) m) ∈ {z : Ob X₀ × Stage | z.2 ∉ Gd}} ≤ 0 := by
    refine stage_le hk hF hFk hFs m (measurable_snd measurableSet_Gd.compl)
      (Eventually.of_forall fun ω hA' => ?_)
    exact le_of_eq (ae_iff.1 (ae_Gd hk.1 hA'.2.1))
  -- the grid
  set BB : ℕ → Set (Ob X₀ × Stage) := fun j =>
    {z | z.1 ∈ A ∧ z.2.life = ⊤ ∧ z.2 ∈ Gd} ∩ (NG A sel ε R)ᶜ ∩ (EE A sel ε R j)ᶜ with hBB
  have hBm : ∀ j, MeasurableSet (BB j) := fun j =>
    (((measurable_fst hA).inter ((measurable_snd (PathMeasurable.measurable_life
      (measurableSet_singleton _))).inter (measurable_snd measurableSet_Gd))).inter hNG.compl).inter
      (measurableSet_EE hsel ε R j hA).compl
  have hlim : Tendsto (fun j => ((P.restrict {ω | Act (F ω) m}).map fun ω => (ob prior F m ω, stg (F ω) m))
      (BB j)) atTop (𝓝 0) := by
    have hfin : IsFiniteMeasure ((P.restrict {ω | Act (F ω) m}).map
      fun ω => (ob prior F m ω, stg (F ω) m)) := Measure.isFiniteMeasure_map _ _
    rw [← measure_empty (μ := (P.restrict {ω | Act (F ω) m}).map
      fun ω => (ob prior F m ω, stg (F ω) m))]
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty hBm
      (Eventually.of_forall fun z => ?_)
    by_cases h : z ∈ {z : Ob X₀ × Stage | z.1 ∈ A ∧ z.2.life = ⊤ ∧ z.2 ∈ Gd} ∩ (NG A sel ε R)ᶜ
    · obtain ⟨⟨h3, h4, h5⟩, h6⟩ := h
      have h7 : z.2 ∈ someGood W0 (bs (sel z.1)) ε (bs (sel z.1) * Real.sqrt R) (R * bs (sel z.1) / 2) := by
        by_contra hc; exact h6 ⟨h3, h4, hc⟩
      obtain ⟨q, hq⟩ := mem_iUnion.1 h7
      have := balStop_fine h5 (by rw [h4]; exact ENNReal.coe_lt_top) hq
      filter_upwards [this] with j hj
      exact iff_of_false (fun h => h.2 ⟨h3, h5, hj⟩) (notMem_empty z)
    · exact Eventually.of_forall fun j => iff_of_false (fun h' => h h'.1) (notMem_empty z)
  filter_upwards [hlim.eventually (gt_mem_nhds hη)] with j hj
  have hP3 : P {ω | Act (F ω) m ∧ (ob prior F m ω, stg (F ω) m) ∈ BB j} ≤ η := by
    refine le_trans (le_of_eq ?_) hj.le
    rw [Measure.map_apply_of_aemeasurable hZ (hBm j), Measure.restrict_apply₀' hAct]
    congr 1
    ext ω; exact and_comm
  refine (measure_mono (t := ({ω | Act (F ω) m ∧ (ob prior F m ω, stg (F ω) m) ∈ NG A sel ε R} ∪
    {ω | Act (F ω) m ∧ (ob prior F m ω, stg (F ω) m) ∈ {z : Ob X₀ × Stage | z.2 ∉ Gd}}) ∪
    {ω | Act (F ω) m ∧ (ob prior F m ω, stg (F ω) m) ∈ BB j}) ?_).trans ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans ((add_le_add hP1 hP2).trans (add_zero _).le)) hP3))
  rintro ω ⟨h3, h4, h5, h6⟩
  by_cases h7 : (ob prior F m ω, stg (F ω) m) ∈ NG A sel ε R
  · exact Or.inl (Or.inl ⟨h3, h7⟩)
  by_cases h8 : stg (F ω) m ∈ Gd
  · exact Or.inr ⟨h3, ⟨⟨h4, h5, h8⟩, h7⟩, h6⟩
  · exact Or.inl (Or.inr ⟨h3, h8⟩)

end IGBlueprint.Lib.N10_7Fin
