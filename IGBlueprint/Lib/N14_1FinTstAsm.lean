import IGBlueprint.Lib.N14_1FinTstMea
import IGBlueprint.Lib.N14_1FinTstKer

/-!
# Node 14.1, uniqueness: the assembly

**`tests_of_steps`**: the single transition of 11.4, the overlap and the cover give the tests, and
**`uniq_of_steps`** the uniqueness of the bichordal law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1FinTst
open IGBlueprint

attribute [-instance] curveTopology

variable {k a θ ε : ℝ} {w : Word} {n : ℕ} {M : ℝ≥0∞} {D E A : Set Curve} {L fil R : Curve → Curve}
  {B B' : Kernel Curve Curve}

theorem Step.mono (h : Step k w a θ n M ε D E A L fil R B B') {M' : ℝ≥0∞} (hM : M ≤ M') :
    Step k w a θ n M' ε D E A L fil R B B' := by
  have key : ∀ {X : Type} [MeasurableSpace X] (μ : Measure X), M • μ ≤ M' • μ := fun μ => by
    refine Measure.le_iff.2 fun s _ => ?_
    rw [Measure.smul_apply, Measure.smul_apply]
    exact mul_le_mul' hM le_rfl
  exact { h with
    fwd_up := fun x h1 h2 => (h.fwd_up x h1 h2).trans (key _)
    fwd_low := fun x h1 h2 => (h.fwd_low x h1 h2).trans (key _)
    bwd_up := fun x h1 h2 => (h.bwd_up x h1 h2).trans (key _)
    bwd_low := fun x h1 h2 => (h.bwd_low x h1 h2).trans (key _) }

/-- The longer left records: those whose completion has standard ends and is tested. -/
def Gd (a θ : ℝ) (n : ℕ) (A : Set Curve) (L fil : Curve → Curve) : Set Curve :=
  {r | fil r ∈ A ∧ Filled a θ n (fil r) ∧ L (fil r) = r}

theorem Step.measG (h : Step k w a θ n M ε D E A L fil R B B') : MeasurableSet (Gd a θ n A L fil) :=
  (h.measF h.measA).inter ((h.measF (measurableSet_filled a θ n)).inter
    (measurableSet_eq_fun (h.measL.comp h.measF) measurable_id))

/-- Two longer left records, also at different labels, have reference laws with a common part. -/
theorem Step.overlap {M' : ℝ≥0∞} {ε' : ℝ} {E' A' : Set Curve} {L' fil' : Curve → Curve} {C C' : Kernel Curve Curve}
    (h : Step k w a θ n M ε D E A L fil R B B') (h' : Step k w a θ n M' ε' D E' A' L' fil' R C C')
    (hO : ∀ z z', Filled a θ n z → Filled a θ n z' →
      ¬ ((lawR k w z).restrict D).map R ⟂ₘ ((lawR k w z').restrict D).map R)
    {r r' : Curve} (hr : r ∈ Gd a θ n A L fil) (hr' : r' ∈ Gd a θ n A' L' fil') : ¬ B r ⟂ₘ C r' := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h1', h2', h3'⟩ := hr'
  have u := h.fwd_up _ h1 h2.left
  have u' := h'.fwd_up _ h1' h2'.left
  rw [h3] at u
  rw [h3'] at u'
  intro hs
  exact hO _ _ h2 h2' (hs.mono_ac (Measure.absolutelyContinuous_of_le_smul u)
    (Measure.absolutelyContinuous_of_le_smul u'))

variable {σ : Measure (Curve × Curve)}

/-- **The bounds of one label for one candidate law.** -/
theorem Step.joint (h : Step k w a θ n M ε D E A L fil R B B') (hσ : Bichord k w σ) (hD : MeasurableSet D)
    (hE : MeasurableSet E) (hR : Measurable R) (hM0 : M ≠ 0) (hM : M ≠ ∞) :
    let Q := (σ.restrict (A ×ˢ D)).map (Prod.map L R)
    M⁻¹ • (((σ.map Prod.fst).restrict E).map L ⊗ₘ B) ≤ Q ∧ Q ≤ M • (((σ.map Prod.fst).restrict A).map L ⊗ₘ B) ∧
    M⁻¹ • ((((σ.map Prod.snd).restrict D).map R) ⊗ₘ B').map Prod.swap ≤ Q ∧
    Q ≤ M • ((((σ.map Prod.snd).restrict D).map R) ⊗ₘ B').map Prod.swap := by
  have := hσ.1
  have := h.finB
  have := h.finB'
  have hord := hσ.2.1
  have hlR : ∀ᵐ x ∂σ.map Prod.fst, Lft x := (ae_map_iff measurable_fst.aemeasurable measurableSet_lft).2
    (hord.mono fun z hz => ⟨hz.1.1, hz.1.2.2.1, hz.2.2.1⟩)
  obtain ⟨K, hK, e1, e2⟩ := joint_of_given hσ.2.2.2
  obtain ⟨K', hK', e1', e2'⟩ := joint_of_given (given_swap hσ.2.2.1)
  have e3 : (σ.map Prod.swap).map Prod.fst = σ.map Prod.snd := Measure.map_map measurable_fst measurable_swap
  rw [e3] at e1' e2'
  have : IsFiniteMeasure (σ.map Prod.snd) := Measure.isFiniteMeasure_map _ _
  have hlL : ∀ᵐ y ∂σ.map Prod.snd, Rgt y := (ae_map_iff measurable_snd.aemeasurable measurableSet_rgt).2
    (hord.mono fun z hz => ⟨hz.1.2.1, hz.1.2.2.2.1, hz.2.2.2⟩)
  intro Q
  have hQ : Q = (((σ.map Prod.swap).restrict (D ×ˢ A)).map (Prod.map R L)).map Prod.swap := by
    have hm : Measurable (Prod.map R L) := hR.prodMap h.measL
    have hm' : Measurable (Prod.map L R) := h.measL.prodMap hR
    rw [Measure.map_map measurable_swap hm, Measure.restrict_map measurable_swap (hD.prod h.measA),
      Measure.map_map (measurable_swap.comp hm) measurable_swap]
    show (σ.restrict (A ×ˢ D)).map _ = _
    congr 1
    congr 1
    ext z
    exact And.comm
  refine ⟨?_, ?_, ?_, ?_⟩
  · show _ ≤ (σ.restrict (A ×ˢ D)).map (Prod.map L R)
    conv_rhs => rw [e2]
    refine rec_low h.measA hE hD h.measL hR hM0 hM ?_
    filter_upwards [hlR, e1] with x h1 h2 h3
    rw [← h2]
    exact ⟨h.sub x h3 h1, h.fwd_low x h3 h1⟩
  · show (σ.restrict (A ×ˢ D)).map (Prod.map L R) ≤ _
    conv_lhs => rw [e2]
    refine rec_up h.measA hD h.measL hR ?_
    filter_upwards [hlR, e1] with x h1 h2 h3
    rw [← h2]
    exact h.fwd_up x h3 h1
  · rw [hQ, ← Measure.map_smul (hf := measurable_swap.aemeasurable)]
    refine Measure.map_mono ?_ measurable_swap
    conv_rhs => rw [e2']
    refine rec_low hD hD h.measA hR h.measL hM0 hM ?_
    filter_upwards [hlL, e1'] with y h1 h2 h3
    rw [← h2]
    exact ⟨h3, h.bwd_low y h3 h1⟩
  · rw [hQ, ← Measure.map_smul (hf := measurable_swap.aemeasurable)]
    refine Measure.map_mono ?_ measurable_swap
    conv_lhs => rw [e2']
    refine rec_up hD h.measA hR h.measL ?_
    filter_upwards [hlL, e1'] with y h1 h2 h3
    rw [← h2]
    exact h.bwd_up y h3 h1

/-- The two windows of a curve in the families `K` are close to one of finitely many pairs of models. -/
theorem finite_labels {K : End → Set Curve} (hK : ∀ e, IsCompact (K e)) {a : ℝ} (r : (End → Curve) → ℝ)
    (hr : ∀ γ, (∀ e, γ e ∈ K e) → 0 < r γ) :
    ∃ t : Finset (End → Curve), (∀ γ ∈ t, ∀ e, γ e ∈ K e) ∧ ∀ n, InK a n K ⊆ ⋃ γ ∈ t, LongL a (r γ) n γ := by
  have hc : IsCompact (Set.pi univ K) := isCompact_univ_pi hK
  obtain ⟨t, h1, h2⟩ := hc.elim_nhds_subcover (fun γ => {γ' | ∀ e, dist (γ' e) (γ e) < r γ}) fun γ hγ => by
    refine (eventually_all.2 fun e => ?_ : ∀ᶠ γ' in 𝓝 γ, ∀ e, dist (γ' e) (γ e) < r γ)
    have h : Tendsto (fun γ' : End → Curve => γ' e) (𝓝 γ) (𝓝 (γ e)) := (continuous_apply e).continuousAt
    exact h.eventually (Metric.ball_mem_nhds (γ e) (hr γ fun e => hγ e trivial))
  refine ⟨t, fun γ h e => h1 γ h e trivial, fun n x hx => ?_⟩
  have h3 : (fun e => arc (4 * a) (moveHeight (lev n e) x)) ∈ Set.pi univ K := fun e _ => (hx e).1
  obtain ⟨γ, h4, h5⟩ := mem_iUnion₂.1 (h2 h3)
  exact mem_iUnion₂.2 ⟨γ, h4, fun e => ⟨h5 e, (hx e).2⟩⟩

/-- The integral over the tested curves in terms of the records. -/
theorem cover_bound {ρ : Measure Curve} [IsProbabilityMeasure ρ] {m : ℕ} {E A : Fin m → Set Curve}
    {L : Fin m → Curve → Curve} {ε : Fin m → ℝ} (hE : ∀ i, MeasurableSet (E i)) (hA : ∀ i, MeasurableSet (A i))
    (hL : ∀ i, Measurable (L i)) (hEn : ∀ i, ∀ᵐ x ∂ρ, x ∈ E i → dist (L i x) x ≤ ε i)
    (hAn : ∀ i, ∀ x ∈ A i, dist (L i x) x ≤ ε i) (hε : ∀ i, 0 ≤ ε i) (hc : 1 / 2 ≤ ρ (⋃ i, E i))
    {f : Curve → ℝ} {Λ : NNReal} (hf : LipschitzWith Λ f) (h01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∫ x, f x ∂ρ ≤ 1 / 2 + ∑ i, ∫ x, f x ∂(ρ.restrict (E i)).map (L i) + Λ * ∑ i, ε i ∧
      ∀ i, ∫ x, f x ∂(ρ.restrict (A i)).map (L i) ≤ ∫ x, f x ∂ρ + Λ * ∑ i, ε i := by
  have hfm : Measurable f := hf.continuous.measurable
  have hint : ∀ (μ : Measure Curve) [IsFiniteMeasure μ] (g : Curve → Curve), Measurable g → Integrable (fun x => f (g x)) μ :=
    fun μ _ g hg => Integrable.of_bound (hfm.comp hg).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h01 _).1]; exact (h01 _).2)
  have hint0 : ∀ (μ : Measure Curve) [IsFiniteMeasure μ], Integrable f μ := fun μ _ => hint μ id measurable_id
  have hlip : ∀ x y, f x ≤ f y + Λ * dist x y := fun x y => by
    have h := hf.dist_le_mul x y
    rw [Real.dist_eq] at h
    linarith [le_abs_self (f x - f y)]
  have hr : ∀ S : Set Curve, ρ.real S ≤ 1 := fun S => measureReal_le_one
  have hsum : ∀ i, ε i ≤ ∑ i, ε i := fun i => Finset.single_le_sum (fun j _ => hε j) (Finset.mem_univ i)
  refine ⟨?_, fun i => ?_⟩
  · have hU : MeasurableSet (⋃ i, E i) := MeasurableSet.iUnion hE
    have h1 : ∫ x in (⋃ i, E i)ᶜ, f x ∂ρ ≤ 1 / 2 := by
      calc ∫ x in (⋃ i, E i)ᶜ, f x ∂ρ ≤ ∫ x in (⋃ i, E i)ᶜ, (1 : ℝ) ∂ρ :=
            integral_mono (hint0 _) (integrable_const _) fun x => (h01 x).2
        _ = ρ.real (⋃ i, E i)ᶜ := by simp
        _ ≤ 1 / 2 := by
            rw [probReal_compl_eq_one_sub hU]
            have : (1 / 2 : ℝ) ≤ ρ.real (⋃ i, E i) := by
              have h := ENNReal.toReal_mono (measure_ne_top ρ _) hc
              simpa [Measure.real] using h
            linarith
    have h2 : ∫ x in ⋃ i, E i, f x ∂ρ ≤ ∑ i, ∫ x in E i, f x ∂ρ := by
      have h3 : ∫ x, f x ∂(ρ.restrict (⋃ i, E i)) ≤ ∫ x, f x ∂(∑ i, ρ.restrict (E i)) := by
        refine integral_mono_measure ?_ (ae_of_all _ fun x => (h01 x).1) (hint0 _)
        have := Measure.restrict_iUnion_le (μ := ρ) (s := E)
        rwa [Measure.sum_fintype] at this
      rwa [integral_finsetSum_measure fun i _ => hint0 _] at h3
    have h4 : ∀ i, ∫ x in E i, f x ∂ρ ≤ ∫ x, f x ∂(ρ.restrict (E i)).map (L i) + Λ * ε i := fun i => by
      rw [integral_map (hL i).aemeasurable hfm.aestronglyMeasurable]
      calc ∫ x in E i, f x ∂ρ ≤ ∫ x in E i, (f (L i x) + Λ * ε i) ∂ρ := by
            refine integral_mono_ae (hint0 _) ((hint _ _ (hL i)).add (integrable_const _)) ?_
            filter_upwards [ae_restrict_of_ae (hEn i), ae_restrict_mem (hE i)] with x h5 h6
            refine (hlip x (L i x)).trans ?_
            rw [dist_comm]
            exact add_le_add_right (mul_le_mul_of_nonneg_left (h5 h6) Λ.2) _
        _ = ∫ x in E i, f (L i x) ∂ρ + ρ.real (E i) * (Λ * ε i) := by
            rw [integral_add (hint _ _ (hL i)) (integrable_const _)]
            simp
        _ ≤ _ := add_le_add_right (mul_le_of_le_one_left (mul_nonneg Λ.2 (hε i)) (hr _)) _
    rw [← integral_add_compl hU (hint0 _)]
    have h5 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h4 i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h5
    linarith
  · rw [integral_map (hL i).aemeasurable hfm.aestronglyMeasurable]
    calc ∫ x in A i, f (L i x) ∂ρ ≤ ∫ x in A i, (f x + Λ * ε i) ∂ρ := by
          refine integral_mono_ae (hint _ _ (hL i)) ((hint0 _).add (integrable_const _)) ?_
          filter_upwards [ae_restrict_mem (hA i)] with x h6
          exact (hlip (L i x) x).trans (add_le_add_right (mul_le_mul_of_nonneg_left (hAn i x h6) Λ.2) _)
      _ = ∫ x in A i, f x ∂ρ + ρ.real (A i) * (Λ * ε i) := by
          rw [integral_add (hint0 _) (integrable_const _)]
          simp
      _ ≤ ∫ x, f x ∂ρ + Λ * ∑ i, ε i := by
          refine add_le_add (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun x => (h01 x).1)
            (hint0 _)) ?_
          exact (mul_le_of_le_one_left (mul_nonneg Λ.2 (hε i)) (hr _)).trans
            (mul_le_mul_of_nonneg_left (hsum i) Λ.2)

/-- **The tests from the three steps.** -/
theorem tests_of_steps (hT : Trans11_4 k w) (hO : Overlap k w) (hC : Cover k w) :
    ∀ ν π, Bichord k w ν → Bichord k w π →
      ∃ F : Frame, Nonempty (Tested F (ν.map Prod.fst)) ∧ Nonempty (Tested F (π.map Prod.fst)) := by
  intro ν π hν hπ
  obtain ⟨a₀, ha₀, hT⟩ := hT
  obtain ⟨a, haa, θ, hθ, hθ', K, hK, hcov⟩ := hC a₀ ha₀
  have ha : 0 < a := ha₀.trans_le haa
  obtain ⟨ρ₀, hρ₀, R, hR, hT⟩ := hT a haa θ hθ hθ'
  obtain ⟨N₀, hO⟩ := hO a ha θ hθ hθ' ρ₀ hρ₀
  choose! ρ₁ M N ε hρ₁ hM hε hS using hT
  obtain ⟨t, ht, hcv⟩ := finite_labels (fun e => (hK e).1) (a := a) ρ₁ fun γ h => hρ₁ γ fun e => (hK e).2 _ (h e)
  obtain ⟨N₁, h₁⟩ := hcov ν hν
  obtain ⟨N₂, h₂⟩ := hcov π hπ
  -- the labels, the first level and the constant
  set e := t.equivFin.symm with he
  let γ : Fin t.card → End → Curve := fun i => (e i).1
  have hγ : ∀ i j, Model a θ (γ i j) := fun i j => (hK j).2 _ (ht _ (e i).2 j)
  set N' : ℕ := N₀ + N₁ + N₂ + ∑ i, N (γ i) with hN'
  have hN : ∀ i n, N (γ i) ≤ n + N' := fun i n => by
    have := Finset.single_le_sum (f := fun i => N (γ i)) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  set M' : ℝ≥0∞ := 1 + ∑ i, M (γ i) with hM'
  have hM0 : M' ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'
  have hM1 : M' ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.sum_ne_top.2 fun i _ => hM _ (hγ i)⟩
  choose A L fil B B' hst using fun (n : ℕ) (i : Fin t.card) => hS (γ i) (hγ i) (n + N') (hN i n)
  have hst' : ∀ n i, Step k w a θ (n + N') M' (ε (γ i) (n + N')) (RightD a θ ρ₀ (n + N'))
      (LongL a (ρ₁ (γ i)) (n + N') (γ i)) (A n i) (L n i) (fil n i) (R (n + N')) (B n i) (B' n i) := fun n i =>
    (hst n i).mono ((Finset.single_le_sum (f := fun i => M (γ i)) (fun j _ => bot_le) (Finset.mem_univ i)).trans
      le_add_self)
  have hD : ∀ n, MeasurableSet (RightD a θ ρ₀ n) := measurableSet_rightD ha θ ρ₀
  have hE : ∀ n i, MeasurableSet (LongL a (ρ₁ (γ i)) n (γ i)) := fun n i => measurableSet_longL ha _ _ _
  let F : Frame :=
    { m := t.card, δ := 1 / 2, c := M'⁻¹, C := M'
      δ_nonneg := by norm_num, δ_lt := by norm_num
      c_ne_zero := ENNReal.inv_ne_zero.2 hM1, c_ne_top := ENNReal.inv_ne_top.2 hM0, C_ne_top := hM1
      X := fun _ _ => Curve, Y := fun _ => Curve, mX := fun _ _ => inferInstance, mY := fun _ => inferInstance
      r := fun _ _ x => x, measurable_r := fun _ _ => measurable_id
      B := B, B' := B', finB := fun n i => (hst n i).finB, finB' := fun n i => (hst n i).finB'
      G := fun n i => Gd a θ (n + N') (A n i) (L n i) (fil n i)
      overlap := fun n i j x hx x' hx' => (hst n i).overlap (hst n j)
        (fun z z' hz hz' => hO (n + N') (by omega) z z' hz hz' _ (hR _)) hx hx' }
  have key : ∀ σ, Bichord k w σ → (∀ n, N' ≤ n → 1 / 2 ≤ (σ.map Prod.fst) (InK a n K)) →
      Nonempty (Tested F (σ.map Prod.fst)) := by
    intro σ hσ hc
    have := hσ.1
    have : IsProbabilityMeasure (σ.map Prod.fst) := ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]; exact measure_univ⟩
    have : IsFiniteMeasure (σ.map Prod.snd) := Measure.isFiniteMeasure_map _ _
    have hlR : ∀ᵐ x ∂σ.map Prod.fst, Lft x := (ae_map_iff measurable_fst.aemeasurable measurableSet_lft).2
      (hσ.2.1.mono fun z hz => ⟨hz.1.1, hz.1.2.2.1, hz.2.2.1⟩)
    have hj := fun n i => (hst' n i).joint hσ (hD _) (hE _ i) (hR _) hM0 hM1
    refine ⟨{
      E := fun n i => ((σ.map Prod.fst).restrict (LongL a (ρ₁ (γ i)) (n + N') (γ i))).map (L n i)
      A := fun n i => ((σ.map Prod.fst).restrict (A n i)).map (L n i)
      D := fun n => ((σ.map Prod.snd).restrict (RightD a θ ρ₀ (n + N'))).map (R (n + N'))
      Q := fun n i => (σ.restrict (A n i ×ˢ RightD a θ ρ₀ (n + N'))).map (Prod.map (L n i) (R (n + N')))
      finE := fun n i => Measure.isFiniteMeasure_map _ _
      finA := fun n i => Measure.isFiniteMeasure_map _ _
      finD := fun n => Measure.isFiniteMeasure_map _ _
      forward_low := fun n i => (hj n i).1
      forward_up := fun n i => (hj n i).2.1
      back_low := fun n i => (hj n i).2.2.1
      back_up := fun n i => (hj n i).2.2.2
      longer := fun n i => ?_
      cover := ?_ }⟩
    · refine (ae_map_iff (hst n i).measL.aemeasurable (hst n i).measG).2 ?_
      filter_upwards [ae_restrict_of_ae hlR, ae_restrict_mem (hE (n + N') i)] with x h1 h2
      exact (hst n i).fil_mem x h2 h1
    · rintro f ⟨Λ, hf⟩ h01
      refine ⟨fun n => Λ * ∑ i, |ε (γ i) (n + N')|, ?_, fun n => ?_⟩
      · have h1 : ∀ i, Tendsto (fun n => |ε (γ i) (n + N')|) atTop (𝓝 0) := fun i => by
          have := ((hε _ (hγ i)).comp (tendsto_add_atTop_nat N')).abs
          simpa using this
        have h2 := (tendsto_finsetSum Finset.univ fun i _ => h1 i).const_mul (Λ : ℝ)
        simpa using h2
      · refine cover_bound (fun i => hE _ i) (fun i => (hst n i).measA) (fun i => (hst n i).measL)
          (fun i => hlR.mono fun x h1 h2 => ((hst n i).near x ((hst n i).sub x h2 h1)).trans (le_abs_self _))
          (fun i x hx => ((hst n i).near x hx).trans (le_abs_self _)) (fun i => abs_nonneg _) ?_ hf h01
        refine (hc (n + N') (by omega)).trans (measure_mono fun x hx => ?_)
        obtain ⟨γ', h1, h2⟩ := mem_iUnion₂.1 (hcv _ hx)
        refine mem_iUnion.2 ⟨e.symm ⟨γ', h1⟩, ?_⟩
        show x ∈ LongL a (ρ₁ (e (e.symm ⟨γ', h1⟩)).1) (n + N') (e (e.symm ⟨γ', h1⟩)).1
        rw [Equiv.apply_symm_apply]
        exact h2
  exact ⟨F, key ν hν fun n hn => h₁ n (by omega), key π hπ fun n hn => h₂ n (by omega)⟩

/-- **Uniqueness of the bichordal law from the three steps.** -/
theorem uniq_of_steps (hT : Trans11_4 k w) (hO : Overlap k w) (hC : Cover k w) : Uniq k w :=
  uniq_of_tests (tests_of_steps hT hO hC)

end IGBlueprint.Lib.N14_1FinTst
