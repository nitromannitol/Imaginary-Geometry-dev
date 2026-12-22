import IGBlueprint.Lib.N7_4ReversalBridge
import IGBlueprint.Lib.N7_4SideFieldLaw
import IGBlueprint.Lib.N7_4Disintegrate
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N4_2Core

/-!
# Node 7.4, Module 10 (board draft): Bayes conditioning on survival, zero-end remaining wall,
# and exact `Pass.turnedField` GFF law

Proves strictly (standard axioms only):
1. **`given_normalize_restrict`**: exact Bayes conditioning theorem — if `Given μ X Y κ`
   on a finite measure `μ` and `Q ⊆ α × β` is measurable with `0 < μ {ω | (X ω, Y ω) ∈ Q}`,
   then under `μ' := normalize (μ.restrict {ω | (X ω, Y ω) ∈ Q})`,
   `Given μ' X Y (fun x => normalize ((κ x).restrict {y | (x, y) ∈ Q}))`!
2. **`restrictedPaired`**, **`restrictedPaired_prob_and_fst`**: defines the canonical survival-conditioned
   coupling `normalize ((paired k (p.actual k)).restrict {z | p.avoids z.1})`, proving it is a
   probability measure with first marginal `p.ordinaryLaw k` and `≪ paired k (p.actual k)`.
3. **`remaining_ends_zero_of_good`**: for any good pass `A` whose input wall `A.data` is valid
   and `endsOK`, the remaining wall `A.remaining` satisfies `bottom = 0`, `top = 0`, and `endsOK`!
4. **`turnedField_law_eq_passWord`**: for any `ordinary k`, `s : Side`, and valid `u : Wall`,
   pushing `(passWord k s u).field k` through `Pass.turnedField`'s map
   `pullAdd hWin (fun z => -z⁻¹) (fun z => chi k * (2 * z.arg - π) + s.sign * 2 * lp k)`
   yields the EXACT GFF law `(passWord k s.opp u.flip).field k`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

/-! ### 1. Exact Bayes conditioning for `Given` under restriction and normalization -/

/-- Under a finite measure `μ` with `Given μ X Y κ`, restricting to `E = {ω | (X ω, Y ω) ∈ Q}`
(with `0 < μ E`) and normalizing produces conditional kernel
`x ↦ normalize ((κ x).restrict {y | (x, y) ∈ Q})`. -/
theorem given_normalize_restrict {Ω α β : Type} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [Nonempty β]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → α} {Y : Ω → β} {κ : α → Measure β}
    (hXm : Measurable X) (hYm : Measurable Y)
    (hG : Given μ X Y κ)
    {Q : Set (α × β)} (hQ : MeasurableSet Q)
    (hpos : 0 < μ {ω | (X ω, Y ω) ∈ Q}) :
    let E : Set Ω := {ω | (X ω, Y ω) ∈ Q}
    let μ' : Measure Ω := normalize (μ.restrict E)
    IsProbabilityMeasure μ' ∧
    (∀ᵐ x ∂μ'.map X, 0 < κ x {y | (x, y) ∈ Q} ∧ κ x {y | (x, y) ∈ Q} < ⊤) ∧
    Given μ' X Y (fun x => normalize ((κ x).restrict {y | (x, y) ∈ Q})) := by
  intro E μ'
  have hEm : MeasurableSet E := (hXm.prodMk hYm) hQ
  have hμE_ne0 : μ E ≠ 0 := hpos.ne'
  have hμE_lt : μ E < ⊤ := measure_lt_top μ E
  have hμ'_prob : IsProbabilityMeasure μ' := by
    refine ⟨?_⟩
    show (μ.restrict E univ)⁻¹ * (μ.restrict E univ) = 1
    rw [Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hμE_ne0 hμE_lt.ne
  haveI : IsProbabilityMeasure μ' := hμ'_prob
  haveI : IsFiniteMeasure (μ.map X) :=
    Measure.isFiniteMeasure_map μ X
  obtain ⟨K, hKm, hKae⟩ := exists_markov_kernel_ae hG.2.2.1 hG.2.2.2.1
  haveI : IsMarkovKernel K := hKm
  -- Joint law `(X, Y)` under `μ` equals `(μ.map X) ⊗ₘ K`
  have hjoint : μ.map (fun ω => (X ω, Y ω)) = (μ.map X) ⊗ₘ K := by
    haveI : IsFiniteMeasure (μ.map (fun ω => (X ω, Y ω))) :=
      Measure.isFiniteMeasure_map μ (fun ω => (X ω, Y ω))
    haveI : IsFiniteMeasure ((μ.map X) ⊗ₘ K) := inferInstance
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply (hXm.prodMk hYm) (hA.prod hB), Measure.compProd_apply_prod hA hB]
    have h1 : (fun ω => (X ω, Y ω)) ⁻¹' (A ×ˢ B) = {ω | X ω ∈ A ∧ Y ω ∈ B} := rfl
    rw [h1, hG.2.2.2.2 A B hA hB]
    have hfm : AEMeasurable (fun x => κ x B) (μ.map X) :=
      (Measure.measurable_coe hB).comp_aemeasurable hG.2.2.1
    rw [← setLIntegral_map_ae hA hfm hXm]
    refine setLIntegral_congr_fun_ae hA ?_
    filter_upwards [hKae] with x hx _
    exact hx.symm ▸ rfl
  -- Slice kernel `x ↦ (K x).restrict {y | (x, y) ∈ Q}`
  let qSlice : α → Set β := fun x => {y | (x, y) ∈ Q}
  have hqSlice_m : ∀ x, MeasurableSet (qSlice x) := fun x => measurable_prodMk_left hQ
  let w : α → ℝ≥0∞ := fun x => K x (qSlice x)
  have hw_meas : Measurable w := by
    have h1 : w = fun x => ∫⁻ y, Q.indicator 1 (x, y) ∂K x := funext fun x => by
      dsimp only [w]
      have h2 : (fun y => Q.indicator (1 : α × β → ℝ≥0∞) (x, y)) = (qSlice x).indicator 1 := by
        funext y; by_cases h : (x, y) ∈ Q <;> simp [qSlice, h]
      rw [h2, lintegral_indicator_one (hqSlice_m x)]
    rw [h1]
    exact (measurable_const.indicator hQ).lintegral_kernel_prod_right'
  -- Exact slice formula for `μ.restrict E`
  have hrestrict_eval : ∀ (A : Set α) (B : Set β), MeasurableSet A → MeasurableSet B →
      μ.restrict E {ω | X ω ∈ A ∧ Y ω ∈ B} =
        ∫⁻ x in A, K x (B ∩ qSlice x) ∂μ.map X := by
    intro A B hA hB
    have hAB : MeasurableSet {ω : Ω | X ω ∈ A ∧ Y ω ∈ B} := (hXm hA).inter (hYm hB)
    rw [Measure.restrict_apply hAB]
    have hpre : {ω | X ω ∈ A ∧ Y ω ∈ B} ∩ E =
        (fun ω => (X ω, Y ω)) ⁻¹' ((A ×ˢ B) ∩ Q) := rfl
    rw [hpre, ← Measure.map_apply (hXm.prodMk hYm) ((hA.prod hB).inter hQ), hjoint,
      Measure.compProd_apply ((hA.prod hB).inter hQ)]
    have hind : ∀ x : α, K x (Prod.mk x ⁻¹' ((A ×ˢ B) ∩ Q)) =
        A.indicator (fun x => K x (B ∩ qSlice x)) x := fun x => by
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]; congr 1; ext y; simp [qSlice, hx]
      · rw [indicator_of_notMem hx]
        have hemp : Prod.mk x ⁻¹' ((A ×ˢ B) ∩ Q) = ∅ := by ext y; simp [hx]
        rw [hemp, measure_empty]
    simp_rw [hind]
    exact lintegral_indicator hA _
  -- `μ'.map X = (μ.map X).withDensity (fun x => (μ E)⁻¹ * w x)`
  have hmapX : μ'.map X = (μ.map X).withDensity (fun x => (μ E)⁻¹ * w x) := by
    ext A hA
    rw [Measure.map_apply hXm hA, withDensity_apply _ hA]
    show (μ.restrict E univ)⁻¹ * (μ.restrict E (X ⁻¹' A)) = _
    rw [Measure.restrict_apply_univ]
    have h1 := hrestrict_eval A univ hA MeasurableSet.univ
    have hpreA : {ω | X ω ∈ A ∧ Y ω ∈ (univ : Set β)} = X ⁻¹' A := by ext ω; simp
    rw [hpreA] at h1
    rw [h1]
    have huniv : ∀ x, K x (univ ∩ qSlice x) = w x := fun x => by simp [w, qSlice]
    simp_rw [huniv]
    exact (lintegral_const_mul _ hw_meas).symm
  -- `μ'.map X`-a.e. positivity and finiteness of `w x`
  have hw_pos_ae : ∀ᵐ x ∂μ'.map X, 0 < w x ∧ w x < ⊤ := by
    have h0_zero : (μ'.map X) {x | w x = 0} = 0 := by
      have hm0 : MeasurableSet {x | w x = 0} :=
        measurableSet_eq_fun hw_meas measurable_const
      rw [hmapX, withDensity_apply _ hm0]
      have hzero : ∫⁻ x in {x | w x = 0}, (μ E)⁻¹ * w x ∂μ.map X =
          ∫⁻ _ in {x | w x = 0}, (0 : ℝ≥0∞) ∂μ.map X :=
        setLIntegral_congr_fun hm0 fun x hx => by
          change w x = 0 at hx; rw [hx, mul_zero]
      rw [hzero, lintegral_zero]
    have hpos_ae : ∀ᵐ x ∂μ'.map X, w x ≠ 0 := by
      rw [ae_iff]; simpa using h0_zero
    filter_upwards [hpos_ae] with x hx
    refine ⟨pos_iff_ne_zero.2 hx, lt_of_le_of_lt (measure_mono (subset_univ _)) ?_⟩
    rw [measure_univ]; exact ENNReal.one_lt_top
  -- `μ'.map X ≪ μ.map X`
  have hacX : μ'.map X ≪ μ.map X := by
    rw [hmapX]; exact withDensity_absolutelyContinuous _ _
  have hκ_pos_ae : ∀ᵐ x ∂μ'.map X, 0 < κ x (qSlice x) ∧ κ x (qSlice x) < ⊤ := by
    filter_upwards [hw_pos_ae, hacX hKae] with x hwx hKx
    rwa [← hKx]
  -- Measurability of the conditional kernel `x ↦ normalize ((K x).restrict (qSlice x))`
  let κ' : α → Measure β := fun x => normalize ((K x).restrict (qSlice x))
  have hκ'_meas : Measurable κ' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have hnum : Measurable (fun x => K x (B ∩ qSlice x)) := by
      have h1 : (fun x => K x (B ∩ qSlice x)) =
          fun x => ∫⁻ y, ((univ ×ˢ B) ∩ Q).indicator 1 (x, y) ∂K x := funext fun x => by
        have h2 : (fun y => ((univ ×ˢ B) ∩ Q).indicator (1 : α × β → ℝ≥0∞) (x, y)) =
            (B ∩ qSlice x).indicator 1 := by
          funext y; by_cases h : y ∈ B ∧ (x, y) ∈ Q <;> simp [qSlice, h]
        rw [h2, lintegral_indicator_one (hB.inter (hqSlice_m x))]
      rw [h1]
      exact (measurable_const.indicator ((MeasurableSet.univ.prod hB).inter hQ)).lintegral_kernel_prod_right'
    have heq : (fun x => κ' x B) = fun x => (w x)⁻¹ * K x (B ∩ qSlice x) := funext fun x => by
      show ((K x).restrict (qSlice x) univ)⁻¹ * ((K x).restrict (qSlice x) B) = _
      rw [Measure.restrict_apply_univ, Measure.restrict_apply hB]
    rw [heq]
    exact (hw_meas.inv).mul hnum
  have hκ_ae_eq : (fun x => normalize ((κ x).restrict (qSlice x))) =ᵐ[μ'.map X] κ' := by
    filter_upwards [hacX hKae] with x hx
    simp only [κ', hx]
  have hκ_aem : AEMeasurable (fun x => normalize ((κ x).restrict (qSlice x))) (μ'.map X) :=
    hκ'_meas.aemeasurable.congr hκ_ae_eq.symm
  have hκ_prob : ∀ᵐ x ∂μ'.map X, IsProbabilityMeasure (normalize ((κ x).restrict (qSlice x))) := by
    filter_upwards [hκ_pos_ae] with x ⟨h1, h2⟩
    refine ⟨?_⟩
    show ((κ x).restrict (qSlice x) univ)⁻¹ * ((κ x).restrict (qSlice x) univ) = 1
    rw [Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel h1.ne' h2.ne
  refine ⟨hμ'_prob, hκ_pos_ae, hXm.aemeasurable, hYm.aemeasurable, hκ_aem, hκ_prob, ?_⟩
  intro A B hA hB
  -- Compute LHS = `(μ E)⁻¹ * ∫⁻ x in A, K x (B ∩ qSlice x) ∂(μ.map X)`
  have hLHS : μ' {ω | X ω ∈ A ∧ Y ω ∈ B} =
      (μ E)⁻¹ * ∫⁻ x in A, K x (B ∩ qSlice x) ∂μ.map X := by
    show (μ.restrict E univ)⁻¹ * (μ.restrict E {ω | X ω ∈ A ∧ Y ω ∈ B}) = _
    rw [Measure.restrict_apply_univ, hrestrict_eval A B hA hB]
  -- Compute RHS = `∫⁻ x in A, κ' x B ∂(μ'.map X)`
  have hfm : AEMeasurable (fun x => normalize ((κ x).restrict (qSlice x)) B) (μ'.map X) :=
    (Measure.measurable_coe hB).comp_aemeasurable hκ_aem
  rw [hLHS, ← setLIntegral_map_ae hA hfm hXm]
  have hcongr : ∫⁻ x in A, normalize ((κ x).restrict (qSlice x)) B ∂μ'.map X =
      ∫⁻ x in A, κ' x B ∂μ'.map X :=
    setLIntegral_congr_fun_ae hA (hκ_ae_eq.mono fun x hx _ => congrArg (fun ν => ν B) hx)
  rw [hcongr, hmapX, restrict_withDensity hA]
  have hwd : ∫⁻ x, κ' x B ∂((μ.map X).restrict A).withDensity (fun x => (μ E)⁻¹ * w x) =
      ∫⁻ x in A, (μ E)⁻¹ * w x * κ' x B ∂μ.map X :=
    lintegral_withDensity_eq_lintegral_mul (f := fun x => (μ E)⁻¹ * w x) (g := fun x => κ' x B)
      ((μ.map X).restrict A) (measurable_const.mul hw_meas) ((Measure.measurable_coe hB).comp hκ'_meas)
  rw [hwd, ← lintegral_const_mul _ (by
    have h1 : (fun x => K x (B ∩ qSlice x)) =
        fun x => ∫⁻ y, ((univ ×ˢ B) ∩ Q).indicator 1 (x, y) ∂K x := funext fun x => by
      have h2 : (fun y => ((univ ×ˢ B) ∩ Q).indicator (1 : α × β → ℝ≥0∞) (x, y)) =
          (B ∩ qSlice x).indicator 1 := by
        funext y; by_cases h : y ∈ B ∧ (x, y) ∈ Q <;> simp [qSlice, h]
      rw [h2, lintegral_indicator_one (hB.inter (hqSlice_m x))]
    rw [h1]
    exact (measurable_const.indicator ((MeasurableSet.univ.prod hB).inter hQ)).lintegral_kernel_prod_right')]
  refine setLIntegral_congr_fun hA fun x _ => ?_
  have hκ'B : κ' x B = (w x)⁻¹ * K x (B ∩ qSlice x) := by
    show ((K x).restrict (qSlice x) univ)⁻¹ * ((K x).restrict (qSlice x) B) = _
    rw [Measure.restrict_apply_univ, Measure.restrict_apply hB]
  rw [hκ'B]
  by_cases hw0 : w x = 0
  · have hsub0 : K x (B ∩ qSlice x) = 0 :=
      le_antisymm ((measure_mono inter_subset_right).trans (le_of_eq hw0)) zero_le
    rw [hw0, hsub0, mul_zero, mul_zero, zero_mul]
  · have hw_lt : w x ≠ ⊤ := by
      have : w x ≤ 1 := by
        calc w x = K x (qSlice x) := rfl
          _ ≤ K x univ := measure_mono (subset_univ _)
          _ = 1 := measure_univ
      exact (lt_of_le_of_lt this ENNReal.one_lt_top).ne
    rw [mul_assoc, ← mul_assoc (w x) (w x)⁻¹, ENNReal.mul_inv_cancel hw0 hw_lt, one_mul]

/-! ### 2. Canonical survival-conditioned coupling `(M, h)` -/

/-- The normalized survival-conditioned paired law of `(M, h)` for a valid `endsOK` profile `p`. -/
def restrictedPaired (p : Profile) (k : ℝ) : Measure (Curve × HField) :=
  normalize ((paired k (p.actual k)).restrict {z : Curve × HField | p.avoids z.1})

theorem restrictedPaired_prob_and_fst {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid)
    (he : p.endsOK)
    (h72 : IsProbabilityMeasure (p.reference k) ∧
      (∀ᵐ c ∂p.reference k, p.isMiddle c ∧ 0 < p.density k c) ∧
      0 < p.weighted k univ ∧ proportional (reverseLaw (p.weighted k)) (p.turned.weighted k) ∧
      (p.endsOK → p.weighted k univ < ⊤ ∧ 0 < p.mass k ∧
        proportional (p.weighted k) (p.restricted k))) :
    IsProbabilityMeasure (restrictedPaired p k) ∧
    (restrictedPaired p k).map Prod.fst = p.ordinaryLaw k ∧
    restrictedPaired p k ≪ paired k (p.actual k) := by
  obtain ⟨hmass_pos, hmass_lt, -, -⟩ := ordinaryLaw_of_n7_2 he h72
  have hord := Profile.wordFor_ordered hp k id
  have hfst_paired : (paired k (p.actual k)).map Prod.fst = chordal k (p.actual k) :=
    N4_5ZT.paired_fst hk.1 hord
  have hAv_m : MeasurableSet {c : Curve | p.avoids c} := measurableSet_avoids p
  have hE_mass : (paired k (p.actual k)) {z : Curve × HField | p.avoids z.1} = p.mass k := by
    have h1 := Measure.map_apply measurable_fst hAv_m (μ := paired k (p.actual k))
    rw [hfst_paired] at h1
    change (paired k (p.actual k)) (Prod.fst ⁻¹' {c | p.avoids c}) = p.restricted k univ
    rw [← h1, Profile.restricted, Measure.restrict_apply_univ]
  have hprob : IsProbabilityMeasure (restrictedPaired p k) := by
    refine ⟨?_⟩
    show ((paired k (p.actual k)).restrict {z | p.avoids z.1} univ)⁻¹ *
      ((paired k (p.actual k)).restrict {z | p.avoids z.1} univ) = 1
    rw [Measure.restrict_apply_univ, hE_mass]
    exact ENNReal.inv_mul_cancel hmass_pos.ne' hmass_lt.ne
  have hfst : (restrictedPaired p k).map Prod.fst = p.ordinaryLaw k := by
    ext A hA
    rw [Measure.map_apply measurable_fst hA]
    show ((paired k (p.actual k)).restrict {z | p.avoids z.1} univ)⁻¹ *
      ((paired k (p.actual k)).restrict {z | p.avoids z.1} (Prod.fst ⁻¹' A)) =
      (p.restricted k univ)⁻¹ * (p.restricted k A)
    rw [Measure.restrict_apply_univ, hE_mass, Measure.restrict_apply (measurable_fst hA),
      Profile.restricted, Measure.restrict_apply hA, ← hfst_paired,
      Measure.map_apply measurable_fst (hA.inter hAv_m)]
    have hms : (paired k (p.actual k)).map Prod.fst {c | p.avoids c} = p.mass k := by
      rw [hfst_paired]
      show chordal k (p.actual k) {c | p.avoids c} = (chordal k (p.actual k)).restrict {c | p.avoids c} univ
      rw [Measure.restrict_apply_univ]
    rw [show ((paired k (p.actual k)).map Prod.fst).restrict {c | p.avoids c} univ = p.mass k by
      rw [Measure.restrict_apply_univ, hms]]
    rfl
  have hac : restrictedPaired p k ≪ paired k (p.actual k) := by
    intro S hS
    show ((paired k (p.actual k)).restrict {z | p.avoids z.1} univ)⁻¹ *
      ((paired k (p.actual k)).restrict {z | p.avoids z.1} S) = 0
    have h0 : (paired k (p.actual k)).restrict {z | p.avoids z.1} S = 0 :=
      Measure.restrict_le_self.absolutelyContinuous hS
    rw [h0, mul_zero]
  exact ⟨hprob, hfst, hac⟩

/-! ### 3. Zero-endpoint theorem for `A.remaining` of any good pass on an `endsOK` wall -/

/-- For any good pass `A` whose input wall `A.data` is valid and `endsOK` (`0 ≤ bottom, 0 ≤ top`),
the remaining wall `A.remaining` vanishes at both ends (`bottom = 0`, `top = 0`) and is `endsOK`. -/
theorem remaining_ends_zero_of_good {A : Pass} (hg : A.good) (hv : A.data.valid)
    (he : A.data.endsOK) :
    A.remaining.bottom = 0 ∧ A.remaining.top = 0 ∧ A.remaining.endsOK := by
  obtain ⟨-, hhc, hsimp, hdisj_opp, hret_of, hret_base, hdesc, hnonpos⟩ := hg
  obtain ⟨hrem_v, -, hae_exp⟩ := hdesc
  have hret_sc := hret_of.2.2.2.2.1
  have hret_cont : ContinuousOn A.retained.chart (closure half) := hret_sc.1.1.2
  have hret_side : A.retained.side = A.side.opp := by
    have hsub := hret_of.2.2.2.2.2.1
    rw [hret_base] at hsub
    have hmem : realPt A.side.opp.sign ∈ A.retained.side.physicalRay :=
      hsub ⟨A.side.opp.sign, by show 0 < A.side.opp.sign * A.side.opp.sign; rw [N4_5G.sign_sq]; norm_num, rfl⟩
    obtain ⟨t, ht, hte⟩ := hmem
    have : t = A.side.opp.sign := N4_5D.realPt_inj hte
    subst this
    cases hs : A.side <;> cases hr : A.retained.side <;> rw [hs, hr] at ht <;>
      simp [Side.opp, Side.ray, Side.sign] at ht ⊢
    all_goals linarith
  have hdisj_r : Disjoint A.arc.realTrace A.side.opp.ray := by
    refine disjoint_left.2 fun x hx hxr =>
      disjoint_left.1 hdisj_opp hx ⟨x, hxr, rfl⟩
  have hfl := N14_1.first_last hsimp hhc.1 hhc.2.1 hret_of (hret_side ▸ hdisj_r)
  have h0 : A.retained.chart (pt 0) = pt 0 := by
    rw [hret_sc.1.2.1, hfl.1, show A.arc.run 0 = pt 0 from hhc.1]
  have h1 : A.retained.chart pole = pole := by
    rw [hret_sc.1.2.2, hfl.2, show A.arc.run 1 = pole from hhc.2.1]
  -- Continuity of `r ↦ A.retained.atReal (A.side.sign * r)` at `0` (tends to `0`)
  have htend0 : Tendsto (fun r : ℝ => |A.retained.atReal (A.side.sign * r)|) (𝓝[>] 0) (𝓝 0) := by
    have hch0 : Tendsto (fun r : ℝ => A.retained.chart (realPt (A.side.sign * r))) (𝓝 0) (𝓝 (pt 0)) := by
      have hsub : Continuous (fun r : ℝ => realPt (A.side.sign * r)) :=
        OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
      have h0' : realPt (A.side.sign * 0) = pt 0 := by simp [realPt]
      rw [← h0]
      exact (hret_cont (pt 0) N6_6.pt_zero_mem_closure_half).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨by rw [← h0']; exact hsub.tendsto 0,
          Eventually.of_forall fun r => N9_8.realPt_mem_closure_half _⟩)
    have hval0 : Tendsto (fun r : ℝ => value (A.retained.chart (realPt (A.side.sign * r)))) (𝓝 0) (𝓝 0) :=
      (SphereRiemann.continuousAt_value 0).tendsto.comp hch0
    have hre0 : Tendsto (fun r : ℝ => |A.retained.atReal (A.side.sign * r)|) (𝓝 0) (𝓝 0) := by
      have h := (continuous_abs.comp Complex.continuous_re).continuousAt.tendsto.comp hval0
      rw [show (abs ∘ Complex.re) (0 : ℂ) = 0 by simp] at h
      exact h
    exact hre0.mono_left nhdsWithin_le_nhds
  -- Continuity at `+∞`: on `A.original r`, `|A.retained.atReal (A.side.sign * r)|` exceeds any `M` for large `r`
  have hlarge : ∀ M : ℝ, ∀ᶠ r : ℝ in atTop, A.original r → M < |A.retained.atReal (A.side.sign * r)| := by
    intro M
    have hchInf : Tendsto (fun r : ℝ => A.retained.chart (realPt (A.side.sign * r))) atTop (𝓝 pole) := by
      have hcob : Tendsto (fun r : ℝ => ((A.side.sign * r : ℝ) : ℂ)) atTop (Bornology.cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_mono' atTop (Eventually.of_forall fun r => ?_) tendsto_id
        show r ≤ ‖((A.side.sign * r : ℝ) : ℂ)‖
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, N14_1.abs_sign, one_mul]
        exact le_abs_self r
      have hptInf := OnePoint.tendsto_coe_infty (X := ℂ)
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at hptInf
      rw [← h1]
      exact (hret_cont pole N17_2Chart.pole_mem).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hptInf.comp hcob,
          Eventually.of_forall fun r => N9_8.realPt_mem_closure_half _⟩)
    have hK_closed : IsClosed (pt '' Metric.closedBall (0 : ℂ) (max M 0)) :=
      ((isCompact_closedBall (0 : ℂ) (max M 0)).image OnePoint.continuous_coe).isClosed
    have hpole_out : pole ∈ (pt '' Metric.closedBall (0 : ℂ) (max M 0))ᶜ := by
      rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
    filter_upwards [hchInf.eventually (hK_closed.isOpen_compl.mem_nhds hpole_out)] with r hr horig
    have hmem : A.retained.chart (realPt (A.side.sign * r)) ∈ A.side.physicalRay :=
      horig.self_of_nhds
    obtain ⟨y, -, hy⟩ := hmem
    have hat : A.retained.atReal (A.side.sign * r) = y := by
      unfold Pocket.atReal; rw [← hy]; rfl
    rw [hat]
    by_contra hle
    push_neg at hle
    apply hr
    refine ⟨(y : ℂ), ?_, hy⟩
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact hle.trans (le_max_left M 0)
  -- Bottom: `A.remaining.val r = A.remaining.bottom` for small `r > 0`, and `exposed r ≥ 0` there
  have hbot_eq : A.remaining.bottom = 0 := by
    -- Find `r₀ > 0` below all step positions of `A.remaining` and small enough that
    -- `|A.retained.atReal (A.side.sign * r)|` is below all step positions of `A.data`.
    have hex_min : ∀ u : Wall, u.valid → ∃ c > 0, ∀ i : u.Idx, c < u.pos i := fun u hu => by
      by_cases hne : (Finset.univ.image u.pos).Nonempty
      · obtain ⟨m, hm, hmin⟩ := (Finset.univ.image u.pos).exists_min_image id hne
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hm
        exact ⟨u.pos i / 2, half_pos (hu.2 i), fun j =>
          lt_of_lt_of_le (half_lt_self (hu.2 i)) (hmin (u.pos j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, one_pos, fun i => by
          have : u.pos i ∈ (∅ : Finset ℝ) := hne ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
          exact (Finset.notMem_empty _ this).elim⟩
    obtain ⟨c₁, hc₁, hc₁_lt⟩ := hex_min A.remaining hrem_v
    obtain ⟨c₂, hc₂, hc₂_lt⟩ := hex_min A.data hv
    have hev_small : ∀ᶠ r in 𝓝[>] (0 : ℝ), |A.retained.atReal (A.side.sign * r)| < c₂ :=
      htend0.eventually (gt_mem_nhds hc₂)
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.mem_nhdsWithin_iff.1 hev_small
    set ε : ℝ := min c₁ δ
    have hε : 0 < ε := lt_min hc₁ hδ
    have hpos_vol : volume.restrict (Ioi (0 : ℝ)) (Ioo 0 ε) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 Ioo_subset_Ioi_self,
        Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
    have hex_r : ∃ r ∈ Ioo 0 ε, A.remaining.val r = A.exposed r := by
      by_contra hcon
      push_neg at hcon
      have hzero : volume.restrict (Ioi (0 : ℝ)) (Ioo 0 ε) = 0 :=
        measure_mono_null (fun r hr => hcon r hr) (ae_iff.1 hae_exp)
      exact hpos_vol hzero
    obtain ⟨r, hr, hr_eq⟩ := hex_r
    have hrem_r : A.remaining.val r = A.remaining.bottom := by
      unfold Wall.val
      have : ∑ i : A.remaining.Idx, (if A.remaining.pos i ≤ r then A.remaining.diff i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => if_neg (not_le.2 ((lt_of_lt_of_le hr.2 (min_le_left _ _)).trans (hc₁_lt i)))
      rw [this, add_zero]
    have hdata_ge0 : 0 ≤ A.exposed r := by
      unfold Pass.exposed
      split_ifs with horig
      · have hlt2 : |A.retained.atReal (A.side.sign * r)| < c₂ :=
          hδ_lt ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact lt_of_lt_of_le hr.2 (min_le_right _ _), hr.1⟩
        have hval : A.data.val |A.retained.atReal (A.side.sign * r)| = A.data.bottom := by
          unfold Wall.val
          have : ∑ i : A.data.Idx, (if A.data.pos i ≤ |A.retained.atReal (A.side.sign * r)| then A.data.diff i else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => if_neg (not_le.2 (hlt2.trans (hc₂_lt i)))
          rw [this, add_zero]
        rw [hval]; exact he.1
      · exact le_rfl
    have hbot_le : A.remaining.bottom ≤ 0 := by
      rw [← Wall.val_zero hrem_v]; exact hnonpos 0 le_rfl
    have hbot_ge : 0 ≤ A.remaining.bottom := by
      rw [← hrem_r, hr_eq]; exact hdata_ge0
    linarith
  -- Top: `A.remaining.val r = A.remaining.top` for large `r`, and `exposed r ≥ 0` there
  have htop_eq : A.remaining.top = 0 := by
    have hex_max : ∀ u : Wall, ∃ M : ℝ, 0 < M ∧ ∀ i : u.Idx, u.pos i < M := fun u => by
      by_cases hne : (Finset.univ.image u.pos).Nonempty
      · obtain ⟨m, hm, hmax⟩ := (Finset.univ.image u.pos).exists_max_image id hne
        exact ⟨max m 0 + 1, by linarith [le_max_right m 0], fun i =>
          lt_of_le_of_lt (hmax (u.pos i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
            (lt_of_le_of_lt (le_max_left m 0) (lt_add_one _))⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, one_pos, fun i => by
          have : u.pos i ∈ (∅ : Finset ℝ) := hne ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
          exact (Finset.notMem_empty _ this).elim⟩
    obtain ⟨M₁, hM₁, hM₁_gt⟩ := hex_max A.remaining
    obtain ⟨M₂, hM₂, hM₂_gt⟩ := hex_max A.data
    obtain ⟨R, hR⟩ := eventually_atTop.1 (hlarge M₂)
    set R₀ : ℝ := max (max M₁ R) 1
    have hR₀_pos : 0 < R₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hpos_vol : volume.restrict (Ioi (0 : ℝ)) (Ioo R₀ (R₀ + 1)) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.2 (show Ioo R₀ (R₀ + 1) ⊆ Ioi 0 from fun x hx => hR₀_pos.trans hx.1),
        Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
    have hex_r : ∃ r ∈ Ioo R₀ (R₀ + 1), A.remaining.val r = A.exposed r := by
      by_contra hcon
      push_neg at hcon
      exact hpos_vol (measure_mono_null (fun r hr => hcon r hr) (ae_iff.1 hae_exp))
    obtain ⟨r, hr, hr_eq⟩ := hex_r
    have hr_gt_M₁ : M₁ < r := lt_of_le_of_lt ((le_max_left M₁ R).trans (le_max_left _ _)) hr.1
    have hr_ge_R : R ≤ r := ((le_max_right M₁ R).trans (le_max_left _ _)).trans hr.1.le
    have hrem_r : A.remaining.val r = A.remaining.top := by
      unfold Wall.val Wall.top
      congr 1
      exact Finset.sum_congr rfl fun i _ => if_pos ((hM₁_gt i).trans hr_gt_M₁).le
    have hdata_ge0 : 0 ≤ A.exposed r := by
      unfold Pass.exposed
      split_ifs with horig
      · have hgt2 : M₂ < |A.retained.atReal (A.side.sign * r)| := hR r hr_ge_R horig
        have hval : A.data.val |A.retained.atReal (A.side.sign * r)| = A.data.top := by
          unfold Wall.val Wall.top
          congr 1
          exact Finset.sum_congr rfl fun i _ => if_pos ((hM₂_gt i).trans hgt2).le
        rw [hval]; exact he.2
      · exact le_rfl
    have htop_le : A.remaining.top ≤ 0 := by
      rw [← hrem_r]; exact hnonpos r (hR₀_pos.trans hr.1).le
    have htop_ge : 0 ≤ A.remaining.top := by
      rw [← hrem_r, hr_eq]; exact hdata_ge0
    linarith
  exact ⟨hbot_eq, htop_eq, by rw [Wall.endsOK, hbot_eq, htop_eq]; exact ⟨le_rfl, le_rfl⟩⟩

/-! ### 4. Exact GFF law of `Pass.turnedField` -/

/-- The affine-conformal field map used by `Pass.turnedField`. -/
def turnedMap (k : ℝ) (s : Side) (h : HField) : HField :=
  pullAdd hWin N7_1F.J (fun z => chi k * (2 * z.arg - π) + s.sign * 2 * lp k) h

theorem chi_mul_pi_eq {k : ℝ} (hk : 0 < k) :
    chi k * π = 2 * lam k - 2 * lp k := by
  have hsq : 0 < √k := Real.sqrt_pos.2 hk
  have hsq2 : √k * √k = k := Real.mul_self_sqrt hk.le
  unfold chi QuantumZipper.chiC lp dual
  rw [show lam (16 / k) = π / √(16 / k) from rfl,
    show lam k = π / √k from rfl,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 16),
    show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  field_simp [hsq.ne']
  nlinarith [hsq2]

private theorem harmonicAt_const_mul_local {f : ℂ → ℝ} {z : ℂ}
    (h : InnerProductSpace.HarmonicAt f z) (c : ℝ) :
    InnerProductSpace.HarmonicAt (fun w => c * f w) z :=
  h.const_smul (c := c)

theorem harmonicOnNhd_arg_H : InnerProductSpace.HarmonicOnNhd (fun z : ℂ => z.arg) QuantumZipper.H := by
  intro z hz
  have hmem : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr (show z.im ≠ 0 from hz.ne'))
  have h := (analyticAt_clog hmem).harmonicAt_im
  simpa only [Complex.log_im] using h

/-- Pushing `(passWord k s u).field k` through `turnedMap k s` produces the exact GFF law
`(passWord k s.opp u.flip).field k`. -/
theorem turnedField_law_eq_passWord {k : ℝ} {s : Side} {u : Wall}
    (hk : 0 < k) (hu : u.valid) :
    ((passWord k s u).field k).map (turnedMap k s) = (passWord k s.opp u.flip).field k := by
  set w := passWord k s u
  set w' := passWord k s.opp u.flip
  set g : ℂ → ℝ := fun z => chi k * (2 * z.arg - π) + s.sign * 2 * lp k
  have hg_cont : ContinuousOn g QuantumZipper.H := by
    intro z hz
    have hmem : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr (show z.im ≠ 0 from hz.ne'))
    have ha : ContinuousAt Complex.arg z := Complex.continuousAt_arg hmem
    exact (((continuousAt_const.mul ((continuousAt_const.mul ha).sub continuousAt_const)).add
      continuousAt_const)).continuousWithinAt
  have hg_harm : InnerProductSpace.HarmonicOnNhd g QuantumZipper.H := by
    intro z hz
    have h1 := (harmonicAt_const_mul_local (harmonicOnNhd_arg_H z hz) 2).sub (InnerProductSpace.harmonicAt_const π)
    exact (harmonicAt_const_mul_local h1 (chi k)).add (InnerProductSpace.harmonicAt_const (s.sign * 2 * lp k))
  have hg_bdd : ∃ C : ℝ, ∀ z ∈ QuantumZipper.H, |g z| ≤ C := by
    refine ⟨|chi k| * (3 * π) + |s.sign * 2 * lp k|, fun z _ => ?_⟩
    have harg : |z.arg| ≤ π := Complex.abs_arg_le_pi z
    calc |g z| ≤ |chi k * (2 * z.arg - π)| + |s.sign * 2 * lp k| := abs_add_le _ _
      _ = |chi k| * |2 * z.arg - π| + |s.sign * 2 * lp k| := by rw [abs_mul]
      _ ≤ |chi k| * (2 * |z.arg| + π) + |s.sign * 2 * lp k| := by
        gcongr
        calc |2 * z.arg - π| ≤ |2 * z.arg| + |π| := abs_sub _ _
          _ = 2 * |z.arg| + π := by rw [abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
      _ ≤ |chi k| * (3 * π) + |s.sign * 2 * lp k| := by nlinarith [abs_nonneg (chi k)]
  -- Measurability of `turnedMap k s`
  let cJ := N4_5J.pchart N7_1F.J g
  have hcJ_conf : cJ.IsConformal :=
    N4_5J.isConformal_pchart N7_1F.differentiableOn_J N7_1F.mapsTo_J N7_1F.injOn_J
  have hcJ_dom : (cJ.dom : Set ℂ) = QuantumZipper.H := by
    rw [hcJ_conf.coe_dom]; exact N7_1F.image_J
  have hg_neg : g = fun z => -((-1 : ℝ)) * g z := funext fun z => by ring
  have htm_meas : Measurable (turnedMap k s) := by
    have hex : ∀ h : HField, ∃ f : HField, PullAdd N7_1F.J g h f := fun h => by
      rw [hg_neg]
      exact ⟨_, N4_5J.pullAdd_pchart hcJ_conf N7_1F.injOn_J hg_cont (-1) h⟩
    exact N9_5.measurable_pullAdd (V := hWin) (U := hWin)
      (fun z hz => N7_1F.deriv_J_ne (N7_1F.ne_zero_of_mem hz)) hex
  -- Bounded harmonic extension of `w'.heights k` off `w'.marks` via `z ↦ w.mean k (J z) + g z`
  let b : ℂ → ℝ := fun z => w.mean k (N7_1F.J z) + g z
  have hb_ext : InteractingSLE.IsBoundedHarmonicExtension (w'.heights k) w'.marks b := by
    obtain ⟨hh, ⟨C₀, hC₀⟩, hlim⟩ := N7_1F.mean_spec k w
    obtain ⟨C₁, hC₁⟩ := hg_bdd
    refine ⟨?_, ⟨C₀ + C₁, fun z hz => ?_⟩, fun x hx => ?_⟩
    · exact (LQGMetric.harmonicOnNhd_comp_holo QuantumZipper.isOpen_H QuantumZipper.isOpen_H hh
        N7_1F.differentiableOn_J N7_1F.mapsTo_J).add hg_harm
    · exact (abs_add_le _ _).trans (add_le_add (hC₀ _ (N7_1F.J_mem hz)) (hC₁ z hz))
    · have hx0 : x ≠ 0 := fun h => hx (h ▸ mem_insert 0 _)
      -- Check `-x⁻¹ ∉ w.marks` and compute exact boundary limit of `b` at `x`
      have hflip_v : u.flip.valid := Wall.valid_flip hu
      have hw_ord : w.ordered := passWord_ordered hu
      have hw'_ord : w'.ordered := passWord_ordered hflip_v
      have hmem_m : ∀ (d : Side) (v : Wall) (j : v.Idx),
          d.sign * v.pos j ∈ (passWord k d v).marks := by
        intro d v j
        cases d
        · right; left
          refine ⟨⟨j.1 + 1, by simp [passWord, Wall.marks, Wall.change, Side.select]⟩, ?_⟩
          simp [passWord, Word.xL, Wall.marks, Wall.change, Wall.pos, Side.select]
        · right; right
          refine ⟨⟨j.1 + 1, by simp [passWord, Wall.marks, Wall.change, Side.select]⟩, ?_⟩
          simp [passWord, Word.xR, Wall.marks, Wall.change, Wall.pos, Side.select]
      have hx_not_u : x ∈ s.opp.ray → ∀ j : u.Idx, |x|⁻¹ ≠ u.pos j := by
        intro hsx j hj
        apply hx
        have hx_eq : x = s.opp.sign * |x| := by
          have : 0 < s.opp.sign * x := hsx
          rw [N14_1.abs_of_ray this, ← mul_assoc, N4_5G.sign_sq, one_mul]
        have hflip_len : u.flip.steps.length = u.steps.length := by
          simp [Wall.flip, Wall.change, Wall.reverse]
        let j' : u.flip.Idx := ⟨u.steps.length - 1 - j.1, by have := j.2; omega⟩
        have hpos_j' : u.flip.pos j' = (u.pos j)⁻¹ := by
          have hj1 : j'.1 < u.steps.reverse.length := by simp [List.length_reverse]; have := j.2; omega
          have hj1' : j'.1 < (u.steps.reverse.map fun x : ℝ × ℝ => (x.1⁻¹, -x.2)).length := by
            simpa using hj1
          have hfp : u.flip.pos j' = u.reverse.pos (j'.cast (by simp [Wall.flip, Wall.change])) :=
            Wall.pos_change u.reverse (fun x => -x) j'
          rw [hfp]
          unfold Wall.pos
          rw [List.get_eq_getElem, List.get_eq_getElem]
          change ((u.steps.reverse.map fun x : ℝ × ℝ => (x.1⁻¹, -x.2))[j'.1]'hj1').1 =
            (u.steps[j.1]'j.2).1⁻¹
          rw [List.getElem_map, List.getElem_reverse]
          have hidx : u.steps.length - 1 - j'.1 = j.1 := by dsimp [j']; have := j.2; omega
          simp only [hidx]
        have hinv : |x| = u.flip.pos j' := by rw [hpos_j', ← hj, inv_inv]
        rw [hx_eq, hinv]
        exact hmem_m s.opp u.flip j'
      have hJx_not_marks : -x⁻¹ ∉ w.marks := by
        intro hm
        have hJx0 : -x⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hx0)
        simp only [Word.marks, InteractingSLE.forceJumpSet, mem_insert_iff, mem_union, mem_range] at hm
        rcases hm with h0 | ⟨i, hi⟩ | ⟨i, hi⟩
        · exact hJx0 h0
        · cases s
          · -- `s = .left`, `w.left` has marks `0` and `-u.pos j`
            rcases i with ⟨v, hv⟩
            cases v with
            | zero =>
              have : w.xL ⟨0, hv⟩ = 0 := by simp [w, passWord, Word.xL, Wall.marks, Side.select]
              exact hJx0 (hi.symm.trans this)
            | succ j =>
              have hj_lt : j < u.steps.length := by
                simpa [w, passWord, Wall.marks, Wall.change, Side.select] using hv
              have hj_eq : w.xL ⟨j + 1, hv⟩ = -(u.pos ⟨j, hj_lt⟩) := by
                simp [w, passWord, Word.xL, Wall.marks, Wall.change, Wall.pos, Side.sign, Side.select]
              have hval : -x⁻¹ = -(u.pos ⟨j, hj_lt⟩) := hi.symm.trans hj_eq
              have hx_pos : 0 < x := by
                have hp := hu.2 ⟨j, hj_lt⟩
                have : 0 < x⁻¹ := by linarith
                exact inv_pos.1 this
              have hsx : x ∈ Side.left.opp.ray := by simpa [Side.opp, Side.ray, Side.sign] using hx_pos
              have habs : |x|⁻¹ = u.pos ⟨j, hj_lt⟩ := by
                rw [abs_of_pos hx_pos]; linarith
              exact hx_not_u hsx _ habs
          · -- `s = .right`, `w.left = [(0, avoid k)]`
            have : w.xL i = 0 := by
              have hi0 : i.1 = 0 := Nat.lt_one_iff.1 (by simpa [w, passWord, Side.select] using i.2)
              change ([(0, avoid k)].get ⟨i.1, by simpa [w, passWord, Side.select] using i.2⟩).1 = 0
              simp [hi0]
            exact hJx0 (hi.symm.trans this)
        · cases s
          · -- `s = .left`, `w.right = [(0, avoid k)]`
            have : w.xR i = 0 := by
              have hi0 : i.1 = 0 := Nat.lt_one_iff.1 (by simpa [w, passWord, Side.select] using i.2)
              change ([(0, avoid k)].get ⟨i.1, by simpa [w, passWord, Side.select] using i.2⟩).1 = 0
              simp [hi0]
            exact hJx0 (hi.symm.trans this)
          · -- `s = .right`, `w.right` has marks `0` and `+u.pos j`
            rcases i with ⟨v, hv⟩
            cases v with
            | zero =>
              have : w.xR ⟨0, hv⟩ = 0 := by simp [w, passWord, Word.xR, Wall.marks, Side.select]
              exact hJx0 (hi.symm.trans this)
            | succ j =>
              have hj_lt : j < u.steps.length := by
                simpa [w, passWord, Wall.marks, Wall.change, Side.select] using hv
              have hj_eq : w.xR ⟨j + 1, hv⟩ = u.pos ⟨j, hj_lt⟩ := by
                simp [w, passWord, Word.xR, Wall.marks, Wall.change, Wall.pos, Side.sign, Side.select]
              have hval : -x⁻¹ = u.pos ⟨j, hj_lt⟩ := hi.symm.trans hj_eq
              have hx_neg : x < 0 := by
                have hp := hu.2 ⟨j, hj_lt⟩
                have : x⁻¹ < 0 := by linarith
                exact inv_lt_zero.1 this
              have hsx : x ∈ Side.right.opp.ray := by
                show 0 < -1 * x; linarith
              have habs : |x|⁻¹ = u.pos ⟨j, hj_lt⟩ := by
                rw [abs_of_neg hx_neg, inv_neg]; linarith
              exact hx_not_u hsx _ habs
      -- Boundary limit of `z ↦ z.arg` at `x ≠ 0` from `H`
      have harg_lim : Tendsto (fun z : ℂ => z.arg) (𝓝[QuantumZipper.H] (x : ℂ))
          (𝓝 (if 0 < x then 0 else π)) := by
        split_ifs with hxp
        · have hmem : (x : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl hxp)
          have h0 : ((x : ℂ)).arg = 0 := Complex.arg_ofReal_of_nonneg hxp.le
          rw [← h0]
          exact (Complex.continuousAt_arg hmem).tendsto.mono_left nhdsWithin_le_nhds
        · have hxn : x < 0 := lt_of_le_of_ne (le_of_not_gt hxp) hx0
          have hpi : ((x : ℂ)).arg = π := Complex.arg_ofReal_of_neg hxn
          rw [← hpi]
          exact (N4_2.continuousWithinAt_arg_upper (Complex.ofReal_ne_zero.2 hx0)
            (by simp)).mono_left (nhdsWithin_mono _ fun z (hz : 0 < z.im) => show 0 ≤ z.im from hz.le)
      have hg_lim : Tendsto g (𝓝[QuantumZipper.H] (x : ℂ))
          (𝓝 (chi k * (2 * (if 0 < x then 0 else π) - π) + s.sign * 2 * lp k)) :=
        ((tendsto_const_nhds.mul ((tendsto_const_nhds.mul harg_lim).sub tendsto_const_nhds)).add
          tendsto_const_nhds)
      have hmean_lim : Tendsto (fun z => w.mean k (N7_1F.J z)) (𝓝[QuantumZipper.H] (x : ℂ))
          (𝓝 (w.heights k (-x⁻¹))) :=
        (hlim (-x⁻¹) hJx_not_marks).comp (N7_1F.tendsto_J hx0)
      have hval_flip : x ∈ s.opp.ray → u.flip.val |x| = -u.val |x|⁻¹ := by
        intro hsx
        have hrev_v := Wall.valid_reverse hu
        rw [Wall.flip, Wall.val_change_eq hrev_v]
        congr 1
        rw [Wall.val, Wall.val]
        show (u.bottom + ∑ j : u.Idx, u.diff j) + _ = u.bottom + _
        have hlen : u.reverse.steps.length = u.steps.length := by simp [Wall.reverse]
        let e : u.reverse.Idx ≃ u.Idx :=
          (finCongr hlen).trans
            { toFun := fun i => ⟨u.steps.length - 1 - i.1, by have := i.2; omega⟩
              invFun := fun i => ⟨u.steps.length - 1 - i.1, by have := i.2; omega⟩
              left_inv := fun i => Fin.ext (by have := i.2; dsimp; omega)
              right_inv := fun i => Fin.ext (by have := i.2; dsimp; omega) }
        have hsum : ∑ i : u.reverse.Idx, (if u.reverse.pos i ≤ |x| then u.reverse.diff i else 0) =
            ∑ j : u.Idx, (if (u.pos j)⁻¹ ≤ |x| then -u.diff j else 0) := by
          refine Fintype.sum_equiv e _ _ fun i => ?_
          have hi_rev : i.1 < u.steps.reverse.length := by
            have := i.2; simp only [Wall.reverse, List.length_map] at this; exact this
          have hi_map : i.1 < (u.steps.reverse.map fun y : ℝ × ℝ => (y.1⁻¹, -y.2)).length := i.2
          have hpos : u.reverse.pos i = (u.pos (e i))⁻¹ := by
            unfold Wall.pos
            rw [List.get_eq_getElem, List.get_eq_getElem]
            change ((u.steps.reverse.map fun y : ℝ × ℝ => (y.1⁻¹, -y.2))[i.1]'hi_map).1 =
              (u.steps[u.steps.length - 1 - i.1]'(by have := hi_rev; rw [List.length_reverse] at this; omega)).1⁻¹
            rw [List.getElem_map, List.getElem_reverse]
          have hdiff : u.reverse.diff i = -u.diff (e i) := by
            unfold Wall.diff
            rw [List.get_eq_getElem, List.get_eq_getElem]
            change ((u.steps.reverse.map fun y : ℝ × ℝ => (y.1⁻¹, -y.2))[i.1]'hi_map).2 =
              -(u.steps[u.steps.length - 1 - i.1]'(by have := hi_rev; rw [List.length_reverse] at this; omega)).2
            rw [List.getElem_map, List.getElem_reverse]
          rw [hpos, hdiff]
        rw [hsum, add_assoc]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hpos_j : 0 < u.pos j := hu.2 j
        have habs_pos : 0 < |x| := abs_pos.2 hx0
        have hne_j : |x|⁻¹ ≠ u.pos j := hx_not_u hsx j
        by_cases hle : (u.pos j)⁻¹ ≤ |x|
        · have hge : |x|⁻¹ ≤ u.pos j := by
            have := inv_anti₀ (inv_pos.2 hpos_j) hle
            rwa [inv_inv] at this
          have hlt : |x|⁻¹ < u.pos j := lt_of_le_of_ne hge hne_j
          rw [if_pos hle, if_neg (not_le.2 hlt)]; ring
        · have hgt : |x| < (u.pos j)⁻¹ := not_le.1 hle
          have hlt : u.pos j < |x|⁻¹ := by
            have := inv_strictAnti₀ habs_pos hgt
            rwa [inv_inv] at this
          rw [if_neg hle, if_pos hlt.le, add_zero]
      -- Verify exact algebraic equality of the boundary limit with `w'.heights k x`
      have heq_lim : w.heights k (-x⁻¹) +
          (chi k * (2 * (if 0 < x then 0 else π) - π) + s.sign * 2 * lp k) = w'.heights k x := by
        have hchi := chi_mul_pi_eq hk
        have h2lp := two_lp_eq_half_k_lam hk
        have hlam_eq : InteractingSLE.sleLambda k = lam k := rfl
        have hnot_xL : ∀ i, w'.xL i ≠ x := fun i h => hx (Or.inr (Or.inl ⟨i, h⟩))
        have hnot_JxL : ∀ i, w.xL i ≠ -x⁻¹ := fun i h => hJx_not_marks (Or.inr (Or.inl ⟨i, h⟩))
        cases s
        · -- `s = .left`, `s.opp = .right`, `s.sign = -1`
          by_cases hxp : 0 < x
          · have hJx_neg : -x⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 hxp)
            have hsx : x ∈ Side.left.opp.ray := by simpa [Side.opp, Side.ray, Side.sign] using hxp
            rw [if_pos hxp, N5_3.heights_left hw_ord k hJx_neg hnot_JxL,
              N5_3.heights_right hw'_ord k hxp.le,
              show |-x⁻¹| = |x|⁻¹ by rw [abs_neg, abs_inv],
              show x = |x| from (abs_of_pos hxp).symm]
            have hc1 : w.cum .left |x|⁻¹ = -2 + u.val |x|⁻¹ :=
              passWord_cum_side hu (inv_nonneg.2 (abs_nonneg x))
            have hc2 : w'.cum .right |x| = -2 + u.flip.val |x| :=
              passWord_cum_side hflip_v (abs_nonneg x)
            rw [show |(|x|)|⁻¹ = |x|⁻¹ by rw [abs_abs], hc1, hc2, hval_flip hsx]
            simp only [Side.sign]
            linarith [hchi, h2lp]
          · have hxn : x < 0 := lt_of_le_of_ne (le_of_not_gt hxp) hx0
            have hJx_pos : 0 < -x⁻¹ := neg_pos.2 (inv_lt_zero.2 hxn)
            rw [if_neg hxp, N5_3.heights_right hw_ord k hJx_pos.le,
              N5_3.heights_left hw'_ord k hxn hnot_xL]
            have hc1 : w.cum .right (-x⁻¹) = avoid k :=
              passWord_cum_opp k .left u hJx_pos.le
            have hc2 : w'.cum .left |x| = avoid k :=
              passWord_cum_opp k .right u.flip (abs_nonneg x)
            rw [hc1, hc2]
            simp only [Side.sign, avoid]
            linarith [hchi, h2lp]
        · -- `s = .right`, `s.opp = .left`, `s.sign = +1`
          by_cases hxp : 0 < x
          · have hJx_neg : -x⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 hxp)
            rw [if_pos hxp, N5_3.heights_left hw_ord k hJx_neg hnot_JxL,
              N5_3.heights_right hw'_ord k hxp.le]
            have hc1 : w.cum .left |-x⁻¹| = avoid k :=
              passWord_cum_opp k .right u (abs_nonneg _)
            have hc2 : w'.cum .right x = avoid k :=
              passWord_cum_opp k .left u.flip hxp.le
            rw [hc1, hc2]
            simp only [Side.sign, avoid]
            linarith [hchi, h2lp]
          · have hxn : x < 0 := lt_of_le_of_ne (le_of_not_gt hxp) hx0
            have hJx_pos : 0 < -x⁻¹ := neg_pos.2 (inv_lt_zero.2 hxn)
            have hsx : x ∈ Side.right.opp.ray := by show 0 < -1 * x; linarith
            rw [if_neg hxp, N5_3.heights_right hw_ord k hJx_pos.le,
              N5_3.heights_left hw'_ord k hxn hnot_xL,
              show -x⁻¹ = |x|⁻¹ by rw [abs_of_neg hxn, inv_neg]]
            have hc1 : w.cum .right |x|⁻¹ = -2 + u.val |x|⁻¹ :=
              passWord_cum_side hu (inv_nonneg.2 (abs_nonneg x))
            have hc2 : w'.cum .left |x| = -2 + u.flip.val |x| :=
              passWord_cum_side hflip_v (abs_nonneg x)
            rw [hc1, hc2, hval_flip hsx]
            simp only [Side.sign]
            linarith [hchi, h2lp]
      rw [← heq_lim]
      exact hmean_lim.add hg_lim
  -- Conclude `IsGFFWithBoundaryData (w.field k) (turnedMap k s) (w'.heights k) w'.marks`
  -- via `N4_5J.zbgff_pull`, then apply `N14_1.map_eq_word_field_of_boundary`!
  haveI : IsProbabilityMeasure (w.field k) := N7_1F.isProb_word k w
  have hGFF : InteractingSLE.IsGFFWithBoundaryData (w.field k) (turnedMap k s) (w'.heights k) w'.marks := by
    refine ⟨htm_meas, fun u₀ hu₀ => ?_⟩
    have he : EqOn u₀ b QuantumZipper.H :=
      InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension (N7_1H.finite_marks w') hb_ext hu₀
    have hdU : cJ.dom ≤ hWin := hcJ_conf.dom_le
    have hsplit : IsOpen ((hWin : Set ℂ) \ cJ.dom) := by
      rw [hcJ_dom]; show IsOpen (QuantumZipper.H \ QuantumZipper.H)
      rw [diff_self]; exact isOpen_empty
    have hG : LQGMetric.IsZBGFFProcess hWin (N4_5J.offProc hWin (w.mean k)) (w.field k) := by
      have e : N4_5J.offProc hWin (w.mean k) = fun φ (f : HField) => f φ - ∫ z, w.mean k z * φ z := by
        funext φ f; rw [N4_5J.offProc, N7_1F.testIncl_self]
      rw [e]; exact N7_1F.zb_word k w
    have hP := N4_5J.zbgff_pull hcJ_conf hdU hsplit hG
    have key : ∀ (φ : HTest) (f : HField), turnedMap k s f φ - ∫ z, u₀ z * φ z =
        N4_5J.offProc hWin (w.mean k) (N4_5J.ztest hcJ_conf hWin φ) f := by
      intro φ f
      have hpull := N4_5J.pull_apply hcJ_conf N7_1F.injOn_J hg_cont hdU le_rfl (-1)
        (w.mean k) f φ
      rw [show (fun z => -(-1 : ℝ) * g z) = g from hg_neg.symm] at hpull
      rw [turnedMap, hpull, N7_1F.integral_congr_H he φ, N4_5J.offProc, N4_5J.pmean]
      have hsum : ∫ z, b z * φ z = (∫ z, w.mean k (N7_1F.J z) * φ z) + ∫ z, g z * φ z := by
        have hloc1 : Integrable (fun z => w.mean k (N7_1F.J z) * φ z) := by
          obtain ⟨hh, -, -⟩ := N7_1F.mean_spec k w
          have hc1 : ContinuousOn (fun z => w.mean k (N7_1F.J z)) (points hWin) := fun z hz =>
            ((hh (N7_1F.J z) (N7_1F.J_mem hz)).1.continuousAt).comp_continuousWithinAt
              (N7_1F.differentiableOn_J z hz).continuousWithinAt
          have hsub : tsupport (φ : ℂ → ℝ) ⊆ points hWin := φ.tsupport_subset
          have hi : IntegrableOn (fun z => w.mean k (N7_1F.J z) * φ z) (tsupport (φ : ℂ → ℝ)) volume :=
            ((hc1.mul φ.continuous.continuousOn).mono hsub).integrableOn_compact
              φ.hasCompactSupport
          exact (integrableOn_iff_integrable_of_support_subset (μ := volume) fun z hz =>
            subset_closure (fun h0 => hz (by show _ * φ z = 0; rw [h0, mul_zero]))).1 hi
        have hloc2 : Integrable (fun z => g z * φ z) := by
          have hsub : tsupport (φ : ℂ → ℝ) ⊆ QuantumZipper.H := φ.tsupport_subset
          have hi : IntegrableOn (fun z => g z * φ z) (tsupport (φ : ℂ → ℝ)) volume :=
            ((hg_cont.mul φ.continuous.continuousOn).mono hsub).integrableOn_compact
              φ.hasCompactSupport
          exact (integrableOn_iff_integrable_of_support_subset (μ := volume) fun z hz =>
            subset_closure (fun h0 => hz (by show _ * φ z = 0; rw [h0, mul_zero]))).1 hi
        calc ∫ z, b z * φ z = ∫ z, (w.mean k (N7_1F.J z) * φ z + g z * φ z) :=
              integral_congr_ae (Eventually.of_forall fun z => by dsimp only [b]; ring)
          _ = (∫ z, w.mean k (N7_1F.J z) * φ z) + ∫ z, g z * φ z := integral_add hloc1 hloc2
      rw [hsum]
      ring
    have e : (fun φ (f : HField) => turnedMap k s f φ - ∫ z, u₀ z * φ z) =
        fun φ f => N4_5J.offProc hWin (w.mean k) (N4_5J.ztest hcJ_conf hWin φ) f := by
      funext φ f; exact key φ f
    rw [e]; exact hP
  exact N14_1.map_eq_word_field_of_boundary hGFF k w' subset_rfl (fun _ _ => rfl)

end IGBlueprint.Lib.N7_4


