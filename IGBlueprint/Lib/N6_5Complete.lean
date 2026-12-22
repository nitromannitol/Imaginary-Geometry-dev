import IGBlueprint.Lib.N6_5Couple
import IGBlueprint.Lib.N6_5FirstCaseMain
import IGBlueprint.Lib.N6_5Ratio
import IGBlueprint.Lib.N6_5Germ

/-!
# Node 6.5, part 12: full assembly of `n6_5_of_inputs`

Assembles the complete proof of `ReversalByPowers k w` for every `flowing k`, `w.legal`,
`w.atMostOne` taking `Input3_2`, `Input6_3`, `Input6_4`, `InputRect k`, and `InputOneSided k`
as explicit premises (100% strict, zero `sorryAx`).

Follows `IG.tex:2562–2672`:
1. Reduce to canonical `w₀ := canonWord w` via `reversalByPowers_of_canonWord`.
2. Choose `a := min 1 ((min (w₀.cum .left 0) (w₀.total .left) + 2) / 2) ∈ (0, 2)` and form the
   shifted words `w_A := shiftCanon w (-a) a`, `v_X := canonWord w₀.check`,
   `v_Y := shiftCanon w₀.check a (-a)`.
3. Construct the unweighted two-order pair laws `J₁` for `(w_A, w₀)` and `P_*` for `(v_X, v_Y)`
   via `exists_pair_law`, and set `Q := J₁.map (fun p => (changeEnds p.2, changeEnds p.1))`.
4. Verify both reversed conditionals of `Q` using `firstCase_holder_left` and `firstCase_holder_right`,
   and extract Borel `g, h` and full-measure sets `G_X, G_Y` via `exists_ratio_functions`.
5. Intersect `G_X, G_Y` with `GoodX k w₀` and `Holder` sets, apply `stub_eq_implies_g_eq` and
   `ae_const_of_stub_eq_mixture` to deduce `∃ c, ∀ᵐ x ∂M_X, g x = c`.
6. Conclude `IsTilt (reverseLaw (chordal k w₀)) (chordal k w₀.check) (powers k w₀)` via
   `isTilt_of_ratio_ae_const`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N6_5

open IGBlueprint IGBlueprint.Lib

/-! ### Shifting the `0`-mark of a canonical word -/

/-- Shifts the `0`-mark of a canonical mark list (whose head is at `0`) by `δ`. -/
def shiftHeadMark (l : Marks) (δ : ℝ) : Marks :=
  match l with
  | [] => [(0, δ)]
  | m :: rest => (m.1, m.2 + δ) :: rest

theorem shiftHeadMark_pairwise {l : Marks} {R : (ℝ × ℝ) → (ℝ × ℝ) → Prop} (δ : ℝ)
    (hR : ∀ a b c : ℝ × ℝ, a.1 = c.1 → (R a b ↔ R c b))
    (hp : l.Pairwise R) : (shiftHeadMark l δ).Pairwise R := by
  cases l with
  | nil => simp [shiftHeadMark]
  | cons m rest =>
    rw [shiftHeadMark, List.pairwise_cons] at *
    exact ⟨fun b hb => (hR m b (m.1, m.2 + δ) rfl).1 (hp.1 b hb), hp.2⟩

theorem shiftHeadMark_sites_diff {l : Marks} (δ : ℝ) (hhead : ∀ m rest, l = m :: rest → m.1 = 0) :
    {x : ℝ | (∃ b, (x, b) ∈ shiftHeadMark l δ) ∧ x ≠ 0} =
      {x : ℝ | (∃ b, (x, b) ∈ l) ∧ x ≠ 0} := by
  cases l with
  | nil =>
    ext x; simp [shiftHeadMark]
  | cons m rest =>
    have hm0 : m.1 = 0 := hhead m rest rfl
    ext x
    simp only [shiftHeadMark, mem_setOf_eq, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨b, ⟨rfl, _⟩ | hmem⟩, hx0⟩
      · exact (hx0 hm0).elim
      · exact ⟨⟨b, Or.inr hmem⟩, hx0⟩
    · rintro ⟨⟨b, ⟨rfl, _⟩ | hmem⟩, hx0⟩
      · exact (hx0 hm0).elim
      · exact ⟨⟨b, Or.inr hmem⟩, hx0⟩

theorem shiftHeadMark_sideTilt {k : ℝ} {l : Marks} (δ : ℝ)
    (hhead : ∀ m rest, l = m :: rest → m.1 = 0) :
    sideTilt k (shiftHeadMark l δ) = sideTilt k l := by
  cases l with
  | nil =>
    funext c; simp [shiftHeadMark, sideTilt]
  | cons m rest =>
    have hm0 : m.1 = 0 := hhead m rest rfl
    funext c
    unfold sideTilt shiftHeadMark
    simp [Fin.prod_univ_succ, hm0]

theorem shiftHeadMark_sideTiltMeas {k : ℝ} {l : Marks} (δ : ℝ)
    (hhead : ∀ m rest, l = m :: rest → m.1 = 0) :
    sideTiltMeas k (shiftHeadMark l δ) = sideTiltMeas k l := by
  cases l with
  | nil =>
    funext c; simp [shiftHeadMark, sideTiltMeas]
  | cons m rest =>
    have hm0 : m.1 = 0 := hhead m rest rfl
    funext c
    unfold sideTiltMeas shiftHeadMark
    simp [Fin.prod_univ_succ, hm0]

theorem shiftHeadMark_cum {l : Marks} (δ : ℝ) (hhead : ∀ m rest, l = m :: rest → m.1 = 0)
    {r : ℝ} (hr : 0 ≤ r) :
    ((shiftHeadMark l δ).map fun m => if |m.1| ≤ r then m.2 else 0).sum =
      (l.map fun m => if |m.1| ≤ r then m.2 else 0).sum + δ := by
  cases l with
  | nil => simp [shiftHeadMark, hr]
  | cons m rest =>
    have hm0 : m.1 = 0 := hhead m rest rfl
    simp [shiftHeadMark, hm0, hr]; ring

theorem canonSide_head_zero (w : Word) (s : Side) :
    ∀ m rest, canonSide w s = m :: rest → m.1 = 0 := by
  intro m rest h
  unfold canonSide at h
  cases hsep : sepMark w s with
  | none => rw [hsep] at h; cases h; rfl
  | some x =>
    rw [hsep] at h; dsimp only at h
    split_ifs at h <;> (cases h; rfl)

/-- Shift the `0`-mark of `canonWord w` on `.left` by `δL` and on `.right` by `δR`. -/
def shiftCanon (w : Word) (δL δR : ℝ) : Word :=
  ⟨shiftHeadMark (canonSide w .left) δL, shiftHeadMark (canonSide w .right) δR⟩

theorem shiftCanon_pairwise_left {w : Word} (hw : w.ordered) (δL δR : ℝ) :
    (shiftCanon w δL δR).left.Pairwise (fun a b => b.1 < a.1) :=
  shiftHeadMark_pairwise δL (fun _ _ _ h => by simp [h]) (canonWord_pairwise_left hw)

theorem shiftCanon_pairwise_right {w : Word} (hw : w.ordered) (δL δR : ℝ) :
    (shiftCanon w δL δR).right.Pairwise (fun a b => a.1 < b.1) :=
  shiftHeadMark_pairwise δR (fun _ _ _ h => by simp [h]) (canonWord_pairwise_right hw)

theorem shiftCanon_ordered {w : Word} (hw : w.ordered) (δL δR : ℝ) :
    (shiftCanon w δL δR).ordered := by
  rw [N7_1K.ordered_iff]
  have hleL : ∀ m ∈ (shiftCanon w δL δR).left, m.1 ≤ 0 := by
    intro m hm
    unfold shiftCanon at hm; dsimp only at hm
    cases hc : canonSide w .left with
    | nil => rw [hc] at hm; simp [shiftHeadMark] at hm; subst hm; exact le_rfl
    | cons m0 rest =>
      rw [hc, shiftHeadMark, List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact (canonSide_head_zero w .left m0 rest hc).le
      · exact (canonSide_left_pairwise hw).2 m (hc ▸ List.mem_cons_of_mem _ hm')
  have hgeR : ∀ m ∈ (shiftCanon w δL δR).right, 0 ≤ m.1 := by
    intro m hm
    unfold shiftCanon at hm; dsimp only at hm
    cases hc : canonSide w .right with
    | nil => rw [hc] at hm; simp [shiftHeadMark] at hm; subst hm; exact le_rfl
    | cons m0 rest =>
      rw [hc, shiftHeadMark, List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact (canonSide_head_zero w .right m0 rest hc).symm.le
      · exact (canonSide_right_pairwise hw).2 m (hc ▸ List.mem_cons_of_mem _ hm')
  exact ⟨⟨(shiftCanon_pairwise_left hw δL δR).imp fun h => h.le, hleL⟩,
    (shiftCanon_pairwise_right hw δL δR).imp fun h => h.le, hgeR⟩

theorem shiftCanon_cum_left {w : Word} (hat : w.atMostOne) (δL δR : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (shiftCanon w δL δR).cum .left r = w.cum .left r + δL := by
  rw [N14_1.cum_list']
  change ((shiftHeadMark (canonSide w .left) δL).map fun m => if |m.1| ≤ r then m.2 else 0).sum = _
  rw [shiftHeadMark_cum δL (canonSide_head_zero w .left) hr]
  have h := cum_canonWord hat .left hr
  rw [N14_1.cum_list'] at h
  change ((canonSide w .left).map fun m => if |m.1| ≤ r then m.2 else 0).sum = w.cum .left r at h
  rw [h]

theorem shiftCanon_cum_right {w : Word} (hat : w.atMostOne) (δL δR : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (shiftCanon w δL δR).cum .right r = w.cum .right r + δR := by
  rw [N14_1.cum_list']
  change ((shiftHeadMark (canonSide w .right) δR).map fun m => if |m.1| ≤ r then m.2 else 0).sum = _
  rw [shiftHeadMark_cum δR (canonSide_head_zero w .right) hr]
  have h := cum_canonWord hat .right hr
  rw [N14_1.cum_list'] at h
  change ((canonSide w .right).map fun m => if |m.1| ≤ r then m.2 else 0).sum = w.cum .right r at h
  rw [h]

theorem shiftCanon_sites_diff (w : Word) (δL δR : ℝ) (s : Side) :
    (shiftCanon w δL δR).sites s \ {0} = (canonWord w).sites s \ {0} := by
  cases s with
  | left => exact shiftHeadMark_sites_diff δL (canonSide_head_zero w .left)
  | right => exact shiftHeadMark_sites_diff δR (canonSide_head_zero w .right)

theorem canonWord_sites_diff_subset (w : Word) (s : Side) :
    (canonWord w).sites s \ {0} ⊆ w.sites s \ {0} := by
  rintro z ⟨⟨b, hm⟩, hz0⟩
  have he : (canonWord w).atSide s = canonSide w s := by cases s <;> rfl
  rw [he] at hm; unfold canonSide at hm
  cases hsep : sepMark w s with
  | none => rw [hsep] at hm; simp at hm; exact (hz0 hm.1).elim
  | some x0 =>
    rw [hsep] at hm; dsimp only at hm
    split_ifs at hm
    · simp at hm; exact (hz0 hm.1).elim
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (hz0 rfl).elim
      · exact sepMark_mem hsep

theorem shiftCanon_atMostOne {w : Word} (hat : w.atMostOne) (δL δR : ℝ) :
    (shiftCanon w δL δR).atMostOne := by
  intro s x hx y hy
  rw [shiftCanon_sites_diff] at hx hy
  exact hat s (canonWord_sites_diff_subset w s hx) (canonWord_sites_diff_subset w s hy)

theorem check_atMostOne {w : Word} (hat : w.atMostOne) : w.check.atMostOne := by
  intro s x hx y hy
  have hmem : ∀ z, z ∈ w.check.sites s \ {0} → -z⁻¹ ∈ w.sites s.opp \ {0} := by
    rintro z ⟨⟨b, hm⟩, hz0⟩
    have he : w.check.atSide s = w.checkSide s.opp := by cases s <;> rfl
    rw [he] at hm; unfold Word.checkSide at hm
    simp only [List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, _⟩ | hm
    · exact (hz0 rfl).elim
    · rw [List.mem_map] at hm
      obtain ⟨m, hm1, hm2⟩ := hm
      rw [List.mem_reverse, List.mem_filter] at hm1
      have hm0 : m.1 ≠ 0 := of_decide_eq_true hm1.2
      have hze : -(m.1)⁻¹ = z := congrArg Prod.fst hm2
      have hinv : -z⁻¹ = m.1 := by rw [← hze, inv_neg, neg_neg, inv_inv]
      exact ⟨⟨m.2, hinv ▸ hm1.1⟩, hinv ▸ hm0⟩
  have heq := hat s.opp (hmem x hx) (hmem y hy)
  have h1 : x⁻¹ = y⁻¹ := by linarith
  exact inv_injective h1

theorem cum_check_shiftCanon {w : Word} (hat : w.atMostOne) (δL δR : ℝ) (s : Side)
    {r : ℝ} (hr : 0 ≤ r) :
    (shiftCanon w δL δR).check.cum s r =
      w.check.cum s r + (match s with | .left => δR | .right => δL) := by
  have h1 : ∀ u : Word, u.check.atSide s = u.checkSide s.opp := fun u => by cases s <;> rfl
  rw [N14_1.cum_list', h1, N7_1K.cum_checkSide _ _ hr,
    ← cum_check_canonWord hat s hr, N14_1.cum_list', h1, N7_1K.cum_checkSide _ _ hr]
  have hshift_list : ∀ (l : Marks) (δ : ℝ), (∀ m rest, l = m :: rest → m.1 = 0) →
      ((shiftHeadMark l δ).map fun m => if m.1 = 0 ∨ r < |m.1|⁻¹ then m.2 else 0).sum =
        (l.map fun m => if m.1 = 0 ∨ r < |m.1|⁻¹ then m.2 else 0).sum + δ := by
    intro l δ hh
    cases l with
    | nil => simp [shiftHeadMark]
    | cons m rest =>
      have hm0 : m.1 = 0 := hh m rest rfl
      simp [shiftHeadMark, hm0]; ring
  cases s with
  | left => exact hshift_list (canonSide w .right) δR (canonSide_head_zero w .right)
  | right => exact hshift_list (canonSide w .left) δL (canonSide_head_zero w .left)

/-! ### Measure-theoretic helpers for `AEMeasurable` under a mixture and inverse density -/

/-- Combining `AEMeasurable` under two finite measures into `AEMeasurable` under their average. -/
theorem aemeasurable_mixture {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ μ₂ : Measure α} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {f : α → β} (h1 : AEMeasurable f μ₁) (h2 : AEMeasurable f μ₂) :
    AEMeasurable f ((1 / 2 : ℝ≥0∞) • (μ₁ + μ₂)) := by
  set μ := μ₁ + μ₂ with hμdef
  set S : Set α := {x | μ₁.rnDeriv μ x ≠ 0} with hSdef
  have hSm : MeasurableSet S := (Measure.measurable_rnDeriv μ₁ μ) (measurableSet_singleton 0).compl
  have hμ₁_ac : μ₁ ≪ μ := fun s hs => by
    rw [hμdef, Measure.add_apply] at hs; exact (add_eq_zero.1 hs).1
  have hμ₁_wd : μ.withDensity (μ₁.rnDeriv μ) = μ₁ := Measure.withDensity_rnDeriv_eq μ₁ μ hμ₁_ac
  have hμ₁_Sc : μ₁ Sᶜ = 0 := by
    rw [← hμ₁_wd, withDensity_apply _ hSm.compl]
    have h0 : ∀ x ∈ Sᶜ, μ₁.rnDeriv μ x = 0 := fun x hx => by
      simp only [S, mem_compl_iff, mem_ofPred_eq, not_not] at hx; exact hx
    rw [setLIntegral_congr_fun hSm.compl h0, lintegral_zero]
  set f₁ := h1.mk f
  set f₂ := h2.mk f
  have hf₁m : Measurable f₁ := h1.measurable_mk
  have hf₂m : Measurable f₂ := h2.measurable_mk
  let fc : α → β := fun x => if x ∈ S then f₁ x else f₂ x
  have hfcm : Measurable fc := Measurable.ite hSm hf₁m hf₂m
  refine ⟨fc, hfcm, ?_⟩
  have hN₁_null : μ₁ (toMeasurable μ₁ {x | f x ≠ f₁ x}) = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.1 h1.ae_eq_mk
  have hN₁S_null : μ (toMeasurable μ₁ {x | f x ≠ f₁ x} ∩ S) = 0 := by
    have hN1m : MeasurableSet (toMeasurable μ₁ {x | f x ≠ f₁ x} ∩ S) :=
      (measurableSet_toMeasurable _ _).inter hSm
    have hzero : ∫⁻ x in toMeasurable μ₁ {x | f x ≠ f₁ x} ∩ S, μ₁.rnDeriv μ x ∂μ = 0 := by
      rw [← withDensity_apply _ hN1m, hμ₁_wd]
      exact measure_mono_null inter_subset_left hN₁_null
    have hae0 := (setLIntegral_eq_zero_iff' hN1m (Measure.measurable_rnDeriv μ₁ μ).aemeasurable).1 hzero
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hae0)
    exact fun h => hx.2 (h hx)
  have hμ₂_N₁S : μ₂ (toMeasurable μ₁ {x | f x ≠ f₁ x} ∩ S) = 0 := by
    have h := hN₁S_null
    rw [hμdef, Measure.add_apply] at h
    exact (add_eq_zero.1 h).2
  have hae1 : f =ᵐ[μ₁] fc := by
    have hS_ae : ∀ᵐ x ∂μ₁, x ∈ S := ae_iff.2 hμ₁_Sc
    filter_upwards [h1.ae_eq_mk, hS_ae] with x hx hxs
    simp only [fc, ite_eq_left hxs]; exact hx
  have hae2 : f =ᵐ[μ₂] fc := by
    have hnot : ∀ᵐ x ∂μ₂, x ∉ toMeasurable μ₁ {x | f x ≠ f₁ x} ∩ S :=
      ae_iff.2 (by simpa using hμ₂_N₁S)
    filter_upwards [h2.ae_eq_mk, hnot] with x hx hns
    by_cases hxs : x ∈ S
    · simp only [fc, ite_eq_left hxs]
      by_contra hne
      exact hns ⟨subset_toMeasurable _ _ hne, hxs⟩
    · simp only [fc, ite_eq_right hxs]; exact hx
  rw [Filter.EventuallyEq, ae_iff, Measure.smul_apply, smul_eq_mul, Measure.add_apply,
    ae_iff.1 hae1, ae_iff.1 hae2, add_zero, mul_zero]

/-- Inverting a positive measurable tilt recovers `AEMeasurable` of the untilted kernel. -/
theorem aemeasurable_of_normalize_weight {μ : Measure Curve} [IsProbabilityMeasure μ]
    {K Ktilde : Curve → Measure Curve} {f c : Curve → ℝ}
    (hKtilde : AEMeasurable Ktilde μ)
    (hKtilde_prob : ∀ᵐ x ∂μ, IsProbabilityMeasure (Ktilde x))
    (hfm : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    (hcm : Measurable c)
    (heq : ∀ᵐ x ∂μ, Ktilde x = normalize (weight (K x) f) ∧
      0 < c x ∧ Integrable f (K x) ∧ (∫ y, f y ∂K x) = c x ∧ ∀ᵐ y ∂K x, 0 < f y) :
    AEMeasurable K μ := by
  obtain ⟨κ, hκ, hκ_eq⟩ := N1_1.exists_markov_version hKtilde hKtilde_prob
  letI := hκ
  let K' : Curve → Measure Curve := fun x =>
    ENNReal.ofReal (c x) • (κ x).withDensity (fun y => ENNReal.ofReal (f y)⁻¹)
  have hK'_m : Measurable K' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have hfun : (fun x => K' x B) = fun x =>
        ENNReal.ofReal (c x) * ∫⁻ y, B.indicator (fun y => ENNReal.ofReal (f y)⁻¹) y ∂κ x := by
      funext x
      simp only [K', Measure.smul_apply, smul_eq_mul, withDensity_apply _ hB, lintegral_indicator hB]
    rw [hfun]
    have hmeas_int : Measurable fun x =>
        ∫⁻ y, B.indicator (fun y => ENNReal.ofReal (f y)⁻¹) y ∂κ x :=
      Measurable.lintegral_kernel_prod_right'
        (f := fun p : Curve × Curve => B.indicator (fun y => ENNReal.ofReal (f y)⁻¹) p.2)
        ((hfm.inv.ennreal_ofReal).indicator hB |>.comp measurable_snd)
    exact hcm.ennreal_ofReal.mul hmeas_int
  refine ⟨K', hK'_m, ?_⟩
  filter_upwards [heq, hκ_eq] with x ⟨hKt, hcpos, hfI, hfc, hfpos⟩ hκx
  have hwt_univ : weight (K x) f univ = ENNReal.ofReal (c x) := by
    unfold weight
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfI (ae_of_all _ hf0), hfc]
  dsimp only [K']
  rw [hκx, hKt]
  unfold normalize
  rw [hwt_univ]
  unfold weight
  ext B hB
  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hB, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hcpos).ne' ENNReal.ofReal_ne_top, one_mul]
  rw [show (fun y => ENNReal.ofReal (f y)⁻¹) = fun y => ENNReal.ofReal (f⁻¹ y) from rfl,
    setLIntegral_withDensity_eq_setLIntegral_mul (K x)
      hfm.ennreal_ofReal hfm.inv.ennreal_ofReal hB]
  have hone : ∀ᵐ y ∂K x, y ∈ B →
      ENNReal.ofReal (f y) * ENNReal.ofReal (f y)⁻¹ = 1 := by
    filter_upwards [hfpos] with y hy _
    rw [← ENNReal.ofReal_mul (hf0 y), mul_inv_cancel₀ hy.ne', ENNReal.ofReal_one]
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [setLIntegral_congr_fun_ae hB hone, setLIntegral_const, one_mul]

/-- `ratioFn` lies in `[0, 1]` pointwise whenever its inputs are nonnegative and `ZL > 0`. -/
theorem ratioFn_mem_Icc_nonneg {pX zX Tr Tl : Curve → ℝ} {ZL : ℝ}
    (hp : ∀ x, 0 ≤ pX x) (hz : ∀ x, 0 ≤ zX x) (hTr : ∀ x, 0 ≤ Tr x) (hTl : ∀ x, 0 ≤ Tl x)
    (hZL : 0 < ZL) (x : Curve) :
    0 ≤ ratioFn pX zX Tr Tl ZL x ∧ ratioFn pX zX Tr Tl ZL x ≤ 1 := by
  unfold ratioFn
  have hden0 : 0 ≤ Tr x * (ZL * Tl x) := mul_nonneg (hTr x) (mul_nonneg hZL.le (hTl x))
  have hq : 0 ≤ zX x / (Tr x * (ZL * Tl x)) := div_nonneg (hz x) hden0
  refine ⟨div_nonneg (hp x) (add_nonneg (hp x) hq), ?_⟩
  by_cases hsum : pX x + zX x / (Tr x * (ZL * Tl x)) = 0
  · rw [hsum, div_zero]; exact zero_le_one
  · rw [div_le_one (lt_of_le_of_ne (add_nonneg (hp x) hq) (Ne.symm hsum))]
    linarith

/-- Reversal of a holder curve is a holder for `w.check` on the opposite side. -/
theorem holder_changeEnds_of_holder {c : Curve} {s : Side} {w : Word} (h : Holder c s w) :
    Holder (changeEnds c) s.opp w.check := by
  refine ⟨N6_6Pocket.simple_changeEnds h.1, halfChord_changeEnds h.2.1, ?_, ?_⟩
  · unfold noRealInterval
    by_contra hne
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 hne
    rw [mem_interior] at hy
    obtain ⟨U, hUsub, hUo, hyU⟩ := hy
    have hy0 : y ≠ 0 := by rintro rfl; have := (hUsub hyU).2; simp [Side.ray] at this
    obtain ⟨V, hVsub, hVo, hVmem⟩ := mem_nhds_iff.1
      (((continuousAt_id.inv₀ (neg_ne_zero.2 (inv_ne_zero hy0))).neg) (hUo.mem_nhds (by simp [hyU])))
    have hVray : V ∩ s.ray ⊆ c.realTrace ∩ s.ray := by
      rintro t ⟨htV, htray⟩
      have ht0 : t ≠ 0 := by rintro rfl; simp [Side.ray] at htray
      refine ⟨?_, htray⟩
      have h1 : realPt (-t⁻¹) ∈ (changeEnds c).trace := (hUsub (hVsub htV)).1
      rw [N6_6Pocket.trace_changeEnds] at h1
      obtain ⟨z, hz, hze⟩ := h1
      have := congrArg exchange hze
      rw [N3_2.exchange_exchange, exchange_realPt (neg_ne_zero.2 (inv_ne_zero ht0))] at this
      have hzt : realPt t = z := by simpa [inv_neg, neg_neg, inv_inv] using this.symm
      rw [Curve.realTrace, mem_preimage, hzt]; exact hz
    have hmem_ray : -y⁻¹ ∈ s.ray := by
      cases s with
      | left =>
        have : (0 : ℝ) < (1 : ℝ) * y := (hUsub hyU).2
        show 0 < (-1 : ℝ) * (-y⁻¹); rw [neg_one_mul, neg_neg, inv_pos]; linarith
      | right =>
        have : (0 : ℝ) < (-1 : ℝ) * y := (hUsub hyU).2
        show 0 < (1 : ℝ) * (-y⁻¹); rw [one_mul, neg_pos, inv_lt_zero]; linarith
    have hray_open : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
    have hint := interior_maximal hVray (hVo.inter hray_open) ⟨hVmem, hmem_ray⟩
    rw [show interior (c.realTrace ∩ s.ray) = ∅ from h.2.2.1] at hint
    exact hint
  · rw [Set.disjoint_left]
    rintro y ⟨⟨b', hm⟩, hy0⟩ hmem
    have he : w.check.atSide s.opp = w.checkSide s := by cases s <;> rfl
    rw [he] at hm; unfold Word.checkSide at hm
    simp only [List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, _⟩ | hm
    · exact hy0 rfl
    · rw [List.mem_map] at hm
      obtain ⟨m, hm1, hm2⟩ := hm
      rw [List.mem_reverse, List.mem_filter] at hm1
      have hm0 : m.1 ≠ 0 := of_decide_eq_true hm1.2
      have hye : -(m.1)⁻¹ = y := congrArg Prod.fst hm2
      rw [Curve.realTrace, mem_preimage, N6_6Pocket.trace_changeEnds] at hmem
      obtain ⟨z, hz, hze⟩ := hmem
      have := congrArg exchange hze
      rw [N3_2.exchange_exchange, ← hye, exchange_realPt (neg_ne_zero.2 (inv_ne_zero hm0))] at this
      have hmem' : m.1 ∈ c.realTrace := by
        have hzm : realPt m.1 = z := by simpa [inv_neg, neg_neg, inv_inv] using this.symm
        rw [Curve.realTrace, mem_preimage, hzm]; exact hz
      exact Set.disjoint_left.1 h.2.2.2 ⟨⟨m.2, hm1.1⟩, hm0⟩ hmem'

/-- Replacing a word with another whose nonzero sites on `s` are a subset preserves `Holder`. -/
theorem holder_of_sites_subset {c : Curve} {s : Side} {w₁ w₂ : Word}
    (h : Holder c s w₁) (hs : w₂.sites s \ {0} ⊆ w₁.sites s \ {0}) :
    Holder c s w₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono_left hs⟩

/-- Under `holderDraw k w.check s.opp (a - 2) (changeEnds C)` (for `Holder C s w`), `sideTiltMeas`
agrees a.e. with `sideTilt` and is strictly positive a.e. -/
theorem ae_holderDraw_sideTiltMeas_pos {k a : ℝ} (hk : flowing k) (ha0 : 0 < a)
    {w : Word} (hw : w.legal) (s : Side) {C : Curve} (hC : Holder C s w) :
    ∀ᵐ y ∂holderDraw k w.check s.opp (a - 2) (changeEnds C),
      sideTiltMeas k (w.atSide s) y = sideTilt k (w.atSide s) y ∧
      0 < sideTiltMeas k (w.atSide s) y := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have hρ : -2 < a - 2 := by linarith
  have hchk_leg : w.check.legal := N7_1K.legal_check hw
  have hCstar : Holder (changeEnds C) s.opp w.check := holder_changeEnds_of_holder hC
  have hHL := N6_4.holderLaw_holderDraw hk hchk_leg.1 (fun r hr => hchk_leg.2 s.opp r hr) hρ hCstar
  have hmiss : ∀ m ∈ w.atSide s, m.1 ≠ 0 →
      ∀ᵐ y ∂holderDraw k w.check s.opp (a - 2) (changeEnds C), realPt (-(m.1)⁻¹) ∉ y.trace := by
    intro m hm hm0
    have hCx : realPt (-(m.1)⁻¹) ∉ (changeEnds C).trace := by
      intro hmem
      rw [N6_6Pocket.trace_changeEnds] at hmem
      obtain ⟨z, hz, hze⟩ := hmem
      have hz1 : z = realPt m.1 := by
        have := congrArg exchange hze
        rw [N3_2.exchange_exchange, exchange_realPt (neg_ne_zero.2 (inv_ne_zero hm0))] at this
        simpa using this
      have hmem' : m.1 ∈ C.realTrace := by rw [Curve.realTrace, mem_preimage]; exact hz1 ▸ hz
      exact Set.disjoint_left.1 hC.2.2.2 ⟨⟨m.2, hm⟩, hm0⟩ hmem'
    obtain ⟨q, hq⟩ := N6_6Pocket.exists_ispec hCstar.1 hCstar.2.1.1 hCstar.2.1.2.1 hCstar.2.1.2.2 hCx
    have hq_ray : -(m.1)⁻¹ ∈ s.opp.ray := by
      cases s with
      | left =>
        have hlt := lt_of_le_of_ne (N14_1.left_nonpos hw.1 hm) hm0
        show 0 < (1 : ℝ) * (-(m.1)⁻¹); rw [one_mul, neg_pos, inv_lt_zero]; exact hlt
      | right =>
        have hgt := lt_of_le_of_ne (N14_1.right_nonneg hw.1 hm) (Ne.symm hm0)
        show 0 < (-1 : ℝ) * (-(m.1)⁻¹); rw [neg_one_mul, neg_neg, inv_pos]; exact hgt
    have hq_side : q.side = s.opp := N6_6.side_eq_of_sign (N6_6.ispec_sign hq) hq_ray
    obtain ⟨vq, hvq_read, hvq_law⟩ := hHL.2.2.1 q hq.1 hq_side
    have hvq_leg : vq.legal := by
      refine ⟨hvq_read.1, fun e r hr => ?_⟩
      rw [N5_3.readsWord_cum_eq hvq_read (N5_3.pocketWord_reads hq.1 w.check (a - 2)) e r hr]
      exact (N5_3.pocketWord_legal_reads hq.1 (N5_3.pocket_atReal_strictMono hq.1) hchk_leg hρ).1.2 e r hr
    have hsign_ray : q.side.sign ∈ q.side.ray := by
      show 0 < q.side.sign * q.side.sign; rw [N6_6.sign_mul_self]; exact one_pos
    have hmb := N5_3.ae_ordinary_word_polar hk' hvq_leg hsign_ray
    rw [← hvq_law.2] at hmb
    filter_upwards [hHL.2.1, ae_of_ae_map hvq_law.1 hmb] with y hyP hmbr hmem
    have hbp := N6_6Branch.branch_geometry hq.1 hyP.2.1 (hyP.2.2.2.1 q hq.1 hq_side)
    have hloc := N6_6Region.pasted_local hq.1 hCstar.1 hyP ⟨hmem, Or.inr hq.2.1⟩
    rw [← hbp.2.2.2.2] at hloc
    obtain ⟨u, hu, huq⟩ := hloc
    have hu_eq : u = realPt q.side.sign :=
      hq.1.2.2.2.2.1.2 (hbp.2.2.2.1 hu) (N9_8.realPt_mem_closure_half _) (huq.trans hq.2.2.1.symm)
    exact hmbr (hu_eq ▸ hu)
  have hall : ∀ᵐ y ∂holderDraw k w.check s.opp (a - 2) (changeEnds C),
      ∀ m ∈ w.atSide s, m.1 ≠ 0 → realPt (-(m.1)⁻¹) ∉ y.trace := by
    have h1 : ∀ᵐ y ∂holderDraw k w.check s.opp (a - 2) (changeEnds C),
        ∀ m ∈ ((w.atSide s).toFinset : Set (ℝ × ℝ)), m.1 ≠ 0 → realPt (-(m.1)⁻¹) ∉ y.trace := by
      rw [ae_ball_iff (Finset.countable_toSet _)]
      intro m hm
      by_cases hm0 : m.1 = 0
      · exact ae_of_all _ fun _ h => absurd hm0 h
      · exact (hmiss m (List.mem_toFinset.1 (Finset.mem_coe.1 hm)) hm0).mono fun _ h _ => h
    exact h1.mono fun y hy m hm => hy m (Finset.mem_coe.2 (List.mem_toFinset.2 hm))
  filter_upwards [hHL.2.1, hall] with y hyP hmy
  have heq := sideTiltMeas_eq_of_simple (k := k) hyP.2.1 hyP.1 hmy
  refine ⟨heq, ?_⟩
  rw [heq]
  unfold sideTilt
  refine Finset.prod_pos fun i _ => ?_
  dsimp only
  split_ifs with h0
  · exact one_pos
  · obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec hyP.2.1 hyP.1.1 hyP.1.2.1 hyP.1.2.2
      (hmy _ (List.get_mem _ i) h0)
    exact Real.rpow_pos_of_pos (sideD_pos_of_ispec hp) _

/-- Pushforward of `Given` under `T (a, b) = (changeEnds b, changeEnds a)` along `Prod.fst` and `Prod.snd`. -/
theorem given_map_changeEnds_swap {J : Measure (Curve × Curve)} [IsProbabilityMeasure J]
    {KL : Curve → Measure Curve} (hGL : Given J Prod.snd Prod.fst KL) :
    let T : Curve × Curve → Curve × Curve := fun p => (changeEnds p.2, changeEnds p.1)
    Given (J.map T) Prod.fst Prod.snd (fun x => reverseLaw (KL (changeEnds x))) := by
  intro T
  have hTm : Measurable T :=
    (N17_2Rev.measurable_changeEnds.comp measurable_snd).prodMk
      (N17_2Rev.measurable_changeEnds.comp measurable_fst)
  obtain ⟨κ, hκ, hκK, hκlaw⟩ := N1_1.map_pair_eq_compProd hGL
  letI := hκ
  let κ' : Kernel Curve Curve :=
    Kernel.comap (κ.map changeEnds) changeEnds N17_2Rev.measurable_changeEnds
  haveI : IsMarkovKernel κ' := by
    refine ⟨fun c => ?_⟩
    simp only [κ', Kernel.comap_apply, Kernel.map_apply _ N17_2Rev.measurable_changeEnds]
    exact (Measure.isProbabilityMeasure_map_iff N17_2Rev.measurable_changeEnds.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (reverseLaw (J.map Prod.snd)) :=
    (Measure.isProbabilityMeasure_map_iff N17_2Rev.measurable_changeEnds.aemeasurable).2 inferInstance
  have hQ_comp : J.map T = (reverseLaw (J.map Prod.snd)) ⊗ₘ κ' := by
    apply Measure.ext_prod
    intro A B hA hB
    rw [Measure.map_apply hTm (hA.prod hB), Measure.compProd_apply_prod hA hB]
    have hpre : T ⁻¹' (A ×ˢ B) = Prod.swap ⁻¹'
        ((changeEnds ⁻¹' A) ×ˢ (changeEnds ⁻¹' B)) := rfl
    rw [hpre, ← Measure.map_apply measurable_swap ((N17_2Rev.measurable_changeEnds hA).prod
      (N17_2Rev.measurable_changeEnds hB))]
    change J.map (fun ω => (ω.2, ω.1)) ((changeEnds ⁻¹' A) ×ˢ (changeEnds ⁻¹' B)) = _
    rw [hκlaw, Measure.compProd_apply_prod (N17_2Rev.measurable_changeEnds hA)
      (N17_2Rev.measurable_changeEnds hB)]
    unfold reverseLaw
    rw [setLIntegral_map hA (κ'.measurable_coe hB) N17_2Rev.measurable_changeEnds]
    exact setLIntegral_congr_fun (N17_2Rev.measurable_changeEnds hA) fun c _ => by
      simp only [κ', Kernel.comap_apply, Kernel.map_apply _ N17_2Rev.measurable_changeEnds,
        changeEnds_changeEnds, Measure.map_apply N17_2Rev.measurable_changeEnds hB]
  have hκ'_eq : ∀ᵐ x ∂reverseLaw (J.map Prod.snd), κ' x = reverseLaw (KL (changeEnds x)) := by
    unfold reverseLaw
    exact N1_1.ae_map_invol N17_2Rev.measurable_changeEnds changeEnds_changeEnds
      (hκK.mono fun c hc => by
        simp only [κ', Kernel.comap_apply, Kernel.map_apply _ N17_2Rev.measurable_changeEnds,
          changeEnds_changeEnds, hc])
  exact (given_of_eq_compProd hQ_comp hκ'_eq).2

/-- Pushforward of `Given J Prod.fst Prod.snd KR` under `T (a, b) = (changeEnds b, changeEnds a)`
gives `Given (J.map T) Prod.snd Prod.fst (fun y => reverseLaw (KR (changeEnds y)))`. -/
theorem given_snd_map_changeEnds_swap {J : Measure (Curve × Curve)} [IsProbabilityMeasure J]
    {KR : Curve → Measure Curve} (hGR : Given J Prod.fst Prod.snd KR) :
    let T : Curve × Curve → Curve × Curve := fun p => (changeEnds p.2, changeEnds p.1)
    Given (J.map T) Prod.snd Prod.fst (fun y => reverseLaw (KR (changeEnds y))) := by
  intro T
  have hTm : Measurable T :=
    (N17_2Rev.measurable_changeEnds.comp measurable_snd).prodMk
      (N17_2Rev.measurable_changeEnds.comp measurable_fst)
  obtain ⟨κ, hκ, hκK, hκlaw⟩ := N1_1.map_pair_eq_compProd hGR
  letI := hκ
  let κ' : Kernel Curve Curve :=
    Kernel.comap (κ.map changeEnds) changeEnds N17_2Rev.measurable_changeEnds
  haveI : IsMarkovKernel κ' := by
    refine ⟨fun c => ?_⟩
    simp only [κ', Kernel.comap_apply, Kernel.map_apply _ N17_2Rev.measurable_changeEnds]
    exact (Measure.isProbabilityMeasure_map_iff N17_2Rev.measurable_changeEnds.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (reverseLaw (J.map Prod.fst)) :=
    (Measure.isProbabilityMeasure_map_iff N17_2Rev.measurable_changeEnds.aemeasurable).2 inferInstance
  have hQsw : (J.map T).map Prod.swap = (reverseLaw (J.map Prod.fst)) ⊗ₘ κ' := by
    apply Measure.ext_prod
    intro A B hA hB
    rw [Measure.map_map measurable_swap hTm, Measure.map_apply (measurable_swap.comp hTm) (hA.prod hB),
      Measure.compProd_apply_prod hA hB]
    have hpre : (Prod.swap ∘ T) ⁻¹' (A ×ˢ B) = (changeEnds ⁻¹' A) ×ˢ (changeEnds ⁻¹' B) := by
      ext p; simp [T]
    have hJ_eq : J = (J.map Prod.fst) ⊗ₘ κ := by
      have : J.map (fun p : Curve × Curve => (p.1, p.2)) = J := Measure.map_id
      rwa [this] at hκlaw
    rw [hpre, hJ_eq, Measure.compProd_apply_prod (N17_2Rev.measurable_changeEnds hA)
      (N17_2Rev.measurable_changeEnds hB)]
    unfold reverseLaw
    rw [setLIntegral_map hA (κ'.measurable_coe hB) N17_2Rev.measurable_changeEnds]
    have hfst_cp : Measure.map Prod.fst (J.map Prod.fst ⊗ₘ κ) = J.map Prod.fst :=
      Measure.fst_compProd (J.map Prod.fst) κ
    rw [hfst_cp]
    exact setLIntegral_congr_fun (μ := J.map Prod.fst) (N17_2Rev.measurable_changeEnds hA)
      (f := fun c => κ c (changeEnds ⁻¹' B)) (g := fun c => κ' (changeEnds c) B)
      (fun c _ => by
        simp only [κ', Kernel.comap_apply, Kernel.map_apply _ N17_2Rev.measurable_changeEnds,
          changeEnds_changeEnds, Measure.map_apply N17_2Rev.measurable_changeEnds hB])
  have hκ'_eq : ∀ᵐ y ∂reverseLaw (J.map Prod.fst), κ' y = reverseLaw (KR (changeEnds y)) := by
    unfold reverseLaw
    exact N1_1.ae_map_invol N17_2Rev.measurable_changeEnds changeEnds_changeEnds
      (hκK.mono fun c hc => by
        simp only [κ', Kernel.comap_apply, Kernel.map_apply _ N17_2Rev.measurable_changeEnds,
          changeEnds_changeEnds, hc])
  obtain ⟨hsw_fst, hG_sw⟩ := given_of_eq_compProd hQsw hκ'_eq
  have hQ_snd : (J.map T).map Prod.snd = reverseLaw (J.map Prod.fst) := by
    rw [← hsw_fst, Measure.map_map measurable_fst measurable_swap]; rfl
  refine ⟨measurable_snd.aemeasurable, measurable_fst.aemeasurable,
    by rw [hQ_snd, ← hsw_fst]; exact hG_sw.2.2.1,
    by rw [hQ_snd, ← hsw_fst]; exact hG_sw.2.2.2.1, ?_⟩
  intro A B hA hB
  have h1 := hG_sw.2.2.2.2 A B hA hB
  have hlhs : (J.map T).map Prod.swap {p : Curve × Curve | p.1 ∈ A ∧ p.2 ∈ B} =
      (J.map T) {p : Curve × Curve | p.2 ∈ A ∧ p.1 ∈ B} := by
    change (J.map T).map Prod.swap (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B) =
      (J.map T) (Prod.snd ⁻¹' A ∩ Prod.fst ⁻¹' B)
    rw [Measure.map_apply measurable_swap ((measurable_fst hA).inter (measurable_snd hB))]
    rfl
  have hrhs : ∫⁻ p in Prod.fst ⁻¹' A, reverseLaw (KR (changeEnds p.1)) B ∂(J.map T).map Prod.swap =
      ∫⁻ p in Prod.snd ⁻¹' A, reverseLaw (KR (changeEnds p.2)) B ∂J.map T := by
    have heq1 : ∫⁻ p in Prod.fst ⁻¹' A, reverseLaw (KR (changeEnds p.1)) B ∂(J.map T).map Prod.swap =
        ∫⁻ p in Prod.fst ⁻¹' A, κ' p.1 B ∂(J.map T).map Prod.swap := by
      refine setLIntegral_congr_fun_ae (measurable_fst hA) ?_
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (hsw_fst.symm ▸ hκ'_eq)] with p hp _
      exact (congrArg (fun m : Measure Curve => m B) hp).symm
    have heq2 : ∫⁻ p in Prod.snd ⁻¹' A, reverseLaw (KR (changeEnds p.2)) B ∂J.map T =
        ∫⁻ p in Prod.snd ⁻¹' A, κ' p.2 B ∂J.map T := by
      refine setLIntegral_congr_fun_ae (measurable_snd hA) ?_
      filter_upwards [ae_of_ae_map measurable_snd.aemeasurable (hQ_snd.symm ▸ hκ'_eq)] with p hp _
      exact (congrArg (fun m : Measure Curve => m B) hp).symm
    rw [heq1, heq2]
    change ∫⁻ p in Prod.fst ⁻¹' A, ((fun a => κ' a B) ∘ Prod.fst) p ∂(J.map T).map Prod.swap = _
    rw [setLIntegral_map (measurable_fst hA)
      ((κ'.measurable_coe hB).comp measurable_fst) measurable_swap]
    rfl
  rw [hlhs, hrhs] at h1
  exact h1

/-- Replacing the kernel in `Given` by an a.e.-equal kernel preserves `Given` when `f` is measurable. -/
theorem given_congr_ae {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {f : X × Y → X} {g : X × Y → Y} (hf : Measurable f)
    {K₁ K₂ : X → Measure Y} (hG : Given P f g K₁)
    (heq : ∀ᵐ x ∂P.map f, K₁ x = K₂ x) :
    Given P f g K₂ := by
  refine ⟨hG.1, hG.2.1, hG.2.2.1.congr heq, ?_, ?_⟩
  · filter_upwards [hG.2.2.2.1, heq] with x hx h12; rwa [← h12]
  · intro A B hA hB
    rw [hG.2.2.2.2 A B hA hB]
    refine setLIntegral_congr_fun_ae (hf hA) ?_
    filter_upwards [ae_of_ae_map hf.aemeasurable heq] with p hp _
    exact congrArg (fun m : Measure Y => m B) hp

/-! ### Main theorem: `n6_5_of_inputs` -/

/-- **Complete strict proof of node 6.5 (`ReversalByPowers k w`) from explicit inputs**:
takes `Input3_2`, `Input6_3`, `Input6_4`, `InputRect k`, `InputOneSided k` as explicit premises
and uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem n6_5_of_inputs (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal) (hat : w.atMostOne)
    (h32 : Input3_2) (h63 : Input6_3) (h64 : Input6_4) (hrect : InputRect k)
    (hOne : InputOneSided k) :
    ReversalByPowers k w := by
  -- Step 1: reduce to canonical `w₀ := canonWord w`.
  refine reversalByPowers_of_canonWord hk hw hat ?_
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  set w₀ := canonWord w with hw₀def
  have hw₀_leg : w₀.legal := legal_canonWord hw hat
  have hw₀_at : w₀.atMostOne := fun s x hx y hy =>
    hat s (canonWord_sites_diff_subset w s hx) (canonWord_sites_diff_subset w s hy)
  have hchk_leg : w₀.check.legal := N7_1K.legal_check hw₀_leg
  have hchk_at : w₀.check.atMostOne := check_atMostOne hw₀_at
  -- Step 2: choose `a ∈ (0, 2)` strictly below both `w₀.cum .left 0 + 2` and `w₀.total .left + 2`.
  have hl0_gt : -2 < w₀.cum .left 0 := hw₀_leg.2 .left 0 le_rfl
  have hltot_gt : -2 < w₀.total .left := by
    cases hsep : sepMark w₀ .left with
    | none => rw [← cum_eq_total_of_sepMark_none hsep le_rfl]; exact hl0_gt
    | some x =>
      have := hw₀_leg.2 .left |x| (abs_nonneg x)
      rwa [cum_atMostOne_cases hw₀_at hsep (abs_nonneg x), if_pos le_rfl] at this
  set a : ℝ := min 1 ((min (w₀.cum .left 0) (w₀.total .left) + 2) / 2) with hadef
  have ha0 : 0 < a := lt_min one_pos (by linarith [lt_min hl0_gt hltot_gt])
  have ha2 : a < 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hρ : -2 < a - 2 := by linarith
  have ha_lt_l : ∀ r : ℝ, 0 ≤ r → -2 < w₀.cum .left r - a := fun r hr => by
    have hmin_le : min (w₀.cum .left 0) (w₀.total .left) ≤ w₀.cum .left r := by
      cases hsep : sepMark w₀ .left with
      | none => rw [cum_eq_total_of_sepMark_none hsep hr]; exact min_le_right _ _
      | some x =>
        rw [cum_atMostOne_cases hw₀_at hsep hr]
        split_ifs
        · exact min_le_right _ _
        · exact min_le_left _ _
    have ha_le : a ≤ (min (w₀.cum .left 0) (w₀.total .left) + 2) / 2 := min_le_right _ _
    linarith [lt_min hl0_gt hltot_gt]
  -- Define the four words `w_A`, `w₀`, `v_X`, `v_Y`.
  set w_A : Word := shiftCanon w (-a) a with hwAdef
  set v_X : Word := canonWord w₀.check with hvXdef
  set v_Y : Word := shiftCanon w₀.check a (-a) with hvYdef
  have hwA_ord : w_A.ordered := shiftCanon_ordered hw.1 (-a) a
  have hwA_leg : w_A.legal := by
    refine ⟨hwA_ord, fun s r hr => ?_⟩
    cases s with
    | left =>
      rw [shiftCanon_cum_left hat (-a) a hr, ← cum_canonWord hat .left hr]
      linarith [ha_lt_l r hr]
    | right =>
      rw [shiftCanon_cum_right hat (-a) a hr, ← cum_canonWord hat .right hr]
      linarith [hw₀_leg.2 .right r hr]
  have hwA_at : w_A.atMostOne := shiftCanon_atMostOne hat (-a) a
  have hvX_leg : v_X.legal := legal_canonWord hchk_leg hchk_at
  have hvY_ord : v_Y.ordered := shiftCanon_ordered hchk_leg.1 a (-a)
  have hvY_at : v_Y.atMostOne := shiftCanon_atMostOne hchk_at a (-a)
  have hcum_wAchk_vY : ∀ s r, 0 ≤ r → w_A.check.cum s r = v_Y.cum s r := by
    intro s r hr
    rw [cum_check_shiftCanon hat (-a) a s hr, ← cum_check_canonWord hat s hr]
    cases s with
    | left => rw [shiftCanon_cum_left hchk_at a (-a) hr]
    | right => rw [shiftCanon_cum_right hchk_at a (-a) hr]
  have hvY_leg : v_Y.legal := by
    refine ⟨hvY_ord, fun s r hr => ?_⟩
    rw [← hcum_wAchk_vY s r hr]
    exact (N7_1K.legal_check hwA_leg).2 s r hr
  have hcum_wA_w0 : ∀ s r, 0 ≤ r → (YuWays.tildeWord w_A (a - 2)).cum s r = w₀.cum s r := by
    intro s r hr
    rw [N3_2.cum_add_root _ _ _ hr]
    cases s with
    | left =>
      rw [shiftCanon_cum_left hat (-a) a hr, cum_canonWord hat .left hr]; simp [Side.select]
    | right =>
      rw [shiftCanon_cum_right hat (-a) a hr, cum_canonWord hat .right hr]; simp [Side.select]
  have hcum_vX_vY : ∀ s r, 0 ≤ r → (YuWays.tildeWord v_X (a - 2)).cum s r = v_Y.cum s r := by
    intro s r hr
    rw [N3_2.cum_add_root _ _ _ hr, cum_canonWord hchk_at s hr]
    cases s with
    | left => rw [shiftCanon_cum_left hchk_at a (-a) hr]; simp [Side.select]; ring
    | right => rw [shiftCanon_cum_right hchk_at a (-a) hr]; simp [Side.select]; ring
  -- Cumulative equalities for `chordal` and `holderDraw`:
  have hch_vX : chordal k v_X = chordal k w₀.check := chordal_canonWord hk.1 hchk_leg.1 hchk_at
  have hch_vY : chordal k v_Y = chordal k w_A.check :=
    (N14_1.chordal_eq_of_cum hk.1 (N7_1K.ordered_check hwA_ord) hvY_ord hcum_wAchk_vY).symm
  have hhd_vX : holderDraw k v_X .left (a - 2) = holderDraw k w₀.check .left (a - 2) :=
    funext (N5_3.holderDraw_congr (fun s _ hr => cum_canonWord hchk_at s hr) k .left (a - 2))
  have hhd_vY : holderDraw k w_A.check .right (a - 2) = holderDraw k v_Y .right (a - 2) :=
    funext (N5_3.holderDraw_congr hcum_wAchk_vY k .right (a - 2))
  -- Exact `sideTilt` and `sideTiltMeas` equalities between `w_A` and `w₀`:
  have hST_wA_l : sideTilt k w_A.left = sideTilt k w₀.left :=
    shiftHeadMark_sideTilt (-a) (canonSide_head_zero w .left)
  have hSTM_wA_l : sideTiltMeas k w_A.left = sideTiltMeas k w₀.left :=
    shiftHeadMark_sideTiltMeas (-a) (canonSide_head_zero w .left)
  have hST_wA_r : sideTilt k w_A.right = sideTilt k w₀.right :=
    shiftHeadMark_sideTilt a (canonSide_head_zero w .right)
  have hSTM_wA_r : sideTiltMeas k w_A.right = sideTiltMeas k w₀.right :=
    shiftHeadMark_sideTiltMeas a (canonSide_head_zero w .right)
  -- Step 3: construct pair laws `J₁` for `(w_A, w₀)` and `P_*` for `(v_X, v_Y)`.
  obtain ⟨J₁, hJ₁_prob, hJ₁_fst, hJ₁_snd, hJ₁_R, hJ₁_L⟩ :=
    exists_pair_law hk hrect hwA_leg hw₀_leg
      (shiftCanon_pairwise_left hw.1 (-a) a) (shiftCanon_pairwise_right hw.1 (-a) a)
      hρ hcum_wA_w0
  obtain ⟨Pstar, hPstar_prob, hPstar_fst, hPstar_snd, hPstar_R, hPstar_L⟩ :=
    exists_pair_law hk hrect hvX_leg hvY_leg
      (canonWord_pairwise_left hchk_leg.1) (canonWord_pairwise_right hchk_leg.1)
      hρ hcum_vX_vY
  letI := hJ₁_prob
  letI := hPstar_prob
  rw [hch_vX] at hPstar_fst
  rw [hhd_vX] at hPstar_L
  -- Push `J₁` forward by `T (cA, cB) = (changeEnds cB, changeEnds cA)` to form `Q`.
  let T : Curve × Curve → Curve × Curve := fun p => (changeEnds p.2, changeEnds p.1)
  have hTm : Measurable T :=
    (N17_2Rev.measurable_changeEnds.comp measurable_snd).prodMk
      (N17_2Rev.measurable_changeEnds.comp measurable_fst)
  set Q : Measure (Curve × Curve) := J₁.map T with hQdef
  haveI hQ_prob : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hTm.aemeasurable).2 inferInstance
  have hQ_fst : Q.map Prod.fst = reverseLaw (chordal k w₀) := by
    rw [hQdef, Measure.map_map measurable_fst hTm]
    change J₁.map (changeEnds ∘ Prod.snd) = reverseLaw (chordal k w₀)
    rw [← Measure.map_map N17_2Rev.measurable_changeEnds measurable_snd, hJ₁_snd]; rfl
  have hQ_snd : Q.map Prod.snd = reverseLaw (chordal k w_A) := by
    rw [hQdef, Measure.map_map measurable_snd hTm]
    change J₁.map (changeEnds ∘ Prod.fst) = reverseLaw (chordal k w_A)
    rw [← Measure.map_map N17_2Rev.measurable_changeEnds measurable_fst, hJ₁_fst]; rfl
  -- Set up the ingredients of `exists_ratio_functions`.
  set KX := holderDraw k v_Y .right (a - 2)
  set HY := holderDraw k w₀.check .left (a - 2)
  set Tr := sideTiltMeas k w₀.right
  set Tl := sideTiltMeas k w₀.left
  set ZL := firstCaseHolderNorm k a w_A .left
  set ZR := firstCaseHolderNorm k a w₀ .right
  set MX := (1 / 2 : ℝ≥0∞) • (Pstar.map Prod.fst + Q.map Prod.fst) with hMXdef
  set MY := (1 / 2 : ℝ≥0∞) • (Pstar.map Prod.snd + Q.map Prod.snd) with hMYdef
  have hMX_eq : MX = (1 / 2 : ℝ≥0∞) • (chordal k w₀.check + reverseLaw (chordal k w₀)) := by
    rw [hMXdef, hPstar_fst, hQ_fst]
  have hMY_eq : MY = (1 / 2 : ℝ≥0∞) • (chordal k w_A.check + reverseLaw (chordal k w_A)) := by
    rw [hMYdef, hPstar_snd, hch_vY, hQ_snd]
  haveI : IsProbabilityMeasure (chordal k w₀.check) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 hchk_leg.1
  haveI : IsProbabilityMeasure (chordal k w₀) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 hw₀_leg.1
  haveI : IsProbabilityMeasure (chordal k w_A) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 hwA_leg.1
  haveI : IsProbabilityMeasure (chordal k w_A.check) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (N7_1K.legal_check hwA_leg).1
  haveI : IsProbabilityMeasure (reverseLaw (chordal k w₀)) :=
    (Measure.isProbabilityMeasure_map_iff N17_2Rev.measurable_changeEnds.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (reverseLaw (chordal k w_A)) :=
    (Measure.isProbabilityMeasure_map_iff N17_2Rev.measurable_changeEnds.aemeasurable).2 inferInstance
  haveI hMX_prob : IsProbabilityMeasure MX := by
    refine ⟨?_⟩
    rw [hMX_eq, Measure.smul_apply, smul_eq_mul, Measure.add_apply, measure_univ, measure_univ,
      one_div, show (1 : ℝ≥0∞) + 1 = 2 from one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  haveI hMY_prob : IsProbabilityMeasure MY := by
    refine ⟨?_⟩
    rw [hMY_eq, Measure.smul_apply, smul_eq_mul, Measure.add_apply, measure_univ, measure_univ,
      one_div, show (1 : ℝ≥0∞) + 1 = 2 from one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  -- Helper: a.e. under a mixture `(1/2) • (μ₁ + μ₂)` iff a.e. under both `μ₁` and `μ₂`.
  have hae_mix : ∀ {μ₁ μ₂ : Measure Curve} {p : Curve → Prop},
      (∀ᵐ x ∂μ₁, p x) → (∀ᵐ x ∂μ₂, p x) → ∀ᵐ x ∂((1 / 2 : ℝ≥0∞) • (μ₁ + μ₂)), p x := by
    intro μ₁ μ₂ p h1 h2
    rw [ae_iff, Measure.smul_apply, smul_eq_mul, Measure.add_apply, ae_iff.1 h1, ae_iff.1 h2,
      add_zero, mul_zero]
  -- Positivity & measurability of `Tr` and `Tl` under `MX` and `MY`:
  have ae_sideTilt_pos_rev : ∀ {u : Word} (hu : u.legal) (s : Side),
      ∀ᵐ x ∂reverseLaw (chordal k u), 0 < sideTilt k (u.atSide s) x := by
    intro u hu s
    filter_upwards [ae_reverseLaw_simple_miss hk' hu s] with x hx
    refine sideTilt_pos_of fun m hm hm0 => ?_
    obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec hx.1 hx.2.1.1 hx.2.1.2.1 hx.2.1.2.2 (hx.2.2.2 m hm hm0)
    exact sideD_pos_of_ispec hp
  have hTr_posX : ∀ᵐ x ∂MX, 0 < Tr x := by
    rw [hMX_eq]
    refine hae_mix ?_ ?_
    · filter_upwards [ae_sideTiltMeas_eq_check hk' hw₀_leg .right,
        ae_sideTilt_pos_check hk' hw₀_leg .right] with x h1 h2
      show 0 < sideTiltMeas k (w₀.atSide .right) x; rwa [h1]
    · filter_upwards [ae_sideTiltMeas_eq_reverseLaw hk' hw₀_leg .right,
        ae_sideTilt_pos_rev hw₀_leg .right] with x h1 h2
      show 0 < sideTiltMeas k (w₀.atSide .right) x; rwa [h1]
  have hTl_posX : ∀ᵐ x ∂MX, 0 < Tl x := by
    rw [hMX_eq]
    refine hae_mix ?_ ?_
    · filter_upwards [ae_sideTiltMeas_eq_check hk' hw₀_leg .left,
        ae_sideTilt_pos_check hk' hw₀_leg .left] with x h1 h2
      show 0 < sideTiltMeas k (w₀.atSide .left) x; rwa [h1]
    · filter_upwards [ae_sideTiltMeas_eq_reverseLaw hk' hw₀_leg .left,
        ae_sideTilt_pos_rev hw₀_leg .left] with x h1 h2
      show 0 < sideTiltMeas k (w₀.atSide .left) x; rwa [h1]
  have hTr_posY : ∀ᵐ y ∂MY, 0 < Tr y := by
    rw [hMY_eq]
    refine hae_mix ?_ ?_
    · filter_upwards [ae_sideTiltMeas_eq_check hk' hwA_leg .right,
        ae_sideTilt_pos_check hk' hwA_leg .right] with y h1 h2
      rw [← hSTM_wA_r]; exact h1.symm ▸ h2
    · filter_upwards [ae_sideTiltMeas_eq_reverseLaw hk' hwA_leg .right,
        ae_sideTilt_pos_rev hwA_leg .right] with y h1 h2
      rw [← hSTM_wA_r]; exact h1.symm ▸ h2
  have hTl_posY : ∀ᵐ y ∂MY, 0 < Tl y := by
    rw [hMY_eq]
    refine hae_mix ?_ ?_
    · filter_upwards [ae_sideTiltMeas_eq_check hk' hwA_leg .left,
        ae_sideTilt_pos_check hk' hwA_leg .left] with y h1 h2
      rw [← hSTM_wA_l]; exact h1.symm ▸ h2
    · filter_upwards [ae_sideTiltMeas_eq_reverseLaw hk' hwA_leg .left,
        ae_sideTilt_pos_rev hwA_leg .left] with y h1 h2
      rw [← hSTM_wA_l]; exact h1.symm ▸ h2
  -- Holder properties for `MX`-a.e. `x` and `MY`-a.e. `y`:
  have hX_hold_wA : ∀ᵐ x ∂MX, Holder (changeEnds x) .left w_A ∧
      Holder x .right v_Y ∧ sideTilt k w_A.left x = Tl x := by
    have h1 : ∀ᵐ x ∂chordal k w₀.check, Holder (changeEnds x) .left w_A ∧
        Holder x .right v_Y ∧ sideTilt k w_A.left x = Tl x := by
      filter_upwards [ae_holder_of_legal hk' hchk_leg .right,
        ae_sideTiltMeas_eq_check hk' hw₀_leg .left] with x hx htl
      have hce : Holder (changeEnds x) .left w₀.check.check := holder_changeEnds_of_holder hx
      have hsites_chk : w_A.sites .left \ {0} ⊆ w₀.check.check.sites .left \ {0} := by
        rw [shiftCanon_sites_diff]
        rintro z ⟨⟨b, hm⟩, hz0⟩
        refine ⟨⟨b, ?_⟩, hz0⟩
        -- `w₀.check.check.atSide .left = w₀.check.checkSide .right`, containing `(z, b)` whenever `(z, b) ∈ w₀.left`!
        change (z, b) ∈ w₀.check.checkSide .right
        unfold Word.checkSide
        refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨(-z⁻¹, -b), ?_, by simp [inv_neg, neg_neg, inv_inv]⟩)
        rw [List.mem_reverse, List.mem_filter]
        refine ⟨?_, decide_eq_true (neg_ne_zero.2 (inv_ne_zero hz0))⟩
        change (-z⁻¹, -b) ∈ w₀.checkSide .left
        unfold Word.checkSide
        exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨(z, b),
          List.mem_reverse.2 (List.mem_filter.2 ⟨hm, decide_eq_true hz0⟩), rfl⟩)
      have hsites_vY : v_Y.sites .right \ {0} ⊆ w₀.check.sites .right \ {0} := by
        rw [shiftCanon_sites_diff]
        exact canonWord_sites_diff_subset w₀.check .right
      exact ⟨holder_of_sites_subset hce hsites_chk, holder_of_sites_subset hx hsites_vY,
        by rw [hST_wA_l]; exact htl.symm⟩
    have h2 : ∀ᵐ x ∂reverseLaw (chordal k w₀), Holder (changeEnds x) .left w_A ∧
        Holder x .right v_Y ∧ sideTilt k w_A.left x = Tl x := by
      have hce_w0 : ∀ᵐ x ∂reverseLaw (chordal k w₀), Holder (changeEnds x) .left w₀ := by
        unfold reverseLaw
        exact N1_1.ae_map_invol N17_2Rev.measurable_changeEnds changeEnds_changeEnds
          ((ae_holder_of_legal hk' hw₀_leg .left).mono fun c hc => by rwa [changeEnds_changeEnds])
      filter_upwards [hce_w0, ae_sideTiltMeas_eq_reverseLaw hk' hw₀_leg .left] with x hx htl
      have h1 := holder_of_sites_subset hx (le_of_eq (shiftCanon_sites_diff w (-a) a .left))
      have h2 := holder_changeEnds_of_holder hx
      rw [changeEnds_changeEnds] at h2
      have hsites_vY : v_Y.sites .right \ {0} ⊆ w₀.check.sites .right \ {0} := by
        rw [shiftCanon_sites_diff]
        exact canonWord_sites_diff_subset w₀.check .right
      exact ⟨h1, holder_of_sites_subset h2 hsites_vY, by rw [hST_wA_l]; exact htl.symm⟩
    rw [hMX_eq]
    exact hae_mix h1 h2
  have hY_hold_w0 : ∀ᵐ y ∂MY, Holder (changeEnds y) .right w₀ ∧
      Holder y .left w₀.check ∧ sideTilt k w₀.right y = Tr y := by
    have h1 : ∀ᵐ y ∂chordal k w_A.check, Holder (changeEnds y) .right w₀ ∧
        Holder y .left w₀.check ∧ sideTilt k w₀.right y = Tr y := by
      filter_upwards [ae_holder_of_legal hk' (N7_1K.legal_check hwA_leg) .left,
        ae_sideTiltMeas_eq_check hk' hwA_leg .right] with y hy htr
      have hce : Holder (changeEnds y) .right w_A.check.check := holder_changeEnds_of_holder hy
      have hsites_chk : w₀.sites .right \ {0} ⊆ w_A.check.check.sites .right \ {0} := by
        rw [← shiftCanon_sites_diff w (-a) a .right]
        rintro z ⟨⟨b, hm⟩, hz0⟩
        refine ⟨⟨b, ?_⟩, hz0⟩
        change (z, b) ∈ w_A.check.checkSide .left
        unfold Word.checkSide
        refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨(-z⁻¹, -b), ?_, by simp [inv_neg, neg_neg, inv_inv]⟩)
        rw [List.mem_reverse, List.mem_filter]
        refine ⟨?_, decide_eq_true (neg_ne_zero.2 (inv_ne_zero hz0))⟩
        change (-z⁻¹, -b) ∈ w_A.checkSide .right
        unfold Word.checkSide
        exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨(z, b),
          List.mem_reverse.2 (List.mem_filter.2 ⟨hm, decide_eq_true hz0⟩), rfl⟩)
      have hce_w0 : Holder (changeEnds y) .right w₀ := holder_of_sites_subset hce hsites_chk
      have hy_chk : Holder y .left w₀.check := by
        have := holder_changeEnds_of_holder hce_w0
        rwa [changeEnds_changeEnds] at this
      exact ⟨hce_w0, hy_chk, by rw [← hST_wA_r, ← hSTM_wA_r]; exact htr.symm⟩
    have h2 : ∀ᵐ y ∂reverseLaw (chordal k w_A), Holder (changeEnds y) .right w₀ ∧
        Holder y .left w₀.check ∧ sideTilt k w₀.right y = Tr y := by
      have hce_wA : ∀ᵐ y ∂reverseLaw (chordal k w_A), Holder (changeEnds y) .right w_A := by
        unfold reverseLaw
        exact N1_1.ae_map_invol N17_2Rev.measurable_changeEnds changeEnds_changeEnds
          ((ae_holder_of_legal hk' hwA_leg .right).mono fun c hc => by rwa [changeEnds_changeEnds])
      filter_upwards [hce_wA, ae_sideTiltMeas_eq_reverseLaw hk' hwA_leg .right] with y hy htr
      have hce_w0 : Holder (changeEnds y) .right w₀ :=
        holder_of_sites_subset hy (by rw [shiftCanon_sites_diff])
      have hy_chk : Holder y .left w₀.check := by
        have := holder_changeEnds_of_holder hce_w0
        rwa [changeEnds_changeEnds] at this
      exact ⟨hce_w0, hy_chk, by rw [← hST_wA_r, ← hSTM_wA_r]; exact htr.symm⟩
    rw [hMY_eq]
    exact hae_mix h1 h2
  -- Extract `ZL > 0`, `ZR > 0`, `hnormL`, `hnormR`, `hQK`, `hQH`, `hKX_prob`, `hHY_prob` from
  -- `firstCase_holder_left` and `firstCase_holder_right`!
  obtain ⟨x_ex, hx_ex_wA, -, -⟩ := hX_hold_wA.exists
  have hZL_pos : 0 < ZL :=
    (firstCase_holder_left hk ha0 ha2 hwA_leg hwA_at hx_ex_wA h32 hrect hOne).1
  obtain ⟨y_ex, hy_ex_w0, -, -⟩ := hY_hold_w0.exists
  have hZR_pos : 0 < ZR :=
    (firstCase_holder_right hk ha0 ha2 hw₀_leg hw₀_at hy_ex_w0 h32 hrect hOne).1
  have hnormL_full : ∀ᵐ x ∂MX,
      reverseLaw (holderDraw k w_A .left (a - 2) (changeEnds x)) = normalize (weight (KX x) Tl) ∧
      IsProbabilityMeasure (KX x) ∧
      Integrable Tl (KX x) ∧ (∫ y, Tl y ∂KX x) = ZL * Tl x ∧ ∀ᵐ y ∂KX x, 0 < Tl y := by
    filter_upwards [hX_hold_wA] with x ⟨hx_wA, _, hst_x⟩
    obtain ⟨-, hTilt_x, hint_x⟩ :=
      firstCase_holder_left hk ha0 ha2 hwA_leg hwA_at hx_wA h32 hrect hOne
    rw [changeEnds_changeEnds, hhd_vY] at hTilt_x hint_x
    have hae_pos := ae_holderDraw_sideTiltMeas_pos hk ha0 hwA_leg .left hx_wA
    change ∀ᵐ y ∂holderDraw k w_A.check .right (a - 2) (changeEnds (changeEnds x)), _ at hae_pos
    rw [changeEnds_changeEnds, hhd_vY] at hae_pos
    have hae_eq : sideTilt k w_A.left =ᵐ[KX x] Tl :=
      hae_pos.mono fun y hy => by
        rw [← hSTM_wA_l]; exact hy.1.symm
    have hTilt_m := isTilt_congr_ae hTilt_x hae_eq
    have hint_m : (∫ y, Tl y ∂KX x) = ZL * Tl x := by
      rw [← integral_congr_ae hae_eq, hint_x, hst_x]
    have hprob_x : IsProbabilityMeasure (KX x) :=
      (N6_4.holderLaw_holderDraw hk hvY_leg.1 (fun r hr => hvY_leg.2 .right r hr) hρ
        (holder_of_sites_subset (by
          have := holder_changeEnds_of_holder hx_wA; rwa [changeEnds_changeEnds] at this)
          (by
            -- `v_Y.sites .right \ {0} ⊆ w_A.check.sites .right \ {0}` (same nonzero left marks as `w₀`!)
            rintro z ⟨⟨b, hm⟩, hz0⟩
            have hsub1 : z ∈ w₀.check.sites .right \ {0} :=
              (shiftCanon_sites_diff w₀.check a (-a) .right ▸ canonWord_sites_diff_subset w₀.check .right)
                ⟨⟨b, hm⟩, hz0⟩
            obtain ⟨⟨b0, hm0⟩, -⟩ := hsub1
            change (z, b0) ∈ w₀.checkSide .left at hm0
            unfold Word.checkSide at hm0
            simp only [List.mem_cons, Prod.mk.injEq] at hm0
            rcases hm0 with ⟨rfl, _⟩ | hm0
            · exact (hz0 rfl).elim
            · rw [List.mem_map] at hm0
              obtain ⟨m, hm1, hm2⟩ := hm0
              rw [List.mem_reverse, List.mem_filter] at hm1
              have hne : m.1 ≠ 0 := of_decide_eq_true hm1.2
              have hmA : m.1 ∈ w_A.sites .left \ {0} := by
                rw [shiftCanon_sites_diff]; exact ⟨⟨m.2, hm1.1⟩, hne⟩
              obtain ⟨⟨bA, hmA'⟩, -⟩ := hmA
              refine ⟨⟨-bA, ?_⟩, hz0⟩
              change (z, -bA) ∈ w_A.checkSide .left
              unfold Word.checkSide
              exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨(m.1, bA),
                List.mem_reverse.2 (List.mem_filter.2 ⟨hmA', decide_eq_true hne⟩),
                Prod.ext (by simpa using congrArg Prod.fst hm2) rfl⟩)))).1
    exact ⟨hTilt_m.2.2.2, hprob_x, hTilt_m.1, hint_m,
      hae_pos.mono fun y hy => hSTM_wA_l ▸ hy.2⟩
  have hnormR_full : ∀ᵐ y ∂MY,
      reverseLaw (holderDraw k w₀ .right (a - 2) (changeEnds y)) = normalize (weight (HY y) Tr) ∧
      IsProbabilityMeasure (HY y) ∧
      Integrable Tr (HY y) ∧ (∫ x, Tr x ∂HY y) = ZR * Tr y ∧ ∀ᵐ x ∂HY y, 0 < Tr x := by
    filter_upwards [hY_hold_w0] with y ⟨hy_w0, hy_chk, hst_y⟩
    obtain ⟨-, hTilt_y, hint_y⟩ :=
      firstCase_holder_right hk ha0 ha2 hw₀_leg hw₀_at hy_w0 h32 hrect hOne
    rw [changeEnds_changeEnds] at hTilt_y hint_y
    have hae_pos := ae_holderDraw_sideTiltMeas_pos hk ha0 hw₀_leg .right hy_w0
    rw [changeEnds_changeEnds] at hae_pos
    have hae_eq : sideTilt k w₀.right =ᵐ[HY y] Tr := hae_pos.mono fun x hx => hx.1.symm
    have hTilt_m := isTilt_congr_ae hTilt_y hae_eq
    have hint_m : (∫ x, Tr x ∂HY y) = ZR * Tr y := by
      rw [← integral_congr_ae hae_eq, hint_y, hst_y]
    have hprob_y : IsProbabilityMeasure (HY y) :=
      (N6_4.holderLaw_holderDraw hk hchk_leg.1 (fun r hr => hchk_leg.2 .left r hr) hρ hy_chk).1
    exact ⟨hTilt_m.2.2.2, hprob_y, hTilt_m.1, hint_m, hae_pos.mono fun x hx => hx.2⟩
  -- Deduce `hQK`, `hQH`, and `AEMeasurable` of `KX` under `MX` and `HY` under `MY`!
  have hμX_ac : Pstar.map Prod.fst ≪ MX := fun s hs => by
    rw [hMXdef, Measure.smul_apply, smul_eq_mul, Measure.add_apply] at hs
    exact (add_eq_zero.1 ((mul_eq_zero.1 hs).resolve_left (by norm_num))).1
  have hνX_ac : Q.map Prod.fst ≪ MX := fun s hs => by
    rw [hMXdef, Measure.smul_apply, smul_eq_mul, Measure.add_apply] at hs
    exact (add_eq_zero.1 ((mul_eq_zero.1 hs).resolve_left (by norm_num))).2
  have hμY_ac : Pstar.map Prod.snd ≪ MY := fun s hs => by
    rw [hMYdef, Measure.smul_apply, smul_eq_mul, Measure.add_apply] at hs
    exact (add_eq_zero.1 ((mul_eq_zero.1 hs).resolve_left (by norm_num))).1
  have hνY_ac : Q.map Prod.snd ≪ MY := fun s hs => by
    rw [hMYdef, Measure.smul_apply, smul_eq_mul, Measure.add_apply] at hs
    exact (add_eq_zero.1 ((mul_eq_zero.1 hs).resolve_left (by norm_num))).2
  have hQK_raw := given_map_changeEnds_swap hJ₁_L
  have hQH_raw := given_snd_map_changeEnds_swap hJ₁_R
  have hQK : Given Q Prod.fst Prod.snd (fun x => normalize (weight (KX x) Tl)) :=
    given_congr_ae measurable_fst hQK_raw (Filter.Eventually.mono (hνX_ac.ae_le hnormL_full) fun _ h => h.1)
  have hQH : Given Q Prod.snd Prod.fst (fun y => normalize (weight (HY y) Tr)) :=
    given_congr_ae measurable_snd hQH_raw (Filter.Eventually.mono (hνY_ac.ae_le hnormR_full) fun _ h => h.1)
  have hKX_aem : AEMeasurable KX MX := by
    have hQ_aem : AEMeasurable KX (Q.map Prod.fst) :=
      aemeasurable_of_normalize_weight hQK_raw.2.2.1 hQK_raw.2.2.2.1
        (measurable_sideTiltMeas k w₀.left) (sideTiltMeas_nonneg k w₀.left)
        (measurable_const.mul (measurable_sideTiltMeas k w₀.left))
        (by
          filter_upwards [hνX_ac.ae_le hnormL_full, hνX_ac.ae_le hTl_posX] with x hx htl
          exact ⟨hx.1, mul_pos hZL_pos htl, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩)
    exact aemeasurable_mixture hPstar_R.2.2.1 hQ_aem
  have hHY_aem : AEMeasurable HY MY := by
    have hQ_aem : AEMeasurable HY (Q.map Prod.snd) :=
      aemeasurable_of_normalize_weight hQH_raw.2.2.1 hQH_raw.2.2.2.1
        (measurable_sideTiltMeas k w₀.right) (sideTiltMeas_nonneg k w₀.right)
        (measurable_const.mul (measurable_sideTiltMeas k w₀.right))
        (by
          filter_upwards [hνY_ac.ae_le hnormR_full, hνY_ac.ae_le hTr_posY] with y hy htr
          exact ⟨hy.1, mul_pos hZR_pos htr, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2⟩)
    exact aemeasurable_mixture hPstar_L.2.2.1 hQ_aem
  -- Step 5: extract Borel `g, h` and full-measure sets `GX₀, GY₀` via `exists_ratio_functions`!
  obtain ⟨hgm, hhm, GX₀, GY₀, hGX₀m, hGY₀m, hGX₀_null, hGY₀_null, hGX₀_K, hGY₀_H⟩ :=
    exists_ratio_functions hPstar_R hPstar_L
      (measurable_sideTiltMeas k w₀.right) (measurable_sideTiltMeas k w₀.left)
      (sideTiltMeas_nonneg k w₀.right) (sideTiltMeas_nonneg k w₀.left)
      hZL_pos hZR_pos hQK hQH
      hTr_posX hTl_posX hTr_posY hTl_posY
      (hnormL_full.mono fun _ h => h.2.2) (hnormR_full.mono fun _ h => h.2.2)
      hKX_aem (hnormL_full.mono fun _ h => h.2.1)
      hHY_aem (hnormR_full.mono fun _ h => h.2.1)
  set g := ratioFn (fun x => ((Pstar.map Prod.fst).rnDeriv MX x).toReal)
    (fun x => ((Q.map Prod.fst).rnDeriv MX x).toReal) Tr Tl ZL
  set h := ratioFn (fun y => ((Pstar.map Prod.snd).rnDeriv MY y).toReal)
    (fun y => ((Q.map Prod.snd).rnDeriv MY y).toReal) Tl Tr ZR
  -- Shrink `GY₀` to `GY := GY₀ \ B_Y` so every `y ∈ GY` satisfies `Holder y .left w₀.check`.
  set B_Y : Set Curve := toMeasurable MY {y | ¬ Holder y .left w₀.check}
  have hBYm : MeasurableSet B_Y := measurableSet_toMeasurable _ _
  have hBY0 : MY B_Y = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 (hY_hold_w0.mono fun _ h => h.2.1)
  set GY : Set Curve := GY₀ \ B_Y
  have hGYm : MeasurableSet GY := hGY₀m.diff hBYm
  -- Show `KX x B_Y = 0` for `MX`-a.e. `x`!
  have hKX_BY0 : ∀ᵐ x ∂MX, KX x B_Y = 0 := by
    have hP_zero : ∀ᵐ x ∂Pstar.map Prod.fst, KX x B_Y = 0 := by
      have h0 : Pstar {p : Curve × Curve | p.1 ∈ univ ∧ p.2 ∈ B_Y} = 0 := by
        have hsub : {p : Curve × Curve | p.1 ∈ univ ∧ p.2 ∈ B_Y} = Prod.snd ⁻¹' B_Y := by
          ext p; simp
        rw [hsub, ← Measure.map_apply measurable_snd hBYm]
        exact hμY_ac hBY0
      rw [hPstar_R.2.2.2.2 univ B_Y MeasurableSet.univ hBYm, preimage_univ, Measure.restrict_univ] at h0
      have hK_aem : AEMeasurable (fun x => KX x B_Y) (Pstar.map Prod.fst) :=
        (Measure.measurable_coe hBYm).comp_aemeasurable hPstar_R.2.2.1
      have h1 : ∫⁻ x, KX x B_Y ∂Pstar.map Prod.fst = 0 := by
        rw [← lintegral_map' hK_aem measurable_fst.aemeasurable] at h0
        exact h0
      exact (lintegral_eq_zero_iff' hK_aem).1 h1
    have hQ_zero : ∀ᵐ x ∂Q.map Prod.fst, KX x B_Y = 0 := by
      have h0 : Q {p : Curve × Curve | p.1 ∈ univ ∧ p.2 ∈ B_Y} = 0 := by
        have hsub : {p : Curve × Curve | p.1 ∈ univ ∧ p.2 ∈ B_Y} = Prod.snd ⁻¹' B_Y := by
          ext p; simp
        rw [hsub, ← Measure.map_apply measurable_snd hBYm]
        exact hνY_ac hBY0
      rw [hQK.2.2.2.2 univ B_Y MeasurableSet.univ hBYm, preimage_univ, Measure.restrict_univ] at h0
      have hKt_aem : AEMeasurable (fun x => normalize (weight (KX x) Tl) B_Y) (Q.map Prod.fst) :=
        (Measure.measurable_coe hBYm).comp_aemeasurable hQK.2.2.1
      have h1 : ∫⁻ x, normalize (weight (KX x) Tl) B_Y ∂Q.map Prod.fst = 0 := by
        rw [← lintegral_map' hKt_aem measurable_fst.aemeasurable] at h0
        exact h0
      have hnw0 := (lintegral_eq_zero_iff' hKt_aem).1 h1
      filter_upwards [hnw0, hνX_ac.ae_le hnormL_full, hνX_ac.ae_le hTl_posX] with x hnx hx htl
      have hwt_univ : weight (KX x) Tl univ = ENNReal.ofReal (ZL * Tl x) := by
        unfold weight
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal hx.2.2.1 (ae_of_all _ (sideTiltMeas_nonneg k w₀.left)),
          hx.2.2.2.1]
      unfold normalize at hnx
      rw [Measure.smul_apply, smul_eq_mul, hwt_univ] at hnx
      have hwt_BY0 : weight (KX x) Tl B_Y = 0 :=
        (mul_eq_zero.1 hnx).resolve_left
          (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
      unfold weight at hwt_BY0
      rw [withDensity_apply _ hBYm] at hwt_BY0
      have hae0 := (setLIntegral_eq_zero_iff' hBYm
        (measurable_sideTiltMeas k w₀.left).ennreal_ofReal.aemeasurable).1 hwt_BY0
      refine measure_mono_null_ae ?_ (measure_empty (μ := KX x))
      filter_upwards [hae0, hx.2.2.2.2] with y hy0 hypos hyB
      exact (ENNReal.ofReal_pos.2 hypos).ne' (hy0 hyB)
    rw [hMXdef]
    exact hae_mix hP_zero hQ_zero
  -- Shrink `GX₀` to `GX := GX₀ \ B_X` so every `x ∈ GX` satisfies `GoodX k w₀ x ∧ Holder x .right v_Y`
  -- AND `KX x B_Y = 0` AND `IsProbabilityMeasure (KX x)`!
  have hGoodX_ae : ∀ᵐ x ∂MX, GoodX k w₀ x := hMX_eq ▸ ae_goodX_mixture hk hw₀_leg hw₀_at h63
  set B_X : Set Curve := toMeasurable MX
    {x | ¬ (GoodX k w₀ x ∧ Holder x .right v_Y ∧ KX x B_Y = 0 ∧ IsProbabilityMeasure (KX x))}
  have hBXm : MeasurableSet B_X := measurableSet_toMeasurable _ _
  have hBX0 : MX B_X = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 (by
      filter_upwards [hGoodX_ae, hX_hold_wA, hKX_BY0, hnormL_full] with x h1 h2 h3 h4
      exact ⟨h1, h2.2.1, h3, h4.2.1⟩)
  set GX : Set Curve := GX₀ \ B_X
  have hGXm : MeasurableSet GX := hGX₀m.diff hBXm
  have hGX0 : MX GXᶜ = 0 := by
    have hsub : GXᶜ ⊆ GX₀ᶜ ∪ B_X := by intro x hx; simp only [GX, mem_compl_iff, mem_diff] at hx; tauto
    exact measure_mono_null hsub (measure_union_null hGX₀_null hBX0)
  -- Step 6: apply `stub_eq_implies_g_eq` and `ae_const_of_stub_eq_mixture`!
  letI := CurveBorel.sphMetric
  have hr0_pos : 0 < dist (pt 0 : Sph) pole / 3 :=
    div_pos (dist_pos.2 (OnePoint.coe_ne_infty _)) (by norm_num)
  have hstub_eq : ∀ r : ℝ, 0 < r → r < dist (pt 0 : Sph) pole / 3 →
      ∀ x₁ ∈ GX, ∀ x₂ ∈ GX, x₁.stub r = x₂.stub r → x₁.rev.stub r = x₂.rev.stub r → g x₁ = g x₂ := by
    intro r hr0 hr1 x₁ hx₁ x₂ hx₂ hs0 hs1
    refine stub_eq_implies_g_eq hk ha0 ha2 hw₀_leg hvY_leg hvY_at (g := g) (h := h) (GX := GX) (GY := GY)
      (fun x hx => by
        have hnotB : x ∉ B_X := hx.2
        have hprop : GoodX k w₀ x ∧ Holder x .right v_Y ∧ KX x B_Y = 0 ∧ IsProbabilityMeasure (KX x) :=
          by_contra fun hn => hnotB (subset_toMeasurable _ _ hn)
        exact ⟨hprop.1, hprop.2.1⟩)
      (fun x hx => by
        have hnotB : x ∉ B_X := hx.2
        have hprop : GoodX k w₀ x ∧ Holder x .right v_Y ∧ KX x B_Y = 0 ∧ IsProbabilityMeasure (KX x) :=
          by_contra fun hn => hnotB (subset_toMeasurable _ _ hn)
        haveI := hprop.2.2.2
        have h1 : ∀ᵐ y ∂KX x, y ∈ GY₀ ∧ h y = g x :=
          ae_iff.2 ((prob_compl_eq_zero_iff (hGY₀m.inter (measurableSet_eq_fun hhm measurable_const))).2
            (hGX₀_K x hx.1))
        have h2 : ∀ᵐ y ∂KX x, y ∉ B_Y := ae_iff.2 (by simpa using hprop.2.2.1)
        filter_upwards [h1, h2] with y ⟨hy1, hy2⟩ hnyB
        exact ⟨⟨hy1, hnyB⟩, hy2⟩)
      (fun y hy => by
        have hnotB : y ∉ B_Y := hy.2
        have hyH : Holder y .left w₀.check := by_contra fun hn => hnotB (subset_toMeasurable _ _ hn)
        haveI : IsProbabilityMeasure (HY y) :=
          (N6_4.holderLaw_holderDraw hk hchk_leg.1 (fun t ht => hchk_leg.2 .left t ht) hρ hyH).1
        have h1 : ∀ᵐ x ∂HY y, x ∈ GX₀ ∧ g x = h y :=
          ae_iff.2 ((prob_compl_eq_zero_iff (hGX₀m.inter (measurableSet_eq_fun hgm measurable_const))).2
            (hGY₀_H y hy.1))
        exact ⟨hyH, h1.mono fun _ hx => hx.2⟩)
      h32 h64 hrect hOne hr0 hr1 hx₁ hx₂ hs0 hs1
  have hg_bounds : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x =>
    ratioFn_mem_Icc_nonneg (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
      (sideTiltMeas_nonneg k w₀.right) (sideTiltMeas_nonneg k w₀.left) hZL_pos x
  obtain ⟨c, hc_ae⟩ := ae_const_of_stub_eq_mixture hk hw₀_leg h63 hgm
    (fun x => (hg_bounds x).1) (fun x => (hg_bounds x).2) hGXm (hMX_eq ▸ hGX0) hr0_pos hstub_eq
  -- Step 7: extract `IsTilt (reverseLaw (chordal k w₀)) (chordal k w₀.check) (powers k w₀)`!
  have hc_ae' : ∀ᵐ x ∂MX, g x = c := hMX_eq.symm ▸ hc_ae
  have hTilt_m := (isTilt_of_ratio_ae_const (μX := Pstar.map Prod.fst) (νX := Q.map Prod.fst)
    (measurable_sideTiltMeas k w₀.right) (measurable_sideTiltMeas k w₀.left)
    (sideTiltMeas_nonneg k w₀.right) (sideTiltMeas_nonneg k w₀.left)
    hZL_pos hTr_posX hTl_posX hc_ae').2
  rw [hPstar_fst, hQ_fst] at hTilt_m
  have hpow_ae : (fun x => Tr x * Tl x) =ᵐ[chordal k w₀.check] powers k w₀ := by
    filter_upwards [ae_sideTiltMeas_eq_check hk' hw₀_leg .right,
      ae_sideTiltMeas_eq_check hk' hw₀_leg .left] with x hr hl
    show sideTiltMeas k (w₀.atSide .right) x * sideTiltMeas k (w₀.atSide .left) x =
      sideTilt k (w₀.atSide .right) x * sideTilt k (w₀.atSide .left) x
    rw [hr, hl]
  exact isTilt_congr_ae hTilt_m hpow_ae

end IGBlueprint.Lib.N6_5
