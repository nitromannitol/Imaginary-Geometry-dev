import IGBlueprint.Laws
import Mathlib.Dynamics.Ergodic.Function

/-!
# Node 24.5: the measure-theoretic core of the rank argument

IG.tex 10222-10231. For a ray law `Q h` given the field, the rank of `X` is a function of the pair,
invariant under the dyadic shift; by mixing (24.4) it is almost surely a constant `c`
(`ae_const_of_mixing`, step 3 of the plan). Sampling three rays given the field, the two strict
chains starting at `X` are disjoint (no double order), lie by transitivity in the event that both
others are above `X`, and each has probability `c²`, as does that event. So `2c² ≤ c²`, `c = 0`,
and the rays tie almost surely (`upper_rank_zero`, `ae_tie_of_rank`, steps 4-5).

We use the upper rank `Q h {y | x ≺ y}`; the printed lower rank is the same argument mirrored.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N24_5

open IGBlueprint

/-! ### (A) Mixing makes invariant functions constant -/

/-- **(A)** Under a mixing shift (the two clauses of `Mixing`), an almost surely invariant
measurable function is almost surely constant. No measurability of the shift is needed. -/
theorem ae_const_of_mixing {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → Ω} (hT : HasLawOn P T P)
    (hmix : ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => P.real (A ∩ (T^[n]) ⁻¹' B)) atTop (𝓝 (P.real A * P.real B)))
    {g : Ω → ℝ≥0∞} (hg : Measurable g) (hinv : g ∘ T =ᵐ[P] g) :
    ∃ c, g =ᵐ[P] fun _ => c := by
  have hit : ∀ n : ℕ, g ∘ T^[n] =ᵐ[P] g := by
    intro n
    induction n with
    | zero => exact EventuallyEq.rfl
    | succ n ih =>
      have h1 : g ∘ T^[n] =ᵐ[P.map T] g := by
        rw [hT.2]
        exact ih
      rw [Function.iterate_succ]
      exact (ae_eq_comp hT.1 h1).trans hinv
  have hset : ∀ U : Set ℝ≥0∞, MeasurableSet U →
      P.real (g ⁻¹' U) = 0 ∨ P.real (g ⁻¹' U) = 1 := by
    intro U hU
    have hA : MeasurableSet (g ⁻¹' U) := hg hU
    have he : ∀ n : ℕ, P.real (g ⁻¹' U ∩ (T^[n]) ⁻¹' (g ⁻¹' U)) = P.real (g ⁻¹' U) := by
      intro n
      apply measureReal_congr
      filter_upwards [hit n] with ω hω
      have e : g (T^[n] ω) = g ω := hω
      show (ω ∈ g ⁻¹' U ∩ (T^[n]) ⁻¹' (g ⁻¹' U)) = (ω ∈ g ⁻¹' U)
      simp only [Set.mem_inter_iff, Set.mem_preimage, e, and_self]
    have hlim := hmix _ _ hA hA
    simp_rw [he] at hlim
    have hx : P.real (g ⁻¹' U) = P.real (g ⁻¹' U) * P.real (g ⁻¹' U) :=
      tendsto_nhds_unique tendsto_const_nhds hlim
    have h2 : P.real (g ⁻¹' U) * (P.real (g ⁻¹' U) - 1) = 0 := by
      rw [mul_sub, mul_one]
      linarith
    rcases mul_eq_zero.1 h2 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
  rcases hset U hU with h | h
  · right
    have h0 : P (g ⁻¹' U) = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h
      exact h.resolve_right (measure_ne_top P _)
    exact ae_iff.2 (measure_mono_null (fun x hx => not_not.1 hx) h0)
  · left
    have h1 : P (g ⁻¹' U) = 1 := by
      rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h
      exact h
    have h0 : P (g ⁻¹' U)ᶜ = 0 := (prob_compl_eq_zero_iff (hg hU)).2 h1
    exact ae_iff.2 (measure_mono_null (fun x hx => hx) h0)

/-! ### (B) A constant rank is zero -/

section Rank

variable {S : Type} [MeasurableSpace S]

/-- The indicator of the order. -/
def ind (r : S → S → Prop) (x y : S) : ℝ≥0∞ := {z : S × S | r z.1 z.2}.indicator 1 (x, y)

theorem measurable_ind {r : S → S → Prop} (hr : MeasurableSet {z : S × S | r z.1 z.2}) :
    Measurable (Function.uncurry (ind r)) := by
  show Measurable fun z : S × S => {z : S × S | r z.1 z.2}.indicator 1 (z.1, z.2)
  exact measurable_one.indicator hr

theorem measurable_ind_comp {α : Type} [MeasurableSpace α] {r : S → S → Prop}
    (hr : MeasurableSet {z : S × S | r z.1 z.2}) {f g : α → S} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun a => ind r (f a) (g a) :=
  (measurable_ind hr).comp (hf.prodMk hg)

theorem lintegral_ind {r : S → S → Prop} (hr : MeasurableSet {z : S × S | r z.1 z.2})
    (ν : Measure S) (x : S) : ∫⁻ y, ind r x y ∂ν = ν {y | r x y} := by
  have e : (fun y => ind r x y) = {y | r x y}.indicator 1 := funext fun y => by
    by_cases h : r x y <;> simp [ind, Set.indicator_apply, h]
  rw [e]
  exact lintegral_indicator_one (measurable_prodMk_left hr)

/-- A triple integral as an iterated one. -/
theorem lintegral_triple (ν : Measure S) [SFinite ν] {F : S × (S × S) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂ν.prod (ν.prod ν) = ∫⁻ a, ∫⁻ b, ∫⁻ d, F (a, (b, d)) ∂ν ∂ν ∂ν := by
  rw [lintegral_prod _ hF.aemeasurable]
  exact lintegral_congr fun a => lintegral_prod _ (hF.comp measurable_prodMk_left).aemeasurable

/-- The chain `a ≺ b ≺ d` integrates to `c²` when every upper rank is `c`. -/
theorem lintegral_chain {r : S → S → Prop} (hr : MeasurableSet {z : S × S | r z.1 z.2})
    (ν : Measure S) [IsProbabilityMeasure ν] {c : ℝ≥0∞}
    (hc : ∀ᵐ x ∂ν, ∫⁻ y, ind r x y ∂ν = c) :
    ∫⁻ a, ∫⁻ b, ∫⁻ d, ind r a b * ind r b d ∂ν ∂ν ∂ν = c * c := by
  have mi : ∀ x, Measurable fun y => ind r x y := fun x =>
    measurable_ind_comp hr measurable_const measurable_id
  calc ∫⁻ a, ∫⁻ b, ∫⁻ d, ind r a b * ind r b d ∂ν ∂ν ∂ν
      = ∫⁻ a, ∫⁻ b, ind r a b * c ∂ν ∂ν := lintegral_congr fun a =>
        lintegral_congr_ae (hc.mono fun b hb => by
          beta_reduce
          rw [lintegral_const_mul _ (mi b), hb])
    _ = ∫⁻ a, c * c ∂ν := lintegral_congr_ae (hc.mono fun a ha => by
        beta_reduce
        rw [lintegral_mul_const _ (mi a), ha])
    _ = c * c := by rw [lintegral_const, measure_univ, mul_one]

/-- **(B) A constant upper rank is zero.** For a measurable order that is almost surely
asymmetric on pairs and transitive on triples of independent samples of `ν`, if the upper rank
`ν {y | x ≺ y}` is almost surely a constant, then the samples are almost surely not ordered. -/
theorem upper_rank_zero {r : S → S → Prop} (hr : MeasurableSet {z : S × S | r z.1 z.2})
    {ν : Measure S} [IsProbabilityMeasure ν]
    (hasym : ∀ᵐ z ∂ν.prod ν, ¬ (r z.1 z.2 ∧ r z.2 z.1))
    (htr : ∀ᵐ z ∂ν.prod (ν.prod ν), r z.1 z.2.1 → r z.2.1 z.2.2 → r z.1 z.2.2)
    {c : ℝ≥0∞} (hc : ∀ᵐ x ∂ν, ν {y | r x y} = c) :
    ∀ᵐ z ∂ν.prod ν, ¬ r z.1 z.2 := by
  obtain ⟨x0, hx0⟩ := hc.exists
  have hcT : c ≠ ⊤ := hx0 ▸ measure_ne_top ν _
  have hrank : ∀ᵐ x ∂ν, ∫⁻ y, ind r x y ∂ν = c :=
    hc.mono fun x hx => (lintegral_ind hr ν x).trans hx
  have mi : ∀ x, Measurable fun y => ind r x y := fun x =>
    measurable_ind_comp hr measurable_const measurable_id
  -- the second transitivity, for the chain `a ≺ d ≺ b`
  have hmp : (ν.prod (ν.prod ν)).map (Prod.map id Prod.swap) = ν.prod (ν.prod ν) := by
    rw [← Measure.map_prod_map ν (ν.prod ν) measurable_id measurable_swap, Measure.map_id,
      Measure.prod_swap]
  have htrS : ∀ᵐ z ∂ν.prod (ν.prod ν), r z.1 z.2.2 → r z.2.2 z.2.1 → r z.1 z.2.1 := by
    have h1 : ∀ᵐ z ∂(ν.prod (ν.prod ν)).map (Prod.map id Prod.swap),
        r z.1 z.2.1 → r z.2.1 z.2.2 → r z.1 z.2.2 := by
      rw [hmp]
      exact htr
    exact ae_of_ae_map (measurable_id.prodMap measurable_swap).aemeasurable h1
  have hasS : ∀ᵐ z ∂ν.prod (ν.prod ν), ¬ (r z.2.1 z.2.2 ∧ r z.2.2 z.2.1) := by
    have h1 : ∀ᵐ z ∂(ν.prod (ν.prod ν)).map Prod.snd, ¬ (r z.1 z.2 ∧ r z.2 z.1) := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
      exact hasym
    exact ae_of_ae_map measurable_snd.aemeasurable h1
  -- the three events on triples `(a, (b, d))`
  have mG : Measurable fun z : S × (S × S) => ind r z.1 z.2.1 * ind r z.2.1 z.2.2 :=
    (measurable_ind_comp hr measurable_fst (measurable_fst.comp measurable_snd)).mul
      (measurable_ind_comp hr (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_snd))
  have mH : Measurable fun z : S × (S × S) => ind r z.1 z.2.2 * ind r z.2.2 z.2.1 :=
    (measurable_ind_comp hr measurable_fst (measurable_snd.comp measurable_snd)).mul
      (measurable_ind_comp hr (measurable_snd.comp measurable_snd)
        (measurable_fst.comp measurable_snd))
  have mK : Measurable fun z : S × (S × S) => ind r z.1 z.2.1 * ind r z.1 z.2.2 :=
    (measurable_ind_comp hr measurable_fst (measurable_fst.comp measurable_snd)).mul
      (measurable_ind_comp hr measurable_fst (measurable_snd.comp measurable_snd))
  have hpt : ∀ᵐ z ∂ν.prod (ν.prod ν),
      ind r z.1 z.2.1 * ind r z.2.1 z.2.2 + ind r z.1 z.2.2 * ind r z.2.2 z.2.1 ≤
        ind r z.1 z.2.1 * ind r z.1 z.2.2 := by
    filter_upwards [htr, htrS, hasS] with z t1 t2 as
    obtain ⟨a, b, d⟩ := z
    by_cases hab : r a b <;> by_cases hbd : r b d <;> by_cases had : r a d <;>
      by_cases hdb : r d b <;> simp_all [ind, Set.indicator_apply]
  have hGi : ∫⁻ z, ind r z.1 z.2.1 * ind r z.2.1 z.2.2 ∂ν.prod (ν.prod ν) = c * c := by
    rw [lintegral_triple ν mG]
    exact lintegral_chain hr ν hrank
  have hHi : ∫⁻ z, ind r z.1 z.2.2 * ind r z.2.2 z.2.1 ∂ν.prod (ν.prod ν) = c * c := by
    rw [lintegral_triple ν mH]
    have e : ∀ a, ∫⁻ b, ∫⁻ d, ind r a d * ind r d b ∂ν ∂ν =
        ∫⁻ d, ∫⁻ b, ind r a d * ind r d b ∂ν ∂ν := fun a =>
      lintegral_lintegral_swap (mH.comp measurable_prodMk_left).aemeasurable
    simp only [e]
    exact lintegral_chain hr ν hrank
  have hKi : ∫⁻ z, ind r z.1 z.2.1 * ind r z.1 z.2.2 ∂ν.prod (ν.prod ν) = c * c := by
    rw [lintegral_triple ν mK]
    calc ∫⁻ a, ∫⁻ b, ∫⁻ d, ind r a b * ind r a d ∂ν ∂ν ∂ν
        = ∫⁻ a, (∫⁻ b, ind r a b ∂ν) * ∫⁻ d, ind r a d ∂ν ∂ν := lintegral_congr fun a => by
          rw [← lintegral_mul_const _ (mi a)]
          exact lintegral_congr fun b => lintegral_const_mul _ (mi a)
      _ = ∫⁻ a, c * c ∂ν := lintegral_congr_ae (hrank.mono fun a ha => by
          beta_reduce
          rw [ha])
      _ = c * c := by rw [lintegral_const, measure_univ, mul_one]
  have hle : c * c + c * c ≤ c * c := by
    calc c * c + c * c
        = ∫⁻ z, ind r z.1 z.2.1 * ind r z.2.1 z.2.2 ∂ν.prod (ν.prod ν) +
          ∫⁻ z, ind r z.1 z.2.2 * ind r z.2.2 z.2.1 ∂ν.prod (ν.prod ν) := by rw [hGi, hHi]
      _ = ∫⁻ z, (ind r z.1 z.2.1 * ind r z.2.1 z.2.2 + ind r z.1 z.2.2 * ind r z.2.2 z.2.1)
          ∂ν.prod (ν.prod ν) := (lintegral_add_left mG _).symm
      _ ≤ ∫⁻ z, ind r z.1 z.2.1 * ind r z.1 z.2.2 ∂ν.prod (ν.prod ν) := lintegral_mono_ae hpt
      _ = c * c := hKi
  have hcc : c * c = 0 := by
    have hfin : c * c ≠ ⊤ := ENNReal.mul_ne_top hcT hcT
    have h1 : c * c + c * c ≤ c * c + 0 := by rwa [add_zero]
    exact nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left hfin).1 h1)
  have hc0 : c = 0 := mul_self_eq_zero.1 hcc
  have hsec : ∀ᵐ a ∂ν, ν (Prod.mk a ⁻¹' {z : S × S | r z.1 z.2}) = 0 :=
    hc.mono fun a ha => ha.trans hc0
  have hR : (ν.prod ν) {z : S × S | r z.1 z.2} = 0 := by
    rw [Measure.prod_apply hr]
    exact (lintegral_congr_ae hsec).trans lintegral_zero
  exact ae_iff.2 (measure_mono_null (fun z hz => not_not.1 hz) hR)

/-- Almost sure statements on `ν ⊗ ν` hold for the swapped pair. -/
theorem ae_prod_swap {ν : Measure S} [SFinite ν] {p : S × S → Prop}
    (h : ∀ᵐ z ∂ν.prod ν, p z) : ∀ᵐ z ∂ν.prod ν, p z.swap := by
  have h' : ∀ᵐ z ∂(ν.prod ν).map Prod.swap, p z := by
    rw [Measure.prod_swap]
    exact h
  exact ae_of_ae_map measurable_swap.aemeasurable h'

end Rank

/-- **(B) for a kernel.** Rays given the field with an order that is almost surely asymmetric,
transitive, and of one constant upper rank `c` tie almost surely: neither is below the other. -/
theorem ae_tie_of_rank {Hf S : Type} [MeasurableSpace Hf] [MeasurableSpace S] {μ : Measure Hf}
    {Q : Hf → Measure S} {lt : Hf → S → S → Prop}
    (hlt : MeasurableSet {z : Hf × S × S | lt z.1 z.2.1 z.2.2})
    (hQ : ∀ᵐ h ∂μ, IsProbabilityMeasure (Q h))
    (hasym : ∀ᵐ h ∂μ, ∀ᵐ x ∂(Q h).prod (Q h), ¬ (lt h x.1 x.2 ∧ lt h x.2 x.1))
    (htr : ∀ᵐ h ∂μ, ∀ᵐ x ∂(Q h).prod ((Q h).prod (Q h)),
      lt h x.1 x.2.1 → lt h x.2.1 x.2.2 → lt h x.1 x.2.2)
    {c : ℝ≥0∞} (hc : ∀ᵐ h ∂μ, ∀ᵐ x ∂Q h, Q h {y | lt h x y} = c) :
    ∀ᵐ h ∂μ, ∀ᵐ x ∂(Q h).prod (Q h), ¬ lt h x.1 x.2 ∧ ¬ lt h x.2 x.1 := by
  filter_upwards [hQ, hasym, htr, hc] with h hP ha ht hch
  haveI := hP
  have hr : MeasurableSet {z : S × S | lt h z.1 z.2} := measurable_prodMk_left hlt
  have h0 := upper_rank_zero hr ha ht hch
  filter_upwards [h0, ae_prod_swap h0] with x h1 h2
  exact ⟨h1, h2⟩


end IGBlueprint.Lib.N24_5
