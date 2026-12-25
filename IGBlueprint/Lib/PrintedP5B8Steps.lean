import IGBlueprint.Lib.PrintedP5B9Defs
import IGBlueprint.Lib.PrintedP5Read
import IGBlueprint.Lib.PrintedP5StopsLib
import IGBlueprint.Lib.CurveRepMeasurable
import Mathlib.MeasureTheory.Function.Floor

/-!
# IG IV, Theorem 1.7, part B, countably many sizes and the measurability in the record

Line 2 whole and line 1 stopped at the size `T` form the stopped record. The main result
`b8_steps_measurable` says that the size `T` and the Green covariance off the two lines are functions of the
stopped record, together with any further integers on the record: `T` is measurable for the record, and the
covariance agrees almost everywhere with such a function.

* A size is approximated from above by the multiples of `2⁻ⁿ`, which are countably many values
  (`dyadicUp`).
* A function which agrees almost everywhere with a measurable function of an almost everywhere measurable record
  is almost everywhere strongly measurable for the record (`aestronglyMeasurable_readSigma`).
* The covariance off the closure of the points on the record is a measurable function of the record
  (`measurable_covRaw`). For almost every field the stopped line is a closed set, so this closure is the set of
  the two lines.
* The stopped record is almost everywhere measurable (`aemeasurable_stoppedLines`), and the size `T` is the size
  of the stopped line (`ae_eq_len`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint

namespace PrintedP5B8Steps

/-! ### Countably many sizes -/

/-- The least multiple of `2⁻ⁿ` which is at least `t`. -/
def dyadicUp (n : ℕ) (t : ℝ) : ℝ := ⌈t * 2 ^ n⌉ / 2 ^ n

/-- The approximation takes its values among the multiples of `2⁻ⁿ`. -/
theorem dyadicUp_eq (n : ℕ) (t : ℝ) : ∃ k : ℤ, dyadicUp n t = k / 2 ^ n := ⟨_, rfl⟩

theorem le_dyadicUp (n : ℕ) (t : ℝ) : t ≤ dyadicUp n t := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  unfold dyadicUp
  rw [le_div_iff₀ hp]
  exact Int.le_ceil _

theorem dyadicUp_lt (n : ℕ) (t : ℝ) : dyadicUp n t < t + ((2 : ℝ) ^ n)⁻¹ := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  unfold dyadicUp
  rw [div_lt_iff₀ hp, add_mul, inv_mul_cancel₀ hp.ne']
  exact Int.ceil_lt_add_one _

/-- The approximation decreases when the mesh is refined. -/
theorem dyadicUp_antitone (t : ℝ) : Antitone fun n => dyadicUp n t := by
  refine antitone_nat_of_succ_le fun n => ?_
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hc : ⌈t * 2 ^ (n + 1)⌉ ≤ 2 * ⌈t * 2 ^ n⌉ := by
    rw [Int.ceil_le]
    have h1 := Int.le_ceil (t * 2 ^ n)
    have h2 : t * 2 ^ (n + 1) = 2 * (t * 2 ^ n) := by ring
    rw [h2]
    push_cast
    linarith
  have hc' : (⌈t * 2 ^ (n + 1)⌉ : ℝ) ≤ 2 * ⌈t * 2 ^ n⌉ := by exact_mod_cast hc
  show (⌈t * 2 ^ (n + 1)⌉ : ℝ) / 2 ^ (n + 1) ≤ ⌈t * 2 ^ n⌉ / 2 ^ n
  rw [div_le_div_iff₀ (by positivity) hp]
  calc (⌈t * 2 ^ (n + 1)⌉ : ℝ) * 2 ^ n ≤ 2 * ⌈t * 2 ^ n⌉ * 2 ^ n := by gcongr
    _ = ⌈t * 2 ^ n⌉ * 2 ^ (n + 1) := by ring

/-- The approximation tends to the size. -/
theorem tendsto_dyadicUp (t : ℝ) : Tendsto (fun n => dyadicUp n t) atTop (𝓝 t) := by
  have h : Tendsto (fun n : ℕ => t + ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 t) := by
    have h1 : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    simpa using h1.const_add t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => le_dyadicUp n t)
    fun n => (dyadicUp_lt n t).le

theorem measurable_dyadicUp (n : ℕ) : Measurable (dyadicUp n) := by
  show Measurable fun t : ℝ => (⌈t * 2 ^ n⌉ : ℝ) / 2 ^ n
  exact ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
    (measurable_id.mul_const ((2 : ℝ) ^ n)).ceil).div_const ((2 : ℝ) ^ n)

/-! ### Functions of a record -/

section Record

variable {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H] {P : Measure Ω} {Z : Ω → H}

/-- A measurable map which agrees almost everywhere with a measurable function of the record is measurable for
the record. -/
theorem measurable_readSigma_of_ae {X : Type} [MeasurableSpace X] {g : H → X} (hg : Measurable g)
    {h : Ω → X} (hh : Measurable h) (he : ∀ᵐ x ∂P, h x = g (Z x)) : Measurable[readSigma P Z] h := by
  intro S hS
  refine MeasurableSpace.measurableSet_generateFrom ⟨hh hS, Z ⁻¹' (g ⁻¹' S), ⟨g ⁻¹' S, hg hS, rfl⟩, ?_⟩
  filter_upwards [he] with x hx
  show h x ∈ S ↔ g (Z x) ∈ S
  rw [hx]

/-- **L1.** If the record is almost everywhere measurable, a function which agrees almost everywhere with a
measurable function of the record is almost everywhere strongly measurable for the record. -/
theorem aestronglyMeasurable_readSigma (hZ : AEMeasurable Z P) {g : H → ℝ} (hg : Measurable g) {h : Ω → ℝ}
    (he : ∀ᵐ x ∂P, h x = g (Z x)) : AEStronglyMeasurable[readSigma P Z] h P := by
  have h1 : Measurable[readSigma P Z] (g ∘ hZ.mk Z) :=
    measurable_readSigma_of_ae hg (hg.comp hZ.measurable_mk)
      (hZ.ae_eq_mk.mono fun x hx => by rw [Function.comp_apply, ← hx])
  refine ⟨g ∘ hZ.mk Z, h1.stronglyMeasurable, ?_⟩
  filter_upwards [he, hZ.ae_eq_mk] with x h2 h3
  rw [h2, Function.comp_apply, h3]

/-- What is read from a record is also read from the record with a further entry. -/
theorem readSigma_fst_le {K : Type} [MeasurableSpace K] (J : Ω → K) :
    readSigma P Z ≤ readSigma P (fun x => (Z x, J x)) := by
  refine MeasurableSpace.generateFrom_le fun A hA => ?_
  obtain ⟨hAm, B, ⟨S, hS, rfl⟩, hAB⟩ := hA
  exact MeasurableSpace.measurableSet_generateFrom
    ⟨hAm, (fun x => (Z x, J x)) ⁻¹' (Prod.fst ⁻¹' S), ⟨Prod.fst ⁻¹' S, measurable_fst hS, rfl⟩, hAB⟩

end Record

/-! ### The covariance as a function of the record -/

/-- The points of line 2 on its record and the points of the stopped line 1, before the closure is taken. -/
def rawBoth (D : (ℚ → Option Curve) × Curve) : Set ℂ := (⋃ q : ℚ, ⋃ c ∈ D.1 q, offSet c) ∪ offHit D.2

/-- If the stopped line is closed, the closure of the points on the record is the set of the two lines. -/
theorem closure_rawBoth {D : (ℚ → Option Curve) × Curve} (h : IsClosed (offHit D.2)) :
    closure (rawBoth D) = offBoth D := by
  rw [rawBoth, closure_union, h.closure_eq]
  rfl

/-- The points of a line stopped at any size form a closed set. -/
theorem isClosed_offHit {a : OffRay} (ha : Continuous a.u) (s : ℝ) : IsClosed (offHit (offStopped a s)) := by
  unfold offHit
  split_ifs
  · exact isClosed_offSet ha s
  · exact isClosed_empty

/-- Whether a curve has more than one point is a measurable property: it says that its representative of
constant speed is not constant, which is an open condition on the representatives. -/
theorem measurableSet_nontrivial : MeasurableSet {c : Curve | c.Nontrivial} := by
  have e : {c : Curve | c.Nontrivial} = Curve.rep ⁻¹' ⋃ t : unitInterval, {p : RawCurve | p t ≠ p 0} := by
    ext c
    have htr : c.trace = range c.rep := by
      ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨⟨t, ht⟩, ?_⟩
        show c.rep ⟨t, ht⟩ = c.run t
        unfold Curve.run
        rw [dite_eq_left ht]
      · rintro ⟨t, rfl⟩
        refine ⟨t, t.2, ?_⟩
        unfold Curve.run
        rw [dite_eq_left t.2]
    simp only [mem_ofPred_eq, mem_preimage, mem_iUnion]
    unfold Curve.Nontrivial
    rw [htr]
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, hst⟩
      by_cases hs : c.rep s = c.rep 0
      · exact ⟨t, fun ht => hst (hs.trans ht.symm)⟩
      · exact ⟨s, hs⟩
    · rintro ⟨t, ht⟩
      exact ⟨_, ⟨t, rfl⟩, _, ⟨0, rfl⟩, ht⟩
  rw [e]
  exact Lib.CurveRepMeasurable.measurable_rep
    (isOpen_iUnion fun t => isOpen_ne_fun (continuous_eval_const t) (continuous_eval_const 0)).measurableSet

/-- The entries of a record which satisfy a measurable property, or are empty, form a measurable set. -/
theorem measurableSet_optionAll {A : Set Curve} (hA : MeasurableSet A) :
    MeasurableSet {o : Option Curve | ∀ c ∈ o, c ∈ A} := by
  have e : {o : Option Curve | ∀ c ∈ o, c ∈ A} = {none} ∪ some '' A := by
    ext o
    cases o <;> simp
  rw [e]
  exact (MeasurableSpace.measurableSet_generateFrom (Set.mem_insert _ _)).union
    (MeasurableSpace.measurableSet_generateFrom (Set.mem_insert_of_mem _ ⟨A, hA, rfl⟩))

/-- The records whose points avoid a closed set form a measurable set. -/
theorem measurableSet_disjoint_rawBoth {C : Set ℂ} (hC : IsClosed C) :
    MeasurableSet {D : (ℚ → Option Curve) × Curve | Disjoint (rawBoth D) C} := by
  have e : {D : (ℚ → Option Curve) × Curve | Disjoint (rawBoth D) C} =
      (⋂ q : ℚ, (fun D : (ℚ → Option Curve) × Curve => D.1 q) ⁻¹'
        {o : Option Curve | ∀ c ∈ o, c ∈ {c : Curve | Disjoint (offSet c) C}}) ∩
      Prod.snd ⁻¹' ({c : Curve | c.Nontrivial}ᶜ ∪ {c : Curve | Disjoint (offSet c) C}) := by
    ext D
    by_cases h : D.2.Nontrivial <;> simp [rawBoth, offHit, h, disjoint_iUnion_left]
  rw [e]
  refine (MeasurableSet.iInter fun q => ?_).inter
    (measurable_snd (measurableSet_nontrivial.compl.union (measurableSet_disjoint_offSet hC)))
  exact ((measurable_pi_apply q).comp measurable_fst) (measurableSet_optionAll (measurableSet_disjoint_offSet hC))

/-- **L2.** The Green covariance off the closure of the points on the record is a measurable function of the
record. -/
theorem measurable_covRaw (U : Window) (φ : ℂ → ℝ) :
    Measurable fun D : (ℚ → Option Curve) × Curve => greenCov (points U \ closure (rawBoth D)) φ φ :=
  measurable_green_closure U (S := rawBoth) (fun _ hC => measurableSet_disjoint_rawBoth hC) φ

/-! ### The stopped record -/

/-- On a line whose size increases strictly, the first time at which the size at time `t` is reached is `t`. -/
theorem offTime_at_size {a : OffRay} (ha : Lib.N46_2Fin.Arcy a) {t : ℝ} (ht : 0 ≤ t) :
    offTime a (a.size t) = t := by
  have e : {r : ℝ | 0 ≤ r ∧ a.size r = a.size t} = {t} := by
    ext r
    constructor
    · rintro ⟨h1, h2⟩
      exact Lib.N53_1Fin.size_inj ha h1 ht h2
    · rintro rfl
      exact ⟨ht, rfl⟩
  unfold offTime
  rw [e, csInf_singleton]

open IGBlueprint.Lib.N46_2Fin in
/-- A measurable line stopped at an almost everywhere measurable size which it reaches is almost everywhere
measurable. The first time at which the size `T` is reached is at most `s` exactly when the size at time `s` is at
least `T`, which is a measurable condition. -/
theorem aemeasurable_offStopped {U : Window} {P : Measure (Fld U)} {F : Fld U → OffRay} (hF : Measurable F)
    {T : Fld U → ℝ} (hT : AEMeasurable T P) (hn : ∀ᵐ f ∂P, Arcy (F f) ∧ ∃ t : ℝ, 0 ≤ t ∧ (F f).size t = T f) :
    AEMeasurable (fun f => offStopped (F f) (T f)) P := by
  have hpath : Measurable fun f => pathOf (F f) := measurable_pathOf.comp hF
  have h1 : AEMeasurable (fun f => offTime (F f) (T f)) P := by
    have key : ∀ s : ℝ, NullMeasurableSet {f | offTime (F f) (T f) ≤ s} P := by
      intro s
      have h2 : NullMeasurableSet ({_f : Fld U | 0 ≤ s} ∩ {f | T f ≤ (rayOf (pathOf (F f))).size s}) P :=
        (MeasurableSet.const _).nullMeasurableSet.inter (nullMeasurableSet_le hT
          (measurable_size.comp (hpath.prodMk measurable_const)).aemeasurable)
      refine h2.congr ?_
      filter_upwards [hn] with f hf
      obtain ⟨ha, t, ht, hts⟩ := hf
      refine propext ?_
      show (0 ≤ s ∧ T f ≤ (rayOf (pathOf (F f))).size s) ↔ offTime (F f) (T f) ≤ s
      rw [pathOf_ray ha.1, ← hts, offTime_at_size ha ht]
      constructor
      · rintro ⟨h0, h1⟩
        by_contra h2
        exact absurd (size_lt ha h0 (not_le.1 h2)) (not_lt.2 h1)
      · intro h1
        refine ⟨ht.trans h1, ?_⟩
        rcases h1.eq_or_lt with h2 | h2
        · rw [h2]
        · exact (size_lt ha ht h2).le
    have h3 : NullMeasurable (fun f => offTime (F f) (T f)) P := by
      have h4 : @Measurable (NullMeasurableSpace (Fld U) P) ℝ _ _ (fun f => offTime (F f) (T f)) :=
        measurable_of_Iic fun s => key s
      exact fun s hs => h4 hs
    exact h3.aemeasurable
  refine (measurable_lifted.comp_aemeasurable (hpath.aemeasurable.prodMk h1)).congr ?_
  filter_upwards [hn] with f hf
  show (rayOf (pathOf (F f))).liftedPart (offTime (F f) (T f)) = _
  rw [pathOf_ray hf.1.1]
  rfl

/-- The record of a line of the graph is almost everywhere measurable. -/
theorem aemeasurable_sample {b : Background} {p : Seed} {u : ℂ} {v : ℝ} {F : Fld b.U → OffRay}
    (hF : OffGraph b p u v F) : AEMeasurable (fun f => (F f).sample) b.law := by
  refine ⟨fun f q => PassStop.sampleOf q (F f),
    Measurable.of_eval fun q => (PassStop.measurable_sampleOf q).comp hF.1, ?_⟩
  filter_upwards [hF.2] with f hf
  exact funext fun q => (PassStop.sampleOf_eq (Lib.N46_2Fin.arcy_of_cont hf.1) q).symm

variable {b : Background} {p : Seed} {u₁ u₂ : ℂ} {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} {T : Fld b.U → ℝ}

/-- **L3.** Line 2 whole and line 1 stopped at a measurable size which it reaches form an almost everywhere
measurable record. -/
theorem aemeasurable_stoppedLines (hF₁ : OffGraph b p u₁ v₁ F₁) (hF₂ : OffGraph b p u₂ v₂ F₂)
    (hTm : Measurable T) (hTr : ∀ᵐ f ∂b.law, ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f) :
    AEMeasurable (stoppedLines b F₁ F₂ T) b.law := by
  have h1 : AEMeasurable (fun f => offStopped (F₁ f) (T f)) b.law :=
    aemeasurable_offStopped hF₁.1 hTm.aemeasurable (by
      filter_upwards [hF₁.2, hTr] with f hf ht
      exact ⟨Lib.N46_2Fin.arcy_of_cont hf.1, ht⟩)
  exact (aemeasurable_sample hF₂).prodMk h1

/-- The size `T` is the size of the stopped line, for almost every field. -/
theorem ae_eq_len (hF₁ : OffGraph b p u₁ v₁ F₁) (hTr : ∀ᵐ f ∂b.law, ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f) :
    ∀ᵐ f ∂b.law, T f = Stops.len (stoppedLines b F₁ F₂ T f).2 := by
  filter_upwards [hF₁.2, hTr] with f hf ht
  exact (Stops.len_stopped (Lib.N46_2Fin.arcy_of_cont hf.1).1 ht).symm

/-- For almost every field the covariance off the two lines is the covariance off the closure of the points on
the record. -/
theorem ae_cov_eq (hF₁ : OffGraph b p u₁ v₁ F₁) (φ : ℂ → ℝ) :
    ∀ᵐ f ∂b.law, greenCov (points b.U \ offBoth (stoppedLines b F₁ F₂ T f)) φ φ =
      greenCov (points b.U \ closure (rawBoth (stoppedLines b F₁ F₂ T f))) φ φ := by
  filter_upwards [hF₁.2] with f hf
  rw [closure_rawBoth (D := stoppedLines b F₁ F₂ T f)
    (isClosed_offHit (Lib.N46_2Fin.arcy_of_cont hf.1).1 (T f))]

end PrintedP5B8Steps

open PrintedP5B8Steps

/-- **The measurability.** Let line 1 be stopped at a measurable size `T` which it reaches, and let `J` be any
further integers on the record. Then `T` is measurable for the record of line 2 whole, line 1 up to `T` and `J`,
and the Green covariance of every test off the two lines agrees almost everywhere with a function which is
measurable for this record. -/
theorem b8_steps_measurable {b : Background} {p : Seed} {u₁ u₂ : ℂ} {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay}
    (hF₁ : OffGraph b p u₁ v₁ F₁) (hF₂ : OffGraph b p u₂ v₂ F₂) {T : Fld b.U → ℝ} (hTm : Measurable T)
    (hTr : ∀ᵐ f ∂b.law, ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f) (J : Fld b.U → ℤ × ℤ) :
    Measurable[readSigma b.law (stoppedRecord b F₁ F₂ T J)] T ∧
      ∀ φ : Test b.U, AEStronglyMeasurable[readSigma b.law (stoppedRecord b F₁ F₂ T J)]
        (fun f => greenCov (points b.U \ offBoth (stoppedLines b F₁ F₂ T f)) φ φ) b.law := by
  have hle : readSigma b.law (stoppedLines b F₁ F₂ T) ≤ readSigma b.law (stoppedRecord b F₁ F₂ T J) :=
    readSigma_fst_le J
  refine ⟨?_, fun φ => ?_⟩
  · exact (measurable_readSigma_of_ae (Z := stoppedLines b F₁ F₂ T) (Stops.measurable_len.comp measurable_snd)
      hTm (ae_eq_len hF₁ hTr)).mono hle le_rfl
  · exact (aestronglyMeasurable_readSigma (aemeasurable_stoppedLines hF₁ hF₂ hTm hTr) (measurable_covRaw b.U φ)
      (ae_cov_eq hF₁ φ)).mono hle


end IGBlueprint.PrintedP5
