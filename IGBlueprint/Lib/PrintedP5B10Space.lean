import IGBlueprint.Lib.PrintedP5B9Defs
import IGBlueprint.Lib.PrintedP5Read
import IGBlueprint.Lib.PrintedP5Near
import IGBlueprint.Lib.PrintedP5SizePoint
import IGBlueprint.Lib.PrintedP5PassStop
import IGBlueprint.Lib.N28_2FinCo
import IGBlueprint.Lib.N30_2Ker
import IGBlueprint.Lib.N30_4FinMix
import IGBlueprint.Lib.N32_3FinBase
import IGBlueprint.Lib.N42_1FinRead
import IGBlueprint.Lib.N22_1FinRsQ
import IGBlueprint.Lib.N46_2FinMeaE
import IGBlueprint.Lib.N46_2FinMeaF
import IGBlueprint.Lib.N53_1FinHPth

/-!
# Reading two lines: from the space of the field to any sample space

Two lines are given as functions of the field: line 2 is read whole and line 1 up to a stopping time.
On the space of the field, the field given the record of the two lines and two integers is described by
a function `M` of that record (`ReadOn`). Here the same description is carried to any sample space which
carries the field with its law.

* A stopping time on the sample space is almost surely a stopping time of the field (hypothesis `hon`).
* The record on the sample space is almost surely the record of the field, read by one measurable map.
  Hence the joint law of the record and the integers is the same on both spaces, and so is the
  conditional law `ν` of the integers given the record.
* The conditional characters pass from the space of the field to the sample space.
* For almost every record and almost every integer pair `k` of `ν`, the pair `k` is the pair of some
  field with the same record. The values on the lines hold for that field. They depend on the field only
  through the record, up to a multiple of the period, so they hold for the given sample point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5.PrintedP5B10Space

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_2Fin (Arcy rayOf pathOf measurable_pathOf pathOf_ray arcy_of_cont measurable_lifted
  measurable_size measurableSet_isNone measurable_get size_lt)
open IGBlueprint.PrintedP5.PassStop (sampleOf measurable_sampleOf sampleOf_eq stopOf measurable_stopOf stopOf_eq)

/-! ### The record of the two lines as one measurable map -/

/-- The first time at which a line reaches a given size, written as a measurable function of the line and
the size. -/
def b10Time : OffRay × ℝ → ℝ :=
  stopOf (fun (q : ℝ) (z : OffRay × ℝ) => ((rayOf (pathOf z.1)).size q, z.2))
    (fun q => {w : ℝ × ℝ | 0 ≤ q ∧ w.2 ≤ w.1})

theorem measurable_b10Time : Measurable b10Time := by
  unfold b10Time
  refine measurable_stopOf (fun q => ?_) (fun q => ?_)
  · exact (measurable_size.comp ((measurable_pathOf.comp measurable_fst).prodMk measurable_const)).prodMk
      measurable_snd
  · exact (MeasurableSet.const _).inter (measurableSet_le measurable_snd measurable_fst)

/-- For a local arc which reaches the size `s`, the measurable time is the first time of size `s`. -/
theorem b10Time_eq {a : OffRay} (ha : Arcy a) {s : ℝ} (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = s) :
    b10Time (a, s) = offTime a s := by
  have hl := PrintedP5.offTime_least ha.1 hs
  unfold b10Time
  refine stopOf_eq hl.1.1 fun q => ?_
  show (0 ≤ (q : ℝ) ∧ s ≤ (rayOf (pathOf a)).size q) ↔ offTime a s ≤ q
  rw [pathOf_ray ha.1]
  constructor
  · rintro ⟨hq, hsq⟩
    by_contra hc
    exact lt_irrefl _ ((size_lt ha hq (not_le.1 hc)).trans_le (hl.1.2.trans_le hsq))
  · intro hq
    exact ⟨hl.1.1.trans hq, hl.1.2.symm.trans_le (PrintedP5.size_mono ha hl.1.1 hq)⟩

/-- The record of line 2 whole and of line 1 stopped at the size `T`, as a measurable function. -/
def b10Lines {X : Type} (F₁ F₂ : X → OffRay) (T : X → ℝ) (f : X) : (ℚ → Option Curve) × Curve :=
  (fun q => sampleOf q (F₂ f), (rayOf (pathOf (F₁ f))).liftedPart (b10Time (F₁ f, T f)))

theorem measurable_b10Lines {X : Type} [MeasurableSpace X] {F₁ F₂ : X → OffRay} {T : X → ℝ}
    (h₁ : Measurable F₁) (h₂ : Measurable F₂) (hT : Measurable T) : Measurable (b10Lines F₁ F₂ T) := by
  show Measurable fun f =>
    ((fun q => sampleOf q (F₂ f)), (rayOf (pathOf (F₁ f))).liftedPart (b10Time (F₁ f, T f)))
  refine Measurable.prodMk (measurable_pi_iff.2 fun q => (measurable_sampleOf q).comp h₂) ?_
  exact measurable_lifted.comp ((measurable_pathOf.comp h₁).prodMk (measurable_b10Time.comp (h₁.prodMk hT)))

/-- Where both lines are local arcs and line 1 reaches the size `T`, the measurable record is the record. -/
theorem b10Lines_eq {b : Background} {F₁ F₂ : Fld b.U → OffRay} {T : Fld b.U → ℝ} {f : Fld b.U}
    (h1 : Arcy (F₁ f)) (h2 : Arcy (F₂ f)) (hr : ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f) :
    b10Lines F₁ F₂ T f = stoppedLines b F₁ F₂ T f := by
  show ((fun q => sampleOf q (F₂ f)), (rayOf (pathOf (F₁ f))).liftedPart (b10Time (F₁ f, T f))) =
    ((F₂ f).sample, (F₁ f).liftedPart (offTime (F₁ f) (T f)))
  rw [pathOf_ray h1.1, b10Time_eq h1 hr]
  exact Prod.ext (funext fun q => sampleOf_eq h2 q) rfl

/-- Two measurable maps to optional values agree on a measurable set. -/
theorem b10_option_eq {X A : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableEq A] [Inhabited A]
    {f g : X → Option A} (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | f x = g x} := by
  have e : {x | f x = g x} = ({x | f x = none} ∩ {x | g x = none}) ∪
      ({x | f x = none}ᶜ ∩ {x | g x = none}ᶜ ∩ {x | (f x).getD default = (g x).getD default}) := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
    rcases f x with _ | a <;> rcases g x with _ | c <;> simp
  rw [e]
  have h1 : MeasurableSet {x | f x = none} := hf measurableSet_isNone
  have h2 : MeasurableSet {x | g x = none} := hg measurableSet_isNone
  exact (h1.inter h2).union ((h1.compl.inter h2.compl).inter
    (measurableSet_eq_fun ((measurable_get default).comp hf) ((measurable_get default).comp hg)))

/-- The graph of a measurable record is a measurable set. -/
theorem b10_diag {X : Type} [MeasurableSpace X] {H : X → (ℚ → Option Curve) × Curve} (hH : Measurable H) :
    MeasurableSet {q : ((ℚ → Option Curve) × Curve) × X | H q.2 = q.1} := by
  have e : {q : ((ℚ → Option Curve) × Curve) × X | H q.2 = q.1} =
      {q | (H q.2).2 = q.1.2} ∩ ⋂ r : ℚ, {q | (H q.2).1 r = q.1.1 r} := by
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · intro h
      exact ⟨by rw [h], fun r => by rw [h]⟩
    · rintro ⟨h1, h2⟩
      exact Prod.ext (funext h2) h1
  rw [e]
  refine (measurableSet_eq_fun (measurable_snd.comp (hH.comp measurable_snd))
    (measurable_snd.comp measurable_fst)).inter (MeasurableSet.iInter fun r => b10_option_eq ?_ ?_)
  · exact (measurable_pi_apply r).comp (measurable_fst.comp (hH.comp measurable_snd))
  · exact (measurable_pi_apply r).comp (measurable_fst.comp measurable_fst)

/-! ### Conditional laws -/

/-- The conditional kernel of a measure depends only on the measure. -/
theorem b10_condKernel {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {ρ₁ ρ₂ : Measure (α × β)} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] (h : ρ₁ = ρ₂) :
    ρ₁.condKernel = ρ₂.condKernel := by
  subst h
  rfl

/-- **The integers seen under the conditional law.** If a property holds almost everywhere, then for
almost every point `x` and almost every value `z` of the conditional law of `J` given `H` at `H x`, some
point with the property has the record `H x` and the value `z`. -/
theorem b10_ae_exists {X Y Z : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] [Countable Z]
    [MeasurableSingletonClass Z] {μ : Measure X} [IsFiniteMeasure μ] {H : X → Y} {J : X → Z}
    (hH : Measurable H) (hJ : Measurable J) (hD : MeasurableSet {q : Y × X | H q.2 = q.1}) {p : X → Prop}
    (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂μ, ∀ᵐ z ∂(condDistrib J H μ (H x)), ∃ x', p x' ∧ H x' = H x ∧ J x' = z := by
  obtain ⟨N, hNae, hNm, hNp⟩ := hp.exists_measurable_mem
  have hmeas : MeasurableSet {q : Y × X | q.2 ∈ N ∧ H q.2 = q.1} := (measurable_snd hNm).inter hD
  -- The conditional law of the point itself given the record sits on good points with that record.
  have h1 : ∀ᵐ q ∂((μ.map H) ⊗ₘ condDistrib (id : X → X) H μ), q.2 ∈ N ∧ H q.2 = q.1 := by
    rw [compProd_map_condDistrib hH.aemeasurable aemeasurable_id]
    refine (ae_map_iff (hH.aemeasurable.prodMk aemeasurable_id) hmeas).2 ?_
    filter_upwards [hNae] with x hx
    exact ⟨hx, rfl⟩
  have h2 := Measure.ae_ae_of_ae_compProd h1
  have h3 := condDistrib_comp (μ := μ) hH.aemeasurable aemeasurable_id hJ
  -- The conditional law of `J` is the image of that law under `J`.
  have h4 : ∀ᵐ y ∂μ.map H, ∀ᵐ z ∂(condDistrib J H μ y), ∃ x', p x' ∧ H x' = y ∧ J x' = z := by
    filter_upwards [h2, h3] with y hy hy'
    have e : condDistrib J H μ y = (condDistrib (id : X → X) H μ y).map J :=
      hy'.trans (Kernel.map_apply _ hJ y)
    rw [e]
    refine (ae_map_iff hJ.aemeasurable MeasurableSet.of_discrete).2 ?_
    filter_upwards [hy] with x' hx'
    exact ⟨x', hNp x' hx'.1, hx'.2, rfl⟩
  exact ae_of_ae_map hH.aemeasurable h4

/-- A property of almost every field holds at the field of almost every sample point. -/
theorem b10_ae_of_law {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {g : Ω → X}
    {μ : Measure X} (hg : HasLawOn P g μ) {q : X → Prop} (h : ∀ᵐ f ∂μ, q f) : ∀ᵐ x ∂P, q (g x) :=
  ae_of_ae_map hg.1 (by rw [hg.2]; exact h)

/-- The character of a test is bounded, hence integrable for a finite law. -/
theorem b10_integrable_cis {U : Window} (μ : Measure (Fld U)) [IsFiniteMeasure μ] (φ : Test U) :
    Integrable (fun g : Fld U => cis (g φ)) μ := by
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun g => ?_)
  · exact (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      (N30_2Ker.measurable_eval_fld φ)).mul_const _)).aestronglyMeasurable
  · exact (Complex.norm_exp_ofReal_mul_I _).le

/-! ### The values on a line depend only on its trace -/

/-- If every simple arc of `a` within `J` is followed, by an increasing change of time, by an arc of `c`
within `J'`, then the values on `c` within `J'` give the values on `a` within `J`. -/
theorem b10_offLine_of_fol {U : Window} {p : Seed} {a c : OffRay} {J J' : Set ℝ} {v d : ℝ} {K : Set ℂ}
    {M : Fld U} (ha : Continuous a.u) (hc : Continuous c.u)
    (hσ : ∀ s r : ℝ, s < r → Icc s r ⊆ J → ∃ σ : ℝ → ℝ, Icc (σ s) (σ r) ⊆ J' ∧ N28_2Fin.Fol a.u c.u s r σ)
    (h : offLine p c J' v d K M) : offLine p a J v d K M := by
  intro s r hsr hJ hinj
  obtain ⟨σ, hJ', hf⟩ := hσ s r hsr hJ
  have hs : s ∈ Icc s r := left_mem_Icc.2 hsr.le
  have hr : r ∈ Icc s r := right_mem_Icc.2 hsr.le
  have hlt : σ s < σ r := hf.mono hs hr hsr
  have hpos : ∀ t ∈ Icc s r, c.pos (σ t) = a.pos t := fun t ht => congrArg Complex.exp (hf.pos t ht)
  have hsurj : ∀ y ∈ Icc (σ s) (σ r), ∃ t ∈ Icc s r, σ t = y := fun y hy =>
    intermediate_value_Icc hsr.le hf.cont hy
  -- The arc of `c` is simple, since the arc of `a` is.
  have hinj' : InjOn c.pos (Icc (σ s) (σ r)) := by
    intro y hy y' hy' hyy
    obtain ⟨t, ht, rfl⟩ := hsurj y hy
    obtain ⟨t', ht', rfl⟩ := hsurj y' hy'
    rw [hpos t ht, hpos t' ht'] at hyy
    rw [hinj ht ht' hyy]
  -- The two arcs are the same curve in the plane.
  have hpiece0 := N28_2Fin.arc_of_fol (α := a.pos) (β := c.pos) (σ := σ) hsr
    (Complex.continuous_exp.comp ha).continuousOn (Complex.continuous_exp.comp hc).continuousOn
    ⟨hf.cont, hf.mono, fun t ht => congrArg Complex.exp (hf.pos t ht)⟩
  have hpiece : a.piece s r = c.piece (σ s) (σ r) := hpiece0
  have hps : c.pos (σ s) = a.pos s := hpos s hs
  obtain ⟨E, T, n, h1, h2, h3, h4⟩ := h (σ s) (σ r) hlt hJ' hinj'
  refine ⟨E, T, n, h1, h2, by rw [hpiece, h3, hps], ?_⟩
  intro f G R hR hfc hfi hfd hfm hGc hGe hGu ρ hρ
  have hGu' : ∀ y ∈ Ioo (-R) R, ∃ t ∈ Ioo (σ s) (σ r), G y = c.u t := by
    intro y hy
    obtain ⟨t, ht, hGt⟩ := hGu y hy
    have ht' : t ∈ Icc s r := Ioo_subset_Icc_self ht
    refine ⟨σ t, ⟨hf.mono hs ht' ht.1, hf.mono ht' hr ht.2⟩, ?_⟩
    rw [hGt, hf.pos t ht']
  have := h4 f G R hR hfc hfi hfd hfm hGc hGe hGu' ρ hρ
  rw [hps] at this
  exact this

/-- **Line 1.** Two local arcs with the same stopped line have the same values on the stopped part. -/
theorem b10_line1 {U : Window} {p : Seed} {a c : OffRay} {S S' v d : ℝ} {K : Set ℂ} {M : Fld U}
    (ha : Arcy a) (hc : Arcy c) (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = S) (hs' : ∃ t : ℝ, 0 ≤ t ∧ c.size t = S')
    (h : offStopped a S = offStopped c S') (hl : offLine p c (Icc 0 (offTime c S')) v d K M) :
    offLine p a (Icc 0 (offTime a S)) v d K M := by
  -- The size is read from the stopped line, so the two sizes agree.
  have e : S' = S := by
    calc S' = Curve.clock (offStopped c S').rep 1 := (PrintedP5.clock_offStopped hc hs').symm
      _ = Curve.clock (offStopped a S).rep 1 := by rw [h]
      _ = S := PrintedP5.clock_offStopped ha hs
  rw [e] at hl h
  have hS0 : 0 ≤ S := by
    obtain ⟨t₀, ht₀, hts⟩ := hs
    rw [← hts]
    exact (PrintedP5.size_start ha.1).symm.trans_le (PrintedP5.size_mono ha le_rfl ht₀)
  rcases hS0.eq_or_lt with h0 | h0
  · -- At size zero the stopped part is one point, which carries no arc.
    subst h0
    have e0 : offTime a 0 = 0 := by
      have := PrintedP5.offTime_size ha (le_refl (0 : ℝ))
      rwa [PrintedP5.size_start ha.1] at this
    intro s r hsr hJ _
    rw [e0] at hJ
    have h1 := hJ (left_mem_Icc.2 hsr.le)
    have h2 := hJ (right_mem_Icc.2 hsr.le)
    exact absurd (h2.2.trans h1.1) (not_le.2 hsr)
  · -- At positive size the line `c` follows `a` by the times of equal size.
    have hf := PrintedP5.follow ha hc h0 hs h
    have h2 : a.size (offTime a S) = S := (PrintedP5.offTime_least ha.1 hs).1.2
    refine b10_offLine_of_fol ha.1 hc.1 (fun s r hsr hJ => ?_) hl
    have hs0 := hJ (left_mem_Icc.2 hsr.le)
    have hr0 := hJ (right_mem_Icc.2 hsr.le)
    refine ⟨fun t => offTime c (a.size t), Icc_subset_Icc (PrintedP5.offTime_nonneg c _) ?_,
      hf.mono' hs0.1 hr0.2⟩
    have h1 : offTime c (a.size r) ≤ offTime c (a.size (offTime a S)) := (hf.maps hr0).2
    rw [h2] at h1
    exact h1

/-- **Line 2.** Two local arcs with the same record of the whole line have the same values. -/
theorem b10_line2 {U : Window} {p : Seed} {a c : OffRay} {v d : ℝ} {K : Set ℂ} {M : Fld U}
    (ha : Arcy a) (hc : Arcy c) (h : c.sample = a.sample) (hl : offLine p c (Ici 0) v d K M) :
    offLine p a (Ici 0) v d K M := by
  obtain ⟨φ, h0, hφc, hφm, -, he⟩ := N53_1Fin.same_path ha hc h.symm
  refine b10_offLine_of_fol ha.1 hc.1
    (fun s r hsr hJ => ⟨φ, ?_, hφc.mono hJ, hφm.mono hJ, fun t ht => (he t (hJ ht)).symm⟩) hl
  have hs : s ∈ Ici (0 : ℝ) := hJ (left_mem_Icc.2 hsr.le)
  intro y hy
  have h1 : φ 0 ≤ φ s := hφm.monotoneOn (mem_Ici.2 le_rfl) hs hs
  rw [h0] at h1
  exact h1.trans hy.1

end IGBlueprint.PrintedP5.PrintedP5B10Space

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.PrintedP5.PrintedP5B10Space
open IGBlueprint.Lib.N46_2Fin (Arcy arcy_of_cont)

/-- **From the space of the field to any sample space.** If every stopping time on a sample space is
almost surely a stopping time of the field, and on the space of the field the field given the two lines
and the integers is read by one function of the record, then the same holds on every sample space. -/
theorem offPairRead_of_field_of {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ}
    (hon : ∀ F₁ F₂ : Fld b.U → OffRay, OffGraph b p u₁ v₁ F₁ → OffGraph b p u₂ v₂ F₂ →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Fld b.U), HasLawOn P h b.law →
      ∀ τ : Ω → ℝ, RecordStop P (fun x s => ((F₂ (h x)).sample, offPast (F₁ (h x)) s)) τ →
        (∀ᵐ x ∂P, ∃ t : ℝ, 0 ≤ t ∧ (F₁ (h x)).size t = τ x) →
        ∃ T : Fld b.U → ℝ, Measurable T ∧ RecordStop b.law (fun f s => ((F₂ f).sample, offPast (F₁ f) s)) T ∧
          (∀ᵐ f ∂b.law, ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f) ∧ ∀ᵐ x ∂P, T (h x) = τ x)
    (h : ∀ F₁ F₂ : Fld b.U → OffRay, OffGraph b p u₁ v₁ F₁ → OffGraph b p u₂ v₂ F₂ →
      ∀ T : Fld b.U → ℝ, Measurable T →
        RecordStop b.law (fun f s => ((F₂ f).sample, offPast (F₁ f) s)) T →
        (∀ᵐ f ∂b.law, ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f) →
        ∃ K : Fld b.U → ℤ × ℤ, Measurable K ∧ (b.U = ⊤ → ∀ f, (K f).2 = 0) ∧
          ReadOn b p v₁ v₂ F₁ F₂ T univ (fun f => (if 0 < T f then (K f).1 else 0, (K f).2))) :
    OffPairRead b p u₁ u₂ v₁ v₂ := by
  clear hb hp hk h0 hu₁ hu₂
  intro F₁ F₂ hF₁ hF₂ Ω _ P g hP hg a₁ a₂ τ hτ hreach
  have : IsProbabilityMeasure b.law := by rw [← hg.2]; infer_instance
  -- The stopping time is almost surely a stopping time `T` of the field.
  obtain ⟨T, hTm, hTs, hTr, hTe⟩ := hon F₁ F₂ hF₁ hF₂ P g hg τ hτ hreach
  -- The description on the space of the field.
  obtain ⟨K, hKm, hK0, M, hMm, hval, hlaw⟩ := h F₁ F₂ hF₁ hF₂ T hTm hTs hTr
  refine ⟨K, hKm, hK0, ?_⟩
  intro H J _
  set J₀ : Fld b.U → ℤ × ℤ := fun f => (if 0 < T f then (K f).1 else 0, (K f).2)
  have hJ₀m : Measurable J₀ :=
    Measurable.prodMk (Measurable.ite (measurableSet_lt measurable_const hTm) (measurable_fst.comp hKm)
      measurable_const) (measurable_snd.comp hKm)
  have hA₁ : ∀ᵐ f ∂b.law, Arcy (F₁ f) := hF₁.2.mono fun f hf => arcy_of_cont hf.1
  have hA₂ : ∀ᵐ f ∂b.law, Arcy (F₂ f) := hF₂.2.mono fun f hf => arcy_of_cont hf.1
  have hLm : Measurable (b10Lines F₁ F₂ T) := measurable_b10Lines hF₁.1 hF₂.1 hTm
  have hLe : ∀ᵐ f ∂b.law, b10Lines F₁ F₂ T f = stoppedLines b F₁ F₂ T f := by
    filter_upwards [hA₁, hA₂, hTr] with f h1 h2 hr
    exact b10Lines_eq h1 h2 hr
  -- On the sample space the record and the integers are those of the field.
  have hHe : H =ᵐ[P] fun x => b10Lines F₁ F₂ T (g x) := by
    filter_upwards [b10_ae_of_law hg hLe, hTe] with x h1 h2
    exact (congrArg (fun t => ((F₂ (g x)).sample, offStopped (F₁ (g x)) t)) h2.symm).trans h1.symm
  have hJe : J =ᵐ[P] fun x => J₀ (g x) := by
    filter_upwards [hTe] with x h2
    exact congrArg (fun t => (if 0 < t then (K (g x)).1 else 0, (K (g x)).2)) h2.symm
  have hRec : ∀ᵐ x ∂P, (H x, J x) = stoppedRecord b F₁ F₂ T J₀ (g x) := by
    filter_upwards [hHe, hJe, b10_ae_of_law hg hLe] with x h1 h2 h3
    exact Prod.ext (h1.trans h3) h2
  have hHae : AEMeasurable H P := (hLm.comp_aemeasurable hg.1).congr hHe.symm
  have hJae : AEMeasurable J P := (hJ₀m.comp_aemeasurable hg.1).congr hJe.symm
  -- The joint laws, and hence the conditional laws, agree.
  have hjoint : P.map (fun x => (H x, J x)) = b.law.map (fun f => (b10Lines F₁ F₂ T f, J₀ f)) := by
    rw [Measure.map_congr (hHe.prodMk hJe), ← hg.2]
    exact (AEMeasurable.map_map_of_aemeasurable (hLm.prodMk hJ₀m).aemeasurable hg.1).symm
  have e : condDistrib J H P = condDistrib J₀ (b10Lines F₁ F₂ T) b.law := by
    rw [condDistrib_def, condDistrib_def]
    exact b10_condKernel hjoint
  refine ⟨⇑(condDistrib J₀ (b10Lines F₁ F₂ T) b.law), M, ?_, hMm, ?_, ?_⟩
  · have hG := N30_4Fin.given_cond (P := P) hHae hJae
    rw [e] at hG
    exact hG
  · -- The values on the lines, for almost every pair of integers.
    have hF := b10_ae_exists hLm hJ₀m (b10_diag hLm) (hval.and (hA₁.and (hA₂.and (hTr.and hLe))))
    filter_upwards [b10_ae_of_law hg hF, b10_ae_of_law hg (hA₁.and (hA₂.and (hTr.and hLe))), hHe, hTe, hreach]
      with x hx hgx hHx hTx hrx
    obtain ⟨hgA1, hgA2, -, hgL⟩ := hgx
    rw [show H x = b10Lines F₁ F₂ T (g x) from hHx]
    filter_upwards [hx] with k hk
    obtain ⟨f', ⟨hv, hA1', hA2', hr', hL'⟩, hLL, rfl⟩ := hk
    obtain ⟨o1, o2, o3⟩ := hv (mem_univ _)
    have e2 : b10Lines F₁ F₂ T (g x) = stoppedLines b F₁ F₂ T f' := hLL.symm.trans hL'
    have e3 : stoppedLines b F₁ F₂ T (g x) = stoppedLines b F₁ F₂ T f' := hgL.symm.trans e2
    rw [e2]
    refine ⟨o1, ?_, ?_⟩
    · have o2' := offLine_shift o2 (J₀ f').1
      rw [zero_add] at o2'
      refine b10_line1 hgA1 hA1' hrx hr' ?_ o2'
      rw [← hTx]
      exact congrArg Prod.snd e3
    · have o3' := offLine_shift o3 (J₀ f').2
      rw [zero_add] at o3'
      exact b10_line2 hgA2 hA2' (congrArg Prod.fst e3).symm o3'
  · -- The conditional characters pass from the space of the field.
    intro φ hφ
    have hRae : AEMeasurable (stoppedRecord b F₁ F₂ T J₀) b.law :=
      ⟨fun f => (b10Lines F₁ F₂ T f, J₀ f), hLm.prodMk hJ₀m, by
        filter_upwards [hLe] with f hf
        exact Prod.ext hf.symm rfl⟩
    rw [N42_1Fin.readSigma_congr hRec]
    refine (N32_3Fin.condExp_pull hg.1 hg.2 hRae (b10_integrable_cis b.law φ)).symm.trans ?_
    filter_upwards [b10_ae_of_law hg (hlaw φ hφ), hRec] with x h1 h2
    refine (h1 (mem_univ _)).trans ?_
    have h4 : H x = stoppedLines b F₁ F₂ T (g x) := congrArg Prod.fst h2
    exact (congrArg₂ (fun (m : ((ℚ → Option Curve) × Curve) × ℤ × ℤ) (D : (ℚ → Option Curve) × Curve) =>
      charGaussian (M m φ) (greenCov (points b.U \ offBoth D) φ φ)) h2 h4).symm

end IGBlueprint.PrintedP5
