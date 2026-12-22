import IGBlueprint.Laws
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Reading a bit from a record, when it is decided from a second record which is conditionally
independent and whose conditional law is equivalent to a law of the first record (node 34.4). -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N34_4

/-- A kernel of total mass at most one which agrees with `ν` where `ν` has such a mass. -/
private theorem exists_finite_version {A Y : Type} [MeasurableSpace A] [MeasurableSpace Y]
    {μ : Measure A} {ν : A → Measure Y} (hν : AEMeasurable ν μ)
    (hp : ∀ᵐ a ∂μ, IsProbabilityMeasure (ν a)) :
    ∃ K : Kernel A Y, IsFiniteKernel K ∧ ∀ᵐ a ∂μ, K a = ν a := by
  classical
  set f := hν.mk ν with hf
  have hfm : Measurable f := hν.measurable_mk
  have hs : MeasurableSet {a | f a univ ≤ 1} :=
    measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hfm) measurable_const
  let K : Kernel A Y := ⟨fun a => if f a univ ≤ 1 then f a else 0,
    Measurable.ite hs hfm measurable_const⟩
  have hKa : ∀ a, K a = if f a univ ≤ 1 then f a else 0 := fun a => rfl
  refine ⟨K, ⟨⟨1, ENNReal.one_lt_top, fun a => ?_⟩⟩, ?_⟩
  · rw [hKa]
    split_ifs with h
    · exact h
    · simp
  · filter_upwards [hp, hν.ae_eq_mk] with a h1 h2
    have h3 : f a = ν a := h2.symm
    rw [hKa, h3]
    exact if_pos (by rw [h1.measure_univ])

/-- `E` is a function of the record `d` and of `R`. It is also decided, correctly, by `e k` from
`(β d, F, o k)` when `o k` fits, where `o k` is independent of `R` given `d` and its law is equivalent
to a law which depends on `β d` only. Then `E` is a function of `(β d, F)`. -/
theorem fibre_read {X D Bc Fc Rc Y : Type} [MeasurableSpace X] [MeasurableSpace D] [MeasurableSpace Bc]
    [MeasurableSpace Fc] [MeasurableSpace Rc] [MeasurableSpace Y]
    (J : Measure X) [IsFiniteMeasure J] (d : X → D) (β : D → Bc) (hβ : Measurable β) (R : X → Rc)
    (F : X → Fc) (E : X → Bool) (o : ℕ → X → Y) (fits : ℕ → X → Prop)
    (near : ℕ → ℕ → Bc → Set ℕ) (hnear : ∀ a m n, MeasurableSet {b | n ∈ near a m b})
    (hanti : ∀ a b, Antitone fun m => near a m b)
    (hfits : ∀ n, Recovers J d (fun x => @decide (fits n x) (Classical.propDecidable _)))
    (hF : Recovers J (fun x => (d x, R x)) F) (hE : Recovers J (fun x => (d x, R x)) E)
    (e : ℕ → Bc × Fc × Y → Bool × Bool) (he : ∀ n, Measurable (e n))
    (κ : ℕ → D → Measure Y) (ν : ℕ → Bc → Measure Y)
    (hκ : ∀ n, Given J (fun x => (d x, R x)) (o n) (fun p => κ n p.1))
    (hν : ∀ n, AEMeasurable (ν n) (J.map fun x => β (d x)) ∧
      (∀ᵐ b ∂J.map (fun x => β (d x)), IsProbabilityMeasure (ν n b)) ∧
      ∀ᵐ x ∂J, fits n x → Equivalent (κ n (d x)) (ν n (β (d x))))
    (hfit : ∀ᵐ x ∂J, ∀ a, ∃ m, ∀ n ∈ near a m (β (d x)), fits n x)
    (hcomp : ∀ᵐ x ∂J, ∃ a, ∀ m, ∃ n ∈ near a m (β (d x)), (e n (β (d x), F x, o n x)).1 = true)
    (hsound : ∀ᵐ x ∂J, ∀ n, fits n x → (e n (β (d x), F x, o n x)).1 = true →
      (e n (β (d x), F x, o n x)).2 = E x) :
    Recovers J (fun x => (β (d x), F x)) E := by
  classical
  obtain ⟨hG, φ, hφ, hφe⟩ := hF
  obtain ⟨-, Φ, hΦ, hΦe⟩ := hE
  set G : X → D × Rc := fun x => (d x, R x) with hGdef
  have hdm : AEMeasurable (fun x => β (d x)) J :=
    hβ.comp_aemeasurable (measurable_fst.comp_aemeasurable hG)
  have hFm : AEMeasurable F J := (hφ.comp_aemeasurable hG).congr hφe
  -- finite kernels for the two families of laws
  have hVex : ∀ n, ∃ V : Kernel Bc Y, IsFiniteKernel V ∧
      ∀ᵐ b ∂J.map (fun x => β (d x)), V b = ν n b :=
    fun n => exists_finite_version (hν n).1 (hν n).2.1
  choose V hVfin hVe using hVex
  have hKex : ∀ n, ∃ K : Kernel (D × Rc) Y, IsFiniteKernel K ∧
      ∀ᵐ g ∂J.map G, K g = κ n g.1 :=
    fun n => exists_finite_version (hκ n).2.2.1 (hκ n).2.2.2.1
  choose K hKfin hKe using hKex
  have hKx : ∀ n, ∀ᵐ x ∂J, K n (G x) = κ n (d x) := fun n => ae_of_ae_map hG (hKe n)
  -- the joint law of the record and the second record
  have hjoint : ∀ n, J.map (fun x => (G x, o n x)) = (J.map G) ⊗ₘ (K n) := by
    intro n
    have ho : AEMeasurable (o n) J := (hκ n).2.1
    refine Measure.ext_prod fun {s t} hs ht => ?_
    rw [Measure.map_apply_of_aemeasurable (hG.prodMk ho) (hs.prod ht),
      Measure.compProd_apply_prod hs ht, Measure.restrict_map_of_aemeasurable hG hs,
      lintegral_map' ((K n).measurable_coe ht).aemeasurable hG.restrict]
    have h1 := (hκ n).2.2.2.2 s t hs ht
    refine Eq.trans h1 (lintegral_congr_ae (ae_restrict_of_ae ?_))
    filter_upwards [hKx n] with x hx
    show κ n (d x) t = K n (G x) t
    rw [hx]
  have htransfer : ∀ n, ∀ S : Set ((D × Rc) × Y), MeasurableSet S →
      (∀ᵐ g ∂J.map G, K n g (Prod.mk g ⁻¹' S) = 0) → ∀ᵐ x ∂J, (G x, o n x) ∉ S := by
    intro n S hS h0
    have h1 : ((J.map G) ⊗ₘ (K n)) S = 0 := by
      rw [Measure.compProd_apply hS]
      exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS)).2 h0
    rw [← hjoint n, Measure.map_apply_of_aemeasurable (hG.prodMk (hκ n).2.1) hS] at h1
    exact measure_eq_zero_iff_ae_notMem.1 h1
  -- the value read from a sample of the second record
  have hW : ∀ n, Measurable fun p : (D × Rc) × Y => e n (β p.1.1, φ p.1, p.2) := fun n =>
    (he n).comp ((hβ.comp (measurable_fst.comp measurable_fst)).prodMk
      ((hφ.comp measurable_fst).prodMk measurable_snd))
  -- the sampled value is decided only if deciding has positive conditional probability
  have hpos : ∀ n, ∀ᵐ x ∂J, (e n (β (d x), F x, o n x)).1 = true →
      κ n (d x) {y | (e n (β (d x), F x, y)).1 = true} ≠ 0 := by
    intro n
    set A : Set ((D × Rc) × Y) := {p | (e n (β p.1.1, φ p.1, p.2)).1 = true} with hA
    have hAm : MeasurableSet A := (measurable_fst.comp (hW n)) (measurableSet_singleton true)
    set S : Set ((D × Rc) × Y) := A ∩ {p | K n p.1 (Prod.mk p.1 ⁻¹' A) = 0} with hSdef
    have hSm : MeasurableSet S := hAm.inter
      (((Kernel.measurable_kernel_prodMk_left hAm).comp measurable_fst) (measurableSet_singleton 0))
    have h0 : ∀ᵐ x ∂J, (G x, o n x) ∉ S := by
      refine htransfer n S hSm (Eventually.of_forall fun g => ?_)
      by_cases hg : K n g (Prod.mk g ⁻¹' A) = 0
      · exact measure_mono_null (fun y hy => hy.1) hg
      · have : Prod.mk g ⁻¹' S = ∅ := eq_empty_of_forall_notMem fun y hy => hg hy.2
        rw [this, measure_empty]
    filter_upwards [h0, hKx n, hφe] with x h1 h2 h3 h4 h5
    refine h1 ⟨?_, ?_⟩
    · show (e n (β (d x), φ (G x), o n x)).1 = true
      rw [h3]; exact h4
    · show K n (G x) {y | (e n (β (d x), φ (G x), y)).1 = true} = 0
      rw [h2, h3]; exact h5
  -- a wrong value has no conditional probability
  have hwrong : ∀ n (v : Bool), ∀ᵐ x ∂J, fits n x → E x ≠ v →
      κ n (d x) {y | e n (β (d x), F x, y) = (true, v)} = 0 := by
    intro n v
    obtain ⟨-, f, hf, hfe⟩ := hfits n
    set S : Set ((D × Rc) × Y) :=
      {p | f p.1.1 = true} ∩ {p | e n (β p.1.1, φ p.1, p.2) = (true, v)} ∩ {p | Φ p.1 ≠ v} with hSdef
    have hSm : MeasurableSet S := by
      refine ((?_ : MeasurableSet {p : (D × Rc) × Y | f p.1.1 = true}).inter
        (?_ : MeasurableSet {p : (D × Rc) × Y | e n (β p.1.1, φ p.1, p.2) = (true, v)})).inter ?_
      · exact (hf.comp (measurable_fst.comp measurable_fst)) (measurableSet_singleton true)
      · exact (hW n) (measurableSet_singleton (true, v))
      · exact ((hΦ.comp measurable_fst) (measurableSet_singleton v)).compl
    have hnull : J.map (fun x => (G x, o n x)) S = 0 := by
      rw [Measure.map_apply_of_aemeasurable (hG.prodMk (hκ n).2.1) hSm]
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hsound, hfe, hφe, hΦe] with x h1 h2 h3 h4 hx
      obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hx
      have hfit' : fits n x := by
        have h5 : f (d x) = true := hx1
        rw [h2] at h5
        exact of_decide_eq_true h5
      have hx2' : e n (β (d x), F x, o n x) = (true, v) := by
        rw [← h3]; exact hx2
      have h6 := h1 n hfit' (by rw [hx2'])
      rw [hx2'] at h6
      apply hx3
      show Φ (G x) = v
      rw [h4]; exact h6.symm
    rw [hjoint n, Measure.compProd_apply hSm,
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hSm)] at hnull
    have h7 := ae_of_ae_map hG hnull
    filter_upwards [h7, hKx n, hfe, hφe, hΦe] with x h1 h2 h3 h4 h5 hfitx hne
    have h8 : K n (G x) (Prod.mk (G x) ⁻¹' S) = 0 := h1
    rw [h2] at h8
    refine measure_mono_null (fun y hy => ?_) h8
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show f (d x) = true
      rw [h3]; exact decide_eq_true hfitx
    · show e n (β (d x), φ (G x), y) = (true, v)
      rw [h4]; exact hy
    · show Φ (G x) ≠ v
      rw [h5]; exact hne
  -- the function of the record
  set Q : Bc × Fc → Prop := fun p => ∃ a, ∀ m, ∃ n, n ∈ near a m p.1 ∧
    V n p.1 {y | e n (p.1, p.2, y) = (true, true)} ≠ 0 with hQ
  have hVm : ∀ n, Measurable fun p : Bc × Fc => V n p.1 {y | e n (p.1, p.2, y) = (true, true)} := by
    intro n
    set T : Set ((Bc × Fc) × Y) := {q | e n (q.1.1, q.1.2, q.2) = (true, true)} with hT
    have hTm : MeasurableSet T :=
      ((he n).comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
        (measurableSet_singleton (true, true))
    exact Kernel.measurable_kernel_prodMk_left (κ := Kernel.comap (V n) Prod.fst measurable_fst) hTm
  have hQm : MeasurableSet {p | Q p} := by
    have : {p | Q p} = ⋃ a, ⋂ m, ⋃ n, {p : Bc × Fc | n ∈ near a m p.1} ∩
        {p | V n p.1 {y | e n (p.1, p.2, y) = (true, true)} ≠ 0} := by
      ext p; simp [hQ]
    rw [this]
    exact MeasurableSet.iUnion fun a => MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n =>
      ((hnear a m n).preimage measurable_fst).inter ((hVm n) (measurableSet_singleton 0)).compl
  refine ⟨hdm.prodMk hFm, fun p => decide (Q p), ?_, ?_⟩
  · refine measurable_to_countable' fun b => ?_
    cases b
    · have : (fun p => decide (Q p)) ⁻¹' {false} = {p | Q p}ᶜ := by ext p; simp
      rw [this]; exact hQm.compl
    · have : (fun p => decide (Q p)) ⁻¹' {true} = {p | Q p} := by ext p; simp
      rw [this]; exact hQm
  · have hiff : ∀ᵐ x ∂J, ∀ n, fits n x → ∀ T : Set Y,
        (κ n (d x) T = 0 ↔ V n (β (d x)) T = 0) := by
      rw [ae_all_iff]
      intro n
      filter_upwards [(hν n).2.2, ae_of_ae_map hdm (hVe n)] with x h1 h2 hfitx T
      rw [h2]
      exact ⟨fun h => (h1 hfitx).2 h, fun h => (h1 hfitx).1 h⟩
    filter_upwards [hiff, ae_all_iff.2 hpos, ae_all_iff.2 (fun n => ae_all_iff.2 (hwrong n)),
      hfit, hcomp] with x h1 h2 h3 h4 h5
    cases hEx : E x
    · refine decide_eq_false fun hQx => ?_
      obtain ⟨a, ha⟩ := hQx
      obtain ⟨m, hm⟩ := h4 a
      obtain ⟨n, hn, hV⟩ := ha m
      have hfitn := hm n hn
      exact hV ((h1 n hfitn _).1 (h3 n true hfitn (by rw [hEx]; decide)))
    · refine decide_eq_true ?_
      obtain ⟨a, ha⟩ := h5
      obtain ⟨m0, hm0⟩ := h4 a
      refine ⟨a, fun m => ?_⟩
      obtain ⟨n, hn, hdec⟩ := ha (max m m0)
      have hfitn : fits n x := hm0 n (hanti a _ (le_max_right m m0) hn)
      refine ⟨n, hanti a _ (le_max_left m m0) hn, fun hV => ?_⟩
      have h6 : κ n (d x) {y | e n (β (d x), F x, y) = (true, true)} = 0 := (h1 n hfitn _).2 hV
      have h7 := h3 n false hfitn (by rw [hEx]; decide)
      refine h2 n hdec (measure_mono_null (fun y hy => ?_) (measure_union_null h6 h7))
      rcases hb : e n (β (d x), F x, y) with ⟨u, v⟩
      have hu : u = true := by
        have := hy
        simp only [mem_setOf_eq, hb] at this
        exact this
      subst hu
      cases v
      · exact Or.inr hb
      · exact Or.inl hb

end IGBlueprint.Lib.N34_4
