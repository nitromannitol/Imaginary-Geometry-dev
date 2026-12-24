import IGBlueprint.Lib.PrintedP5Core
import IGBlueprint.Lib.N46_1SampleMeas
import IGBlueprint.Lib.N46_1ReadoutArms
import IGBlueprint.Lib.N46_2FinMeaE
import IGBlueprint.Lib.N53_1FinHPth

/-!
# Theorem 1.7 of Imaginary Geometry IV: the stopping time of two lines is a function of the field

A stopping time of the record "all of the second line and the first line up to size `s`", on any probability space
which carries the field, is almost surely a stopping time of the field itself. The time may be zero. The first line
reaches the size.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint

open IGBlueprint.Lib IGBlueprint.Lib.N46_2Fin IGBlueprint.Lib.N29_12Fin

/-- An arc takes all the sizes between zero and any of its sizes. -/
theorem size_reach {a : OffRay} (ha : Arcy a) {c n : ℝ} (hn : 0 < n) (hc : 0 ≤ c) (hcn : c ≤ a.size n) :
    ∃ t : ℝ, 0 ≤ t ∧ a.size t = c := by
  have hco : ContinuousOn a.size (Icc 0 n) := by
    refine ContinuousOn.congr (f := fun t => Curve.clock (N46_1.armRaw a ha.1 n)
      (projIcc 0 1 zero_le_one (t / n))) ((N4_3Rep.continuous_clock _).comp
        (continuous_projIcc.comp (continuous_id.div_const n))).continuousOn fun t ht => ?_
    have h1 : t / n ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hn.le, (div_le_one hn).2 ht.2⟩
    show _ = Curve.clock _ _
    rw [← N46_1.size_scale a ha.1 hn, projIcc_of_mem zero_le_one h1]
    show a.size t = a.size (n * (t / n))
    rw [mul_div_cancel₀ t hn.ne']
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc hn.le hco ⟨by rwa [N53_1Fin.size_zero ha], hcn⟩
  exact ⟨t, ht.1, h⟩

/-- The stopping time of a pair of lines, carried to the space of the field. -/
theorem offPair_on_field {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U)
    {u₁ u₂ : ℂ} (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U) {v₁ v₂ : ℝ}
    {F₁ F₂ : Fld b.U → OffRay} (hF₁ : OffGraph b p u₁ v₁ F₁) (hF₂ : OffGraph b p u₂ v₂ F₂)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Fld b.U}
    (hh : HasLawOn P h b.law) {τ : Ω → ℝ}
    (hτ : RecordStop P (fun x s => ((F₂ (h x)).sample, offPast (F₁ (h x)) s)) τ)
    (hreach : ∀ᵐ x ∂P, ∃ t : ℝ, 0 ≤ t ∧ (F₁ (h x)).size t = τ x) :
    ∃ T : Fld b.U → ℝ, Measurable T ∧
      RecordStop b.law (fun f s => ((F₂ f).sample, offPast (F₁ f) s)) T ∧
      (∀ᵐ f ∂b.law, ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f) ∧
      ∀ᵐ x ∂P, T (h x) = τ x := by
  classical
  have hlaw : b.law = P.map h := hh.2.symm
  have hA₁ : ∀ᵐ f ∂b.law, Arcy (F₁ f) := hF₁.2.mono fun f h' => arcy_of_cont h'.1
  have hA₂ : ∀ᵐ f ∂b.law, Arcy (F₂ f) := hF₂.2.mono fun f h' => arcy_of_cont h'.1
  have trans : ∀ {q : Fld b.U → Prop}, (∀ᵐ f ∂b.law, q f) → ∀ᵐ x ∂P, q (h x) := fun hq =>
    ae_of_ae_map hh.1 (hlaw ▸ hq)
  set G : ℝ → Fld b.U → (ℚ → Option Curve) × (ℚ → Option Curve) :=
    fun t f => ((F₂ f).sample, offPast (F₁ f) t) with hG
  have hGm : ∀ t, AEMeasurable (G t) b.law := by
    intro t
    refine AEMeasurable.prodMk (aemeasurable_pi_lambda fun q => ?_) (aemeasurable_pi_lambda fun q => ?_)
    · exact N46_1.aemeasurable_sample hF₂.1 (hA₂.mono fun _ h' => h'.1) q
    · by_cases hq : (q : ℝ) ≤ t
      · simp only [offPast, if_pos hq]
        exact N46_1.aemeasurable_sample hF₁.1 (hA₁.mono fun _ h' => h'.1) q
      · simp only [offPast, if_neg hq]
        exact aemeasurable_const
  -- the events of the record, on the space of the field
  have hex : ∀ t : ℝ, ∃ S : Set ((ℚ → Option Curve) × (ℚ → Option Curve)), MeasurableSet S ∧
      ∀ᵐ x ∂P, τ x ≤ t ↔ G t (h x) ∈ S := by
    intro t
    obtain ⟨B, ⟨S, hS, hSB⟩, hB⟩ := hτ.2 t
    refine ⟨S, hS, hB.mono fun x hx => hx.trans ?_⟩
    rw [← hSB]
    rfl
  choose S hS hSx using hex
  set D : ℝ → Set (Fld b.U) := fun t => (hGm t).mk (G t) ⁻¹' S t with hD
  have hDm : ∀ t, MeasurableSet (D t) := fun t => (hGm t).measurable_mk (hS t)
  have hDx : ∀ t, ∀ᵐ x ∂P, τ x ≤ t ↔ h x ∈ D t := by
    intro t
    filter_upwards [hSx t, trans (hGm t).ae_eq_mk] with x a c
    rw [a, c]
    rfl
  set T : Fld b.U → ℝ := fun f => (⨅ q : ℚ, if f ∈ D q then (((q : ℝ)) : EReal) else ⊤).toReal with hT
  have hTm : Measurable T :=
    (Measurable.iInf fun q : ℚ => Measurable.ite (hDm q) measurable_const measurable_const).ereal_toReal
  have hTx : ∀ᵐ x ∂P, T (h x) = τ x := by
    filter_upwards [ae_all_iff.2 fun q : ℚ => hDx q] with x hx
    have e : (⨅ q : ℚ, if h x ∈ D q then (((q : ℝ)) : EReal) else ⊤) = (τ x : EReal) := by
      apply le_antisymm
      · by_contra hlt
        obtain ⟨q, h1, h2⟩ := EReal.lt_iff_exists_rat_btwn.1 (not_le.1 hlt)
        have h3 : h x ∈ D q := (hx q).1 (EReal.coe_lt_coe_iff.1 h1).le
        exact absurd (h2.trans_le (iInf_le_of_le q (by rw [if_pos h3]))) (lt_irrefl _)
      · refine le_iInf fun q => ?_
        split_ifs with h1
        · exact EReal.coe_le_coe_iff.2 ((hx q).2 h1)
        · exact le_top
    simp only [hT, e, EReal.toReal_coe]
  refine ⟨T, hTm, ⟨hTm.aemeasurable, fun t => ⟨G t ⁻¹' S t, ⟨S t, hS t, rfl⟩, ?_⟩⟩, ?_, hTx⟩
  · show ∀ᵐ f ∂b.law, T f ≤ t ↔ G t f ∈ S t
    have h1 : ∀ᵐ f ∂b.law, T f ≤ t ↔ f ∈ D t := by
      have hm : MeasurableSet {f | T f ≤ t ↔ f ∈ D t} := by
        have hm1 : MeasurableSet {f | T f ≤ t} := measurableSet_le hTm measurable_const
        have e : {f | T f ≤ t ↔ f ∈ D t} = ({f | T f ≤ t} ∩ D t) ∪ ({f | T f ≤ t}ᶜ ∩ (D t)ᶜ) := by
          ext f
          simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff]
          tauto
        rw [e]
        exact (hm1.inter (hDm t)).union (hm1.compl.inter (hDm t).compl)
      rw [hlaw]
      refine (ae_map_iff hh.1 hm).2 ?_
      filter_upwards [hTx, hDx t] with x a c
      rw [a]
      exact c
    filter_upwards [h1, (hGm t).ae_eq_mk] with f a c
    rw [a, c]
    rfl
  · -- the first line reaches the size
    obtain ⟨y, hym, hyF⟩ : ∃ y : Fld b.U → Pt, Measurable y ∧
        ∀ f, Continuous (F₁ f).u → rayOf (y f) = F₁ f := by
      set y : Fld b.U → Pt := fun f => if hc : Continuous (F₁ f).u then ⟨(F₁ f).u, hc⟩ else 0 with hy
      have hpair : Measurable fun f => ((F₁ f).u, decide (Continuous (F₁ f).u)) :=
        (comap_measurable fun a : OffRay => (a.u, decide (Continuous a.u))).comp hF₁.1
      have hC : MeasurableSet {f | Continuous (F₁ f).u} := by
        have e : {f | Continuous (F₁ f).u} = (fun f => decide (Continuous (F₁ f).u)) ⁻¹' {true} := by
          ext f
          simp
        rw [e]
        exact hpair.snd (measurableSet_singleton true)
      have hym : Measurable y := by
        refine ContinuousMap.measurable_iff_eval.2 fun r => ?_
        have e : (fun f => y f r) = fun f => if Continuous (F₁ f).u then (F₁ f).u r else 0 := by
          funext f
          simp only [hy]
          split_ifs <;> rfl
        rw [e]
        exact Measurable.ite hC ((measurable_pi_apply r).comp hpair.fst) measurable_const
      have hyF : ∀ f, Continuous (F₁ f).u → rayOf (y f) = F₁ f := by
        intro f hc
        simp only [hy, dif_pos hc]
        rfl
      exact ⟨y, hym, hyF⟩
    have hsz : ∀ n : ℕ, Measurable fun f => (rayOf (y f)).size ((n : ℝ) + 1) := by
      intro n
      have h1 := N46_2Fin.measurable_size.comp (hym.prodMk (measurable_const (a := (n : ℝ) + 1)))
      exact h1
    set E : Set (Fld b.U) := {f | 0 ≤ T f ∧ ∃ n : ℕ, T f ≤ (rayOf (y f)).size ((n : ℝ) + 1)} with hE
    have hEm : MeasurableSet E := by
      have e : E = {f | 0 ≤ T f} ∩ ⋃ n : ℕ, {f | T f ≤ (rayOf (y f)).size ((n : ℝ) + 1)} := by
        ext f
        simp only [hE, mem_setOf_eq, mem_inter_iff, mem_iUnion]
      rw [e]
      exact (measurableSet_le measurable_const hTm).inter (MeasurableSet.iUnion fun n =>
        measurableSet_le hTm (hsz n))
    have hEx : ∀ᵐ x ∂P, h x ∈ E := by
      filter_upwards [hTx, hreach, trans hA₁] with x a ⟨t, ht, hs⟩ har
      have h0 : 0 ≤ (F₁ (h x)).size t := by
        rcases ht.eq_or_lt with h1 | h1
        · rw [← h1, N53_1Fin.size_zero har]
        · have := size_lt har le_rfl h1
          rw [N53_1Fin.size_zero har] at this
          exact this.le
      refine ⟨by rw [a, ← hs]; exact h0, ⌈t⌉₊, ?_⟩
      rw [hyF _ har.1, a, ← hs]
      exact (size_lt har ht (by linarith [Nat.le_ceil t])).le
    have hEf : ∀ᵐ f ∂b.law, f ∈ E := by
      rw [hlaw]
      exact (ae_map_iff hh.1 hEm).2 hEx
    filter_upwards [hEf, hA₁] with f hf har
    obtain ⟨h0, n, hn⟩ := hf
    rw [hyF _ har.1] at hn
    exact size_reach har (by positivity) h0 hn

end IGBlueprint.PrintedP5
