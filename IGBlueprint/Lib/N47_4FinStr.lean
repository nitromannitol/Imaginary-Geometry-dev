import IGBlueprint.Lib.N47_4FinSup

/-!
# Node 47.4, the law of the field in the cells: events which are known from the remainders

`Loc P h m A ρ O E`: for each unit test `v`, on the event `A` with the support of `v` in `O (ρ ω)`, the event `E` is known from the remainder of the
field after the projection on `v`.

`star`: the conditional law of the field given `ρ` on `A` is Gaussian in the open set `O (ρ ω)`; then the characters of the field at a test in this set
are the same after the restriction to an event `E` with `Loc`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint
open IGBlueprint.Lib.N42_1Fin (gc)
open IGBlueprint.Lib.N21_1Parts (cis_eq norm_cis)

section Fun

variable {Ω E : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} {R : Ω → E}

theorem known_iff {A : Set Ω} : Known P (observed R) A ↔ ∃ B : Set E, MeasurableSet B ∧ ∀ᵐ x ∂P, x ∈ A ↔ R x ∈ B := by
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, h⟩; exact ⟨B, hB, h⟩
  · rintro ⟨B, hB, h⟩; exact ⟨_, ⟨B, hB, rfl⟩, h⟩

theorem Kn.inter {A B : Set Ω} (hA : Known P (observed R) A) (hB : Known P (observed R) B) : Known P (observed R) (A ∩ B) := by
  obtain ⟨S, hS, h1⟩ := known_iff.1 hA
  obtain ⟨T, hT, h2⟩ := known_iff.1 hB
  exact known_iff.2 ⟨S ∩ T, hS.inter hT, by filter_upwards [h1, h2] with x a b using and_congr a b⟩

theorem Kn.diff {A B : Set Ω} (hA : Known P (observed R) A) (hB : Known P (observed R) B) : Known P (observed R) (A \ B) := by
  obtain ⟨S, hS, h1⟩ := known_iff.1 hA
  obtain ⟨T, hT, h2⟩ := known_iff.1 hB
  exact known_iff.2 ⟨S \ T, hS.diff hT, by filter_upwards [h1, h2] with x a b using and_congr a (not_congr b)⟩

theorem Kn.iUnion {ι : Type} [Countable ι] {A : ι → Set Ω} (h : ∀ n, Known P (observed R) (A n)) : Known P (observed R) (⋃ n, A n) := by
  choose B hB h1 using fun n => known_iff.1 (h n)
  exact known_iff.2 ⟨⋃ n, B n, MeasurableSet.iUnion hB, by
    filter_upwards [ae_all_iff.2 h1] with x a
    simp only [mem_iUnion, a]⟩

theorem Kn.congr {A B : Set Ω} (hA : Known P (observed R) A) (h : ∀ᵐ x ∂P, x ∈ B ↔ x ∈ A) : Known P (observed R) B := by
  obtain ⟨S, hS, h1⟩ := known_iff.1 hA
  exact known_iff.2 ⟨S, hS, by filter_upwards [h1, h] with x a b using b.trans a⟩

/-- A real function whose sets are known is a function of the record. -/
theorem fun_of_known {f : Ω → ℝ} {S : Set Ω} (hf : ∀ q : ℚ, Known P (observed R) (S ∩ {x | f x < q})) :
    ∃ g : E → ℝ, Measurable g ∧ ∀ᵐ x ∂P, x ∈ S → f x = g (R x) := by
  choose B hB h1 using fun q => known_iff.1 (hf q)
  let G : E → EReal := fun e => ⨅ q : ℚ, if e ∈ B q then ((q : ℝ) : EReal) else ⊤
  have hG : Measurable G := Measurable.iInf fun q => Measurable.ite (hB q) measurable_const measurable_const
  refine ⟨fun e => (G e).toReal, hG.ereal_toReal, ?_⟩
  filter_upwards [ae_all_iff.2 h1] with x hx hxS
  have e : G (R x) = (f x : EReal) := by
    refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf fun q => ?_)
    · obtain ⟨q, h2, h3⟩ := EReal.lt_iff_exists_rat_btwn.1 hc
      have h4 : R x ∈ B q := (hx q).1 ⟨hxS, EReal.coe_lt_coe_iff.1 h2⟩
      refine lt_of_le_of_lt (iInf_le _ q) ?_
      rw [ite_eq_left h4]; exact h3
    · by_cases h4 : R x ∈ B q
      · rw [ite_eq_left h4]
        exact EReal.coe_le_coe_iff.2 (le_of_lt ((hx q).2 h4).2)
      · rw [ite_eq_right h4]; exact le_top
  show f x = (G (R x)).toReal
  rw [e, EReal.toReal_coe]

end Fun

variable {Ω X : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {h : Ω → HField} {m : ℂ → ℝ}

/-- The support of `v` lies in the open set of the record, on `A`. -/
def Saf (A : Set Ω) (ρ : Ω → X) (O : X → Set ℂ) (v : HTest) : Set Ω := A ∩ {ω | tsupport (v : ℂ → ℝ) ⊆ O (ρ ω)}

/-- `E` is known from the remainders. -/
def Loc (P : Measure Ω) (h : Ω → HField) (m : ℂ → ℝ) (A : Set Ω) (ρ : Ω → X) (O : X → Set ℂ) (E : Set Ω) : Prop :=
  ∀ v : HTest, OrthonormalTests (one v) → Known P (observed (Rm v m h)) (Saf A ρ O v ∩ E)

variable {A : Set Ω} {ρ : Ω → X} {O : X → Set ℂ}

omit [MeasurableSpace X] in
theorem Loc.compl {E : Set Ω} (hu : Loc P h m A ρ O Set.univ) (hE : Loc P h m A ρ O E) : Loc P h m A ρ O Eᶜ := fun v hv =>
  Kn.congr (Kn.diff (hu v hv) (hE v hv)) (ae_of_all _ fun ω => by
    simp only [mem_inter_iff, mem_univ, and_true, mem_compl_iff, Set.mem_sdiff]; tauto)

omit [MeasurableSpace X] in
theorem Loc.inter {E E' : Set Ω} (hE : Loc P h m A ρ O E) (hE' : Loc P h m A ρ O E') : Loc P h m A ρ O (E ∩ E') := fun v hv =>
  Kn.congr (Kn.inter (hE v hv) (hE' v hv)) (ae_of_all _ fun ω => by simp only [mem_inter_iff]; tauto)

omit [MeasurableSpace X] in
theorem Loc.iUnion {ι : Type} [Countable ι] {E : ι → Set Ω} (hE : ∀ i, Loc P h m A ρ O (E i)) : Loc P h m A ρ O (⋃ i, E i) := fun v hv =>
  Kn.congr (Kn.iUnion fun i => hE i v hv) (ae_of_all _ fun ω => by simp only [mem_inter_iff, mem_iUnion]; exact exists_and_left.symm)

omit [MeasurableSpace X] in
theorem Loc.congr {E E' : Set Ω} (hE : Loc P h m A ρ O E) (he : ∀ᵐ ω ∂P, ω ∈ A → (ω ∈ E' ↔ ω ∈ E)) : Loc P h m A ρ O E' := fun v hv =>
  Kn.congr (hE v hv) (he.mono fun ω e => by
    simp only [mem_inter_iff, Saf]
    exact ⟨fun a => ⟨a.1, (e a.1.1).1 a.2⟩, fun a => ⟨a.1, (e a.1.1).2 a.2⟩⟩)

/-- What is needed of the conditional law of the field given `ρ`, for one test `φ`. -/
structure GauAt (P : Measure Ω) (h : Ω → HField) (A : Set Ω) (ρ : Ω → X) (O : X → Set ℂ) (κ : X → Measure Ω) (M V : X → ℝ) (φ : HTest) : Prop where
  given : Given (P.restrict A) ρ id κ
  nullA : NullMeasurableSet A P
  mM : Measurable M
  mV : Measurable V
  opn : ∀ᵐ ω ∂P, ω ∈ A → IsOpen (O (ρ ω)) ∧ O (ρ ω) ⊆ IGBlueprint.H
  safe : ∀ v : HTest, ∃ D : Set X, MeasurableSet D ∧ ∀ᵐ ω ∂P, ω ∈ A → (tsupport (v : ℂ → ℝ) ⊆ O (ρ ω) ↔ ρ ω ∈ D)
  char : ∀ᵐ ω ∂P, ω ∈ A → tsupport (φ : ℂ → ℝ) ⊆ O (ρ ω) → V (ρ ω) = gc (O (ρ ω)) φ φ ∧
    ∫ g, cis (h g φ) ∂κ (ρ ω) = cis (M (ρ ω)) * (Real.exp (-V (ρ ω) / 2) : ℂ)

/-- Integrals of a function of the condition and the variable over events of the condition. -/
theorem given_int2 {Y : Type} [MeasurableSpace Y] [Nonempty Y] {μ : Measure Ω} [IsFiniteMeasure μ] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (hK : Given μ F G K) {f : X × Y → ℂ} (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ 1) {D : Set X} (hD : MeasurableSet D) :
    ∫ ω in F ⁻¹' D, f (F ω, G ω) ∂μ = ∫ ω in F ⁻¹' D, (∫ y, f (F ω, y) ∂K (F ω)) ∂μ := by
  obtain ⟨κ, hκ, hκK, hj⟩ := N1_1.map_pair_eq_compProd hK
  have hF := hK.1
  have hp := hK.1.prodMk hK.2.1
  have hs : MeasurableSet (D ×ˢ (univ : Set Y)) := hD.prod MeasurableSet.univ
  have h1 : ∫ z in D ×ˢ univ, f z ∂(μ.map fun ω => (F ω, G ω)) = ∫ ω in F ⁻¹' D, f (F ω, G ω) ∂μ := by
    refine (setIntegral_map (f := f) hs hf.aestronglyMeasurable hp).trans ?_
    have : (fun ω => (F ω, G ω)) ⁻¹' (D ×ˢ (univ : Set Y)) = F ⁻¹' D := by ext ω; simp
    rw [this]
  have h2 : ∫ ω in F ⁻¹' D, (∫ y, f (F ω, y) ∂K (F ω)) ∂μ = ∫ ω in F ⁻¹' D, (∫ y, f (F ω, y) ∂κ (F ω)) ∂μ :=
    integral_congr_ae (ae_restrict_of_ae ((ae_of_ae_map hF hκK).mono fun ω e => by simp only [e]))
  rw [← h1, h2, hj, Measure.setIntegral_compProd hD MeasurableSet.univ]
  · simp only [Measure.restrict_univ]
    rw [setIntegral_map hD (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).aestronglyMeasurable hF]
  · have : IsFiniteMeasure (μ.map F) := inferInstance
    exact (Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun z => hb z)).integrableOn

variable {κ : X → Measure Ω} {M V : X → ℝ} {φ : HTest}

theorem GauAt.null (G : GauAt P h A ρ O κ M V φ) {D : Set X} (hD : MeasurableSet D) : NullMeasurableSet (ρ ⁻¹' D ∩ A) P ∧
    (P.restrict A).restrict (ρ ⁻¹' D) = P.restrict (A ∩ ρ ⁻¹' D) := by
  have h1 : NullMeasurableSet (ρ ⁻¹' D) (P.restrict A) := G.given.1.nullMeasurableSet_preimage hD
  have h2 : NullMeasurableSet (ρ ⁻¹' D ∩ A) P := by
    obtain ⟨T, hT, he⟩ := h1
    refine (hT.nullMeasurableSet.inter G.nullA).congr ?_
    filter_upwards [(ae_restrict_iff'₀ G.nullA).1 he.mem_iff] with ω a
    exact propext ⟨fun b => ⟨(a b.2).2 b.1, b.2⟩, fun b => ⟨(a b.2).1 b.1, b.2⟩⟩
  refine ⟨h2, ?_⟩
  rw [Measure.restrict_restrict₀ h1, inter_comm]

/-- The integral over an event of the record. -/
theorem GauAt.int [IsProbabilityMeasure P] (G : GauAt P h A ρ O κ M V φ) (hh : Measurable h)
    {D : Set X} (hD : MeasurableSet D) (hDs : ∀ᵐ ω ∂P, ω ∈ A → ρ ω ∈ D → tsupport (φ : ℂ → ℝ) ⊆ O (ρ ω)) :
    ∫ ω in A ∩ ρ ⁻¹' D, cis (h ω φ - M (ρ ω)) ∂P = ∫ ω in A ∩ ρ ⁻¹' D, (Real.exp (-V (ρ ω) / 2) : ℂ) ∂P := by
  have hΩ : Nonempty Ω := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact (IsProbabilityMeasure.ne_zero P) (Measure.eq_zero_of_isEmpty P)
  have hf : Measurable fun z : X × Ω => cis (h z.2 φ - M z.1) :=
    measurable_cis.comp ((((LQGMetric.measurable_distOn_apply φ).comp hh).comp measurable_snd).sub (G.mM.comp measurable_fst))
  have h1 := given_int2 G.given hf (fun _ => (norm_cis _).le) hD
  rw [(G.null hD).2] at h1
  refine h1.trans (integral_congr_ae ?_)
  have h2 := (G.null hD).1
  rw [inter_comm] at h2
  refine (ae_restrict_iff'₀ h2).2 ?_
  filter_upwards [G.char, hDs] with ω a1 a2 hω
  obtain ⟨-, a3⟩ := a1 hω.1 (a2 hω.1 hω.2)
  show ∫ y, cis (h y φ - M (ρ ω)) ∂κ (ρ ω) = _
  have e : ∀ y, cis (h y φ - M (ρ ω)) = cis (h y φ) * cis (-M (ρ ω)) := fun y => by rw [← cis_add, sub_eq_add_neg]
  simp only [e]
  rw [integral_mul_const, a3, mul_right_comm, ← cis_add, add_neg_cancel, cis_zero, one_mul]

/-- **Events which are known from the remainders do not change the conditional law.** -/
theorem star [IsProbabilityMeasure P] (F : Fr P h m) (G : GauAt P h A ρ O κ M V φ)
    (hL : ∀ D : Set X, MeasurableSet D → Loc P h m A ρ O (ρ ⁻¹' D)) {E : Set Ω} (hE : Loc P h m A ρ O E) (hEn : NullMeasurableSet E P) :
    ∫ ω in Saf A ρ O φ ∩ E, cis (h ω φ) ∂P = ∫ ω in Saf A ρ O φ ∩ E, cis (M (ρ ω)) * (Real.exp (-V (ρ ω) / 2) : ℂ) ∂P := by
  obtain ⟨Dφ, hDφ, hDφe⟩ := G.safe φ
  have hSn : NullMeasurableSet (Saf A ρ O φ) P := by
    have h1 := (G.null hDφ).1
    rw [inter_comm] at h1
    refine h1.congr ?_
    filter_upwards [hDφe] with ω a
    exact propext ⟨fun b => ⟨b.1, (a b.1).2 b.2⟩, fun b => ⟨b.1, (a b.1).1 b.2⟩⟩
  by_cases hφ : φ = 0
  · refine integral_congr_ae ((ae_restrict_iff'₀ (hSn.inter hEn)).2 ?_)
    filter_upwards [G.char, G.given.2.2.2.1 |> fun hp => (ae_restrict_iff'₀ G.nullA).1 (ae_of_ae_map G.given.1 hp)] with ω a a' hω
    have hp := a' hω.1.1
    obtain ⟨-, a2⟩ := a hω.1.1 hω.1.2
    rw [← a2, hφ]
    have e : ∀ ω, cis (h ω (0 : HTest)) = 1 := fun ω => by rw [map_zero, cis_zero]
    simp only [e]
    simp
  · have hOne : ∀ ω, tsupport (φ : ℂ → ℝ) ⊆ O (ρ ω) → (O (ρ ω)).Nonempty := fun ω hω => by
      by_contra hne
      rw [not_nonempty_iff_eq_empty.1 hne] at hω
      exact hφ (DFunLike.ext _ _ fun z => image_eq_zero_of_notMem_tsupport fun hz => hω hz)
    have key : ∀ ε : ℝ, 0 < ε → ‖∫ ω in Saf A ρ O φ ∩ E, cis (h ω φ) ∂P -
        ∫ ω in Saf A ρ O φ ∩ E, cis (M (ρ ω)) * (Real.exp (-V (ρ ω) / 2) : ℂ) ∂P‖ ≤ √ε + ε / 2 := by
      intro ε hε
      obtain ⟨v, hv, hvO⟩ := unit_sup φ hε
      choose Dv hDv hDve using fun k => G.safe (v k)
      let D' : ℕ → Set X := fun k => Dφ ∩ Dv k ∩ {x | (∫ z, v k z * φ z) ^ 2 ≤ V x ∧ V x ≤ (∫ z, v k z * φ z) ^ 2 + ε}
      have hD' : ∀ k, MeasurableSet (D' k) := fun k => (hDφ.inter (hDv k)).inter
        ((measurableSet_le measurable_const G.mV).inter (measurableSet_le G.mV measurable_const))
      let D : ℕ → Set X := disjointed D'
      have hD : ∀ k, MeasurableSet (D k) := fun k => MeasurableSet.disjointed hD' k
      have hDD : ∀ k, D k ⊆ D' k := fun k => disjointed_subset D' k
      let S : ℕ → Set Ω := fun k => A ∩ ρ ⁻¹' D k
      have hSm : ∀ k, NullMeasurableSet (S k) P := fun k => by
        have h1 := (G.null (hD k)).1
        rwa [inter_comm] at h1
      have hSd : Pairwise (Function.onFun Disjoint S) := fun i j hij => disjoint_left.2 fun ω a b =>
        disjoint_left.1 (disjoint_disjointed D' hij) a.2 b.2
      have hvs : ∀ k, tsupport (v k : ℂ → ℝ) ⊆ IGBlueprint.H := fun k => N2_2Integrand.tsupport_test _
      have hSU : ∀ᵐ ω ∂P, ω ∈ Saf A ρ O φ ↔ ω ∈ ⋃ k, S k := by
        filter_upwards [hDφe, ae_all_iff.2 hDve, G.opn, G.char] with ω a1 a2 a3 a4
        constructor
        · rintro ⟨b1, b2⟩
          obtain ⟨k, c1, c2, c3⟩ := hvO _ (a3 b1).1 (a3 b1).2 (hOne ω b2)
          have hm : ρ ω ∈ ⋃ k, D' k := mem_iUnion.2 ⟨k, ⟨(a1 b1).1 b2, (a2 k b1).1 c1⟩, by
            rw [mem_ofPred_eq, (a4 b1 b2).1]; exact ⟨c2, c3⟩⟩
          rw [← iUnion_disjointed] at hm
          obtain ⟨j, hj⟩ := mem_iUnion.1 hm
          exact mem_iUnion.2 ⟨j, b1, hj⟩
        · intro b
          obtain ⟨k, b1, b2⟩ := mem_iUnion.1 b
          exact ⟨b1, (a1 b1).2 (hDD k b2).1.1⟩
      have hsaf : ∀ k, ∀ B : Set X, B ⊆ D k → MeasurableSet B → ∀ᵐ ω ∂P, ω ∈ A ∩ ρ ⁻¹' B ↔ ω ∈ Saf A ρ O (v k) ∩ ρ ⁻¹' B := fun k B hB _ => by
        filter_upwards [hDve k] with ω a
        exact ⟨fun b => ⟨⟨b.1, (a b.1).2 (hDD k (hB b.2)).1.2⟩, b.2⟩, fun b => ⟨b.1.1, b.2⟩⟩
      have hSk : ∀ k, ∀ B : Set X, B ⊆ D k → MeasurableSet B → Known P (observed (Rm (v k) m h)) (A ∩ ρ ⁻¹' B) := fun k B hB hBm =>
        Kn.congr (hL B hBm (v k) (hv k)) (hsaf k B hB hBm)
      have hTk : ∀ k, Known P (observed (Rm (v k) m h)) (S k ∩ E) := fun k =>
        Kn.congr ((hL (D k) (hD k)).inter hE (v k) (hv k)) (by
          filter_upwards [hsaf k (D k) subset_rfl (hD k)] with ω a
          show ω ∈ S k ∧ ω ∈ E ↔ ω ∈ Saf A ρ O (v k) ∧ (ω ∈ ρ ⁻¹' D k ∧ ω ∈ E)
          rw [show ω ∈ S k ↔ _ from a, mem_inter_iff, and_assoc])
      have one_k : ∀ k, ‖∫ ω in S k ∩ E, cis (h ω φ) ∂P - ∫ ω in S k ∩ E, cis (M (ρ ω)) * (Real.exp (-V (ρ ω) / 2) : ℂ) ∂P‖ ≤
          (√ε + ε / 2) * P.real (S k) := by
        intro k
        obtain ⟨M', hM', hMe⟩ := fun_of_known (P := P) (R := Rm (v k) m h) (f := fun ω => M (ρ ω)) (S := S k) fun q => by
          have h1 := hSk k (D k ∩ {x | M x < q}) inter_subset_left ((hD k).inter (measurableSet_lt G.mM measurable_const))
          exact Kn.congr h1 (ae_of_all _ fun ω => ⟨fun b => ⟨b.1.1, b.1.2, b.2⟩, fun b => ⟨⟨b.1, b.2.1⟩, b.2.2⟩⟩)
        refine core F (hv k) (hvs k) φ (hSk k (D k) subset_rfl (hD k)) (hTk k) inter_subset_left hM' hMe
          (V := fun ω => V (ρ ω)) ?_ hε (ae_of_all _ fun ω hω => (hDD k hω.2).2) ?_
        · rw [← (G.null (hD k)).2]
          exact (G.mV.comp_aemeasurable G.given.1).restrict
        · exact G.int F.meas (hD k) (by filter_upwards [hDφe] with ω a b1 b2 using (a b1).2 (hDD k b2).1.1)
      have hU : (Saf A ρ O φ ∩ E : Set Ω) =ᵐ[P] ⋃ k, S k ∩ E := by
        filter_upwards [hSU] with ω a
        rw [← iUnion_inter]
        exact propext (and_congr a Iff.rfl)
      have hTm : ∀ k, NullMeasurableSet (S k ∩ E) P := fun k => (hSm k).inter hEn
      have hTd : Pairwise (Function.onFun (AEDisjoint P) fun k => S k ∩ E) := fun i j hij =>
        ((hSd hij).mono inter_subset_left inter_subset_left).aedisjoint
      have hφm : Measurable fun ω => h ω φ := (LQGMetric.measurable_distOn_apply φ).comp F.meas
      have hi1 : IntegrableOn (fun ω => cis (h ω φ)) (⋃ k, S k ∩ E) P :=
        Integrable.of_bound (measurable_cis.comp hφm).aestronglyMeasurable 1 (ae_of_all _ fun ω => (norm_cis _).le)
      have hAle : P.restrict (⋃ k, S k ∩ E) ≤ P.restrict A := Measure.restrict_mono (iUnion_subset fun k ω a => a.1.1) le_rfl
      have hρA : AEMeasurable ρ (P.restrict (⋃ k, S k ∩ E)) := G.given.1.mono_measure hAle
      have hi2 : IntegrableOn (fun ω => cis (M (ρ ω)) * (Real.exp (-V (ρ ω) / 2) : ℂ)) (⋃ k, S k ∩ E) P := by
        refine Integrable.of_bound (((measurable_cis.comp G.mM).comp_aemeasurable hρA).mul
          (Complex.measurable_ofReal.comp_aemeasurable (((G.mV.comp_aemeasurable hρA).neg.div_const _).exp))).aestronglyMeasurable 1 ?_
        refine (ae_restrict_iff'₀ (NullMeasurableSet.iUnion hTm)).2 (ae_of_all _ fun ω hω => ?_)
        obtain ⟨k, hk⟩ := mem_iUnion.1 hω
        rw [norm_mul, norm_cis, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have h0 : 0 ≤ V (ρ ω) := (sq_nonneg _).trans (hDD k hk.1.2).2.1
        exact Real.exp_le_one_iff.2 (by linarith)
      have s1 := hasSum_integral_iUnion_ae hTm hTd hi1
      have s2 := hasSum_integral_iUnion_ae hTm hTd hi2
      have s3 := s1.sub s2
      rw [setIntegral_congr_set hU, setIntegral_congr_set hU, ← s3.tsum_eq]
      have hsm : HasSum (fun k => P.real (S k)) (P.real (⋃ k, S k)) := by
        have h1 := measure_iUnion₀ (μ := P) (fun i j hij => (hSd hij).aedisjoint) hSm
        have h2 : ∀ k, P (S k) ≠ ⊤ := fun k => measure_ne_top _ _
        have h3 := ENNReal.summable_toReal (f := fun k => P (S k)) (by rw [← h1]; exact measure_ne_top _ _)
        have h4 := h3.hasSum
        rwa [← ENNReal.tsum_toReal_eq h2, ← h1] at h4
      refine (tsum_of_norm_bounded (hsm.mul_left (√ε + ε / 2)) one_k).trans ?_
      have h5 : P.real (⋃ k, S k) ≤ 1 := measureReal_le_one
      have h6 : 0 ≤ √ε + ε / 2 := by positivity
      nlinarith
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    have h1 : Tendsto (fun ε : ℝ => √ε + ε / 2) (𝓝[>] 0) (𝓝 (√0 + 0 / 2)) :=
      (((Real.continuous_sqrt.tendsto 0).add ((continuous_id.div_const 2).tendsto 0)).mono_left nhdsWithin_le_nhds)
    rw [Real.sqrt_zero, zero_div, add_zero] at h1
    exact ge_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun ε hε => key ε hε)

end IGBlueprint.Lib.N47_4Fin
