import IGBlueprint.Lib.N78_MueTxt
import IGBlueprint.Lib.N78_MhsBnk

/-!
# Node 78.1, `pair_agree_boundary`: `BareStep` from the held path and the runs

A moving path which contains a segment of the bank has all its rational heights on the held path or its shift (`flowPart_misses_bank'`), so the held path
contains a segment too, and the two share an arc: `ordered` excludes this. What is left is the held path (`HeldBareStep`)
and that each path has a run in the chambers of the other (`RunStep`).
-/

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mue

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mhd

/-- No segment of the bank lies in `A`. -/
def NoBank (A : Curve) : Prop := ∀ y₁ y₂ : ℝ, y₁ < y₂ → ∃ y ∈ Ioo y₁ y₂, pt ((y : ℂ) * Complex.I) ∉ A.trace

theorem bare_iff {X : DirectedPair} : Bare X ↔ NoBank X.1 ∧ NoBank X.2 :=
  ⟨fun h => ⟨h false, h true⟩, fun h i => by cases i; exacts [h.1, h.2]⟩

/-- **The held path** has almost surely no segment of the bank. -/
def HeldBareStep : Prop :=
  ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) (ρ : Measure Seen)
    (κ : AnnularCut × Curve → Measure Curve) (hML : MovingLaw p (S.R δ u D) j ρ κ),
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) → z.1.marked ∧ NoBank z.2.2

/-- **Each path has almost surely a run in the chambers of the other one.** For `i = j` this is the law of the pieces (`FlowPart`); for the other order the
held path is read in the chambers of the moving one, and the moving law of the other order (on the tests) is needed. -/
def RunStep : Prop :=
  ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) (ρ : Measure Seen)
    (κ : AnnularCut × Curve → Measure Curve) (hML : MovingLaw p (S.R δ u D) j ρ κ),
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
    ∀ᵐ B ∂κ (z.1, z.2.2), ∀ i : Bool, Runs p z.1 (pairAt j z.2.2 B) i

variable {I : AnnularCut} {A B : Curve} {second : Bool}

open IGBlueprint.Lib.N79_1Cross (ext)

theorem bank_closed (A : Curve) (n : ℤ) : IsClosed {y : ℝ | pt (deck n ((y : ℂ) * Complex.I)) ∈ A.trace} := by
  have h : IsClosed A.trace := N9_8.isClosed_trace A
  exact h.preimage (OnePoint.continuous_coe.comp (by unfold deck; fun_prop))

/-- A proper line which contains a segment of the bank runs along it for a whole interval of times. -/
theorem run_of_segment {f g : ℝ → ℂ} (hf : N29_1.ProperLine f) {y₁ y₂ : ℝ} (h : y₁ < y₂) (hF : ∀ y ∈ Icc y₁ y₂, (y : ℂ) * Complex.I ∈ range f)
    (hG : ∀ y ∈ Icc y₁ y₂, (y : ℂ) * Complex.I ∈ range g) : ∃ s u, s < u ∧ f '' Icc s u ⊆ range g := by
  have hF' : ∀ y ∈ Icc y₁ y₂, ∃ t, f t = (y : ℂ) * Complex.I := hF
  choose! κ hκ using hF'
  have κc : ContinuousOn κ (Icc y₁ y₂) := by
    rw [(N77_4.proper_embedding hf).isInducing.continuousOn_iff]
    exact ContinuousOn.congr (f := fun y : ℝ => (y : ℂ) * Complex.I) (by fun_prop) fun y hy => hκ y hy
  have l1 := left_mem_Icc.2 h.le
  have l2 := right_mem_Icc.2 h.le
  have ne : κ y₁ ≠ κ y₂ := fun e => by
    have e1 := (hκ y₁ l1).symm.trans ((congrArg f e).trans (hκ y₂ l2))
    have e2 := congrArg Complex.im e1
    simp at e2
    exact h.ne e2
  have im : uIcc (κ y₁) (κ y₂) ⊆ κ '' Icc y₁ y₂ := by
    have := intermediate_value_uIcc (f := κ) (by rwa [uIcc_of_le h.le] : ContinuousOn κ (uIcc y₁ y₂))
    rwa [uIcc_of_le h.le] at this
  refine ⟨min (κ y₁) (κ y₂), max (κ y₁) (κ y₂), min_lt_max.2 ne, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨y, hy, rfl⟩ := im ht
  rw [hκ y hy]; exact hG y hy

/-- Two members of an ordered pair have no common segment of the bank, nor the second one and the first one moved up by one turn. -/
theorem no_common {X : DirectedPair} (hI : I.marked) (o : I.ordered X) {n : ℤ} (hn : n = 0 ∨ n = 1) {y₁ y₂ : ℝ} (h : y₁ < y₂)
    (hB : ∀ y ∈ Icc y₁ y₂, pt ((y : ℂ) * Complex.I) ∈ X.2.trace) (hA : ∀ y ∈ Icc y₁ y₂, pt (deck (-n) ((y : ℂ) * Complex.I)) ∈ X.1.trace) :
    False := by
  obtain ⟨Y₁, Y₂, R⟩ := rank_of hI o
  have m1 : ∀ y ∈ Icc y₁ y₂, (y : ℂ) * Complex.I ∈ range (ext X.2) := fun y hy => R.two.range_iff.2 (Or.inr (Or.inl (hB y hy)))
  have m2 : ∀ y ∈ Icc y₁ y₂, (y : ℂ) * Complex.I ∈ range (deck n ∘ ext X.1) := fun y hy => by
    obtain ⟨t, ht⟩ := R.one.range_iff.2 (Or.inr (Or.inl (hA y hy)))
    refine ⟨t, ?_⟩
    show deck n (ext X.1 t) = _
    rw [ht]; simp only [deck]; push_cast; ring
  have pa := R.one.proper
  have pb := R.two.proper
  obtain ⟨-, -, n1, n2⟩ := o.2.2 0
  have ep : ∀ (B : Curve) (k : ℤ), ((I.extendedLine B).translate k).pos = deck k ∘ ext B := fun B k => rfl
  have e0 : ∀ B : Curve, deck 0 ∘ ext B = ext B := fun B => by funext t; simp [deck]
  rcases hn with rfl | rfl
  · obtain ⟨s, u, hsu, H⟩ := run_of_segment pa h (by simpa only [e0] using m2) m1
    refine n1 (N77_4.sharedAny_of_shares ?_ ?_ rfl rfl ⟨s, u, hsu, ?_⟩)
    · rw [ep, e0]; exact pa
    · rw [ep, e0]; exact pb
    · rw [ep, ep, e0, e0]; exact H
  · obtain ⟨s, u, hsu, H⟩ := run_of_segment pb h m1 m2
    refine n2 (N77_4.sharedAny_of_shares ?_ ?_ rfl rfl ⟨s, u, hsu, ?_⟩)
    · rw [ep, e0]; exact pb
    · rw [ep]; exact N29_2.properLine_deck pa _
    · rw [ep, ep, e0]; exact H

/-- An interval covered by two closed sets has a smaller one in one of them. -/
theorem half_in {F G : Set ℝ} (hF : IsClosed F) {a b : ℝ} (h : a < b) (hc : Icc a b ⊆ F ∪ G) :
    ∃ c d, c < d ∧ Icc c d ⊆ Icc a b ∧ (Icc c d ⊆ F ∨ Icc c d ⊆ G) := by
  by_cases h1 : Icc a b ⊆ F
  · exact ⟨a, b, h, Subset.rfl, Or.inl h1⟩
  have h2 : ¬ Ioo a b ⊆ F := fun h2 => h1 (by
    have := closure_mono h2
    rwa [closure_Ioo h.ne, hF.closure_eq] at this)
  obtain ⟨y, hy, hyF⟩ := Set.not_subset.1 h2
  have h3 : Ioo a b ∩ Fᶜ ∈ 𝓝 y := inter_mem (Ioo_mem_nhds hy.1 hy.2) (hF.isOpen_compl.mem_nhds hyF)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h3
  have sub : Icc y (y + ε / 2) ⊆ Ioo a b ∩ Fᶜ := fun x hx => hb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2])
  exact ⟨y, y + ε / 2, by linarith, fun x hx => Ioo_subset_Icc_self (sub hx).1, Or.inr fun x hx =>
    (hc (Ioo_subset_Icc_self (sub hx).1)).resolve_left (sub hx).2⟩

/-- **The moving path contains no segment of the bank**, almost surely, whatever the held path is. -/
theorem moving_noBank {p : PairParameters} (hp : p.good) (hI : I.marked) (second : Bool) (ν : Measure Curve) [IsProbabilityMeasure ν]
    (h : FlowPart I p A second ν) : ∀ᵐ B ∂ν, NoBank B := by
  have ho := h.2.2.2
  obtain ⟨B₀, o₀⟩ := ho.exists
  have hA : HeldPath I A second := ⟨B₀, o₀⟩
  have key := E3.flowPart_misses_bank' p hp I hI second A hA ν h
  have h1 : ∀ᵐ B ∂ν, ∀ y : ℚ, pt (((y : ℝ) : ℂ) * Complex.I) ≠ I.start second → pt (((y : ℝ) : ℂ) * Complex.I) ∈ B.trace →
      pt (deck 0 (((y : ℝ) : ℂ) * Complex.I)) ∈ A.trace ∨ second = true ∧ pt (deck (-1) (((y : ℝ) : ℂ) * Complex.I)) ∈ A.trace := by
    refine ae_all_iff.2 fun y => ?_
    by_cases hy : pt (((y : ℝ) : ℂ) * Complex.I) = I.start second
    · exact Eventually.of_forall fun B h => absurd hy h
    filter_upwards [key (((y : ℝ) : ℂ) * Complex.I) (by simp) hy] with B hB
    intro _ hm
    have d0 : deck 0 (((y : ℝ) : ℂ) * Complex.I) = ((y : ℝ) : ℂ) * Complex.I := by simp [deck]
    rw [d0]
    rcases hB hm with h | ⟨hs, -, h | h⟩
    · exact Or.inl h.1
    · exact Or.inl h
    · refine Or.inr ⟨hs, ?_⟩
      subst hs
      convert h using 2; simp only [deck]; push_cast; simp; ring
  filter_upwards [h1, ho] with B hB o
  intro y₁ y₂ h12
  by_contra hno
  push Not at hno
  set st : ℝ := if second then I.force else I.driver with hst
  -- an interval without the start
  obtain ⟨a, b, hab, hsub⟩ : ∃ a b : ℝ, a < b ∧ Icc a b ⊆ Ioo y₁ y₂ \ {st} := by
    have hinf : (Ioo y₁ y₂ \ {st}).Nonempty := ((Set.Ioo_infinite h12).sdiff (Set.finite_singleton st)).nonempty
    obtain ⟨y, hy⟩ := hinf
    have hop : IsOpen (Ioo y₁ y₂ \ {st}) := isOpen_Ioo.sdiff isClosed_singleton
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hop y hy
    exact ⟨y, y + ε / 2, by linarith, fun x hx => hb (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2])⟩
  have cl0 := bank_closed A 0
  have cl1 := bank_closed A (-1)
  have fin : ∀ F : Set ℝ, IsClosed F → (∀ y : ℚ, (y : ℝ) ∈ Icc a b → (y : ℝ) ∈ F) → Icc a b ⊆ F := fun F hF h => by
    have h2 : Ioo a b ⊆ closure (Ioo a b ∩ range ((↑) : ℚ → ℝ)) := (Rat.isDenseEmbedding_coe_real.dense.open_subset_closure_inter isOpen_Ioo)
    have h3 : Ioo a b ∩ range ((↑) : ℚ → ℝ) ⊆ F := by rintro _ ⟨h4, q, rfl⟩; exact h q (Ioo_subset_Icc_self h4)
    have h4 := closure_mono (h2.trans (closure_mono h3))
    rwa [closure_Ioo hab.ne, closure_closure, hF.closure_eq] at h4
  have inB : ∀ y ∈ Icc a b, pt ((y : ℂ) * Complex.I) ∈ B.trace := fun y hy => hno y (hsub hy).1
  have ns : ∀ y ∈ Icc a b, pt ((y : ℂ) * Complex.I) ≠ I.start second := fun y hy h => (hsub hy).2 (by
    have h2 := congrArg Complex.im (N79_1RulHld.pt_emb.injective h)
    rw [mem_singleton_iff, hst]
    cases second <;> simpa using h2)
  cases second
  · have hall : Icc a b ⊆ {y : ℝ | pt (deck 0 ((y : ℂ) * Complex.I)) ∈ A.trace} := fin _ cl0 fun y hy => by
      rcases hB y (ns y hy) (inB y hy) with h | ⟨h, -⟩
      · exact h
      · exact absurd h (by simp)
    exact no_common (X := (B, A)) hI o (Or.inl rfl) hab (fun y hy => by simpa [deck] using hall hy) fun y hy => by simpa [deck] using inB y hy
  · have hall := fin _ (cl0.union cl1) fun y hy => (hB y (ns y hy) (inB y hy)).imp id And.right
    obtain ⟨c, d, hcd, hs, h | h⟩ := half_in cl0 hab hall
    · exact no_common (X := (A, B)) hI o (Or.inl rfl) hcd (fun y hy => inB y (hs hy)) fun y hy => by simpa using h hy
    · exact no_common (X := (A, B)) hI o (Or.inr rfl) hcd (fun y hy => inB y (hs hy)) fun y hy => h hy

/-- **`BareStep`** from the held path and the runs. -/
theorem bareStep_of (h : HeldBareStep) (h' : RunStep) : BareStep := by
  intro p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML
  have h1 := h p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML
  have h3 := h' p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML
  have hf : Measurable fun z : Seen => (z.1, z.2.2) := measurable_fst.prodMk measurable_snd.snd
  have h2 := ae_of_ae_map hf.aemeasurable hML.2.2.2.2
  filter_upwards [h1, h2, h3] with z a1 a2 a3 hpos
  obtain ⟨hI, hA⟩ := a1 hpos
  have hF := a2 hpos
  have : IsProbabilityMeasure (κ (z.1, z.2.2)) := hML.2.1 _
  filter_upwards [moving_noBank hp hI (!j) _ hF, hF.2.2.2, a3 hpos] with B hB o hr
  refine ⟨hI, ?_, ?_, hr⟩
  · cases j <;> exact o
  · rw [bare_iff]
    cases j
    · exact ⟨hA, hB⟩
    · exact ⟨hB, hA⟩

end IGBlueprint.Lib.N78_Mue
