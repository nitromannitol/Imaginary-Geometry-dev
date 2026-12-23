import IGBlueprint.Lib.N44_2FinObs
import IGBlueprint.Lib.N40_4FinLoc
import IGBlueprint.Lib.N26_1FinShift

/-!
# Node 66.3: observed times from codes

`lab_code`: let `c i` be codes, of which the earlier ones are read from the later ones. If on a set `S` of full measure the event `E i`, the time `T i`
and the path up to it are determined by the code `c i`, then they are observed times (`Lab` of node 44.2) for what is read from the codes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N44_2Fin (Lab gp gp_of gp_mem)
open IGBlueprint.Lib.N40_4Fin (Rdb rd_of_det)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- An indicator of a function which is read on the set. -/
theorem ind_rdb {m : MeasurableSpace Ω} {A : Type} [MeasurableSpace A] [Zero A] {E : Set Ω} {R : Ω → A} (h : Rdb m E R) : Measurable[m] (E.indicator R) := by
  intro B hB
  have e : E.indicator R ⁻¹' B = (E ∩ R ⁻¹' B) ∪ (Eᶜ ∩ {_ω | (0 : A) ∈ B}) := by
    ext ω
    by_cases hω : ω ∈ E
    · simp [hω]
    · simp [hω]
  rw [e]
  exact @MeasurableSet.union _ m _ _ (h B hB) (@MeasurableSet.inter _ m _ _ (@MeasurableSet.compl _ _ m h.ev) (@MeasurableSet.const _ m _))

theorem gp_meas {X : Type} [MeasurableSpace X] {c : Ω → X} {S : Set Ω} (hS : MeasurableSet S) (hS0 : P Sᶜ = 0) (ω₀ : Ω) :
    @Measurable _ _ (readSigma P c) (readSigma P c) (gp S ω₀) := by
  have h1 : MeasurableSet[readSigma P c] S := by
    have := @MeasurableSet.compl _ _ (readSigma P c) (N42_1Fin.readSigma_null (F := c) Sᶜ hS.compl hS0)
    rwa [compl_compl] at this
  intro A hA
  have e : gp S ω₀ ⁻¹' A = (A ∩ S) ∪ (Sᶜ ∩ {_ω | ω₀ ∈ A}) := by
    ext ω
    by_cases h : ω ∈ S
    · simp [gp, h]
    · simp [gp, h]
  rw [e]
  exact @MeasurableSet.union _ (readSigma P c) _ _ (@MeasurableSet.inter _ (readSigma P c) _ _ hA h1)
    (@MeasurableSet.inter _ (readSigma P c) _ _ (@MeasurableSet.compl _ _ (readSigma P c) h1) (@MeasurableSet.const _ (readSigma P c) _))

section
variable {Y : Type} [MeasurableSpace Y] {c : ℕ → Ω → Y} {s : ℕ → ℝ≥0} {S : Set Ω} {E : ℕ → Set Ω} {T : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath} {ω₀ : Ω}

/-- What is determined by the codes. -/
structure Obs (P : Measure Ω) (c : ℕ → Ω → Y) (s : ℕ → ℝ≥0) (S : Set Ω) (E : ℕ → Set Ω) (T : ℕ → Ω → ℝ≥0) (X : Ω → HalfPath) : Prop where
  code : ∀ i, Measurable (c i)
  inj : Function.Injective s
  nest : ∀ i j, s i < s j → ∃ f : Y → Y, Measurable f ∧ ∀ᵐ ω ∂P, f (c j ω) = c i ω
  good : MeasurableSet S
  full : P Sᶜ = 0
  ev : ∀ i, MeasurableSet (E i)
  time : ∀ i, Measurable ((E i).indicator (T i))
  path : ∀ i t, Measurable ((E i).indicator fun ω => (X ω).η (min t (T i ω)))
  det : ∀ i, ∀ ω ∈ S, ∀ ω' ∈ S, ω ∈ E i → c i ω = c i ω' → ω' ∈ E i ∧ T i ω = T i ω' ∧ ∀ t ≤ T i ω, (X ω).η t = (X ω').η t
  ord : ∀ ω ∈ S, ∀ i j, ω ∈ E i → ω ∈ E j → s i < s j → T i ω < T j ω
  dense : ∀ ω ∈ S, ∀ a b : ℝ≥0, a < b → ∃ i, ω ∈ E i ∧ a < T i ω ∧ T i ω < b
  val : ∀ ω ∈ S, (X ω).valid

variable [IsFiniteMeasure P] [StandardBorelSpace Ω] [StandardBorelSpace Y] (h : Obs P c s S E T X)
include h

theorem Obs.ae : ∀ᵐ ω ∂P, ω ∈ S := ae_iff.2 h.full

/-- A measurable function which is determined by the code is read from it. -/
theorem Obs.rd (i : ℕ) {A : Type} [MeasurableSpace A] {D : Set Ω} (hD : MeasurableSet D) {R : Ω → A} (hR : Measurable R) {q : Ω → Prop} (hq : ∀ᵐ ω ∂P, q ω)
    (hd : ∀ ω ∈ S, ∀ ω' ∈ S, q ω → q ω' → ω ∈ D → c i ω = c i ω' → ω' ∈ D ∧ R ω = R ω') : Rdb (readSigma P (c i)) D R :=
  rd_of_det (h.code i) hR hD (q := fun ω => ω ∈ S ∧ q ω) (by filter_upwards [h.ae, hq] with ω a b using ⟨a, b⟩)
    fun ω ω' a b => hd ω a.1 ω' b.1 a.2 b.2

theorem Obs.here (i : ℕ) : MeasurableSet[readSigma P (c i)] (E i) :=
  (h.rd i (h.ev i) (R := fun _ => (0:ℝ)) measurable_const (q := fun _ => True) (ae_of_all _ fun _ => trivial)
    fun ω a ω' b _ _ c' d => ⟨(h.det i ω a ω' b c' d).1, rfl⟩).ev

theorem Obs.rt (i : ℕ) : Measurable[readSigma P (c i)] ((E i).indicator (T i)) := by
  have := ind_rdb (h.rd i (h.ev i) (h.time i) (q := fun _ => True) (ae_of_all _ fun _ => trivial) fun ω a ω' b _ _ c' d => by
    obtain ⟨h1, h2, -⟩ := h.det i ω a ω' b c' d
    exact ⟨h1, by rw [indicator_of_mem c', indicator_of_mem h1, h2]⟩)
  rwa [indicator_indicator, inter_self] at this

theorem Obs.rp (i : ℕ) (t : ℝ≥0) : Measurable[readSigma P (c i)] ((E i).indicator fun ω => (X ω).η (min t (T i ω))) := by
  have := ind_rdb (h.rd i (h.ev i) (h.path i t) (q := fun _ => True) (ae_of_all _ fun _ => trivial) fun ω a ω' b _ _ c' d => by
    obtain ⟨h1, h2, h3⟩ := h.det i ω a ω' b c' d
    exact ⟨h1, by rw [indicator_of_mem c', indicator_of_mem h1, ← h2]; exact h3 _ (min_le_right _ _)⟩)
  rwa [indicator_indicator, inter_self] at this

/-- **Codes give observed times.** -/
theorem Obs.lab (h0 : ω₀ ∈ S) : Lab P (fun i => readSigma P (c i)) (fun i => gp S ω₀ ⁻¹' E i) (fun i ω => (E i).indicator (T i) (gp S ω₀ ω))
    (fun ω => X (gp S ω₀ ω)) := by
  have hg : ∀ i, @Measurable _ _ (readSigma P (c i)) (readSigma P (c i)) (gp S ω₀) := fun i => gp_meas h.good h.full ω₀
  have hm := gp_mem h0
  have ind : ∀ i ω, gp S ω₀ ω ∈ E i → (E i).indicator (T i) (gp S ω₀ ω) = T i (gp S ω₀ ω) := fun i ω h => indicator_of_mem h _
  have hB : ∀ i, MeasurableSet[readSigma P (c i)] (gp S ω₀ ⁻¹' E i) := fun i => hg i (h.here i)
  have hT : ∀ i, Measurable[readSigma P (c i)] fun ω => (E i).indicator (T i) (gp S ω₀ ω) := fun i => @Measurable.comp _ _ _ (readSigma P (c i)) (readSigma P (c i)) _ _ _ (h.rt i) (hg i)
  refine ⟨fun i => N42_1Fin.readSigma_le _, fun i s hs h => N42_1Fin.readSigma_null s hs h, hB, hT, fun i t => ?_, fun i j A hA => ?_, fun ω i j hi hj e => ?_,
    fun ω a b hab => ?_, fun ω => h.val _ (hm ω)⟩
  · have := @Measurable.comp _ _ _ (readSigma P (c i)) (readSigma P (c i)) _ _ _ (h.rp i t) (hg i)
    convert this using 1
    funext ω
    by_cases hω : gp S ω₀ ω ∈ E i
    · rw [indicator_of_mem (show ω ∈ gp S ω₀ ⁻¹' E i from hω)]
      show (X (gp S ω₀ ω)).η (min t ((E i).indicator (T i) (gp S ω₀ ω))) = _
      rw [ind i ω hω]
      exact (indicator_of_mem (f := fun ω => (X ω).η (min t (T i ω))) hω).symm
    · rw [indicator_of_notMem (show ω ∉ gp S ω₀ ⁻¹' E i from hω)]
      exact (indicator_of_notMem (f := fun ω => (X ω).η (min t (T i ω))) hω).symm
  · rcases lt_or_ge (s i) (s j) with hs | hs
    · obtain ⟨f, hf, hf'⟩ := h.nest i j hs
      have hle : readSigma P (c i) ≤ readSigma P (c j) := N26_1Fin.readSigma_mono hf hf'
      have e : A ∩ (gp S ω₀ ⁻¹' E i) ∩ ((gp S ω₀ ⁻¹' E j) ∩ {ω | (E i).indicator (T i) (gp S ω₀ ω) < (E j).indicator (T j) (gp S ω₀ ω)}) =
          A ∩ (gp S ω₀ ⁻¹' E i) ∩ (gp S ω₀ ⁻¹' E j) := by
        ext ω
        refine and_congr_right fun h1 => ⟨fun h2 => h2.1, fun h2 => ⟨h2, ?_⟩⟩
        show (E i).indicator (T i) (gp S ω₀ ω) < (E j).indicator (T j) (gp S ω₀ ω)
        rw [ind i ω h1.2, ind j ω h2]
        exact h.ord _ (hm ω) i j h1.2 h2 hs
      rw [e]
      exact @MeasurableSet.inter _ (readSigma P (c j)) _ _ (@MeasurableSet.inter _ (readSigma P (c j)) _ _ (hle _ hA) (hle _ (hB i))) (hB j)
    · have e : A ∩ (gp S ω₀ ⁻¹' E i) ∩ ((gp S ω₀ ⁻¹' E j) ∩ {ω | (E i).indicator (T i) (gp S ω₀ ω) < (E j).indicator (T j) (gp S ω₀ ω)}) = ∅ := by
        refine eq_empty_of_forall_notMem fun ω ⟨h1, h2, h3⟩ => ?_
        replace h3 : (E i).indicator (T i) (gp S ω₀ ω) < (E j).indicator (T j) (gp S ω₀ ω) := h3
        rw [ind i ω h1.2, ind j ω h2] at h3
        rcases hs.lt_or_eq with hs | hs
        · exact lt_asymm h3 (h.ord _ (hm ω) j i h2 h1.2 hs)
        · have := h.inj hs; subst this; exact lt_irrefl _ h3
      rw [e]; exact @MeasurableSet.empty _ (readSigma P (c j))
  · replace e : (E i).indicator (T i) (gp S ω₀ ω) = (E j).indicator (T j) (gp S ω₀ ω) := e
    rw [ind i ω hi, ind j ω hj] at e
    by_contra hne
    rcases lt_or_gt_of_ne (fun h' => hne (h.inj h')) with hs | hs
    · exact (h.ord _ (hm ω) i j hi hj hs).ne e
    · exact (h.ord _ (hm ω) j i hj hi hs).ne' e
  · obtain ⟨i, h1, h2, h3⟩ := h.dense _ (hm ω) a b hab
    refine ⟨i, h1, ?_⟩
    show a < (E i).indicator (T i) (gp S ω₀ ω) ∧ (E i).indicator (T i) (gp S ω₀ ω) < b
    rw [ind i ω h1]; exact ⟨h2, h3⟩

end

end IGBlueprint.Lib.N66_3Fin
