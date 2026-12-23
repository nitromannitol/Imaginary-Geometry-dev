import IGBlueprint.Lib.N44_2FinRun
import IGBlueprint.Lib.N44_2FinLab

/-!
# Node 44.2, step `EdgeStep`: the observed times of the path

`Rds`: each σ-algebra `𝒢 i` knows the set `O i` of the seeds before the seed `i`, and the events of an earlier seed. `lab_of`: then the path in the
clock `kc`, stopped at the visits of the seeds, satisfies `Lab`. Off the good set `S` all data are those of one good point.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib

/-- A measurable choice among countably many events. -/
theorem pick {Ω : Type} [MeasurableSpace Ω] {E : ℕ → Set Ω} (hE : ∀ j, MeasurableSet (E j)) :
    ∃ N : Ω → ℕ, Measurable N ∧ ∀ ω, (∃ j, ω ∈ E j) → ω ∈ E (N ω) := by
  classical
  have h1 : ∀ ω, ∃ j, ω ∈ E j ∨ ∀ k, ω ∉ E k := fun ω => by
    by_cases h : ∃ j, ω ∈ E j
    · exact h.imp fun j hj => .inl hj
    · push Not at h; exact ⟨0, .inr h⟩
  refine ⟨fun ω => Nat.find (h1 ω), measurable_find h1 fun k => ?_, fun ω ⟨j, hj⟩ => ?_⟩
  · have : {ω | ω ∈ E k ∨ ∀ k, ω ∉ E k} = E k ∪ ⋂ k, (E k)ᶜ := by ext ω; simp
    rw [this]; exact (hE k).union (.iInter fun k => (hE k).compl)
  · rcases Nat.find_spec (h1 ω) with h | h
    · exact h
    · exact absurd hj (h j)

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- What the σ-algebras of the seeds know. -/
structure Rds (P : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω) (O : ℕ → Ω → Set ℕ) : Prop where
  le : ∀ i, 𝒢 i ≤ mΩ
  null : ∀ i s, MeasurableSet s → P s = 0 → MeasurableSet[𝒢 i] s
  ord : ∀ i, Measurable[𝒢 i] (O i)
  nest : ∀ i j A, MeasurableSet[𝒢 i] A → MeasurableSet[𝒢 j] (A ∩ {ω | i ∈ O j ω})

open scoped Classical in
/-- The good points, and one good point in place of the others. -/
def gp (S : Set Ω) (ω₀ ω : Ω) : Ω := if ω ∈ S then ω else ω₀

omit mΩ in
theorem gp_of {S : Set Ω} {ω₀ ω : Ω} (h : ω ∈ S) : gp S ω₀ ω = ω := ite_eq_left h

omit mΩ in
theorem gp_mem {S : Set Ω} {ω₀ : Ω} (h : ω₀ ∈ S) (ω : Ω) : gp S ω₀ ω ∈ S := by
  unfold gp; split_ifs with h1
  exacts [h1, h]

variable {P : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω} {O : ℕ → Ω → Set ℕ}

theorem Rds.good (hR : Rds P 𝒢 O) {S : Set Ω} (hS : MeasurableSet S) (hS0 : P Sᶜ = 0) (i : ℕ) : MeasurableSet[𝒢 i] S := by
  have h1 := hR.null i _ hS.compl hS0
  rw [← compl_compl S]; exact @MeasurableSet.compl _ _ (𝒢 i) h1

theorem Rds.fix (hR : Rds P 𝒢 O) {S : Set Ω} (hS : MeasurableSet S) (hS0 : P Sᶜ = 0) (ω₀ : Ω) (i : ℕ) : @Measurable _ _ (𝒢 i) (𝒢 i) (gp S ω₀) := by
  intro A hA
  have e : gp S ω₀ ⁻¹' A = (A ∩ S) ∪ (Sᶜ ∩ {_ω | ω₀ ∈ A}) := by
    ext ω
    by_cases h : ω ∈ S
    · simp [gp, h]
    · simp [gp, h]
  rw [e]
  exact @MeasurableSet.union _ (𝒢 i) _ _ (@MeasurableSet.inter _ (𝒢 i) _ _ hA (hR.good hS hS0 i))
    (@MeasurableSet.inter _ (𝒢 i) _ _ (hR.null i _ hS.compl hS0) (@MeasurableSet.const _ (𝒢 i) _))

omit mΩ in
/-- The path at the time `r` stopped at the seed `i`. -/
theorem path_aux {𝒜 : MeasurableSpace Ω} {A : Set Ω} (hA : MeasurableSet A) {f : Ω → ℂ} {y : ℕ → ℂ} {τ : ℕ → Ω → ℝ≥0} {o : Ω → Set ℕ} {i : ℕ} {r : ℝ≥0}
    (hi : Measurable (τ i)) (hE : ∀ (j : ℕ) (C : Set ℝ≥0), MeasurableSet C → MeasurableSet {ω | τ j ω ∈ C ∧ j ∈ o ω})
    (h1 : ∀ ω ∈ A, r < τ i ω → ∀ n : ℕ, ∃ j ∈ o ω, r < τ j ω ∧ (τ j ω : ℝ) < r + 1 / ((n:ℝ) + 1))
    (h2 : ∀ ω ∈ A, r < τ i ω → ∀ k : ℕ → ℕ, (∀ n, k n ∈ o ω ∧ r < τ (k n) ω ∧ (τ (k n) ω : ℝ) < r + 1 / ((n:ℝ) + 1)) →
      Tendsto (fun n => y (k n)) atTop (𝓝 (f ω)))
    (h3 : ∀ ω ∈ A, ¬ r < τ i ω → f ω = y i) : Measurable (A.indicator f) := by
  classical
  have key : ∀ n : ℕ, ∃ N : Ω → ℕ, Measurable N ∧ ∀ ω, (∃ j ∈ o ω, r < τ j ω ∧ (τ j ω : ℝ) < r + 1 / ((n:ℝ) + 1)) →
      N ω ∈ o ω ∧ r < τ (N ω) ω ∧ (τ (N ω) ω : ℝ) < r + 1 / ((n:ℝ) + 1) := fun n => by
    obtain ⟨N, a1, a2⟩ := pick (E := fun j => {ω | τ j ω ∈ {u : ℝ≥0 | r < u ∧ (u:ℝ) < r + 1 / ((n:ℝ) + 1)} ∧ j ∈ o ω}) fun j => hE j _
      ((measurableSet_lt measurable_const measurable_id).inter (measurableSet_lt measurable_coe_nnreal_real measurable_const))
    refine ⟨N, a1, fun ω ⟨j, b1, b2, b3⟩ => ?_⟩
    obtain ⟨⟨c1, c2⟩, c3⟩ := a2 ω ⟨j, ⟨b2, b3⟩, b1⟩
    exact ⟨c3, c1, c2⟩
  choose N hN hN' using key
  have hm : ∀ n, Measurable (A.indicator fun ω => if r < τ i ω then y (N n ω) else y i) := fun n =>
    (Measurable.ite (measurableSet_lt measurable_const hi) (measurable_from_top.comp (hN n)) measurable_const).indicator hA
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun ω => ?_)
  by_cases hω : ω ∈ A
  · simp only [indicator_of_mem hω]
    by_cases hr : r < τ i ω
    · simp only [hr, ite_true]
      exact h2 ω hω hr (fun n => N n ω) fun n => hN' n ω (h1 ω hω hr n)
    · simp only [hr, ite_false]
      rw [h3 ω hω hr]; exact tendsto_const_nhds
  · simp only [indicator_of_notMem hω]
    exact tendsto_const_nhds

/-- **The observed times of the path.** -/
theorem lab_of (hR : Rds P 𝒢 O) {S : Set Ω} (hS : MeasurableSet S) (hS0 : P Sᶜ = 0) {a : Ω → Curve} {J : Ω → Set ℕ} {y : ℕ → ℂ}
    (hy : Function.Injective y) {t : Ω → ℕ → ℝ} (hV : ∀ ω ∈ S, Vst (a ω) (J ω) y (t ω))
    (hO : ∀ ω ∈ S, ∀ i ∈ J ω, O i ω = {j | j ∈ J ω ∧ t ω j < t ω i}) (hJ : ∀ i, MeasurableSet[𝒢 i] {ω | ω ∈ S ∧ i ∈ J ω}) {ω₀ : Ω} (h₀ : ω₀ ∈ S) :
    Lab P 𝒢 (fun i => {ω | i ∈ J (gp S ω₀ ω)}) (fun i ω => (ko y (O i (gp S ω₀ ω))).toNNReal) (fun ω => hq (a (gp S ω₀ ω)) y) := by
  have hrS := gp_mem h₀
  have hτ : ∀ ω ∈ S, ∀ i ∈ J ω, (ko y (O i ω)).toNNReal = (kc (a ω) y (t ω i)).toNNReal := fun ω hω i hi => by
    rw [(hV ω hω).kc_eq hi, hO ω hω i hi]
  have hB : ∀ i, MeasurableSet[𝒢 i] {ω | i ∈ J (gp S ω₀ ω)} := fun i => by
    have h1 := hR.fix hS hS0 ω₀ i (hJ i)
    convert h1 using 1
    ext ω
    exact ⟨fun h => ⟨hrS ω, h⟩, fun h => h.2⟩
  have hT0 : ∀ i, Measurable[𝒢 i] fun ω => (ko y (O i ω)).toNNReal := fun i =>
    (measurable_real_toNNReal.comp (measurable_ko y)).comp (hR.ord i)
  have hT : ∀ i, Measurable[𝒢 i] fun ω => (ko y (O i (gp S ω₀ ω))).toNNReal := fun i => (hT0 i).comp (hR.fix hS hS0 ω₀ i)
  refine ⟨hR.le, hR.null, hB, hT, fun i r => ?_, fun i j A hA => ?_, fun ω i j hi hj e => ?_, fun ω r s hrs => ?_, fun ω => (hV _ (hrS ω)).follows.valid⟩
  · have h1 : Measurable[𝒢 i] (indicator {ω | ω ∈ S ∧ i ∈ J ω} fun ω => (hq (a ω) y).η (min r (ko y (O i ω)).toNNReal)) := by
      refine path_aux (τ := fun j ω => (ko y (O j ω)).toNNReal) (o := O i) (i := i) (r := r) (y := y) (hJ i) (hT0 i) (fun j C hC => ?_) (fun ω hω h2 n => ?_) (fun ω hω h2 k hk => ?_) fun ω hω h2 => ?_
      · exact hR.nest j i _ (hT0 j hC)
      · have hv := hV ω hω.1
        rw [hτ ω hω.1 i hω.2] at h2
        obtain ⟨j, h3, h4, h5, h6⟩ := hv.path_ex hω.2 h2 n
        refine ⟨j, by rw [hO ω hω.1 i hω.2]; exact ⟨h3, h4⟩, ?_⟩
        rw [hτ ω hω.1 j h3]; exact ⟨h5, h6⟩
      · have hv := hV ω hω.1
        rw [min_eq_left h2.le]
        refine hv.path_lim (r := r) (k := k) (fun n => ?_)
        obtain ⟨h3, h4⟩ := hk n
        rw [hO ω hω.1 i hω.2] at h3
        rw [hτ ω hω.1 _ h3.1] at h4
        exact ⟨h3.1, h4⟩
      · have hv := hV ω hω.1
        rw [min_eq_right (not_lt.1 h2), hτ ω hω.1 i hω.2]
        exact (hv.at_seed hω.2).2
    have h2 := h1.comp (hR.fix hS hS0 ω₀ i)
    convert h2 using 1
    funext ω
    by_cases h3 : i ∈ J (gp S ω₀ ω)
    · rw [indicator_of_mem (show ω ∈ {ω | i ∈ J (gp S ω₀ ω)} from h3)]
      exact (indicator_of_mem (show gp S ω₀ ω ∈ {ω | ω ∈ S ∧ i ∈ J ω} from ⟨hrS ω, h3⟩)
        (fun ω => (hq (a ω) y).η (min r (ko y (O i ω)).toNNReal))).symm
    · rw [indicator_of_notMem (show ω ∉ {ω | i ∈ J (gp S ω₀ ω)} from h3)]
      exact (indicator_of_notMem (show gp S ω₀ ω ∉ {ω | ω ∈ S ∧ i ∈ J ω} from fun h4 => h3 h4.2)
        (fun ω => (hq (a ω) y).η (min r (ko y (O i ω)).toNNReal))).symm
  · have h1 : ∀ ω, i ∈ J (gp S ω₀ ω) → j ∈ J (gp S ω₀ ω) →
        ((ko y (O i (gp S ω₀ ω))).toNNReal < (ko y (O j (gp S ω₀ ω))).toNNReal ↔ i ∈ O j (gp S ω₀ ω)) := fun ω hi hj => by
      have hv := hV _ (hrS ω)
      rw [hτ _ (hrS ω) i hi, hτ _ (hrS ω) j hj, hv.time_lt hi hj, hO _ (hrS ω) j hj]
      exact ⟨fun h => ⟨hi, h⟩, fun h => h.2⟩
    have h2 : A ∩ {ω | i ∈ J (gp S ω₀ ω)} ∩ ({ω | j ∈ J (gp S ω₀ ω)} ∩ {ω | (ko y (O i (gp S ω₀ ω))).toNNReal < (ko y (O j (gp S ω₀ ω))).toNNReal}) =
        ((A ∩ {ω | i ∈ O j ω}) ∩ S ∪ (A ∩ (Sᶜ ∩ {ω | i ∈ O j ω₀}))) ∩ {ω | j ∈ J (gp S ω₀ ω)} := by
      ext ω
      by_cases hω : ω ∈ S
      · have := h1 ω
        simp only [gp_of hω, mem_inter_iff, mem_union, mem_ofPred_eq, mem_compl_iff, hω] at this ⊢
        constructor
        · rintro ⟨⟨a1, a2⟩, a3, a4⟩
          exact ⟨.inl ⟨⟨a1, (this a2 a3).1 a4⟩, trivial⟩, a3⟩
        · rintro ⟨⟨⟨a1, a2⟩, -⟩ | ⟨-, a2, -⟩, a3⟩
          · have a4 : i ∈ J ω := by rw [hO ω hω j a3] at a2; exact a2.1
            exact ⟨⟨a1, a4⟩, a3, (this a4 a3).2 a2⟩
          · exact absurd trivial a2
      · have := h1 ω
        have e : gp S ω₀ ω = ω₀ := ite_eq_right hω
        simp only [e, mem_inter_iff, mem_union, mem_ofPred_eq, mem_compl_iff, hω] at this ⊢
        constructor
        · rintro ⟨⟨a1, a2⟩, a3, a4⟩
          exact ⟨.inr ⟨a1, not_false, (this a2 a3).1 a4⟩, a3⟩
        · rintro ⟨⟨-, a2⟩ | ⟨a1, -, a2⟩, a3⟩
          · exact absurd a2 not_false
          · have a4 : i ∈ J ω₀ := by rw [hO ω₀ h₀ j a3] at a2; exact a2.1
            exact ⟨⟨a1, a4⟩, a3, (this a4 a3).2 a2⟩
    rw [h2]
    refine @MeasurableSet.inter _ (𝒢 j) _ _ (@MeasurableSet.union _ (𝒢 j) _ _ (@MeasurableSet.inter _ (𝒢 j) _ _ (hR.nest i j A hA) (hR.good hS hS0 j)) ?_) (hB j)
    have h3 : MeasurableSet (A ∩ (Sᶜ ∩ {_ω : Ω | i ∈ O j ω₀})) := (hR.le i _ hA).inter (hS.compl.inter (MeasurableSet.const _))
    exact hR.null j _ h3 (measure_mono_null (fun ω hω => hω.2.1) hS0)
  · have hv := hV _ (hrS ω)
    rw [hτ _ (hrS ω) i hi, hτ _ (hrS ω) j hj] at e
    refine hy ?_
    rw [← (hv.at_seed hi).2, ← (hv.at_seed hj).2, e]
  · have hv := hV _ (hrS ω)
    obtain ⟨j, hj, h2⟩ := hv.dense _ _ (hv.tq_mem r).1 (hv.tq_mono hrs) (hv.tq_mem s).2.le
    have e := (hv.at_seed hj).1
    refine ⟨j, hj, ?_⟩
    rw [hτ _ (hrS ω) j hj]
    exact ⟨hv.tq_mono.lt_iff_lt.1 (by rw [e]; exact h2.1), hv.tq_mono.lt_iff_lt.1 (by rw [e]; exact h2.2)⟩

end IGBlueprint.Lib.N44_2Fin
