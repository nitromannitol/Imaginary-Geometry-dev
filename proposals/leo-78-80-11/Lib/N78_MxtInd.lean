import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.HasLaw

/-!
# Independent chords: the earlier ones, one of them and the later ones

`split_law`: a family indexed by a set `S` of numbers, independent with one law; the joint law of the members in `E`, of the member `m` and of the members in `L`
(filled with a constant outside) is a product.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N78_Mxt

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {M : Measure Ω} [IsProbabilityMeasure M]

/-- Constants do not change independence. -/
theorem free_const {Z : ℕ → Ω → Y} {S : Set ℕ} (a : Y) (h : iIndepFun (fun i : S => Z i) M) : iIndepFun (fun (n : ℕ) ω => if n ∈ S then Z n ω else a) M := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s A hA
  by_cases hc : ∃ i ∈ s, i ∉ S ∧ a ∉ A i
  · obtain ⟨i, hi, hn, ha⟩ := hc
    have e1 : (fun ω => if i ∈ S then Z i ω else a) ⁻¹' A i = ∅ := by
      ext z; simp [hn, ha]
    rw [Finset.prod_eq_zero hi (by rw [e1, measure_empty])]
    exact measure_mono_null (iInter₂_subset i hi) (by rw [e1, measure_empty])
  · push Not at hc
    let t : Finset S := s.subtype (· ∈ S)
    have h1 := h t (sets := fun i => A i.1) fun i hi => hA _ (Finset.mem_subtype.1 hi)
    have e1 : ⋂ i ∈ s, (fun ω => if i ∈ S then Z i ω else a) ⁻¹' A i = ⋂ i ∈ t, Z i.1 ⁻¹' A i.1 := by
      ext z
      simp only [mem_iInter, mem_preimage]
      constructor
      · intro h i hi
        have := h i.1 (Finset.mem_subtype.1 hi)
        rwa [ite_eq_left i.2] at this
      · intro h i hi
        by_cases hS : i ∈ S
        · rw [ite_eq_left hS]; exact h ⟨i, hS⟩ (Finset.mem_subtype.2 hi)
        · rw [ite_eq_right hS]; exact hc i hi hS
    rw [e1, h1]
    have e2 : ∏ i ∈ s, M ((fun ω => if i ∈ S then Z i ω else a) ⁻¹' A i) = ∏ i ∈ s with i ∈ S, M (Z i ⁻¹' A i) := by
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun i hi => ?_
      by_cases hS : i ∈ S
      · simp only [ite_eq_left hS]
      · rw [ite_eq_right hS]
        have : (fun ω => if i ∈ S then Z i ω else a) ⁻¹' A i = univ := by ext z; simp [hS, hc i hi hS]
        rw [this, measure_univ]
    rw [e2, ← Finset.prod_subtype_eq_prod_filter]

/-- Members of a set, filled with a constant. -/
def fill1 (Z : ℕ → Ω → Y) (a : Y) (E : Set ℕ) (ω : Ω) : ℕ → Y := fun n => if n ∈ E then Z n ω else a

omit [MeasurableSpace Ω] in
theorem fill1_meas {Z : ℕ → Ω → Y} {a : Y} {E : Set ℕ} {N : MeasurableSpace Ω} (h : ∀ n ∈ E, Measurable[N] (Z n)) : Measurable[N] (fill1 Z a E) := by
  refine @Measurable.of_eval _ _ _ N _ _ fun n => ?_
  by_cases hn : n ∈ E
  · simpa only [fill1, hn, ite_true] using h n hn
  · simpa only [fill1, hn, ite_false] using @measurable_const _ _ _ N a

/-- For measurable members, all numbers. -/
theorem split_meas {Z : ℕ → Ω → Y} (mZ : ∀ n, Measurable (Z n)) (hi : iIndepFun Z M) (a : Y) {E L : Set ℕ} {m : ℕ} (hE : m ∉ E) (hL : m ∉ L)
    (hd : Disjoint E L) :
    M.map (fun ω => (fill1 Z a E ω, Z m ω, fill1 Z a L ω)) =
      (M.map (fill1 Z a E)).prod ((M.map (Z m)).prod (Measure.infinitePi fun n => M.map fun ω => fill1 Z a L ω n)) := by
  have hle : ∀ n, MeasurableSpace.comap (Z n) inferInstance ≤ (inferInstance : MeasurableSpace Ω) := fun n => (mZ n).comap_le
  have hin : iIndep (fun n => MeasurableSpace.comap (Z n) inferInstance) M := hi
  have key : ∀ (T : Set ℕ) n, n ∈ T → Measurable[⨆ i ∈ T, MeasurableSpace.comap (Z i) inferInstance] (Z n) := fun T n hn =>
    (comap_measurable (Z n)).mono (le_iSup₂_of_le n hn le_rfl) le_rfl
  have mE : Measurable (fill1 Z a E) := fill1_meas fun n _ => mZ n
  have mL : Measurable (fill1 Z a L) := fill1_meas fun n _ => mZ n
  have i1 : IndepFun (fill1 Z a E) (fun ω => (Z m ω, fill1 Z a L ω)) M := by
    have h := indep_iSup_of_disjoint hle hin (S := E) (T := insert m L) (disjoint_insert_right.2 ⟨hE, hd⟩)
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h ?_) ?_
    · exact ((key _ m (mem_insert _ _)).prodMk (fill1_meas fun n hn => key _ n (mem_insert_of_mem _ hn))).comap_le
    · exact (fill1_meas fun n hn => key _ n hn).comap_le
  have i2 : IndepFun (Z m) (fill1 Z a L) M := by
    have h := indep_iSup_of_disjoint hle hin (S := {m}) (T := L) (disjoint_singleton_left.2 hL)
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h ?_) ?_
    · exact (fill1_meas fun n hn => key _ n hn).comap_le
    · exact (key ({m} : Set ℕ) m rfl).comap_le
  have i3 : iIndepFun (fun n ω => fill1 Z a L ω n) M := by
    have := hi.comp (fun n y => if n ∈ L then y else a) fun n => by
      by_cases hn : n ∈ L
      · simpa only [hn, ite_true] using measurable_id'
      · simpa only [hn, ite_false] using measurable_const
    exact this
  have m3 : ∀ n, Measurable fun ω => fill1 Z a L ω n := fun n => (measurable_pi_apply n).comp mL
  rw [(indepFun_iff_map_prod_eq_prod_map_map mE.aemeasurable ((mZ m).prodMk mL).aemeasurable).1 i1,
    (indepFun_iff_map_prod_eq_prod_map_map (mZ m).aemeasurable mL.aemeasurable).1 i2, ← (iIndepFun_iff_map_fun_eq_infinitePi_map m3).1 i3]

/-- **The law of the three parts.** -/
theorem split_law {Z : ℕ → Ω → Y} {S : Set ℕ} {μ : Measure Y} (mZ : ∀ n ∈ S, AEMeasurable (Z n) M) (hl : ∀ n ∈ S, M.map (Z n) = μ)
    (hi : iIndepFun (fun i : S => Z i) M) (a : Y) {E L : Set ℕ} (hES : E ⊆ S) (hLS : L ⊆ S) {m : ℕ} (hm : m ∈ S) (hE : m ∉ E) (hL : m ∉ L)
    (hd : Disjoint E L) :
    AEMeasurable (fill1 Z a E) M ∧ AEMeasurable (fill1 Z a L) M ∧
    M.map (fun ω => (fill1 Z a E ω, Z m ω, fill1 Z a L ω)) =
      (M.map (fill1 Z a E)).prod (μ.prod (Measure.infinitePi fun n => if n ∈ L then μ else Measure.dirac a)) := by
  let Z' : ℕ → Ω → Y := fun n => if h : n ∈ S then (mZ n h).mk (Z n) else fun _ => a
  have mZ' : ∀ n, Measurable (Z' n) := fun n => by
    by_cases h : n ∈ S
    · simp only [Z', h, dite_true]; exact (mZ n h).measurable_mk
    · simp only [Z', h, dite_false]; exact measurable_const
  have e : ∀ n ∈ S, Z n =ᵐ[M] Z' n := fun n h => by simp only [Z', h, dite_true]; exact (mZ n h).ae_eq_mk
  have e' : ∀ᵐ ω ∂M, ∀ n ∈ S, Z n ω = Z' n ω := ae_all_iff.2 fun n => by
    by_cases h : n ∈ S
    · exact (e n h).mono fun ω hω _ => hω
    · exact Eventually.of_forall fun ω h' => (h h').elim
  have hi' : iIndepFun Z' M := by
    refine (free_const a hi).congr fun n => ?_
    by_cases h : n ∈ S
    · exact (e n h).mono fun ω hω => by simp only [h, ite_true]; exact hω
    · exact Eventually.of_forall fun ω => by simp only [Z', h, ite_false, dite_false]
  have f : ∀ T ⊆ S, fill1 Z a T =ᵐ[M] fill1 Z' a T := fun T hT => e'.mono fun ω hω => funext fun n => by
    by_cases h : n ∈ T
    · simp only [fill1, h, ite_true]; exact hω n (hT h)
    · simp only [fill1, h, ite_false]
  have mE : Measurable (fill1 Z' a E) := fill1_meas fun n _ => mZ' n
  have mL : Measurable (fill1 Z' a L) := fill1_meas fun n _ => mZ' n
  refine ⟨⟨_, mE, f E hES⟩, ⟨_, mL, f L hLS⟩, ?_⟩
  have h1 : (fun ω => (fill1 Z a E ω, Z m ω, fill1 Z a L ω)) =ᵐ[M] fun ω => (fill1 Z' a E ω, Z' m ω, fill1 Z' a L ω) := by
    filter_upwards [f E hES, e m hm, f L hLS] with ω h1 h2 h3
    rw [h1, h2, h3]
  rw [Measure.map_congr h1, split_meas mZ' hi' a hE hL hd, Measure.map_congr (f E hES), ← Measure.map_congr (e m hm), hl m hm]
  congr 3
  funext n
  by_cases h : n ∈ L
  · simp only [fill1, h, ite_true]
    rw [← hl n (hLS h)]
    exact (Measure.map_congr (e n (hLS h))).symm
  · simp only [fill1, h, ite_false]
    rw [Measure.map_const, measure_univ, one_smul]

end IGBlueprint.Lib.N78_Mxt
