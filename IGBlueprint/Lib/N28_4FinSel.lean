import IGBlueprint.Lib.N28_4FinContact

/-!
# Node 28.4: a measurable choice of seeds beside a point of a stopped path

For a path `x` stopped at `T` and a base point `a`: `ds` is the distance from `a` to the path, `ft`
the first time at which it is attained, `sel` an increasing sequence of labels of seeds in the disc
of radius `ds` around `a` which approach the closest point. All are measurable in the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N28_4Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

section Defs

variable (a : ℂ) (T : ℝ) (c : ℕ → ℂ)

/-- the distance from the base point to the path before `T` -/
def ds (x : ℝ → ℂ) : ℝ := ⨅ q : {q : ℚ // (q : ℝ) < T}, dist (x q) a

/-- the infimum is reached up to the time `q` -/
def attn (x : ℝ → ℂ) (q : ℚ) : Prop :=
  (q : ℝ) < T ∧ ∀ n : ℕ, ∃ r : ℚ, r ≤ q ∧ dist (x r) a < ds a T x + 1 / ((n : ℝ) + 1)

open Classical in
/-- the first time of the closest point -/
def ft (x : ℝ → ℂ) : ℝ := ⨅ q : ℚ, if attn a T x q then (q : ℝ) else T

/-- admissible labels at scale `n` -/
def cand (x : ℝ → ℂ) (n j : ℕ) : Prop :=
  1 ≤ j ∧ dist (c j) a < ds a T x ∧ ∃ r : ℚ, (r : ℝ) < T ∧ |(r : ℝ) - ft a T x| < 1 / ((n : ℝ) + 1) ∧
    dist (c j) (x r) < 1 / ((n : ℝ) + 1)

def sel (x : ℝ → ℂ) : ℕ → ℕ
  | 0 => sInf {j | cand a T c x 0 j}
  | n + 1 => sInf {j | sel x n < j ∧ cand a T c x (n + 1) j}

theorem measurable_sInf_nat {α : Type*} [MeasurableSpace α] {p : ℕ → α → Prop}
    (h : ∀ j, MeasurableSet {x | p j x}) : Measurable fun x => sInf {j | p j x} := by
  classical
  refine measurable_to_countable' fun m => ?_
  have e : (fun x => sInf {j | p j x}) ⁻¹' {m} =
      ({x | p m x} ∩ ⋂ l : ℕ, ⋂ (_ : l < m), {x | p l x}ᶜ) ∪
        {x | m = 0 ∧ ∀ j, ¬ p j x} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter, mem_compl_iff,
      mem_ofPred_eq]
    constructor
    · intro hm
      rcases ({j | p j x} : Set ℕ).eq_empty_or_nonempty with h0 | h0
      · right
        rw [h0, Nat.sInf_empty] at hm
        exact ⟨hm.symm, fun j hj => (h0 ▸ hj : j ∈ (∅ : Set ℕ))⟩
      · left
        exact ⟨hm ▸ Nat.sInf_mem h0, fun l hl hp => by
          have h3 : sInf {j | p j x} ≤ l := Nat.sInf_le hp
          rw [hm] at h3
          omega⟩
    · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩)
      · refine le_antisymm (Nat.sInf_le h1) (le_csInf ⟨m, h1⟩ fun l hl => ?_)
        by_contra hcon
        exact h2 l (not_le.1 hcon) hl
      · rw [show {j | p j x} = ∅ from eq_empty_of_forall_notMem h2, Nat.sInf_empty]
  rw [e]
  refine ((h m).inter (MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => (h l).compl)).union ?_
  by_cases hm : m = 0
  · simp only [hm, true_and]
    rw [show {x | ∀ j, ¬ p j x} = ⋂ j, {x | p j x}ᶜ by ext; simp]
    exact MeasurableSet.iInter fun j => (h j).compl
  · simp [hm]

theorem measurable_ds : Measurable (ds a T) :=
  Measurable.iInf fun q => (measurable_pi_apply (q : ℝ)).dist measurable_const

theorem measurableSet_attn (q : ℚ) : MeasurableSet {x | attn a T x q} := by
  have e : {x | attn a T x q} = {_x : ℝ → ℂ | (q : ℝ) < T} ∩ ⋂ n : ℕ, ⋃ r : ℚ, ⋃ (_ : r ≤ q),
      {x : ℝ → ℂ | dist (x r) a < ds a T x + 1 / ((n : ℝ) + 1)} := by
    ext x
    simp only [attn, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, exists_prop]
  rw [e]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun n => MeasurableSet.iUnion fun r =>
    MeasurableSet.iUnion fun _ => measurableSet_lt
      ((measurable_pi_apply (r : ℝ)).dist measurable_const) ((measurable_ds a T).add_const _))

theorem measurable_ft : Measurable (ft a T) := by
  classical
  refine Measurable.iInf fun q => ?_
  exact Measurable.ite (measurableSet_attn a T q) measurable_const measurable_const

theorem measurableSet_cand (n j : ℕ) : MeasurableSet {x | cand a T c x n j} := by
  have e : {x | cand a T c x n j} = {_x : ℝ → ℂ | 1 ≤ j} ∩ ({x | dist (c j) a < ds a T x} ∩
      ⋃ r : ℚ, ({_x : ℝ → ℂ | (r : ℝ) < T} ∩ ({x | |(r : ℝ) - ft a T x| < 1 / ((n : ℝ) + 1)} ∩
        {x : ℝ → ℂ | dist (c j) (x r) < 1 / ((n : ℝ) + 1)}))) := by
    ext x
    simp only [cand, mem_ofPred_eq, mem_inter_iff, mem_iUnion]
  rw [e]
  refine (MeasurableSet.const _).inter ((measurableSet_lt measurable_const (measurable_ds a T)).inter
    (MeasurableSet.iUnion fun r => (MeasurableSet.const _).inter (MeasurableSet.inter ?_ ?_)))
  · exact measurableSet_lt ((measurable_const.sub (measurable_ft a T)).abs) measurable_const
  · exact measurableSet_lt (measurable_const.dist (measurable_pi_apply (r : ℝ))) measurable_const

theorem measurable_sel (n : ℕ) : Measurable fun x => sel a T c x n := by
  induction n with
  | zero => exact measurable_sInf_nat fun j => measurableSet_cand a T c 0 j
  | succ n ih =>
    refine measurable_sInf_nat (p := fun j x => sel a T c x n < j ∧ cand a T c x (n + 1) j) fun j => ?_
    exact (measurableSet_lt ih measurable_const).inter (measurableSet_cand a T c (n + 1) j)

end Defs

/-! ### Values on a path -/

/-- The point at `s` is isolated in the trace up to `T`. -/
def Iso (x : ℝ → ℂ) (T s : ℝ) : Prop := ∀ N ∈ 𝓝 s, x s ∉ closure (x '' (Iic T \ N))

theorem iso_of_fr {x : ℝ → ℂ} {z : ℂ} (hx : Ridge x z) {s : ℝ} (h : Fr x s) :
    ∃ T > s, Iso x T s := by
  obtain ⟨d, hd, -, hi⟩ := hx.arc s
  refine ⟨s + d, by linarith, fun N hN hcl => ?_⟩
  obtain ⟨M, hMN, hMo, hsM⟩ := mem_nhds_iff.1 hN
  have hsub : x '' (Iic (s + d) \ N) ⊆
      closure (x '' (Iic s \ M)) ∪ x '' (Icc s (s + d) \ M) := by
    rintro _ ⟨r, ⟨hr1, hr2⟩, rfl⟩
    rcases le_total r s with h1 | h1
    · exact Or.inl (subset_closure ⟨r, ⟨h1, fun h2 => hr2 (hMN h2)⟩, rfl⟩)
    · exact Or.inr ⟨r, ⟨⟨h1, hr1⟩, fun h2 => hr2 (hMN h2)⟩, rfl⟩
  have hc : IsClosed (closure (x '' (Iic s \ M)) ∪ x '' (Icc s (s + d) \ M)) :=
    isClosed_closure.union ((isCompact_Icc.diff hMo).image hx.cont).isClosed
  rcases closure_minimal hsub hc hcl with h1 | ⟨r, ⟨hr1, hr2⟩, hr3⟩
  · exact h M (hMo.mem_nhds hsM) h1
  · have := hi ⟨by linarith [hr1.1], hr1.2⟩ ⟨by linarith, by linarith⟩ hr3
    exact hr2 (this ▸ hsM)

theorem iso_mono {x : ℝ → ℂ} {T T' s : ℝ} (h : Iso x T s) (hT : T' ≤ T) : Iso x T' s := by
  intro N hN hcl
  have h1 : Iic T' \ N ⊆ Iic T \ N := sdiff_subset_sdiff_left (Iic_subset_Iic.2 hT)
  exact h N hN (closure_mono (image_mono h1) hcl)

end IGBlueprint.Lib.N28_4Fin
