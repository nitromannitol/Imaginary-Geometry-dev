import IGBlueprint.Lib.N29_11FinStop

/-!
# Node 29.12: measurable selection

`exists_selection`: an analytic relation has a Borel selection at almost every point where its
section is not empty (Jankov and von Neumann). The proof takes the lexicographically least code.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N29_12Fin

section Select

variable {X Y : Type*} (f : (ℕ → ℕ) → X × Y)

/-- The points with a code which begins with `l`. -/
def codes (l : List ℕ) : Set X :=
  {x | ∃ a : ℕ → ℕ, (f a).1 = x ∧ (List.range l.length).map a = l}

/-- The least next digit. -/
def digit (x : X) (l : List ℕ) : ℕ := sInf {m | x ∈ codes f (l ++ [m])}

/-- The beginnings of the least code. -/
def pre (x : X) : ℕ → List ℕ
  | 0 => []
  | n + 1 => pre x n ++ [digit f x (pre x n)]

def code (x : X) (n : ℕ) : ℕ := digit f x (pre f x n)

theorem pre_length (x : X) (n : ℕ) : (pre f x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pre, ih]

theorem pre_eq (x : X) (n : ℕ) : pre f x n = (List.range n).map (code f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, ← ih]; rfl

theorem mem_codes_pre {x : X} (hx : ∃ a, (f a).1 = x) (n : ℕ) : x ∈ codes f (pre f x n) := by
  induction n with
  | zero => obtain ⟨a, ha⟩ := hx; exact ⟨a, ha, rfl⟩
  | succ n ih =>
    obtain ⟨a, ha, h1⟩ := ih
    have h2 : {m | x ∈ codes f (pre f x n ++ [m])}.Nonempty := by
      refine ⟨a (pre f x n).length, a, ha, ?_⟩
      rw [List.length_append, List.length_singleton, List.range_succ, List.map_append, h1]; rfl
    exact Nat.sInf_mem h2

variable [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]

theorem code_spec {f : (ℕ → ℕ) → X × Y} (hf : Continuous f) {x : X} (hx : ∃ a, (f a).1 = x) :
    (f (code f x)).1 = x := by
  choose a ha h1 using fun n => mem_codes_pre f hx n
  have h2 : Tendsto a atTop (𝓝 (code f x)) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_gt_atTop i] with n hn
    have h3 := h1 n
    rw [pre_length, pre_eq] at h3
    exact List.map_inj_left.1 h3 i (List.mem_range.2 hn)
  have h3 : Tendsto (fun n => (f (a n)).1) atTop (𝓝 (f (code f x)).1) :=
    (continuous_fst.comp hf).continuousAt.tendsto.comp h2
  simp only [ha] at h3
  exact (tendsto_nhds_unique h3 tendsto_const_nhds)

variable [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

omit [T2Space X] in
theorem null_codes {f : (ℕ → ℕ) → X × Y} (hf : Continuous f) (l : List ℕ) (μ : Measure X)
    [IsFiniteMeasure μ] : NullMeasurableSet (codes f l) μ := by
  refine QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet ?_ μ
  have h1 : IsClosed {a : ℕ → ℕ | (List.range l.length).map a = l} := by
    have h2 : Continuous fun a : ℕ → ℕ => (List.range l.length).map a := by
      generalize l.length = n
      induction n with
      | zero => exact continuous_const
      | succ n ih =>
        simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil]
        exact (continuous_of_discreteTopology (f := fun q : List ℕ × ℕ => q.1 ++ [q.2])).comp
          (ih.prodMk (continuous_apply n))
    exact isClosed_singleton.preimage h2
  have h3 := h1.analyticSet.image_of_continuous (continuous_fst.comp hf)
  convert h3 using 1
  ext x
  constructor
  · rintro ⟨a, h4, h5⟩; exact ⟨a, h5, h4⟩
  · rintro ⟨a, h4, h5⟩; exact ⟨a, h5, h4⟩

end Select

/-- **Measurable selection.** -/
theorem exists_selection {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty Y] {R : Set (X × Y)} (hR : AnalyticSet R) (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ G : X → Y, Measurable G ∧ ∀ᵐ x ∂μ, (∃ y, (x, y) ∈ R) → (x, G x) ∈ R := by
  classical
  rw [AnalyticSet] at hR
  rcases hR with rfl | ⟨f, hf, rfl⟩
  · exact ⟨fun _ => Classical.arbitrary Y, measurable_const, ae_of_all _ fun x ⟨y, hy⟩ => hy.elim⟩
  let _ : MeasurableSpace (List ℕ) := ⊤
  have hdig : ∀ n, NullMeasurable (fun x => pre f x n) μ ∧ NullMeasurable (fun x => code f x n) μ := by
    have key : ∀ n, NullMeasurable (fun x => pre f x n) μ → NullMeasurable (fun x => code f x n) μ := by
      intro n hn
      have h1 : ∀ l m, NullMeasurableSet {x | digit f x l = m} μ := by
        intro l m
        have h2 : {x | digit f x l = m} =
            ((codes f (l ++ [m])) \ ⋃ i ∈ Iio m, codes f (l ++ [i])) ∪
              ((⋃ i, codes f (l ++ [i]))ᶜ ∩ {_x | m = 0}) := by
          ext x
          simp only [mem_ofPred_eq, mem_union, Set.mem_sdiff, mem_iUnion, mem_Iio, exists_prop, not_exists,
            not_and, mem_inter_iff, mem_compl_iff]
          by_cases hx : ∃ i, x ∈ codes f (l ++ [i])
          · have h3 : x ∈ codes f (l ++ [digit f x l]) :=
              Nat.sInf_mem (s := {m | x ∈ codes f (l ++ [m])}) hx
            constructor
            · rintro rfl
              exact Or.inl ⟨h3, fun i hi h4 => absurd (Nat.sInf_le (s := {m | x ∈ codes f (l ++ [m])}) h4)
                (not_le.2 hi)⟩
            · rintro (⟨h4, h5⟩ | ⟨h4, -⟩)
              · refine le_antisymm (Nat.sInf_le (s := {m | x ∈ codes f (l ++ [m])}) h4) ?_
                by_contra hlt
                exact h5 _ (not_le.1 hlt) h3
              · obtain ⟨i, hi⟩ := hx; exact absurd hi (h4 i)
          · have h4 : digit f x l = 0 := by
              have : {m | x ∈ codes f (l ++ [m])} = ∅ := by
                ext i; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
                exact fun h => hx ⟨i, h⟩
              unfold digit; rw [this, Nat.sInf_empty]
            rw [h4]
            constructor
            · rintro rfl; exact Or.inr ⟨fun i hi => hx ⟨i, hi⟩, rfl⟩
            · rintro (⟨h5, -⟩ | ⟨-, h5⟩)
              · exact absurd ⟨m, h5⟩ hx
              · exact h5.symm
        rw [h2]
        exact ((null_codes hf _ μ).diff (NullMeasurableSet.biUnion (to_countable _)
          fun i _ => null_codes hf _ μ)).union (((NullMeasurableSet.iUnion fun i =>
            null_codes hf _ μ).compl).inter (MeasurableSet.const _).nullMeasurableSet)
      intro A _
      have h3 : (fun x => code f x n) ⁻¹' A =
          ⋃ l : List ℕ, ⋃ m ∈ A, {x | pre f x n = l} ∩ {x | digit f x l = m} := by
        ext x
        simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
        constructor
        · intro h; exact ⟨_, _, h, rfl, rfl⟩
        · rintro ⟨l, m, h4, rfl, rfl⟩; exact h4
      rw [h3]
      exact NullMeasurableSet.iUnion fun l => NullMeasurableSet.biUnion (to_countable _) fun m _ =>
        (hn (s := {l}) trivial).inter (h1 l m)
    intro n
    induction n with
    | zero => exact ⟨measurable_const.nullMeasurable, key 0 measurable_const.nullMeasurable⟩
    | succ n ih =>
      have h1 : NullMeasurable (fun x => pre f x (n + 1)) μ := by
        intro A _
        have h3 : (fun x => pre f x (n + 1)) ⁻¹' A =
            ⋃ l : List ℕ, ⋃ m : ℕ, {x | pre f x n = l} ∩ {x | code f x n = m} ∩ {_x | l ++ [m] ∈ A} := by
          ext x
          simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
          constructor
          · intro h; exact ⟨_, _, ⟨rfl, rfl⟩, h⟩
          · rintro ⟨l, m, ⟨rfl, rfl⟩, h4⟩; exact h4
        rw [h3]
        exact NullMeasurableSet.iUnion fun l => NullMeasurableSet.iUnion fun m =>
          ((ih.1 (s := {l}) trivial).inter (ih.2 (measurableSet_singleton m))).inter
            (MeasurableSet.const _).nullMeasurableSet
      exact ⟨h1, key _ h1⟩
  have hcode : AEMeasurable (code f) μ := aemeasurable_pi_iff.2 fun n => (hdig n).2.aemeasurable
  have hG : AEMeasurable (fun x => (f (code f x)).2) μ :=
    (continuous_snd.comp hf).measurable.comp_aemeasurable hcode
  refine ⟨hG.mk _, hG.measurable_mk, ?_⟩
  filter_upwards [hG.ae_eq_mk] with x hx
  rintro ⟨y, a, ha⟩
  rw [← hx]
  exact ⟨code f x, Prod.ext (code_spec hf ⟨a, congrArg Prod.fst ha⟩) rfl⟩

end IGBlueprint.Lib.N29_12Fin
