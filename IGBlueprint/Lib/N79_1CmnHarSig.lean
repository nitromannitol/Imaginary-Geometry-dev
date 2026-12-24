import IGBlueprint.Lib.GaMarkov79
import IGBlueprint.Lib.N79_1CmnHarGlu

/-!
# `HarmonicPart` of 79.1: the sigma field of what is seen off the discs in the grown cut

For a grown cut `F` the list `inside (F h) n` is read by the field off its discs (`cut_read`, from `CutLocal`), so the
sigma fields `outside I l` are glued along it (`sig`). They decrease in `n` (`sig_anti`), and the cut is read by all of
them (`sig_reads`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N79_1CmnHar

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.QMarkov IGBlueprint.Lib.N79_1Field

variable {p : PairParameters}

theorem outside_anti (I : AnnularCut) {l l' : List Lib.N79_1Cross.Disc} (h : (block l : Set ℂ) ⊆ block l') :
    outside I l' ≤ outside I l := by
  have key : ∀ ψ : {ψ : Test I.window // Disjoint (tsupport (ψ : ℂ → ℝ)) (block l : Set ℂ)},
      Measurable[outside I l] fun h : Fld I.window => h ψ.1 := fun ψ B hB =>
    ⟨(fun v => v ψ) ⁻¹' B, measurable_pi_apply ψ hB, rfl⟩
  have h2 : Measurable[outside I l] fun (h : Fld I.window)
      (ψ : {ψ : Test I.window // Disjoint (tsupport (ψ : ℂ → ℝ)) (block l' : Set ℂ)}) => h ψ.1 :=
    @Measurable.of_eval _ _ _ (outside I l) _ _ fun ψ => key ⟨ψ.1, ψ.2.mono_right h⟩
  exact h2.comap_le

theorem disc_sub_block {l : List Lib.N79_1Cross.Disc} {d : Lib.N79_1Cross.Disc} (hd : d ∈ l) :
    Lib.N79_1Cross.disc d ⊆ (block l : Set ℂ) :=
  subset_biUnion_of_mem (u := fun d => (Lib.N79_1Cross.disc d : Set ℂ)) hd

theorem block_cons_sub {l : List Lib.N79_1Cross.Disc} {d : Lib.N79_1Cross.Disc} {A : Set ℂ} :
    (block (d :: l) : Set ℂ) ⊆ A ↔ Lib.N79_1Cross.disc d ⊆ A ∧ (block l : Set ℂ) ⊆ A := by
  constructor
  · exact fun h => ⟨(disc_sub_block List.mem_cons_self).trans h,
      iUnion₂_subset fun e he => (disc_sub_block (List.mem_cons_of_mem d he)).trans h⟩
  · rintro ⟨h1, h2⟩
    refine iUnion₂_subset fun e he => ?_
    rcases List.mem_cons.1 he with rfl | h
    · exact h1
    · exact (disc_sub_block h).trans h2

/-- When the first `n` discs in the window of `J` are `l`. -/
theorem inside_eq_iff (J : AnnularCut) (n : ℕ) (l : List Lib.N79_1Cross.Disc) :
    inside J n = l ↔ ((List.range n).map dsc).filter (fun d => decide (d ∈ l)) = l ∧ (block l : Set ℂ) ⊆ points J.window ∧
      ∀ d ∈ ((List.range n).map dsc), d ∉ l → ¬ Lib.N79_1Cross.disc d ⊆ points J.window := by
  constructor
  · rintro rfl
    refine ⟨?_, block_inside J n, fun d hd hdl hs => hdl (mem_inside.2 ⟨hd, hs⟩)⟩
    refine List.filter_congr fun d hd => ?_
    simp only [mem_inside, hd, true_and]
  · rintro ⟨h1, h2, h3⟩
    conv_rhs => rw [← h1]
    refine List.filter_congr fun d hd => decide_eq_decide.2 ⟨fun h => ?_, fun h => (disc_sub_block h).trans h2⟩
    by_contra hdl
    exact h3 d hd hdl h

variable {I : AnnularCut} {s : ℝ} {F : Fld I.window → AnnularCut}

/-- **The list of the discs in the grown cut, together with an event of the cut, is read off these discs.** -/
theorem cut_read (hloc : CutLocal p) (hG : Grown p I s F) {B : Set AnnularCut} (hB : MeasurableSet B) (n : ℕ)
    (l : List Lib.N79_1Cross.Disc) : ∃ A, MeasurableSet[outside I l] A ∧
      A =ᵐ[I.gaussian p] (F ⁻¹' B ∩ (fun h => inside (F h) n) ⁻¹' {l} : Set (Fld I.window)) := by
  have hle : ∀ᵐ h ∂I.gaussian p, points (F h).window ⊆ points I.window := hG.2.2.2.2.mono fun h hh => window_le hh
  by_cases h1 : ((List.range n).map dsc).filter (fun d => decide (d ∈ l)) = l
  swap
  · refine ⟨∅, @MeasurableSet.empty _ (outside I l), Eventually.of_forall fun h => propext ⟨fun h' => h'.elim, fun h' => ?_⟩⟩
    exact absurd ((inside_eq_iff _ _ _).1 h'.2).1 h1
  by_cases h2 : (block l : Set ℂ) ⊆ points I.window
  swap
  · refine ⟨∅, @MeasurableSet.empty _ (outside I l), ?_⟩
    filter_upwards [hle] with h hh
    refine propext ⟨fun h' => h'.elim, fun h' => ?_⟩
    exact absurd ((((inside_eq_iff _ _ _).1 h'.2).2.1).trans hh) h2
  obtain ⟨E, hE, hEe⟩ := hloc I s F hG B hB l h2
  have h3 : ∀ d, ∃ A, MeasurableSet[outside I l] A ∧ ∀ᵐ h ∂I.gaussian p, h ∈ A ↔
      Lib.N79_1Cross.disc d ⊆ points (F h).window ∧ (block l : Set ℂ) ⊆ points (F h).window := by
    intro d
    by_cases hd : Lib.N79_1Cross.disc d ⊆ points I.window
    · obtain ⟨A, hA, hAe⟩ := hloc I s F hG univ MeasurableSet.univ (d :: l) (block_cons_sub.2 ⟨hd, h2⟩)
      refine ⟨A, outside_anti I (iUnion₂_subset fun e he => disc_sub_block (List.mem_cons_of_mem d he)) A hA, ?_⟩
      filter_upwards [hAe] with h hh
      rw [hh, block_cons_sub]
      simp
    · refine ⟨∅, @MeasurableSet.empty _ (outside I l), ?_⟩
      filter_upwards [hle] with h hh
      exact ⟨fun h' => h'.elim, fun h' => absurd (h'.1.trans hh) hd⟩
  choose A hA hAe using h3
  refine ⟨E \ ⋃ d ∈ {d | d ∈ (List.range n).map dsc ∧ d ∉ l}, A d,
    @MeasurableSet.diff _ (outside I l) _ _ hE (@MeasurableSet.biUnion _ _ (outside I l) _ _ (to_countable _) fun d _ => hA d), ?_⟩
  filter_upwards [hEe, ae_all_iff.2 hAe] with h a b
  refine propext ?_
  show h ∈ E \ ⋃ d ∈ {d | d ∈ (List.range n).map dsc ∧ d ∉ l}, A d ↔ F h ∈ B ∧ inside (F h) n = l
  rw [inside_eq_iff, Set.mem_sdiff, a]
  simp only [mem_iUnion, b, exists_prop, mem_ofPred_eq, not_exists, not_and]
  constructor
  · rintro ⟨⟨c1, c2⟩, c3⟩
    exact ⟨c1, h1, c2, fun d hd hdl hs => c3 d ⟨hd, hdl⟩ hs c2⟩
  · rintro ⟨c1, -, c2, c3⟩
    exact ⟨⟨c1, c2⟩, fun d hd hs _ => c3 d hd.1 hd.2 hs⟩

theorem cut_reads (hloc : CutLocal p) (hG : Grown p I s F) (n : ℕ) :
    Read (I.gaussian p) (outside I) fun h => inside (F h) n := fun l => by
  obtain ⟨A, hA, e⟩ := cut_read hloc hG MeasurableSet.univ n l
  refine ⟨A, hA, e.trans ?_⟩
  rw [preimage_univ, univ_inter]

/-- What is seen off the first `n` discs in the grown cut. -/
@[instance_reducible]
def sig (hloc : CutLocal p) (hG : Grown p I s F) (n : ℕ) : MeasurableSpace (Fld I.window) :=
  glue (I.gaussian p) (outside I) (fun h => inside (F h) n) (cut_reads hloc hG n)

theorem sig_le (hloc : CutLocal p) (hG : Grown p I s F) (n : ℕ) :
    sig hloc hG n ≤ (inferInstance : MeasurableSpace (Fld I.window)) := glue_le _ _ _

theorem inside_det {J J' : AnnularCut} {n k : ℕ} (h : n ≤ k) (e : inside J k = inside J' k) : inside J n = inside J' n := by
  have h1 : ∀ J : AnnularCut, inside J n = ((List.range n).map dsc).filter fun d => decide (d ∈ inside J k) := fun J => by
    refine List.filter_congr fun d hd => decide_eq_decide.2 ?_
    rw [mem_inside]
    have : d ∈ (List.range k).map dsc := ((List.range_sublist.2 h).map dsc).subset hd
    exact ⟨fun hs => ⟨this, hs⟩, fun hs => hs.2⟩
  rw [h1 J, h1 J', e]

theorem sig_anti (hloc : CutLocal p) (hG : Grown p I s F) : Antitone (sig hloc hG) := fun _ _ h =>
  glue_mono _ _ (fun _ _ e => inside_det h e) fun ω => outside_anti I
    (iUnion₂_subset fun _ hd => disc_sub_block ((inside_sublist (F ω) h).subset hd))

/-- **The grown cut is read off all its discs.** -/
theorem sig_reads (hloc : CutLocal p) (hG : Grown p I s F) (B : Set AnnularCut) (hB : MeasurableSet B) :
    ∃ E, MeasurableSet[⨅ n, sig hloc hG n] E ∧ E =ᵐ[I.gaussian p] F ⁻¹' B := by
  have hF := hG.2.2.2.1
  have e : hF.mk F ⁻¹' B =ᵐ[I.gaussian p] F ⁻¹' B := by
    filter_upwards [hF.ae_eq_mk] with h hh
    refine propext ?_
    show hF.mk F h ∈ B ↔ F h ∈ B
    rw [hh]
  refine ⟨hF.mk F ⁻¹' B, MeasurableSpace.measurableSet_iInf.2 fun n => ⟨hF.measurable_mk hB, fun l => ?_⟩, e⟩
  obtain ⟨A, hA, eA⟩ := cut_read hloc hG hB n l
  exact ⟨A, hA, eA.trans (e.symm.inter EventuallyEq.rfl)⟩

end IGBlueprint.Lib.N79_1CmnHar
