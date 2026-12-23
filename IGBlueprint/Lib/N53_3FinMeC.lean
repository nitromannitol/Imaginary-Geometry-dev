import IGBlueprint.Lib.N34_5FinAsmO
import IGBlueprint.Lib.N46_2FinRcA

/-!
# Node 53.3, `MeasStep`: what is read from a variable

`Evt P X E`: the event `E` is read from `X` up to a null set. Such events are closed under countable operations; a real variable is read if its lower
events are (`rec_real`), and limits and values of paths are read (`rec_lim`, `rec_eval`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N53_3Fin.Me

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (rec_map rec_congr)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)

variable {Ω R Y Y' : Type} [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace Y'] {P : Measure Ω} {X : Ω → R}

/-- The event is read from the variable. -/
def Evt (P : Measure Ω) (X : Ω → R) (E : Ω → Prop) : Prop := ∃ B, MeasurableSet B ∧ ∀ᵐ ω ∂P, (E ω ↔ X ω ∈ B)

theorem Evt.congr {E F : Ω → Prop} (h : Evt P X E) (e : ∀ᵐ ω ∂P, (F ω ↔ E ω)) : Evt P X F := by
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB, by filter_upwards [h, e] with ω a b using b.trans a⟩

theorem Evt.not {E : Ω → Prop} (h : Evt P X E) : Evt P X fun ω => ¬ E ω := by
  obtain ⟨B, hB, h⟩ := h
  exact ⟨Bᶜ, hB.compl, by filter_upwards [h] with ω a using not_congr a⟩

theorem Evt.all {ι : Type} [Countable ι] {E : ι → Ω → Prop} (h : ∀ i, Evt P X (E i)) : Evt P X fun ω => ∀ i, E i ω := by
  choose B hB h using h
  refine ⟨⋂ i, B i, .iInter hB, ?_⟩
  filter_upwards [ae_all_iff.2 h] with ω a
  rw [mem_iInter]; exact forall_congr' a

theorem Evt.ex {ι : Type} [Countable ι] {E : ι → Ω → Prop} (h : ∀ i, Evt P X (E i)) : Evt P X fun ω => ∃ i, E i ω := by
  choose B hB h using h
  refine ⟨⋃ i, B i, .iUnion hB, ?_⟩
  filter_upwards [ae_all_iff.2 h] with ω a
  rw [mem_iUnion]; exact exists_congr a

theorem Evt.and {E F : Ω → Prop} (h : Evt P X E) (h' : Evt P X F) : Evt P X fun ω => E ω ∧ F ω := by
  obtain ⟨B, hB, h⟩ := h
  obtain ⟨C, hC, h'⟩ := h'
  exact ⟨B ∩ C, hB.inter hC, by filter_upwards [h, h'] with ω a b using and_congr a b⟩

theorem Evt.imp {E F : Ω → Prop} (h : Evt P X E) (h' : Evt P X F) : Evt P X fun ω => E ω → F ω := by
  obtain ⟨B, hB, h⟩ := h
  obtain ⟨C, hC, h'⟩ := h'
  exact ⟨Bᶜ ∪ C, hB.compl.union hC, by
    filter_upwards [h, h'] with ω a b
    rw [a, b, mem_union, mem_compl_iff]; tauto⟩

theorem Evt.const (E : Prop) : Evt P X fun _ => E := by
  by_cases h : E
  · exact ⟨univ, .univ, ae_of_all _ fun _ => by simp [h]⟩
  · exact ⟨∅, .empty, ae_of_all _ fun _ => by simp [h]⟩

theorem evt_mem {G : Ω → Y} (h : Recovers P X G) {C : Set Y} (hC : MeasurableSet C) : Evt P X fun ω => G ω ∈ C := by
  obtain ⟨-, f, hf, h⟩ := h
  exact ⟨f ⁻¹' C, hf hC, by filter_upwards [h] with ω a; rw [mem_preimage, a]⟩

theorem evt_lt {F G : Ω → ℝ} (h : Recovers P X F) (h' : Recovers P X G) : Evt P X fun ω => F ω < G ω :=
  evt_mem (Recovers.pair h h') (C := {q : ℝ × ℝ | q.1 < q.2}) (measurableSet_lt measurable_fst measurable_snd)

theorem Recovers.mp {G : Ω → Y} (h : Recovers P X G) {f : Y → Y'} (hf : Measurable f) : Recovers P X fun ω => f (G ω) :=
  Recovers.trans h ⟨N34_5Fin.Recovers.meas h, f, hf, ae_of_all _ fun _ => rfl⟩

theorem Recovers.cst (hX : AEMeasurable X P) (y : Y) : Recovers P X fun _ => y := ⟨hX, fun _ => y, measurable_const, ae_of_all _ fun _ => rfl⟩

theorem Recovers.cg {G G' : Ω → Y} (h : Recovers P X G) (e : ∀ᵐ ω ∂P, G ω = G' ω) : Recovers P X G' := rec_congr h (ae_of_all _ fun _ => rfl) e

/-- **A real variable is read from its lower events.** -/
theorem rec_real (hX : AEMeasurable X P) {F : Ω → ℝ} (h : ∀ a : ℚ, Evt P X fun ω => F ω < a) : Recovers P X F := by
  choose B hB h using h
  let g : R → EReal := fun x => ⨅ a : ℚ, if x ∈ B a then ((a : ℝ) : EReal) else ⊤
  have hg : Measurable g := Measurable.iInf fun a => Measurable.ite (hB a) measurable_const measurable_const
  refine ⟨hX, fun x => (g x).toReal, measurable_ereal_toReal.comp hg, ?_⟩
  filter_upwards [ae_all_iff.2 h] with ω hω
  have e : g (X ω) = ((F ω : ℝ) : EReal) := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun y hy => ?_) (le_iInf fun a => ?_)
    · obtain ⟨a, h1, h2⟩ := EReal.lt_iff_exists_rat_btwn.1 hy
      refine (iInf_le _ a).trans ?_
      have h3 : F ω < a := by exact_mod_cast h1
      rw [ite_eq_left ((hω a).1 h3)]; exact_mod_cast h2.le
    · split_ifs with h1
      · exact_mod_cast ((hω a).2 h1).le
      · exact le_top
  show (g (X ω)).toReal = _
  rw [e, EReal.toReal_coe]

/-- **A limit is read.** -/
theorem rec_lim [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y] [Nonempty Y] {G : ℕ → Ω → Y} {F : Ω → Y}
    (h : ∀ n, Recovers P X (G n)) (hl : ∀ᵐ ω ∂P, Tendsto (fun n => G n ω) atTop (𝓝 (F ω))) : Recovers P X F := by
  have hX := (h 0).1
  choose _ g hg hge using h
  refine ⟨hX, fun x => limUnder atTop fun n => g n x, (StronglyMeasurable.limUnder (l := atTop) fun n => (hg n).stronglyMeasurable).measurable, ?_⟩
  filter_upwards [hl, ae_all_iff.2 hge] with ω h1 h2
  exact (h1.congr fun n => (h2 n).symm).limUnder_eq

/-- **A path at a time is read.** -/
theorem rec_eval {γ : Ω → ℝ → Sph} {τ : Ω → ℝ} (h : Recovers P X γ) (hc : ∀ᵐ ω ∂P, Continuous (γ ω)) (ht : Recovers P X τ) :
    Recovers P X fun ω => γ ω (τ ω) := by
  refine Recovers.cg (Recovers.mp (Recovers.pair ht h) (N46_2Fin.meas_evl 1)) ?_
  filter_upwards [hc] with ω hω
  show N46_2Fin.evl (γ ω) (τ ω * 1) = _
  rw [N46_2Fin.evl_eq hω, mul_one]

/-- **A function which is read at each parameter.** -/
theorem rec_pi {ι : Type} [Countable ι] {G : ι → Ω → Y} (hX : AEMeasurable X P) (h : ∀ i, Recovers P X (G i)) : Recovers P X fun ω i => G i ω := by
  choose _ g hg hge using h
  refine ⟨hX, fun x i => g i x, measurable_pi_iff.2 hg, ?_⟩
  filter_upwards [ae_all_iff.2 hge] with ω h2
  exact funext h2

/-- A finite sum is read. -/
theorem rec_sum {n : ℕ} {G : ℕ → Ω → ℂ} (hX : AEMeasurable X P) (h : ∀ k, Recovers P X (G k)) : Recovers P X fun ω => ∑ k ∈ Finset.range n, G k ω := by
  choose _ g hg hge using h
  refine ⟨hX, fun x => ∑ k ∈ Finset.range n, g k x, Finset.measurable_fun_sum _ fun k _ => hg k, ?_⟩
  filter_upwards [ae_all_iff.2 hge] with ω h2
  exact Finset.sum_congr rfl fun k _ => h2 k

end IGBlueprint.Lib.N53_3Fin.Me
