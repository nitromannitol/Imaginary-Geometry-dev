import IGBlueprint.Lib.N69_4FinUseRnd
import IGBlueprint.Lib.N69_4FinUseWrd
import IGBlueprint.Lib.N69_1FinPas
import IGBlueprint.Lib.N64_6FinLaw
import IGBlueprint.Lib.N69_3FinChd

/-!
# Gap by gap: the word of a gap as a measurable function of the banks

`Okw`: what is used about the word of the outward data. `word_unique`: the law of the field determines it. **`exists_word`**: it can be chosen measurably.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_4Use

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (dual_flowing tipSteps tipSteps_valid)
open IGBlueprint.Lib.N47_2Fin.Wal (norms measurableSet_norms fw_word)
open IGBlueprint.Lib.N47_3Fin (crd)

attribute [-instance] curveTopology

variable {K : ℝ} {b : Steps} {D : HitBook} {F : SphereMap} {G : HField} {W : Word}

/-- The data with a given word. -/
abbrev tp (K : ℝ) (W : Word) : Steps := tipSteps (dual K) W 0

/-- What is used about the word of the outward data. -/
structure Okw (K : ℝ) (W : Word) : Prop where
  norm : W ∈ norms (dual K)
  leg : ((tp K W).innerWord K).legal
  fil : ∀ s r, 0 ≤ r → ((tp K W).innerWord K).cum s r ≤ crit K
  fst : Fst K ((tp K W).innerWord K)

theorem tp_word (hW : W ∈ norms (dual K)) : (tp K W).word (dual K) 0 0 = W := by
  refine Eq.trans ?_ hW.2
  unfold Word.atNewRoot
  refine N63_6Fin.word_congr_ae (tipSteps_valid _ _) ?_ (S := ∅) finite_empty (fun y _ => ?_) _
  · exact N7_3Fin.breaks_valid W (dual K)
  · show W.heights (dual K) y + -0 * chi (dual K) = _
    simp

theorem tp_law (hK : 4 < K) (hW : W ∈ norms (dual K)) : (tp K W).law = W.field (dual K) := by
  have h := N42_1Fin.field_word (dual_flowing hK).1 (tipSteps_valid (k := dual K) W 0)
  rw [show (tipSteps (dual K) W 0).word (dual K) 0 0 = W from tp_word hW] at h
  exact h.symm

/-- The word of a cell. -/
theorem okw_of (hK : 4 < K) (hb : b.valid) (hl : (b.innerWord K).legal) (hc : ∀ s r, 0 ≤ r → (b.innerWord K).cum s r ≤ crit K) (hf : Fst K (b.innerWord K)) :
    Okw K (b.word (dual K) 0 0) := by
  have e : (tp K (b.word (dual K) 0 0)).innerWord K = b.innerWord K := N69_2Fin.inner_word hK hb
  have h1 : (b.word (dual K) 0 0).ordered := N5_2.word_ordered _ _ _ _
  have h2 : (b.word (dual K) 0 0).atNewRoot (dual K) 0 = b.word (dual K) 0 0 := fw_word (dual_flowing hK).1 hb
  have h3 : b.word (dual K) 0 0 ∈ norms (dual K) := ⟨h1, h2⟩
  generalize b.word (dual K) 0 0 = W at e h3
  rw [← e] at hl hc hf
  exact ⟨h3, hl, hc, hf⟩

/-- **The programs in a gap depend on the word of the data only.** -/
theorem gapB_tp (hK : 4 < K) (hb : b.valid) (h : GapB D K F (tp K (b.word (dual K) 0 0)) G) : GapB D K F b G := by
  obtain ⟨S, hS, e⟩ := N69_3Fin.tip_agree hK hb
  have e1 : ∀ q, runB D K F b q G = runB D K F (tp K (b.word (dual K) 0 0)) q G := fun q =>
    runB_congr (N63_6Fin.word_congr_ae (tipSteps_valid _ _) hb hS e _).symm q G
  have e2 : ∀ q, wayB D K F b q G = wayB D K F (tp K (b.word (dual K) 0 0)) q G := fun q => by unfold wayB; rw [e1]
  have e3 : chdB K b G = chdB K (tp K (b.word (dual K) 0 0)) G := by
    have : (tp K (b.word (dual K) 0 0)).innerWord K = b.innerWord K := N69_2Fin.inner_word hK hb
    unfold chdB crd; rw [this]
  have e4 : tipSteps (dual K) ((tp K (b.word (dual K) 0 0)).word (dual K) 0 0) 0 = tipSteps (dual K) (b.word (dual K) 0 0) 0 := by
    rw [N63_6Fin.word_congr_ae (tipSteps_valid _ _) hb hS e _]
  have h8 := h.pth
  rw [e4] at h8
  refine (⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h8⟩ : GapB D K F b G)
  all_goals clear h8 e4
  all_goals generalize tp K (b.word (dual K) 0 0) = b' at h e1 e2 e3
  · intro q hq; rw [e1]; exact h.done q hq
  · intro q hq; rw [e2]; exact h.simple q hq
  · intro q hq; rw [e2]; exact h.start q hq
  · intro q hq; rw [e2]; exact h.finish q hq
  · intro q hq; rw [e2, e3]; exact h.chord q hq
  · rw [e3]; exact h.half
  · rw [e3]; simp only [e2]; exact h.dense

theorem okw_iff : Okw K W ↔ W ∈ norms (dual K) ∧ ((tp K W).innerWord K).legal ∧ (∀ s r, 0 ≤ r → ((tp K W).innerWord K).cum s r ≤ crit K) ∧
    (((tp K W).innerWord K).ordered ∧ Fst K ((tp K W).innerWord K)) := by
  constructor
  · intro h; exact And.intro h.norm (And.intro h.leg (And.intro h.fil (And.intro h.leg.1 h.fst)))
  · rintro ⟨h1, h2, h3, -, h4⟩; exact ⟨h1, h2, h3, h4⟩

/-- The inner word of the data. -/
def iw (K : ℝ) (W : Word) : Word := (tp K W).innerWord K

theorem slice {f : Word × ℝ → Word} (hf : Measurable f) : Measurable fun W => f (W, 0) := hf.comp (measurable_id.prodMk measurable_const)

theorem meas_iw (hK : 4 < K) : Measurable (iw K) := slice (N47_2Fin.Wal.measurable_inner hK)

theorem meas_okw (hK : 4 < K) : MeasurableSet {W : Word | Okw K W} := by
  have m := meas_iw hK
  have n1 : MeasurableSet {W | (iw K W).legal} := N47_2FinLaw.meas_leg m
  have n2 : MeasurableSet {W | ∀ s r, 0 ≤ r → (iw K W).cum s r ≤ crit K} := N47_2FinLaw.meas_fil m K
  have n3 : MeasurableSet {W | (iw K W).ordered ∧ Fst K (iw K W)} := (meas_fst hK).preimage m
  have n0 : MeasurableSet {W | W ∈ norms (dual K)} := measurableSet_norms
  have e : {W : Word | Okw K W} = {W | W ∈ norms (dual K)} ∩ ({W | (iw K W).legal} ∩ ({W | ∀ s r, 0 ≤ r → (iw K W).cum s r ≤ crit K} ∩
      {W | (iw K W).ordered ∧ Fst K (iw K W)})) := Set.ext fun W => okw_iff
  rw [e]
  exact n0.inter (n1.inter (n2.inter n3))

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]

/-- **The word chosen from the law of the field.** -/
theorem exists_word (hK : 4 < K) (L : Kernel X HField) [IsMarkovKernel L] {E : X × HField → HField} (hE : Measurable E) (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ V : X → Word, Measurable V ∧ ∃ M : Set X, MeasurableSet M ∧ (∀ x ∈ M, Okw K (V x) ∧ (V x).field (dual K) = (L x).map fun h => E (x, h)) ∧
      ∀ᵐ x ∂μ, ∀ W, Okw K W → W.field (dual K) = (L x).map (fun h => E (x, h)) → x ∈ M ∧ V x = W := by
  set Λ : Kernel X HField := (Kernel.id ×ₖ L).map E with hΛ
  have e : ∀ x, Λ x = (L x).map fun h => E (x, h) := fun x => by
    rw [hΛ, Kernel.map_apply _ hE, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Measure.map_map hE measurable_prodMk_left]; rfl
  have hk := dual_flowing hK
  have hS : MeasurableSet {p : X × Word | Okw K p.2 ∧ p.2.field (dual K) = Λ p.1} := by
    have : ∀ W : Word, IsProbabilityMeasure (W.field (dual K)) := fun W => N7_1F.isProb_word (dual K) W
    refine (measurable_snd (meas_okw hK)).inter ?_
    exact InteractingSLE.Exist.Param12.measurableSet_eq_measure (F := fun p : X × Word => p.2.field (dual K)) (G := fun p => Λ p.1)
      ((N42_1Fin.measurable_wfield (dual K)).comp measurable_snd) (Λ.measurable.comp measurable_fst) fun p => inferInstance
  obtain ⟨V, hV, hV'⟩ := N64_2Fin.select hS μ
  refine ⟨V, hV, {x | (x, V x) ∈ {p : X × Word | Okw K p.2 ∧ p.2.field (dual K) = Λ p.1}}, (measurable_id.prodMk hV) hS, fun x hx => ⟨hx.1, hx.2.trans (e x)⟩, ?_⟩
  filter_upwards [hV'] with x hx W h1 h2
  have h3 := hx ⟨W, h1, h2.trans (e x).symm⟩
  exact ⟨h3, N64_6Fin.norms_inj hk.1 h3.1.norm h1.norm (h3.2.trans ((e x).trans h2.symm))⟩

end IGBlueprint.Lib.N69_4Use
