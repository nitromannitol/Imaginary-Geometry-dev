import IGBlueprint.Lib.N1_1
import IGBlueprint.Lib.N1_1Runs
import IGBlueprint.Lib.N61_1U
import InteractingSLE.Spec.Sec4.ZeroMarks

/-!
# Node 1.3, part M3: the one-force reading of chordal SLE with a weight-0 mark

A mark of weight `0` does not change the evolution (Leo's `IsIntegratedSLEEvolution.compEmb`):
an evolution of a word whose weights are all `0` is an evolution of the bare word
(`evolves_bare`). Hence:

* the path law of every stage law of such a word is `chordal q .bare` (`hasLawOn_bare`);
* the lifetime is infinite, since a weight-`0` word never meets the threshold
  (`life_eq_top`);
* the driver is `√q B`, so the quadratic variation is `q` (in `body_right`);
* the mark is the force image of the driver (`N2_1.ae_reciprocal_transports`), read on the
  measurable set `MarkSet` (`mem_markSet_of_transports`).

The left side follows by reflection, since the bare chordal law is mirror symmetric
(`inChart_left_bare`). `oneBody_bare` is the body of `OneForceConclusion s (fun _ => chordal q .bare) q 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_3

open IGBlueprint IGBlueprint.Lib.N1_1 InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.StageLaw (reg reg_eq)

/-! ### Words -/

theorem ordered_bare : Word.bare.ordered := by
  unfold Word.ordered InteractingSLE.IsOrderedForceWord
  exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

theorem ordered_right {x : ℝ} (hx : 0 ≤ x) (ρ : ℝ) : (Word.one .right x ρ).ordered := by
  have h1 : (Word.one .right x ρ).right.length = 1 := rfl
  unfold Word.ordered InteractingSLE.IsOrderedForceWord
  refine ⟨fun i => i.elim0, fun i => i.elim0, fun i j _ => ?_, fun i => ?_⟩
  · rcases i with ⟨a, ha⟩
    rcases j with ⟨b, hb⟩
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    exact le_rfl
  · rw [xR_one_right' x ρ i]
    exact hx

theorem rhoR_right (x : ℝ) (i : Fin (Word.one .right x 0).right.length) :
    (Word.one .right x 0).ρR i = 0 := by
  rcases i with ⟨k, hk⟩
  have h1 : (Word.one .right x 0).right.length = 1 := rfl
  obtain rfl : k = 0 := by omega
  rfl

theorem rhoL_left (x : ℝ) (i : Fin (Word.one .left x 0).left.length) :
    (Word.one .left x 0).ρL i = 0 := by
  rcases i with ⟨k, hk⟩
  have h1 : (Word.one .left x 0).left.length = 1 := rfl
  obtain rfl : k = 0 := by omega
  rfl

/-! ### Dropping the weight-0 marks -/

/-- **A weight-0 mark does not change the evolution.** -/
theorem evolves_bare {q : ℝ} {w : Word} (hL : ∀ i, w.ρL i = 0) (hR : ∀ i, w.ρR i = 0)
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {X : Ω → Drive} {B : ℝ≥0 → Ω → ℝ} (h : Evolves q w P F X B) : Evolves q .bare P F X B := by
  haveI : IsEmpty (Fin Word.bare.left.length) := Fin.isEmpty'
  haveI : IsEmpty (Fin Word.bare.right.length) := Fin.isEmpty'
  have h' := h.2.compEmb
    (OrderEmbedding.ofIsEmpty : Fin Word.bare.left.length ↪o Fin w.left.length)
    (OrderEmbedding.ofIsEmpty : Fin Word.bare.right.length ↪o Fin w.right.length)
    (fun i _ => hL i) (fun i _ => hR i)
  refine ⟨h.1, ?_⟩
  convert h' using 1 <;> funext i <;> exact isEmptyElim i

theorem not_threshold_zero {nL nR : ℕ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    (hL : ∀ i, ρL i = 0) (hR : ∀ i, ρR i = 0) (w₀ : ℝ) (vL : Fin nL → ℝ) (vR : Fin nR → ℝ) :
    ¬ InteractingSLE.ForceWord.ThresholdCondition ρL ρR w₀ vL vR := by
  rintro (h | h)
  · rw [Finset.sum_eq_zero fun i _ => hL i] at h
    norm_num at h
  · rw [Finset.sum_eq_zero fun i _ => hR i] at h
    norm_num at h

/-- **A weight-0 word never meets the threshold**: the lifetime is infinite. -/
theorem life_eq_top {q : ℝ} {w : Word} (hL : ∀ i, w.ρL i = 0) (hR : ∀ i, w.ρR i = 0)
    {e : Experiment} {X : e.space → Stage} (hrun : Runs q w e.law X) :
    ∀ᵐ ω ∂e.law, (X ω).life = ⊤ := by
  obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hrun
  filter_upwards [hEv.2.2.2.2.2, hae] with ω hp hfg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h0, hT⟩ := hp
  obtain ⟨hW, hV, -⟩ := hfg.1
  by_contra hne
  have hT' : (((X ω).life.toNNReal : ℝ≥0) : ℝ≥0∞) = (X ω).life := ENNReal.coe_toNNReal hne
  rcases (zero_le : (0 : ℝ≥0) ≤ (X ω).life.toNNReal).eq_or_lt with h | h
  · refine not_threshold_zero hL hR 0 _ _ (h0 ?_)
    show (X ω).life = 0
    rw [← hT', ← h]
    rfl
  · refine not_threshold_zero hL hR ((X ω).W (X ω).life.toNNReal)
      (fun i => (X ω).toDrive.left w i (X ω).life.toNNReal)
      (fun i => (X ω).toDrive.right w i (X ω).life.toNNReal)
      (hT _ h hT' _ _ _ ((Continuous.tendsto ?_ _).mono_left nhdsWithin_le_nhds))
    exact hW.prodMk ((continuous_pi fun (i : Fin w.left.length) => hV .left i.val).prodMk
      (continuous_pi fun (i : Fin w.right.length) => hV .right i.val))

/-- **The path law of a weight-0 word is the bare chordal law.** -/
theorem hasLawOn_bare {q : ℝ} (hq : 0 < q) {w : Word} (hL : ∀ i, w.ρL i = 0)
    (hR : ∀ i, w.ρR i = 0) {ν : Measure Stage} (hν : IsStageLaw q w ν) :
    HasLawOn ν Stage.path (chordal q .bare) := by
  have hp := N61_1.aemeasurable_path_of hν
  refine ⟨hp, ?_⟩
  obtain ⟨e, Y, ⟨hYm, ⟨F, B, hEv⟩, hae⟩, -, hlaw⟩ := hν
  subst hlaw
  have hEb := evolves_bare hL hR hEv
  have hS : IsStageLaw q .bare (stageLaw q .bare) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hq ordered_bare)
  obtain ⟨e₂, X₂, F₂, B₂, h₂, E₂⟩ := N61_1.map_path_eq hq hS (N61_1.aemeasurable_path_of hS)
  show (e.law.map Y).map Stage.path = (stageLaw q .bare).map Stage.path
  rw [E₂, ← N2_1.law_eq hq ordered_bare hEb h₂,
    AEMeasurable.map_map_of_aemeasurable N61_1.measurable_pathOf.aemeasurable
      (N2_1.aemeasurable_killed hq hEb),
    AEMeasurable.map_map_of_aemeasurable hp hYm.aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [hae, hEv.2.2.2.2.2] with ω h h3
  exact (N61_1.pathOf_killed .bare h.2 h.1.1 h3.1).symm

/-! ### The mark is the force image of the driver -/

open Classical in
theorem mem_markSet_of_transports {a : Stage} {x : ℝ} (hx : 0 ≤ x) (ρ : ℝ)
    (hW : Continuous a.W) (hV : ∀ s i, Continuous (a.V s i)) (hW0 : a.W 0 = 0)
    (hl : a.life = ⊤) (htr : a.toDrive.transports (.one .right x ρ)) : a ∈ MarkSet x := by
  refine ⟨decide_eq_true ⟨hW, hV⟩, hW0, mem_iInter.2 fun r => ?_⟩
  have h1 : (Word.one .right x ρ).right.length = 1 := rfl
  set t : ℝ≥0 := (r : ℝ).toNNReal with ht
  obtain ⟨-, hR⟩ := htr t (by rw [hl]; exact ENNReal.coe_lt_top)
  obtain ⟨v, hv, hEq⟩ := hR ⟨0, by omega⟩
  rw [xR_one_right'] at hv
  have hsc : Continuous (a.toDrive.stopW t) := hW.comp (continuous_const.min continuous_id)
  have hs0 : a.toDrive.stopW t 0 = 0 := by
    show a.W (min t 0) = 0
    rw [min_eq_right (show (0 : ℝ≥0) ≤ t from bot_le)]
    exact hW0
  have hv' := isRightForceImage_rightImg hsc hs0 hx
  have e1 : a.V .right 0 t = v t := hEq (show t ∈ Icc 0 t from ⟨bot_le, le_rfl⟩)
  have e2 : v t = rightImg (fun s : ℝ => a.toDrive.stopW t s.toNNReal) x t :=
    (hv.2.2.2 t).trans (hv'.2.2.2 t).symm
  have e3 : rightImg (wR a.W) x t =
      rightImg (fun s : ℝ => a.toDrive.stopW t s.toNNReal) x t := by
    refine InteractingSLE.Supp8.GB6.rightImg_congr (hsc.comp continuous_real_toNNReal)
      t.coe_nonneg fun s hs => ?_
    show a.W s.toNNReal = a.W (min t s.toNNReal)
    rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hs.2)]
  show a.V .right 0 t = rightImg (wR (reg a.W)) x (t : ℝ)
  rw [reg_eq hW, e1, e2, e3]

/-! ### The body for a right mark -/

/-- **The body of the one-force conclusion at a right mark of weight 0.** -/
theorem body_right {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : 0 ≤ x) :
    ∃ ν, IsStageLaw q (.one .right x 0) ν ∧ HasLawOn ν Stage.path (chordal q .bare) ∧
      N1_2.QVBody ν q ∧ ∀ᵐ a ∂ν, a.life = ⊤ ∧ a.toDrive.transports (.one .right x 0) := by
  have hL : ∀ i, (Word.one .right x 0).ρL i = 0 := fun i => i.elim0
  have hR : ∀ i, (Word.one .right x 0).ρR i = 0 := rhoR_right x
  obtain ⟨ν, hν⟩ := StageLaw.exists_isStageLaw hq (ordered_right hx 0)
  refine ⟨ν, hν, hasLawOn_bare hq hL hR hν, ?_⟩
  obtain ⟨e, Y, hrun, -, hlaw⟩ := hν
  have hlife := life_eq_top hL hR hrun
  obtain ⟨hYm, ⟨F, B, hEv⟩, hae⟩ := hrun
  subst hlaw
  haveI := hEv.1
  refine ⟨qvBody_map hYm fun T m u hF => ?_, ?_⟩
  · have h := qv_of_decomp (P := e.law) (W := fun t ω => (Y ω).W t) (B := B) (σ := Real.sqrt q)
      hEv.2.1.1.toIsPreBrownianReal (fun t => (hEv.2.1.2.1 t).mono (F.le t) le_rfl)
      (fun t => (measurable_stage_W t).comp hYm) ?_ hF
    · rwa [Real.sq_sqrt hq.le] at h
    · filter_upwards [hEv.2.1.1.cont, hEv.2.2.2.2.2, hlife] with ω hc hp hl
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hweq, -⟩ := hp
      refine ⟨hc, fun _ => 0, fun T => intervalIntegrable_const, fun t => ?_⟩
      have ht : (t : ℝ≥0∞) < (Drive.life ∘ (Stage.toDrive ∘ Y)) ω := by
        show (t : ℝ≥0∞) < (Y ω).life
        rw [hl]
        exact ENNReal.coe_lt_top
      have h2 := hweq t ht
      simp only [hL, hR, zero_div, intervalIntegral.integral_zero, Finset.sum_const_zero,
        add_zero] at h2
      simp only [intervalIntegral.integral_zero, add_zero]
      exact h2
  · have htr := N2_1.ae_reciprocal_transports hEv
    have hm : MeasurableSet {a : Stage | a.life = ⊤ ∧ a ∈ MarkSet x} :=
      (stage_meas.2.2.1 (measurableSet_singleton ⊤)).inter (measurableSet_markSet x)
    have h2 : ∀ᵐ a ∂(e.law.map Y), a.life = ⊤ ∧ a ∈ MarkSet x := by
      rw [ae_map_iff hYm.aemeasurable hm]
      filter_upwards [hlife, htr, hae, hEv.2.2.2.2.2] with ω hl ht hf hp
      exact ⟨hl, mem_markSet_of_transports hx 0 hf.1.1 hf.1.2.1 hp.1 hl ht.2⟩
    filter_upwards [h2] with a ha
    exact ⟨ha.1, transports_of_mem_markSet hx 0 ha.2⟩

theorem oneBody_right {q : ℝ} (hq : 0 < q) : OneBody .right (fun _ => chordal q .bare) q 0 := by
  refine ⟨hq.le, by norm_num, fun x hx => ?_⟩
  have hsx : Side.right.sign * x = x := one_mul x
  rw [hsx]
  obtain ⟨ν, h1, h2, h3, h4⟩ := body_right hq hx
  exact ⟨ν, h1, h2, h3, h4, fun h0 => absurd h0 hq.ne'⟩

/-! ### The left side, by reflection -/

/-- **The bare chordal law is mirror symmetric.** -/
theorem inChart_left_bare {q : ℝ} (hq : 0 < q) :
    inChart Side.left.toRight (chordal q .bare) = chordal q .bare := by
  obtain ⟨ν, hν, hlaw, -, -⟩ := body_right hq (le_refl (0 : ℝ))
  have h2 := isStageLaw_refl hν
  have hgood : ∀ᵐ a ∂ν, a ∈ PathMeasurable.good := by
    obtain ⟨e, X, ⟨hXm, -, hgen⟩, hX⟩ := hν
    rw [← hX.2]
    exact (ae_map_iff hXm.aemeasurable PathMeasurable.measurableSet_good).2
      (by filter_upwards [hgen] with ω hω; exact PathMeasurable.good_of_generated hω.2)
  have h1 := hasLawOn_refl hlaw hgood
  have h3 := hasLawOn_bare hq (rhoL_left _) (fun i => i.elim0) h2
  rw [toRight_left, ← h1.2]
  exact h3.2

/-- **M3**: the body of `OneForceConclusion s (fun _ => chordal q .bare) q 0`, for `0 < q`. -/
theorem oneBody_bare (s : Side) {q : ℝ} (hq : 0 < q) :
    OneBody s (fun _ => chordal q .bare) q 0 := by
  refine oneBody_of_right s _ q 0 ?_
  cases s
  · show OneBody .right (fun _ => inChart Side.left.toRight (chordal q .bare)) q 0
    rw [inChart_left_bare hq]
    exact oneBody_right hq
  · show OneBody .right (fun _ => inChart Side.right.toRight (chordal q .bare)) q 0
    rw [toRight_right, inChart_id]
    exact oneBody_right hq

end IGBlueprint.Lib.N1_3

