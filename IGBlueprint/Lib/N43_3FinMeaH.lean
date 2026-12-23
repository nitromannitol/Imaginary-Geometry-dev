import IGBlueprint.Lib.N43_3FinMeaG
import IGBlueprint.Lib.N42_1FinCore
import IGBlueprint.Lib.N8_1FinGiv

/-!
# Node 43.3: the first hit of an interval of the real line, and the stage stopped there

`exists_first`: the first zero of a random continuous function is measurable. `exists_stop`: a regular stage stopped at the
first hit of `[q, ∞)` is a measurable function of the stage and `q`. `path_stopped`: the path of a regular stopped stage.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (cutStage cutT Cont continuous_cutT measurable_cutT measurable_cutStage)
open IGBlueprint.Lib.N8_1Fin (measurableSet_reg)

variable {Ω : Type} [MeasurableSpace Ω]

/-- **The first zero of a random continuous function is measurable.** -/
theorem exists_first {u : Ω → ℝ≥0 → ℝ} (hc : ∀ ω, Continuous (u ω)) (h0 : ∀ ω t, 0 ≤ u ω t)
    (hm : ∀ t, Measurable fun ω => u ω t) :
    ∃ τ : Ω → ℝ≥0∞, Measurable τ ∧ ∀ ω t, IsLeast {t | u ω t = 0} t → τ ω = t := by
  refine ⟨fun ω => sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | u ω t = 0}), measurable_of_Iic fun c => ?_, fun ω t ht => ?_⟩
  · induction c using ENNReal.recTopCoe with
    | top => convert MeasurableSet.univ; ext; simp
    | coe s =>
      have e : (fun ω => sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | u ω t = 0})) ⁻¹' Iic (s : ℝ≥0∞) =
          ⋂ n : ℕ, ⋃ k : ℕ, {ω | u ω (min s (TopologicalSpace.denseSeq ℝ≥0 k)) < 1 / ((n : ℝ) + 1)} := by
        ext ω
        simp only [mem_preimage, mem_Iic, mem_iInter, mem_iUnion, mem_ofPred_eq]
        have hcs : Continuous fun t => u ω (min s t) := (hc ω).comp (continuous_const.min continuous_id)
        constructor
        · intro h n
          have hne : ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | u ω t = 0}).Nonempty := by
            by_contra hn
            rw [not_nonempty_iff_eq_empty.1 hn, sInf_empty] at h
            exact absurd h (by simp)
          have hZ : IsClosed {t | u ω t = 0} := isClosed_eq (hc ω) continuous_const
          have h1 := hZ.csInf_mem hne.of_image (OrderBot.bddBelow _)
          have h2 : ((sInf {t | u ω t = 0} : ℝ≥0) : ℝ≥0∞) ≤ s := le_trans (le_sInf (by
            rintro _ ⟨t, ht, rfl⟩
            exact ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) ht))) h
          have h3 : u ω (min s (sInf {t | u ω t = 0})) = 0 := by
            rw [min_eq_right (ENNReal.coe_le_coe.1 h2)]; exact h1
          have ho : IsOpen {t | u ω (min s t) < 1 / ((n : ℝ) + 1)} := isOpen_lt hcs continuous_const
          obtain ⟨_, h4, k, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _ ho
            ⟨_, by rw [mem_ofPred_eq, h3]; positivity⟩
          exact ⟨k, h4⟩
        · intro h
          obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (s := Icc (0 : ℝ≥0) s) ⟨0, by simp⟩ (hc ω).continuousOn
          have h1 : u ω t₀ = 0 := by
            refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (h0 _ _)
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
            obtain ⟨k, hk⟩ := h n
            have h2 : u ω t₀ ≤ u ω (min s (TopologicalSpace.denseSeq ℝ≥0 k)) := hmin ⟨zero_le, min_le_left _ _⟩
            linarith
          have h3 : (t₀ : ℝ≥0∞) ∈ (fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | u ω t = 0} := ⟨t₀, h1, rfl⟩
          exact (sInf_le h3).trans (ENNReal.coe_le_coe.2 ht₀.2)
      rw [e]
      exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => measurableSet_lt (hm _) measurable_const
  · refine le_antisymm (sInf_le ⟨t, ht.1, rfl⟩) (le_sInf ?_)
    rintro _ ⟨t', ht', rfl⟩
    exact ENNReal.coe_le_coe.2 (ht.2 ht')

/-- A constant stage. -/
def still : Stage := ⟨⟨fun _ => 0, fun _ _ _ => 0, 0⟩, fun _ => 0⟩

theorem cont_still : Cont still := ⟨⟨continuous_const, fun _ _ => continuous_const⟩, continuous_const⟩

theorem cont_reg {a : Stage} (h : a ∈ N8_1Fin.Reg) : Cont a := ⟨h.1.1, h.2.1.1⟩

/-- **A regular stage stopped at the first hit of `[q, ∞)`** is measurable. -/
theorem exists_stop {Y : Ω → Stage} {q : Ω → ℝ} (hY : Measurable Y) (hq : Measurable q) :
    ∃ Z : Ω → Stage, Measurable Z ∧ ∀ ω, Y ω ∈ N8_1Fin.Reg → ∀ t : ℝ≥0,
      IsLeast {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (Y ω).life ∧ (Y ω).η t ∈ Complex.ofReal '' Ici (q ω)} t →
        Z ω = RootData.stopped (Y ω) t := by
  let Y' : Ω → Stage := fun ω => if Y ω ∈ N8_1Fin.Reg then Y ω else still
  have hY' : Measurable Y' := Measurable.ite (measurableSet_reg.preimage hY) hY measurable_const
  have hc : ∀ ω, Cont (Y' ω) := fun ω => by
    by_cases h : Y ω ∈ N8_1Fin.Reg
    · show Cont (ite _ _ _); rw [ite_eq_left h]; exact cont_reg h
    · show Cont (ite _ _ _); rw [ite_eq_right h]; exact cont_still
  have hl : Measurable fun ω => (Y' ω).life := PathMeasurable.measurable_life.comp hY'
  let v : Ω → ℝ≥0 → ℂ := fun ω t => (Y' ω).η (cutT t (Y' ω).life)
  have hvc : ∀ ω, Continuous (v ω) := fun ω => (hc ω).2.comp (continuous_cutT _)
  have hvm : ∀ t, Measurable fun ω => v ω t := fun t => by
    have h1 : Measurable (Function.uncurry fun (t : ℝ≥0) ω => (Y' ω).η t) :=
      measurable_uncurry_of_continuous_of_measurable (fun ω => (hc ω).2) fun t => (PathMeasurable.measurable_eta_at t).comp hY'
    exact h1.comp ((measurable_cutT.comp (measurable_const.prodMk hl)).prodMk measurable_id)
  have hz : ∀ (z : ℂ) (q : ℝ), z.im ^ 2 + max (q - z.re) 0 ^ 2 = 0 ↔ z ∈ Complex.ofReal '' Ici q := fun z q => by
    constructor
    · intro h
      have h1 : z.im = 0 := by nlinarith [sq_nonneg z.im, sq_nonneg (max (q - z.re) 0)]
      have h2 : max (q - z.re) 0 = 0 := by nlinarith [sq_nonneg z.im, sq_nonneg (max (q - z.re) 0)]
      refine ⟨z.re, ?_, Complex.ext rfl (by simp [h1])⟩
      have h3 := le_max_left (q - z.re) 0
      rw [h2] at h3
      show q ≤ z.re
      linarith
    · rintro ⟨x, hx, rfl⟩
      have hx' : q ≤ x := hx
      simp [hx']
  obtain ⟨τ, hτ, h⟩ := exists_first (u := fun ω t => (v ω t).im ^ 2 + max (q ω - (v ω t).re) 0 ^ 2)
    (fun ω => ((Complex.continuous_im.comp (hvc ω)).pow 2).add
      (((continuous_const.sub (Complex.continuous_re.comp (hvc ω))).max continuous_const).pow 2))
    (fun ω t => by positivity)
    (fun t => ((Complex.measurable_im.comp (hvm t)).pow_const 2).add
      (((hq.sub (Complex.measurable_re.comp (hvm t))).max measurable_const).pow_const 2))
  refine ⟨fun ω => cutStage (Y' ω) (min (τ ω) (Y' ω).life), measurable_cutStage hY' hc (hτ.min hl) fun ω => min_le_right _ _,
    fun ω hω t ht => ?_⟩
  have e : Y' ω = Y ω := ite_eq_left hω
  have hcut : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ (Y ω).life → cutT s (Y ω).life = s := fun s hs => by
    unfold cutT; rw [min_eq_left hs, ENNReal.toNNReal_coe]
  have hle : ∀ s : ℝ≥0, cutT s (Y ω).life ≤ s ∧ (cutT s (Y ω).life : ℝ≥0∞) ≤ (Y ω).life := fun s => by
    have h1 : (cutT s (Y ω).life : ℝ≥0∞) = min (s : ℝ≥0∞) (Y ω).life :=
      ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))
    exact ⟨ENNReal.coe_le_coe.1 (h1 ▸ min_le_left _ _), h1 ▸ min_le_right _ _⟩
  have h1 : τ ω = t := h ω t ⟨by
    show (v ω t).im ^ 2 + max (q ω - (v ω t).re) 0 ^ 2 = 0
    rw [hz]
    show (Y' ω).η (cutT t (Y' ω).life) ∈ _
    rw [e, hcut t ht.1.1]; exact ht.1.2, fun s hs => by
    have hs' : (v ω s).im ^ 2 + max (q ω - (v ω s).re) 0 ^ 2 = 0 := hs
    rw [hz] at hs'
    have hs2 : (Y' ω).η (cutT s (Y' ω).life) ∈ Complex.ofReal '' Ici (q ω) := hs'
    rw [e] at hs2
    exact (ht.2 ⟨(hle s).2, hs2⟩).trans (hle s).1⟩
  show cutStage (Y' ω) (min (τ ω) (Y' ω).life) = _
  rw [e, h1, min_eq_left ht.1.1]
  unfold cutStage
  rw [ite_eq_right ENNReal.coe_ne_top, ENNReal.toNNReal_coe]

theorem im_reg {a : Stage} (h : a ∈ N8_1Fin.Reg) (t : ℝ≥0) : 0 ≤ (a.η t).im :=
  StrongMarkov.im_nonneg_of_rat h.2.1.1 h.2.2.2.2.1 t

section Path

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- **The path of a regular stopped stage.** -/
theorem path_stopped {a : Stage} (h : a ∈ N8_1Fin.Reg) (t : ℝ≥0) :
    (RootData.stopped a t).path = Curve.ofRaw (PathMeasurable.raw (RootData.stopped a t)) ∧
      (RootData.stopped a t).path.trace ⊆ closure half := by
  have hη : Continuous (RootData.stopped a t).η := h.2.1.1.comp (continuous_const.min continuous_id)
  have hend : (RootData.stopped a t).endPoint = pt (a.η t) := by
    show ite _ _ _ = _
    rw [ite_eq_right (show ¬ (RootData.stopped a t).life = ⊤ from ENNReal.coe_ne_top)]
    show pt (a.η (min t ((t : ℝ≥0∞)).toNNReal)) = _
    rw [ENNReal.toNNReal_coe, min_self]
  have hg : RootData.stopped a t ∈ PathMeasurable.good := by
    refine ⟨hη, fun m => ⟨⌈(t : ℝ)⌉₊, fun q hq => ?_⟩⟩
    have h1 : t ≤ (q : ℝ).toNNReal := by
      rw [← NNReal.coe_le_coe]
      exact ((Nat.le_ceil _).trans hq).trans (Real.le_coe_toNNReal _)
    have h2 : pt ((RootData.stopped a t).η (q : ℝ).toNNReal) = PathMeasurable.endPt (RootData.stopped a t) := by
      show pt (a.η (min t _)) = _
      rw [min_eq_left h1, PathMeasurable.endPt_eq hη, hend]
    rw [h2, dist_self]; positivity
  have hp : ∀ z : ℂ, 0 ≤ z.im → pt z ∈ closure half := fun z hz => N4_1.pt_mem_closure_half hz
  refine ⟨PathMeasurable.path_eq_raw hg, ?_⟩
  rw [PathMeasurable.path_eq_raw hg]
  refine N2_3.trace_ofRaw_subset fun u => ?_
  rw [PathMeasurable.raw_apply, ite_eq_left hg]
  unfold Stage.fromTime
  split_ifs
  · exact hp _ (im_reg h _)
  · rw [hend]; exact hp _ (im_reg h _)

end Path

end IGBlueprint.Lib.N43_3Fin
