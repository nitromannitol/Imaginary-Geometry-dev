import IGBlueprint.Lib.N51_1FinLst
import IGBlueprint.Lib.N64_2FinMsC
import IGBlueprint.Lib.N49_1FinLaw
import IGBlueprint.Lib.N21_1PairRadialReflect
import IGBlueprint.Lib.N40_2RepTurnA

/-!
# Node 66.3, used part: for the plain word both sides of the fusion occur

The reflection of the angles exchanges the two sides of the fusion at `i` and keeps the law of the radial path of the plain word (uniqueness of the radial
law). So neither side has probability zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N66_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Open35_3)
open IGBlueprint.Lib.N36_2Fin.Rad (cw circ_eq legal_cw)
open IGBlueprint.Lib.N21_1Pair (ordered_cut_iff cut_atGap_sum radial_adapted_coordinates adapted_radial_of_coordinates cotInt_reflect noCollisionTime_orient)

/-- The reflection of the radial data of the plain word at `i`. -/
def mir (r : Radial) : Radial := ⟨fun t => 2 * π - r.W t, fun i t => if i < 3 then 4 * π - r.V (2 - i) t else r.V i t, r.life⟩

variable {K : ℝ} {r : Radial}

/-- The word of `i`. -/
abbrev cI (K : ℝ) : CircleWord := cw (π / 2) K

/-- The opposite mark. -/
def op (i : (cI K).Idx) : (cI K).Idx := Fin.rev (n := 3) i

theorem op_op (i : (cI K).Idx) : op (op i) = i := Fin.rev_rev (n := 3) i

def opE : (cI K).Idx ≃ (cI K).Idx := ⟨op, op, op_op, op_op⟩

theorem idx_lt (i : (cI K).Idx) : i.val < 3 := i.isLt

theorem op_val (i : (cI K).Idx) : (op i).val = 2 - i.val :=
  (Fin.val_rev (n := 3) i).trans (by omega)

theorem ρ_op (i : (cI K).Idx) : (cI K).ρ (op i) = (cI K).ρ i := by
  change Fin 3 at i
  fin_cases i <;> rfl

theorem off_zero (i : (cI K).Idx) : (cI K).offset i = 0 := by
  have : (cI K).turns i = 0 := by change Fin 3 at i; fin_cases i <;> rfl
  unfold CircleWord.offset; rw [this]; simp

theorem v_op (i : (cI K).Idx) : (cI K).v (op i) = 4 * π - (cI K).v i := by
  change Fin 3 at i
  fin_cases i
  · show 2 * (π / 2) + 2 * π = 4 * π - 2 * (π / 2); ring
  · show 2 * π = 4 * π - 2 * π; ring
  · show 2 * (π / 2) = 4 * π - (2 * (π / 2) + 2 * π); ring

theorem mir_V (i : (cI K).Idx) (t : ℝ≥0) : (mir r).V i.val t = 4 * π - r.V (op i).val t := by
  show (if i.val < 3 then _ else _) = _
  rw [ite_eq_left (idx_lt i), op_val]

theorem mir_gap (i : (cI K).Idx) : (mir r).gap (cI K) i = fun t => 2 * π - r.gap (cI K) (op i) t := by
  funext t
  unfold Radial.gap
  rw [mir_V, off_zero, off_zero]
  show _ - (2 * π - r.W t) = _; ring

theorem mir_ordered {t : ℝ≥0} (h : (r.atCut (cI K) t).ordered) : ((mir r).atCut (cI K) t).ordered := by
  rw [ordered_cut_iff] at h ⊢
  simp only [mir_gap]
  exact ⟨fun i j hij => sub_le_sub_left (h.1 (Fin.rev_le_rev.2 hij)) _, fun i => ⟨by linarith [(h.2 (op i)).2], by linarith [(h.2 (op i)).1]⟩⟩

theorem mir_atGap (t : ℝ≥0) (e : ℝ) : ((mir r).atCut (cI K) t).atGap e = (r.atCut (cI K) t).atGap (2 * π - e) := by
  rw [cut_atGap_sum, cut_atGap_sum, ← Equiv.sum_comp opE]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (if (mir r).gap (cI K) (op i) t = e then (cI K).ρ (op i) else 0) = _
  rw [mir_gap, op_op, ρ_op]
  have he : 2 * π - r.gap (cI K) i t = e ↔ r.gap (cI K) i t = 2 * π - e := by constructor <;> intro h <;> linarith
  simp only [he]

theorem mir_killed (t : ℝ≥0) : ((mir r).atCut (cI K) t).killed ↔ (r.atCut (cI K) t).killed := by
  simp only [CircleWord.killed, mir_atGap, sub_zero, sub_self, or_comm]

theorem mir_frozen (h : r.frozen (cI K)) : (mir r).frozen (cI K) := by
  refine ⟨continuous_const.sub h.1, fun n => ?_, fun n hn => ?_, fun t ht => ⟨?_, fun i => ?_⟩⟩
  · by_cases hn : n < 3
    · have : (mir r).V n = fun t => 4 * π - r.V (2 - n) t := by funext t; exact ite_eq_left hn
      rw [this]; exact continuous_const.sub (h.2.1 _)
    · have : (mir r).V n = r.V n := by funext t; exact ite_eq_right hn
      rw [this]; exact h.2.1 _
  · have : (mir r).V n = r.V n := by funext t; exact ite_eq_right (not_lt.2 hn)
    rw [this]; exact h.2.2.1 n hn
  · show 2 * π - r.W t = 2 * π - r.W _
    rw [(h.2.2.2 t ht).1]; rfl
  · show (if i < 3 then _ else _) = if i < 3 then _ else _
    rw [(h.2.2.2 t ht).2, (h.2.2.2 t ht).2]; rfl

/-- **The reflected data solve the equation with the reflected noise.** -/
theorem mir_solves {B : Angle} (h : r.solves K 0 (cI K) B) : (mir r).solves K 0 (cI K) (fun t => -B t) := by
  refine ⟨mir_frozen h.1, fun t ht => ?_⟩
  obtain ⟨ho, hk, hf, hw⟩ := h.2 t ht
  refine ⟨mir_ordered ho, (mir_killed t).trans hk, fun i => ⟨?_, ?_⟩, ?_⟩
  · rw [mir_gap]; exact noCollisionTime_orient (hf (op i)).1 true
  · rw [mir_V, mir_gap, cotInt_reflect, (hf (op i)).2, v_op]; ring
  · have e : (∑ i : (cI K).Idx, (cI K).ρ i * cotInt ((mir r).gap (cI K) i) t) = -∑ i : (cI K).Idx, (cI K).ρ i * cotInt (r.gap (cI K) i) t := by
      rw [← Equiv.sum_comp opE, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      show (cI K).ρ (op i) * cotInt ((mir r).gap (cI K) (op i)) t = _
      rw [mir_gap, op_op, ρ_op, cotInt_reflect]; ring
    rw [e]
    show 2 * π - r.W t = _
    rw [hw]
    show 2 * π - (2 * (π / 2) + _ + _ - _) = 2 * (π / 2) + _ + _ - _
    ring

theorem mir_adapted {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial}
    (hX : Adapted F (fun t ω => (X ω).past t)) : Adapted F (fun t ω => (mir (X ω)).past t) := by
  obtain ⟨hW, hV⟩ := radial_adapted_coordinates hX
  refine adapted_radial_of_coordinates (fun t => measurable_const.sub (hW t)) (fun n t => ?_) fun t => ?_
  · by_cases hn : n < 3
    · have : (fun ω => (mir (X ω)).V n t) = fun ω => 4 * π - (X ω).V (2 - n) t := by funext ω; exact ite_eq_left hn
      rw [this]; exact measurable_const.sub (hV _ t)
    · have : (fun ω => (mir (X ω)).V n t) = fun ω => (X ω).V n t := by funext ω; exact ite_eq_right hn
      rw [this]; exact hV _ t
  · exact (hX t).snd.snd

theorem mir_mir (r : Radial) : mir (mir r) = r := by
  obtain ⟨W, V, l⟩ := r
  unfold mir
  congr 1
  · funext t; simp
  · funext i t
    by_cases hi : i < 3
    · have h2 : 2 - i < 3 := by omega
      have h3 : 2 - (2 - i) = i := by omega
      simp only [hi, h2, h3, ite_true]; ring
    · simp only [hi, ite_false]

theorem mir_cont : (Continuous (mir r).W ∧ ∀ i, Continuous ((mir r).V i)) ↔ Continuous r.W ∧ ∀ i, Continuous (r.V i) := by
  have key : ∀ r : Radial, (Continuous r.W ∧ ∀ i, Continuous (r.V i)) → Continuous (mir r).W ∧ ∀ i, Continuous ((mir r).V i) := fun r h => by
    refine ⟨continuous_const.sub h.1, fun n => ?_⟩
    by_cases hn : n < 3
    · have : (mir r).V n = fun t => 4 * π - r.V (2 - n) t := by funext t; exact ite_eq_left hn
      rw [this]; exact continuous_const.sub (h.2 _)
    · have : (mir r).V n = r.V n := by funext t; exact ite_eq_right hn
      rw [this]; exact h.2 _
  exact ⟨fun h => by have := key _ h; rwa [mir_mir] at this, key r⟩

theorem measurable_mir : Measurable mir := by
  have hobs := RadTransfer.measurable_obs
  have hm : Measurable fun r : Radial => ((mir r).W, (mir r).V, (mir r).life, decide (Continuous (mir r).W ∧ ∀ i, Continuous ((mir r).V i))) := by
    have e : (fun r : Radial => ((mir r).W, (mir r).V, (mir r).life, decide (Continuous (mir r).W ∧ ∀ i, Continuous ((mir r).V i)))) =
        (fun z : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool =>
          ((fun s => 2 * π - z.1 s, fun i s => if i < 3 then 4 * π - z.2.1 (2 - i) s else z.2.1 i s, z.2.2.1, z.2.2.2) :
            (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool)) ∘
        (fun r : Radial => (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))) := by
      funext r
      simp only [Function.comp_apply, Prod.mk.injEq]
      exact ⟨rfl, rfl, rfl, decide_eq_decide.2 mir_cont⟩
    rw [e]
    refine Measurable.comp ?_ hobs
    refine (Measurable.of_eval fun s => by fun_prop).prodMk (Measurable.prodMk ?_ measurable_snd.snd)
    refine Measurable.of_eval fun i => Measurable.of_eval fun s => ?_
    have h (j : ℕ) : Measurable fun z : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool => z.2.1 j s :=
      (measurable_pi_apply s).comp ((measurable_pi_apply j).comp measurable_snd.fst)
    by_cases hi : i < 3
    · simp only [hi, ite_true]; exact measurable_const.sub (h _)
    · simp only [hi, ite_false]; exact h _
  intro S hS
  obtain ⟨T, hT, rfl⟩ := hS
  exact hm hT

/-- **The reflection keeps the law of the path of `i`.** -/
theorem mir_law (hK : 4 < K) : (radial K (0 / Real.sqrt K) (cI K)).map mir = radial K (0 / Real.sqrt K) (cI K) := by
  rw [zero_div]
  have hK0 : 0 < K := by linarith
  have ho := (legal_cw hK (α := π / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩).1
  have hs : RadialLaw K 0 (cI K) (radial K 0 (cI K)) := N40_2Rep.radial_spec hK0 ho
  refine N21_1Pair.radialLaw_unique hK0 ?_ hs
  obtain ⟨e, F, X, B, ⟨hP, hX, hB, hA, hsol⟩, hl⟩ := hs
  refine ⟨e, F, fun ω => mir (X ω), fun t ω => -B t ω, ⟨hP, measurable_mir.comp hX, hB.neg, mir_adapted hA, hsol.mono fun ω h => mir_solves h⟩, ?_, ?_⟩
  · exact measurable_mir.comp_aemeasurable hl.1
  · rw [← hl.2, AEMeasurable.map_map_of_aemeasurable measurable_mir.aemeasurable hl.1]; rfl

/-- The reflection exchanges the sides. -/
theorem mir_side (h : r.allFused (cI K) (r.firstFull (cI K))) : (mir r).fusionSide (cI K) ≠ r.fusionSide (cI K) := by
  have hf : ∀ t, (mir r).fullFusion (cI K) t ↔ ∀ i, r.gap (cI K) i t = fullTurn := fun t => by
    unfold Radial.fullFusion
    simp only [mir_gap]
    constructor
    · intro h i; have := h (op i); rw [op_op] at this; unfold fullTurn; linarith
    · intro h i; rw [h (op i)]; unfold fullTurn; ring
  have hg : ∀ t, (∀ i, (mir r).gap (cI K) i t = fullTurn) ↔ r.fullFusion (cI K) t := fun t => by
    unfold Radial.fullFusion
    simp only [mir_gap]
    constructor
    · intro h i; have := h (op i); rw [op_op] at this; unfold fullTurn at this; linarith
    · intro h i; rw [h (op i)]; unfold fullTurn; ring
  have ha : ∀ t, (mir r).allFused (cI K) t ↔ r.allFused (cI K) t := fun t => by
    unfold Radial.allFused; rw [hf, hg]; exact or_comm
  have ht : (mir r).firstFull (cI K) = r.firstFull (cI K) := by unfold Radial.firstFull; simp only [ha]
  have h0 : ¬ (r.fullFusion (cI K) (r.firstFull (cI K)) ∧ ∀ i, r.gap (cI K) i (r.firstFull (cI K)) = fullTurn) := fun ⟨a, b⟩ => by
    have i : (cI K).Idx := (⟨0, by norm_num⟩ : Fin 3)
    have h1 := (a i).symm.trans (b i)
    unfold fullTurn at h1; linarith [Real.pi_pos]
  unfold Radial.fusionSide
  rw [ht, hf]
  rcases h with h | h
  · rw [ite_eq_left h, ite_eq_right fun h2 => h0 ⟨h, h2⟩]; exact Side.noConfusion
  · rw [ite_eq_left h, ite_eq_right fun h2 => h0 ⟨h2, h⟩]; exact Side.noConfusion

/-- **For the plain word both sides of the fusion at `i` occur.** -/
theorem side_occurs (h35 : Open35_3) (hK : narrow K) (s : Side) : ¬ ∀ᵐ g ∂Word.bare.field K, Fusion.side (fusedAt K .bare g Complex.I) ≠ s := by
  intro h
  have hI : Complex.I ∈ H := by show (0:ℝ) < Complex.I.im; simp
  have harg : Complex.I.arg = π / 2 := Complex.arg_I
  have hw := N36_2Fin.bare_branching hK.1
  have hc : Word.bare.circular K Complex.I = cI K := by rw [circ_eq, harg]
  have hlaw : (Word.bare.field K).map (N33_1Rep.radialTarget K .bare Complex.I) = radial K (0 / Real.sqrt K) (cI K) := by
    have := N49_1Fin.radial_law h35 hK.1 hI
    rw [harg] at this; exact this
  have hm : AEMeasurable (N33_1Rep.radialTarget K .bare Complex.I) (Word.bare.field K) := (N51_1Fin.pr_law h35 hK hw hI).1.fst
  have hr : ∀ᵐ r ∂radial K (0 / Real.sqrt K) (cI K), N49_3Fin.Run (cI K) r := by
    have := N49_3Fin.ae_run hK hw hI
    rw [hc] at this; rwa [zero_div]
  have h1 : ∀ᵐ r ∂radial K (0 / Real.sqrt K) (cI K), r.fusionSide (cI K) ≠ s := by
    have hR : N64_2Fin.Rr (radial K (0 / Real.sqrt K) (cI K)) (fun r => r) (fun _ => cI K) fun _ => Complex.I :=
      ⟨aemeasurable_id, aemeasurable_const, aemeasurable_const, ae_of_all _ fun _ => hI, fun _ i => by change Fin 3 at i; fin_cases i <;> rfl, hr⟩
    have hmS : NullMeasurableSet {r : Radial | r.fusionSide (cI K) = s} (radial K (0 / Real.sqrt K) (cI K)) :=
      hR.side.nullMeasurableSet_preimage (measurableSet_singleton s)
    rw [← hlaw] at hmS ⊢
    rw [ae_iff]
    simp only [not_not]
    rw [Measure.map_apply₀ hm hmS]
    refine measure_mono_null (fun g hg => ?_) (ae_iff.1 h)
    have : Fusion.side (fusedAt K .bare g Complex.I) = (N33_1Rep.radialTarget K .bare Complex.I g).fusionSide (cI K) := by rw [← hc]; rfl
    exact fun e => e (this.trans hg)
  have h2 : ∀ᵐ r ∂radial K (0 / Real.sqrt K) (cI K), (mir r).fusionSide (cI K) ≠ s := by
    have h3 := h1
    rw [← mir_law hK.1] at h3
    exact ae_of_ae_map measurable_mir.aemeasurable h3
  have hP : IsProbabilityMeasure (Word.bare.field K) := N15_8Fin.isProb_field K .bare
  have hP' : IsProbabilityMeasure (radial K (0 / Real.sqrt K) (cI K)) := by rw [← hlaw]; exact (Measure.isProbabilityMeasure_map_iff hm).2 hP
  obtain ⟨r, h3, h4, h5⟩ := (h1.and (h2.and hr)).exists
  have h6 := mir_side (N51_1Fin.full_at h5)
  revert h3 h4 h6
  generalize r.fusionSide (cI K) = a
  generalize (mir r).fusionSide (cI K) = b
  cases a <;> cases b <;> cases s <;> simp

end IGBlueprint.Lib.N66_3Fin
