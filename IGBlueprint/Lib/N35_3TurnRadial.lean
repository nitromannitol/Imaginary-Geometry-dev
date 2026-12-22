import IGBlueprint.Lib.N35_3TurnMaps
import IGBlueprint.Lib.N21_1PairCodeCouple
import IGBlueprint.Lib.N21_1PairCodeAt
import IGBlueprint.Lib.N21_1PairCodeKilling
import IGBlueprint.Lib.N35_2Coincident

/-!
# Node 35.3: the radial law of a turned word
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N35_3

theorem turnCore_V {a a' : CircleWord} (c : ℝ) (σ : a.Idx → a'.Idx) (r : Radial) (i : a.Idx)
    (t : ℝ≥0) : (turnCore a a' c σ r).V i.val t =
      r.V (σ i).val t + (c + a'.offset (σ i) - a.offset i) := dite_eq_left i.isLt

theorem turnCore_gap {a a' : CircleWord} (c : ℝ) (σ : a.Idx → a'.Idx) (r : Radial) (i : a.Idx) :
    (turnCore a a' c σ r).gap a i = r.gap a' (σ i) := by
  funext t
  have h := turnCore_V c σ r i t
  change (turnCore a a' c σ r).V i.val t + a.offset i - (r.W t + c) =
    r.V (σ i).val t + a'.offset (σ i) - r.W t
  rw [h]
  ring

/-- The turned path solves the equation of the turned word. -/
theorem turnCore_solves {q μ c : ℝ} {a a' : CircleWord} {σ : a.Idx → a'.Idx}
    (hs : Splits a a' c σ) {r : Radial} {B : Angle} (h : r.solves q μ a' B) :
    (turnCore a a' c σ r).solves q μ a B := by
  have hc := turnCore_cont a a' c σ (r := r) ⟨h.1.1, h.1.2.1⟩
  refine ⟨⟨hc.1, hc.2, fun i hi => ?_, fun t ht => ?_⟩, fun t ht => ?_⟩
  · funext t
    exact dite_eq_right (not_lt.2 hi)
  · have h1 := h.1.2.2.2 t ht
    refine ⟨congrArg (· + c) h1.1, fun i => ?_⟩
    by_cases hi : i < a.data.length
    · have h2 := turnCore_V c σ r ⟨i,hi⟩ t
      have h3 := turnCore_V c σ r ⟨i,hi⟩ r.life.toNNReal
      exact h2.trans ((congrArg (· + _) (h1.2 _)).trans h3.symm)
    · have h2 (s : ℝ≥0) : (turnCore a a' c σ r).V i s = 0 := dite_eq_right hi
      exact (h2 t).trans (h2 _).symm
  · have h1 := h.2 t ht
    have ho := (N21_1Pair.ordered_cut_iff a' r t).1 h1.1
    have hk (y : ℝ) : ((turnCore a a' c σ r).atCut a t).atGap y = (r.atCut a' t).atGap y := by
      rw [N21_1Pair.cut_atGap_sum, N21_1Pair.cut_atGap_sum]
      have h2 := hs.sum fun j => if r.gap a' j t = y then 1 else 0
      simp only [mul_ite, mul_one, mul_zero] at h2
      rw [h2]
      exact Finset.sum_congr rfl fun i _ => by rw [turnCore_gap]
    refine ⟨(N21_1Pair.ordered_cut_iff a _ t).2 ⟨fun i j hij => ?_, fun i => ?_⟩, ?_,
      fun i => ⟨?_, ?_⟩, ?_⟩
    · simp only [turnCore_gap]
      exact ho.1 (hs.mono hij)
    · rw [turnCore_gap]
      exact ho.2 (σ i)
    · unfold CircleWord.killed
      rw [hk, hk]
      exact h1.2.1
    · rw [turnCore_gap]
      exact (h1.2.2.1 (σ i)).1
    · rw [turnCore_gap, turnCore_V, (h1.2.2.1 (σ i)).2]
      have h2 := hs.gap i
      have h3 := hs.start
      unfold CircleWord.gap at h2
      linarith
    · have h2 := hs.sum fun j => cotInt (r.gap a' j) t
      have h3 : (∑ i : a.Idx, a.ρ i*cotInt ((turnCore a a' c σ r).gap a i) t) =
          ∑ i : a.Idx, a.ρ i*cotInt (r.gap a' (σ i)) t :=
        Finset.sum_congr rfl fun i _ => by rw [turnCore_gap]
      rw [h3, ← h2]
      change r.W t + c = _
      rw [h1.2.2.2, hs.start]
      ring

/-- The radial law of a turned word. -/
theorem radial_turn35 {q μ c : ℝ} (hq : 0 < q) {a a' : CircleWord}
    (ha' : a'.ordered) {σ : a.Idx → a'.Idx} (hs : Splits a a' c σ) :
    radial q μ a = (radial q μ a').map (turnRadial a a' c σ) := by
  have h' : RadialLaw q μ a' (radial q μ a') :=
    Classical.epsilon_spec (N21_1Pair.existsUnique_radialLaw_all hq ha').exists
  obtain ⟨⟨Ω, mΩ, P⟩, F, X, B, hS, hlaw⟩ := h'
  have : IsProbabilityMeasure P := hS.1
  have hT := measurable_turnRadial a a' c σ
  have hX : Measurable X := hS.2.1
  have hcont : ∀ᵐ ω ∂P, X ω ∈ RadTransfer.Cont :=
    hS.2.2.2.2.mono fun ω h => ⟨h.1.1, h.1.2.1⟩
  have hset : MeasurableSet (X ⁻¹' RadTransfer.Cont) := hX RadTransfer.measurableSet_cont
  have hadapt : Adapted (RMk.hullFilt F P) fun t ω => (turnRadial a a' c σ (X ω)).past t := by
    intro t
    have h0 := N21_1Pair.hullFilt_initial_null F (X ⁻¹' RadTransfer.Cont)ᶜ hset.compl hcont
    have h1 : MeasurableSet[RMk.hullFilt F P t] (X ⁻¹' RadTransfer.Cont)ᶜ :=
      (RMk.hullFilt F P).mono (zero_le : (0 : ℝ≥0) ≤ t) _ h0
    have h2 : MeasurableSet[RMk.hullFilt F P t] (X ⁻¹' RadTransfer.Cont) := by
      have h3 := h1.compl
      rwa [compl_compl] at h3
    have h : Measurable[RMk.hullFilt F P t] fun ω => (X ω).past t :=
      (hS.2.2.2.1 t).mono (RMk.le_hullFilt F P t) le_rfl
    have key : (fun ω => (turnRadial a a' c σ (X ω)).past t) = fun ω =>
        if ω ∈ X ⁻¹' RadTransfer.Cont then (turnCore a a' c σ (X ω)).past t
        else (default : Radial).past t := by
      funext ω
      by_cases h3 : X ω ∈ RadTransfer.Cont
      · rw [turnRadial_eq a a' c σ h3]
        exact (ite_eq_left h3).symm
      · unfold turnRadial
        rw [ite_eq_right h3]
        exact (ite_eq_right h3).symm
    change Measurable[RMk.hullFilt F P t] fun ω => (turnRadial a a' c σ (X ω)).past t
    rw [key]
    letI : MeasurableSpace Ω := RMk.hullFilt F P t
    refine Measurable.ite h2 (Measurable.prodMk ?_ (Measurable.prodMk ?_ h.snd.snd))
      measurable_const
    · exact Measurable.of_eval fun s => ((measurable_pi_apply s).comp h.fst).add_const c
    · refine Measurable.of_eval fun i => Measurable.of_eval fun s => ?_
      by_cases hi : i < a.data.length
      · have h3 : (fun ω => (turnCore a a' c σ (X ω)).V i (min t s)) = fun ω =>
            (X ω).V (σ ⟨i,hi⟩).val (min t s) + (c + a'.offset (σ ⟨i,hi⟩) - a.offset ⟨i,hi⟩) :=
          funext fun ω => dite_eq_left hi
        rw [h3]
        exact ((measurable_pi_apply s).comp
          ((measurable_pi_apply (σ ⟨i,hi⟩).val).comp h.snd.fst)).add_const _
      · have h3 : (fun ω => (turnCore a a' c σ (X ω)).V i (min t s)) = fun _ => 0 :=
          funext fun ω => dite_eq_right hi
        rw [h3]
        exact measurable_const
  have hsol : ∀ᵐ ω ∂P, (turnRadial a a' c σ (X ω)).solves q μ a (fun t => B t ω) := by
    filter_upwards [hS.2.2.2.2] with ω h
    rw [turnRadial_eq a a' c σ (r := X ω) ⟨h.1.1, h.1.2.1⟩]
    exact turnCore_solves hs h
  have hlaw2 : RadialLaw q μ a (P.map fun ω => turnRadial a a' c σ (X ω)) :=
    ⟨⟨Ω, mΩ, P⟩, RMk.hullFilt F P, fun ω => turnRadial a a' c σ (X ω), B,
      ⟨hS.1, hT.comp hX, N21_1Pair.filteredBrownian_hull hS.2.2.1, hadapt, hsol⟩,
      (hT.comp hX).aemeasurable, rfl⟩
  have h2 : radial q μ a = P.map fun ω => turnRadial a a' c σ (X ω) :=
    N21_1Pair.radialLaw_unique hq (Classical.epsilon_spec ⟨_, hlaw2⟩) hlaw2
  have h3 : P.map X = radial q μ a' := hlaw.2
  rw [h2, ← h3, Measure.map_map hT hX]
  rfl

end IGBlueprint.Lib.N35_3
