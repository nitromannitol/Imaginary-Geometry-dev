import IGBlueprint.Lib.N36_3GapField
import IGBlueprint.Lib.N21_1PairCanonicalLaw
import IGBlueprint.Lib.N21_1PairRadialReflect
import IGBlueprint.Lib.N28_2AccessHit

/-! Seen from the point `i` the force point of the bare tree starts opposite to the
tip, so the law of its gap is unchanged by `θ ↦ 2π - θ`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3
open IGBlueprint IGBlueprint.Lib.N21_1Pair
open InteractingSLE.Sec2.Assembly (PCode enc)

/-- The circle word of the bare tree seen from `i`. -/
def oppWord (ρ : ℝ) : CircleWord := ⟨π, [(π, 0, 0), (2 * π, ρ, 0), (3 * π, 0, 0)]⟩

theorem circular_bare_I (K : ℝ) : Word.bare.circular K I = oppWord (Word.bare.balance K) := by
  have h : 2 * (I - ((0 : ℝ) : ℂ)).arg = π := by
    rw [ofReal_zero, sub_zero, arg_I]; ring
  simp only [Word.circular, Word.bare, oppWord, h, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.map_cons, List.map_nil, List.cons_append, fullTurn]
  congr 1
  rw [show π + 2 * π = 3 * π by ring]

/-- Exchange the two sides of the circle. -/
def mirror (R : Radial) : Radial :=
  ⟨fun t => 2 * π - R.W t,
    fun n t => if h : n < 3 then 4 * π - R.V (Fin.rev ⟨n, h⟩).val t else 0, R.life⟩

theorem mirror_V (R : Radial) (i : Fin 3) (t : ℝ≥0) :
    (mirror R).V i.val t = 4 * π - R.V (Fin.rev i).val t := by
  simp only [mirror, dif_pos i.isLt, Fin.eta]

variable {ρ : ℝ}

theorem opp_v (i : Fin 3) : (oppWord ρ).v (Fin.rev i) = 4 * π - (oppWord ρ).v i := by
  fin_cases i <;> (show _ = _) <;> simp [oppWord, CircleWord.v, Fin.rev] <;> ring

theorem opp_ρ (i : Fin 3) : (oppWord ρ).ρ (Fin.rev i) = (oppWord ρ).ρ i := by
  fin_cases i <;> rfl

theorem opp_turns (i : Fin 3) : (oppWord ρ).turns i = 0 := by
  fin_cases i <;> rfl

theorem opp_offset (i : Fin 3) : (oppWord ρ).offset i = 0 := by
  unfold CircleWord.offset
  rw [opp_turns]; simp

theorem mirror_gap (R : Radial) (i : Fin 3) (t : ℝ≥0) :
    (mirror R).gap (oppWord ρ) i t = 2 * π - R.gap (oppWord ρ) (Fin.rev i) t := by
  have h1 := opp_offset (ρ := ρ) i
  have h2 := opp_offset (ρ := ρ) (Fin.rev i)
  have h3 := mirror_V R i t
  have h4 : (mirror R).W t = 2 * π - R.W t := rfl
  have key : ∀ a b c d o o' : ℝ, o = 0 → o' = 0 → a = 4 * π - b → c = 2 * π - d →
      a + o - c = 2 * π - (b + o' - d) := by
    intro a b c d o o' e1 e2 e3 e4
    subst e1 e2 e3 e4
    ring
  exact key _ _ _ _ _ _ h1 h2 h3 h4

theorem mirror_atGap (R : Radial) (t : ℝ≥0) (x : ℝ) :
    ((mirror R).atCut (oppWord ρ) t).atGap x = (R.atCut (oppWord ρ) t).atGap (2 * π - x) := by
  rw [cut_atGap_sum, cut_atGap_sum]
  change (∑ i : Fin 3, if (mirror R).gap (oppWord ρ) i t = x then (oppWord ρ).ρ i else 0) =
    ∑ i : Fin 3, if R.gap (oppWord ρ) i t = 2 * π - x then (oppWord ρ).ρ i else 0
  rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin 3))
    (fun i => if R.gap (oppWord ρ) i t = 2 * π - x then (oppWord ρ).ρ i else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : 2 * π - R.gap (oppWord ρ) (Fin.rev i) t = x ↔
      R.gap (oppWord ρ) (Fin.rev i) t = 2 * π - x := by
    constructor <;> intro h <;> linarith
  have h := opp_ρ (ρ := ρ) i
  simp only [mirror_gap, he, Fin.revPerm_apply]
  exact if_congr Iff.rfl h.symm rfl

theorem mirror_solves {q : ℝ} {R : Radial} {B : Angle} (h : R.solves q 0 (oppWord ρ) B) :
    (mirror R).solves q 0 (oppWord ρ) (fun t => -B t) := by
  obtain ⟨⟨hW, hV, hz, hl⟩, hs⟩ := h
  refine ⟨⟨continuous_const.sub hW, fun n => ?_, fun n hn => ?_, fun t ht => ?_⟩, fun t ht => ?_⟩
  · by_cases hn : n < 3
    · simp only [mirror, dif_pos hn]
      exact continuous_const.sub (hV _)
    · simp only [mirror, dif_neg hn]
      exact continuous_const
  · have hn3 : ¬n < 3 := not_lt.2 hn
    funext s
    simp only [mirror, dif_neg hn3]
  · have h := hl t ht
    refine ⟨congrArg (fun x => 2 * π - x) h.1, fun n => ?_⟩
    change (mirror R).V n t = (mirror R).V n R.life.toNNReal
    by_cases hn : n < 3
    · simp only [mirror, dif_pos hn]
      rw [h.2]
    · simp only [mirror, dif_neg hn]
  · obtain ⟨ho, hk, hf, hw⟩ := hs t ht
    rw [ordered_cut_iff] at ho
    refine ⟨(ordered_cut_iff _ _ _).2 ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro i j hij
      change (mirror R).gap (oppWord ρ) i t ≤ (mirror R).gap (oppWord ρ) j t
      have h1 := mirror_gap (ρ := ρ) R i t
      have h2 := mirror_gap (ρ := ρ) R j t
      exact h1.trans_le ((sub_le_sub_left (ho.1 (Fin.rev_le_rev.2 hij)) _).trans_eq h2.symm)
    · intro i
      change (mirror R).gap (oppWord ρ) i t ∈ Icc 0 (2 * π)
      have h1 := mirror_gap (ρ := ρ) R i t
      have h : R.gap (oppWord ρ) (Fin.rev (i : Fin 3)) t ∈ Icc 0 (2 * π) := ho.2 (Fin.rev i)
      exact ⟨le_trans (by linarith [h.2]) h1.ge, h1.le.trans (by linarith [h.1])⟩
    · change _ ↔ (t : ℝ≥0∞) = R.life
      rw [← hk]
      simp only [CircleWord.killed, mirror_atGap, sub_zero, sub_self, or_comm]
    · intro i
      have hg : (mirror R).gap (oppWord ρ) i = fun s => 2 * π - R.gap (oppWord ρ) (Fin.rev i) s :=
        funext fun s => mirror_gap R i s
      refine ⟨?_, ?_⟩
      · rw [hg]
        exact noCollisionTime_orient (hf (Fin.rev i)).1 true
      · change (mirror R).V (Fin.val (n := 3) i) t = (oppWord ρ).v i + _
        have h4 : (mirror R).V (Fin.val (n := 3) i) t =
            4 * π - R.V (Fin.val (n := 3) (Fin.rev (n := 3) i)) t := mirror_V R i t
        rw [h4, hg, cotInt_reflect]
        have h2 : R.V (Fin.val (n := 3) (Fin.rev i)) t = (oppWord ρ).v (Fin.rev i) +
            cotInt (R.gap (oppWord ρ) (Fin.rev i)) t := (hf (Fin.rev i)).2
        have h3 := opp_v (ρ := ρ) i
        linear_combination -h2 - h3
    · have hsum : (∑ i : (oppWord ρ).Idx, (oppWord ρ).ρ i * cotInt ((mirror R).gap (oppWord ρ) i) t) =
          -∑ i : (oppWord ρ).Idx, (oppWord ρ).ρ i * cotInt (R.gap (oppWord ρ) i) t := by
        change (∑ i : Fin 3, (oppWord ρ).ρ i * cotInt ((mirror R).gap (oppWord ρ) i) t) =
          -∑ i : Fin 3, (oppWord ρ).ρ i * cotInt (R.gap (oppWord ρ) i) t
        rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin 3))
          (fun i => (oppWord ρ).ρ i * cotInt (R.gap (oppWord ρ) i) t), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hg : (mirror R).gap (oppWord ρ) i = fun s => 2 * π - R.gap (oppWord ρ) (Fin.rev i) s :=
          funext fun s => mirror_gap R i s
        have h5 : (oppWord ρ).ρ (Fin.rev (n := 3) i) = (oppWord ρ).ρ i := opp_ρ i
        rw [hg, cotInt_reflect, Fin.revPerm_apply]
        exact (mul_neg _ _).trans
          (congrArg (fun a => -(a * cotInt (R.gap (oppWord ρ) (Fin.rev i)) t)) h5.symm)
      rw [hsum]
      change 2 * π - R.W t = π + Real.sqrt q * (-B t) + q * 0 * t - _
      change R.W t = π + Real.sqrt q * B t + q * 0 * t - _ at hw
      linear_combination -hw

/-- **The gap of the bare tree seen from `i` is symmetric in law.** -/
theorem oppWord_gap_symm {q : ℝ} (hq : 0 < q) (ha : (oppWord ρ).ordered) (hk : ¬(oppWord ρ).killed)
    (j : Fin 3) (hj : Fin.rev j = j) :
    (radial q 0 (oppWord ρ)).map (fun r => r.gap (oppWord ρ) j) =
      (radial q 0 (oppWord ρ)).map (fun r t => 2 * π - r.gap (oppWord ρ) j t) := by
  obtain ⟨P, hP, F, X, hX, hXc, hLaw⟩ :=
    exists_radialCode_experiment (μ := 0) hq ha hk
  letI : IsProbabilityMeasure P := hP
  obtain ⟨-, hXm, hB, hXa, hXs⟩ := hX
  set X' : PCode → Radial := fun c => mirror (X c) with hX'
  obtain ⟨hW, hV⟩ := radial_adapted_coordinates hXa
  have hW' : ∀ t, Measurable[F t] (fun c => (X' c).W t) := fun t => measurable_const.sub (hW t)
  have hV' : ∀ n t, Measurable[F t] (fun c => (X' c).V n t) := fun n t => by
    by_cases hn : n < 3
    · simp only [hX', mirror, dif_pos hn]
      exact measurable_const.sub (hV _ t)
    · simp only [hX', mirror, dif_neg hn]
      exact measurable_const
  have hXa' : Adapted F (fun t c => (X' c).past t) := by
    refine adapted_radial_of_coordinates hW' hV' fun t => ?_
    exact (hXa t).snd.snd
  have hlife : Measurable fun c => (X c).life := by
    have h : Measurable (fun r : Radial => r.life) := by
      have h0 : Measurable (fun r : Radial => (r.W, r.V, r.life,
          decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))) := comap_measurable _
      exact h0.snd.snd.fst
    exact h.comp hXm
  have hXm' : Measurable X' := by
    refine measurable_radial_of_frozen_coordinates (fun t => (hW' t).mono (F.le t) le_rfl)
      (fun n t => (hV' n t).mono (F.le t) le_rfl) hlife fun c => ?_
    refine ⟨continuous_const.sub (hXc c).1, fun n => ?_⟩
    by_cases hn : n < 3
    · simp only [hX', mirror, dif_pos hn]
      exact continuous_const.sub ((hXc c).2 _)
    · simp only [hX', mirror, dif_neg hn]
      exact continuous_const
  have hsol' : ∀ᵐ c ∂P, (X' c).solves q 0 (oppWord ρ) (fun t => (-codeNoise) t c) := by
    filter_upwards [hXs] with c hc
    exact mirror_solves hc
  have hlaw : P.map X = P.map X' :=
    radialLaw_unique_of_continuous (B := codeNoise) (B' := -codeNoise) hq hB
      (fun c => continuous_codeNoise c) codeNoise_zero hXa hXm hXs
      (IGBlueprint.Lib.N28_2.isFilteredBrownianReal_negate hB)
      (fun c => (continuous_codeNoise c).neg) (fun c => by simp [codeNoise_zero]) hXa' hXm' hsol'
  have hg : Measurable fun r : Radial => r.gap (oppWord ρ) j := by
    have h0 : Measurable (fun r : Radial => (r.W, r.V, r.life,
        decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))) := comap_measurable _
    refine measurable_pi_iff.2 fun t => ?_
    have h1 : Measurable fun r : Radial => r.V (Fin.val (n := 3) j) t :=
      (measurable_pi_apply t).comp ((measurable_pi_apply _).comp h0.snd.fst)
    have h2 : Measurable fun r : Radial => r.W t := (measurable_pi_apply t).comp h0.fst
    exact (h1.add_const _).sub h2
  have hg' : Measurable fun (r : Radial) t => 2 * π - r.gap (oppWord ρ) j t :=
    measurable_pi_iff.2 fun t => measurable_const.sub ((measurable_pi_apply t).comp hg)
  calc (radial q 0 (oppWord ρ)).map (fun r => r.gap (oppWord ρ) j)
      = (P.map X').map (fun r => r.gap (oppWord ρ) j) := by rw [← hLaw, hlaw]
    _ = (P.map X).map (fun r t => 2 * π - r.gap (oppWord ρ) j t) := by
        rw [Measure.map_map hg hXm', Measure.map_map hg' hXm]
        congr 1
        funext c t
        change (mirror (X c)).gap (oppWord ρ) j t = _
        exact (mirror_gap (X c) j t).trans
          (congrArg (fun k : Fin 3 => 2 * π - (X c).gap (oppWord ρ) k t) hj)
    _ = _ := by rw [hLaw]

end IGBlueprint.Lib.N36_3
