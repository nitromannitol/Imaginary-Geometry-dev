import IGBlueprint.Lib.N76_1FinRefl
import MoT.S08IC

/-!
# 4.B3a, part A: the zero set and the law of a Bessel path

The path is an element of `C(ℝ≥0, ℝ)`. `Z f` is its zero set; the next zero is `S08I.rE f` (Borel in `f`).
* `law_eq`: the law of a Bessel path from zero does not depend on the Brownian motion;
* `unbdd`: its zeros are unbounded (recurrence, `IGBlueprint.Lib.BesselRec`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.Bessel QuantumZipper QuantumZipper.RS
open scoped NNReal ENNReal

namespace MoT.S04B3A

/-- The zero set of a continuous path. -/
def Z (f : C(ℝ≥0, ℝ)) : Set ℝ≥0 := {t | f t = 0}

theorem isClosed_Z (f : C(ℝ≥0, ℝ)) : IsClosed (Z f) := isClosed_eq f.continuous continuous_const

theorem toC_apply {f : ℝ≥0 → ℝ} (h : Continuous f) (t : ℝ≥0) : Lev.toC f t = f t := by
  rw [Lev.toC, dite_eq_left h]; rfl

theorem Z_toC {f : ℝ≥0 → ℝ} (h : Continuous f) : Z (Lev.toC f) = {t | f t = 0} := by
  ext t; simp only [Z, mem_ofPred_eq, toC_apply h]

theorem next_mem {F : Set ℝ≥0} (hF : IsClosed F) (hu : ¬ BddAbove F) (t : ℝ≥0) : Lev.next F t ∈ F ∧ t ≤ Lev.next F t := by
  have hne : (F ∩ Ici t).Nonempty := by
    obtain ⟨y, hy, hty⟩ := not_bddAbove_iff.1 hu t
    exact ⟨y, hy, hty.le⟩
  exact (hF.inter isClosed_Ici).csInf_mem hne (OrderBot.bddBelow _)

theorem next_le {F : Set ℝ≥0} {t u : ℝ≥0} (hu : u ∈ F) (h : t ≤ u) : Lev.next F t ≤ u := csInf_le (OrderBot.bddBelow _) ⟨hu, h⟩

theorem next_eq {f : C(ℝ≥0, ℝ)} (hu : ¬ BddAbove (Z f)) (t : ℝ≥0) : Lev.next (Z f) t = S08I.rE f t := by
  obtain ⟨h1, h2⟩ := next_mem (isClosed_Z f) hu t
  have e : S08F.hit (S08I.fwd f t) = Lev.next (Z f) t - t := by
    refine S08F.hit_eq (by show f (t + (Lev.next (Z f) t - t)) = 0; rw [add_tsub_cancel_of_le h2]; exact h1) fun s hs h => ?_
    have := next_le (F := Z f) (t := t) (u := t + s) h le_self_add
    exact this.not_gt (by rw [add_comm]; exact lt_tsub_iff_right.1 hs)
  rw [S08I.rE, e, add_tsub_cancel_of_le h2]

/-- The next-point function, as a Borel function of the path. -/
def nx (f : C(ℝ≥0, ℝ)) : ℝ≥0 → ℝ≥0 := fun t => S08I.rE f t

theorem measurable_nx : Measurable nx := measurable_pi_iff.2 S08I.measurable_rE

theorem unbdd_shift {F : Set ℝ≥0} (h : ¬ BddAbove F) (s : ℝ≥0) : ¬ BddAbove (Lev.shiftSet F s) := by
  refine not_bddAbove_iff.2 fun x => ?_
  obtain ⟨y, hy, hxy⟩ := not_bddAbove_iff.1 h (s + x)
  have hs : s ≤ y := le_self_add.trans hxy.le
  exact ⟨y - s, by show s + (y - s) ∈ F; rwa [add_tsub_cancel_of_le hs], lt_tsub_iff_left.2 hxy⟩

/-! ## Laws -/

/-- An almost surely continuous process with measurable values is a random element of `C(ℝ≥0, ℝ)`. -/
theorem aemeasurable_toC {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable (Y t))
    (hc : ∀ᵐ ω ∂P, Continuous (Y · ω)) : AEMeasurable (fun ω => Lev.toC (Y · ω)) P := by
  classical
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 hc)
  have hN : ∀ ω ∉ N, Continuous (Y · ω) := fun ω h => by_contra fun h' => h (h1 h')
  refine ⟨fun ω => Lev.toC fun t => if ω ∈ N then 0 else Y t ω, ?_, ?_⟩
  · refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    have e : (fun ω => Lev.toC (fun t => if ω ∈ N then 0 else Y t ω) t) = fun ω => if ω ∈ N then 0 else Y t ω := by
      funext ω
      refine toC_apply ?_ t
      by_cases h : ω ∈ N
      · simp only [h, ite_true]; exact continuous_const
      · simp only [h, ite_false]; exact hN ω h
    rw [e]
    exact Measurable.ite h2 measurable_const (hm t)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with ω h
    simp only [h, ite_false]

/-- The Bessel path from zero as a function of the driving path. -/
def bes (a : ℝ) (w : CPath) : C(ℝ≥0, ℝ) := Lev.toC fun t => besselProc a 0 canonBM t w

/-- A Bessel path is `bes` of the driving path. -/
theorem eq_bes {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B Y : ℝ≥0 → Ω → ℝ} {a : ℝ} (ha : 0 < a) (hB : IsPreBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (B · ω)) (hY : ∀ᵐ ω ∂P, IsBesselPath a 0 (B · ω) (Y · ω)) :
    ∀ᵐ ω ∂P, Lev.toC (Y · ω) = bes a (toCPath B hc ω) := by
  filter_upwards [ae_eq_besselProc_of_isBesselPath hB hc hm ha le_rfl hY] with ω h
  exact congrArg Lev.toC (funext fun t => (h t).trans (besselProc_eq_canon hc t ω))

theorem aemeasurable_bes {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {a : ℝ} (ha : 0 < a)
    (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (B · ω)) :
    AEMeasurable (bes a) (P.map (toCPath B hc)) := by
  refine aemeasurable_toC (measurable_besselProc measurable_canonBM continuous_canonBM ha) ?_
  filter_upwards [ae_isBesselPath (isBrownianReal_canonBM hB hm hc).toIsPreBrownianReal continuous_canonBM measurable_canonBM ha le_rfl]
    with ω h using h.1

/-- **The law of a Bessel path from zero** does not depend on the Brownian motion. -/
theorem law_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {B Y : ℝ≥0 → Ω → ℝ} {B' Y' : ℝ≥0 → Ω' → ℝ} {a : ℝ} (ha : 0 < a)
    (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (B · ω)) (hY : ∀ᵐ ω ∂P, IsBesselPath a 0 (B · ω) (Y · ω))
    (hB' : IsPreBrownianReal B' P') (hm' : ∀ t, Measurable (B' t)) (hc' : ∀ ω, Continuous (B' · ω))
    (hY' : ∀ᵐ ω ∂P', IsBesselPath a 0 (B' · ω) (Y' · ω)) :
    IdentDistrib (fun ω => Lev.toC (Y · ω)) (fun ω => Lev.toC (Y' · ω)) P P' := by
  have h1 := aemeasurable_bes ha hB hm hc
  have h2 := aemeasurable_bes ha hB' hm' hc'
  have t1 := (measurable_toCPath hm hc).aemeasurable (μ := P)
  have t2 := (measurable_toCPath hm' hc').aemeasurable (μ := P')
  have h3 : IdentDistrib (fun ω => bes a (toCPath B hc ω)) (fun ω => bes a (toCPath B' hc' ω)) P P' := by
    refine ⟨h1.comp_aemeasurable t1, h2.comp_aemeasurable t2, ?_⟩
    have e1 := AEMeasurable.map_map_of_aemeasurable h1 t1
    have e2 := AEMeasurable.map_map_of_aemeasurable h2 t2
    rw [map_toCPath_eq hB hB' hm hm' hc hc'] at e1
    exact e1.symm.trans e2
  have g1 := eq_bes ha hB hm hc hY
  have g2 := eq_bes ha hB' hm' hc' hY'
  exact ((IdentDistrib.of_ae_eq (h3.aemeasurable_fst.congr (g1.mono fun _ h => h.symm)) g1).trans h3).trans
    (IdentDistrib.of_ae_eq h3.aemeasurable_snd (g2.mono fun _ h => h.symm))

/-! ## Recurrence -/

/-- **The zeros are unbounded.** -/
theorem unbdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B Y : ℝ≥0 → Ω → ℝ} {a : ℝ} (ha : a ∈ Ioo 0 (1 / 2))
    (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (B · ω)) (hY : ∀ᵐ ω ∂P, IsBesselPath a 0 (B · ω) (Y · ω)) :
    ∀ᵐ ω ∂P, ¬ BddAbove {t | Y t ω = 0} := by
  have h : ∀ᵐ ω ∂P, ∀ n m : ℕ, ∃ t : ℝ≥0, 0 < t ∧ besselProc a ((m : ℝ) + 1) (fun u ω => B (n + u) ω - B n ω) t ω = 0 ∧
      IsBesselPath a ((m : ℝ) + 1) (fun u => B (n + u) ω - B n ω) (fun t => besselProc a ((m : ℝ) + 1) (fun u ω => B (n + u) ω - B n ω) t ω) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
    have hB' : IsPreBrownianReal (fun u ω => B (n + u) ω - B n ω) P := hB.shift n
    have hc' : ∀ ω, Continuous fun u => B (n + u) ω - B n ω := fun ω => ((hc ω).comp (continuous_const.add continuous_id)).sub continuous_const
    have hm' : ∀ r, Measurable fun ω => B (n + r) ω - B n ω := fun r => (hm _).sub (hm _)
    filter_upwards [IGBlueprint.Lib.BesselRec.ae_exists_zero_of_pos hB' hc' hm' (fun ω => by simp) ha.1 ha.2 (by positivity : (0 : ℝ) < (m : ℝ) + 1),
      ae_isBesselPath hB' hc' hm' ha.1 (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)] with ω ⟨t, h1, h2⟩ h3
    exact ⟨t, h1, h2, h3⟩
  filter_upwards [h, hY] with ω h hX
  refine not_bddAbove_iff.2 fun x => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge x
  obtain ⟨m, hmx⟩ := exists_nat_ge (Y n ω)
  obtain ⟨t, h1, h2, h3⟩ := h n m
  have hle := (IGBlueprint.Lib.BesselRec.IsBesselPath.shift hX n).le ha.1 le_rfl (by linarith) h3 t
  rw [h2] at hle
  exact ⟨n + t, le_antisymm hle (hX.2.1 _), hn.trans_lt (lt_add_of_pos_right _ h1)⟩

end MoT.S04B3A
