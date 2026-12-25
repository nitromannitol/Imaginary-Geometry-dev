import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_1FinRefl
import MoT.S04B4E

/-!
# Node B4: the transient Bessel process reversed from its last visit (text 06-levels, lines 331 to 339)

The proof does not use L4: the first-hit chart read backwards from its last zero is
found from Lemma L3 (part C), and the level `u` from Brownian scaling of the Bessel process (part B, `big`). The clock is the integral of a function of the
value itself, so reversal in one parametrization reverses time in the other (`reverse_eq`). The given killed process has the law of the one which comes from
the clock, by pathwise uniqueness (parts A and D).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S04B4

open S04B1 InteractingSLE.Bessel

/-- First zero and path. -/
def hitPair (w : HalfPath) : ℝ≥0 × HalfPath := (Lev.hitZero w, w)

theorem measurable_hitPair : Measurable hitPair := S04L2.measurable_hitZero.prodMk measurable_id

open scoped Real Classical in
/-- **4.B4.** `X` is the Bessel process of dimension `3 - 2a > 2` from zero, `u > 0`; `V` is the Bessel process of the dual dimension `1 + 2a < 2` from `u`,
killed at its first zero `ζ`. Then `0 < ζ < ∞`, `X` has a last visit `T` to `u`, and `(T, (X_{T-t})_{t ≤ T})` has the law of `(ζ, V)`. -/
theorem reversal : ∀ {a u : ℝ} (ha : a < 1 / 2) (hu : 0 < u) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {B X : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hX : ∀ᵐ ω ∂P, InteractingSLE.Bessel.IsBesselPath (1 - a) 0 (B · ω) (X · ω))
    {B' V : ℝ≥0 → Ω' → ℝ} {ζ : Ω' → ℝ≥0∞} (hB' : IsBrownianReal B' P') (hVm : ∀ t, AEMeasurable (V t) P')
    (hV : ∀ᵐ ω ∂P', Continuous (V · ω) ∧ V 0 ω = u ∧
      (∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ ω → 0 < V s ω ∧ V s ω = u + B' s ω + ∫ r in (0 : ℝ)..s, a / V r.toNNReal ω) ∧
      ∀ s : ℝ≥0, ζ ω ≤ s → V s ω = 0),
    (∀ᵐ ω ∂P', 0 < ζ ω ∧ ζ ω < ⊤) ∧
    (∀ᵐ ω ∂P, {t | X t ω = u}.Nonempty ∧ BddAbove {t | X t ω = u}) ∧
    IdentDistrib (fun ω => (Lev.lastVisit (X · ω) u, Lev.toC fun t => X (Lev.lastVisit (X · ω) u - t) ω))
      (fun ω => ((ζ ω).toNNReal, Lev.toC (V · ω))) P P' := by
  intro a u ha hu Ω Ω' _ _ P P' B X hB hX B' V ζ hB' hVm hV
  have hd : 0 < 1 / 2 - a := sub_pos.2 ha
  have hc : 0 < 1 - a := by linarith
  let R : TwoSided → ℝ≥0 × (ℝ≥0 → ℝ) := fun b => read 2 1 (revPath 1 (1 / 2 - a) (Real.log u) b)
  let D : HalfPath × HalfPath → ℝ≥0 × (ℝ≥0 → ℝ) := fun p => read 2 1 (downPath 1 (1 / 2 - a) (Real.log u) p.1)
  have hr : Measurable (read 2 1) := measurable_read two_pos one_pos
  have hRm : Measurable R := hr.comp (measurable_revPath _ _ _)
  have hD1 : Measurable fun w => read 2 1 (downPath 1 (1 / 2 - a) (Real.log u) w) := hr.comp (measurable_downPath _ _ _)
  have hDm : Measurable D := hD1.comp measurable_fst
  have hRD : twoSided.map R = (wiener.prod wiener).map D := by
    have e1 : R = read 2 1 ∘ revPath 1 (1 / 2 - a) (Real.log u) := rfl
    have e2 : D = (read 2 1 ∘ downPath 1 (1 / 2 - a) (Real.log u)) ∘ Prod.fst := rfl
    have hD1' : Measurable (read 2 1 ∘ downPath 1 (1 / 2 - a) (Real.log u)) := hD1
    rw [e1, e2, ← Measure.map_map hr (measurable_revPath _ _ _), map_revPath one_pos hd,
      ← Measure.map_map hD1' measurable_fst, Measure.map_fst_prod, measure_univ, one_smul, Measure.map_map hr (measurable_downPath _ _ _)]
  -- the Bessel process from zero
  obtain ⟨β, S, h1, h2, h3⟩ := exists_up ha hu
  obtain ⟨mX, mS, hXS⟩ := map_bessel hc hB.toIsPreBrownianReal hB.cont hX h1 (ae_of_all _ h2) (h3.mono fun _ h => h.1)
  have hRc : ∀ᵐ b ∂twoSided, Continuous (R b).2 := by
    filter_upwards [h3] with b hb
    show Continuous (read 2 1 _).2
    rw [← hb.2.2]; exact hb.1.1.comp (continuous_const.sub continuous_id)
  have hback : (fun b => back u (Lev.toC (S · b))) =ᵐ[twoSided] fun b => ((R b).1, Lev.toC (R b).2) := by
    filter_upwards [h3] with b hb
    show _ = ((read 2 1 _).1, Lev.toC (read 2 1 _).2)
    rw [back_toC hb.1.1, ← hb.2.2]
  have hbackX : (fun ω => (Lev.lastVisit (X · ω) u, Lev.toC fun t => X (Lev.lastVisit (X · ω) u - t) ω)) =ᵐ[P]
      back u ∘ fun ω => Lev.toC (X · ω) := by
    filter_upwards [hX] with ω hω
    exact (back_toC hω.1).symm
  -- the killed process
  obtain ⟨β', g1, g2, g3, g4⟩ := exists_down ha hu
  have hDc : ∀ᵐ p ∂wiener.prod wiener, Continuous (D p).2 := g4.mono fun _ h => h.1
  have mD : AEMeasurable (fun p => Lev.toC (D p).2) (wiener.prod wiener) :=
    aemeasurable_toC (X := fun t p => (D p).2 t) (fun t => ((measurable_pi_apply t).comp (measurable_snd.comp hDm)).aemeasurable) hDc
  obtain ⟨B₁, b1, b2, b3, b4⟩ := exists_good_version hB'.toIsPreBrownianReal hB'.cont
  have hVc : ∀ᵐ ω ∂P', Continuous (V · ω) := hV.mono fun _ h => h.1
  have mV : AEMeasurable (fun ω => Lev.toC (V · ω)) P' := aemeasurable_toC hVm hVc
  have hVs : ∀ᵐ ω ∂P', Sol a u (toPath B₁ b2 ω) (Lev.toC (V · ω)) ∧
      (ζ ω ≠ ⊤ → Lev.toC (V · ω) (Lev.hitZero (Lev.toC (V · ω))) = 0 ∧ Lev.hitZero (Lev.toC (V · ω)) = (ζ ω).toNNReal) ∧
      (Lev.toC (V · ω) (Lev.hitZero (Lev.toC (V · ω))) = 0 → ζ ω ≠ ⊤) := by
    filter_upwards [hV, b4] with ω hω hb
    have e := S04L2.toC_apply hω.1
    refine sol_of_life (by rw [e]; exact hω.2.1) (fun s hs => ?_) fun s hs => by rw [e]; exact hω.2.2.2 s hs
    obtain ⟨p1, p2⟩ := hω.2.2.1 s hs
    refine ⟨by rw [e]; exact p1, ?_⟩
    rw [e, show toPath B₁ b2 ω s = B' s ω from hb s]
    simp only [e]; exact p2
  have hDs : ∀ᵐ p ∂wiener.prod wiener, Sol a u (toPath β' g2 p) (Lev.toC (D p).2) ∧
      Lev.toC (D p).2 (Lev.hitZero (Lev.toC (D p).2)) = 0 ∧ Lev.hitZero (Lev.toC (D p).2) = (D p).1 := by
    filter_upwards [g4] with p hp
    exact hp.2 _ _ (fun _ => rfl) (S04L2.toC_apply hp.1)
  obtain ⟨n1, n2⟩ := map_toPath_eq_wiener b1 b3 (F := toPath B₁ b2) fun _ _ => rfl
  obtain ⟨n3, n4⟩ := map_toPath_eq_wiener g1 g3 (F := toPath β' g2) fun _ _ => rfl
  have hVD : P'.map (fun ω => Lev.toC (V · ω)) = (wiener.prod wiener).map fun p => Lev.toC (D p).2 :=
    map_eq_of_graph (measurableSet_sol a u) (fun _ _ _ h h' => Sol.unique hu h h') n1.aemeasurable mV n3.aemeasurable mD
      (hVs.mono fun _ h => h.1) (hDs.mono fun _ h => h.1) (n2.trans n4.symm)
  have hfin : ∀ᵐ ω ∂P', ζ ω ≠ ⊤ := by
    have hm : MeasurableSet {w : HalfPath | w (Lev.hitZero w) = 0} := measurable_atHit (measurableSet_singleton 0)
    have h := (ae_map_iff mD hm).2 (hDs.mono fun _ h => h.2.1)
    rw [← hVD] at h
    filter_upwards [ae_of_ae_map mV h, hVs] with ω h1 h2 using h2.2.2 h1
  have hpairV : (fun ω => ((ζ ω).toNNReal, Lev.toC (V · ω))) =ᵐ[P'] hitPair ∘ fun ω => Lev.toC (V · ω) := by
    filter_upwards [hVs, hfin] with ω h hζ
    exact Prod.ext (h.2.1 hζ).2.symm rfl
  have hpairD : (fun p => ((D p).1, Lev.toC (D p).2)) =ᵐ[wiener.prod wiener] hitPair ∘ fun p => Lev.toC (D p).2 := by
    filter_upwards [hDs] with p h
    exact Prod.ext h.2.2.symm rfl
  refine ⟨?_, ?_, ⟨((measurable_back u).comp_aemeasurable mX).congr hbackX.symm,
    (measurable_hitPair.comp_aemeasurable mV).congr hpairV.symm, ?_⟩⟩
  · filter_upwards [hV, hfin] with ω hω hζ
    refine ⟨pos_iff_ne_zero.2 fun h0 => ?_, lt_top_iff_ne_top.2 hζ⟩
    have h := hω.2.2.2 0 (by rw [h0]; exact zero_le)
    rw [hω.2.1] at h; exact hu.ne' h
  · have hm : MeasurableSet {x : HalfPath | x (Lev.lastVisit x u) = u} :=
      (measurable_eval_path.comp (measurable_id.prodMk (S04L2.measurable_lastVisit u))) (measurableSet_singleton u)
    have h : ∀ᵐ x ∂twoSided.map (fun b => Lev.toC (S · b)), x (Lev.lastVisit x u) = u := by
      refine (ae_map_iff mS hm).2 ?_
      filter_upwards [h3] with b hb
      rw [toC_eq hb.1.1]; exact hb.2.1.1
    rw [← hXS] at h
    filter_upwards [ae_of_ae_map mX h, hX, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h hω h0
    rw [toC_eq hω.1] at h
    have h' : X (Lev.lastVisit (X · ω) u) ω = u := h
    refine ⟨⟨_, h'⟩, ?_⟩
    by_contra hbd
    have e : Lev.lastVisit (X · ω) u = 0 := NNReal.sSup_of_not_bddAbove hbd
    have hX0 : X 0 ω = 0 := by
      have h1 : X 0 ω = 0 + B 0 ω + _ := hω.2.2.2.2 0
      rw [h1, h0]; simp
    rw [e, hX0] at h'
    exact hu.ne h'
  · calc P.map (fun ω => (Lev.lastVisit (X · ω) u, Lev.toC fun t => X (Lev.lastVisit (X · ω) u - t) ω))
        = (P.map fun ω => Lev.toC (X · ω)).map (back u) := by
          rw [Measure.map_congr hbackX, AEMeasurable.map_map_of_aemeasurable (measurable_back u).aemeasurable mX]
      _ = twoSided.map (fun b => ((R b).1, Lev.toC (R b).2)) := by
          rw [hXS, AEMeasurable.map_map_of_aemeasurable (measurable_back u).aemeasurable mS]
          exact Measure.map_congr hback
      _ = (wiener.prod wiener).map (fun p => ((D p).1, Lev.toC (D p).2)) :=
          map_toC_congr (X := fun t b => (R b).2 t) (Y := fun t p => (D p).2 t) (S := fun b => (R b).1) (T := fun p => (D p).1)
            hRm.aemeasurable hDm.aemeasurable hRc hDc hRD
      _ = P'.map (fun ω => ((ζ ω).toNNReal, Lev.toC (V · ω))) := by
          rw [Measure.map_congr hpairD, Measure.map_congr hpairV, ← AEMeasurable.map_map_of_aemeasurable measurable_hitPair.aemeasurable mD,
            ← AEMeasurable.map_map_of_aemeasurable measurable_hitPair.aemeasurable mV, hVD]

end MoT.S04B4
