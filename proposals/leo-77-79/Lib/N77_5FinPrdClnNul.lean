import IGBlueprint.Lib.N77_5FinPrdClnPul
import IGBlueprint.Lib.N77_5FinPrdFlwCnd
import IGBlueprint.Lib.N77_1FinMixCod

/-!
# 77.5, clean ribbons: the null event

`ana_bad`: the event of `no_bad` is analytic. `null_event`: under almost every conditional law given the retained data, for EVERY fixed point
`z` the second path almost surely meets both neighbouring lifts of the first path over `z`, or none of them.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N77_5FinPrd.Cln

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd
open IGBlueprint.Lib.N77_1Fin (Ana Ln pack passOf pass_lifts pack_eq ana_ends)
open IGBlueprint.Lib.N29_8Plane (meas_ex)
open IGBlueprint.Lib.N77_2Fin (Core core_of_ordered ordered_of_core held_spec rel_spec proper_deck)

/-- The event, for some ordered lifts of the pair. -/
def BadL (z : ℂ) (x : DirectedPair) : Prop :=
  ∃ q : Ln × Ln, (Core q.1 q.2 ∧ x.1 = pack q.1 ∧ x.2 = pack q.2) ∧ Bad z (passOf q.1) (passOf q.2)

theorem ana_bad (z : ℂ) : Ana (BadL z) := by
  have m0 : Measurable fun v : (Ln × Ln) × ℝ => ∃ s, v.1.1 s = v.1.2 v.2 :=
    meas_ex (S := {w : ((Ln × Ln) × ℝ) × ℝ | w.1.1.1 w.2 = w.1.1.2 w.1.2}) (isClosed_eq (by fun_prop) (by fun_prop))
  have hd : Continuous (deck 1) := by unfold deck; fun_prop
  have m1 : Measurable fun v : (Ln × Ln) × ℝ => ∃ s, deck 1 (v.1.1 s) = v.1.2 v.2 :=
    meas_ex (S := {w : ((Ln × Ln) × ℝ) × ℝ | deck 1 (w.1.1.1 w.2) = w.1.1.2 w.1.2}) (isClosed_eq (hd.comp (by fun_prop)) (by fun_prop))
  have m2 : Measurable fun v : (Ln × Ln) × ℝ => Complex.exp (v.1.2 v.2) = z :=
    measurableSet_setOfPred.1 (isClosed_eq (Complex.continuous_exp.comp (by fun_prop)) continuous_const).measurableSet
  have m3 : Measurable fun v : (Ln × Ln) × ℝ => Complex.exp (v.1.2 v.2) = z ∧
      (((∃ s, v.1.1 s = v.1.2 v.2) ∧ ¬ ∃ s, deck 1 (v.1.1 s) = v.1.2 v.2) ∨ ((∃ s, deck 1 (v.1.1 s) = v.1.2 v.2) ∧ ¬ ∃ s, v.1.1 s = v.1.2 v.2)) :=
    m2.and ((m0.and m1.not).or (m1.and m0.not))
  have h1 := (Ana.of_meas m3).ex.comp (f := fun w : DirectedPair × (Ln × Ln) => w.2) measurable_snd
  refine (ana_ends.and h1).ex.congr fun x => exists_congr fun q => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨t, h2, h3⟩
    exact ⟨_, h2, ⟨t, rfl⟩, h3⟩
  · rintro ⟨_, h2, ⟨t, rfl⟩, h3⟩
    exact ⟨t, h2, h3⟩

/-- The event for some lifts is the event for the held lifts. -/
theorem bad_held {z : ℂ} {x : DirectedPair} (h : BadL z x) : Bad z (heldLift x.1) (relativeLift (heldLift x.1) x.2) := by
  obtain ⟨⟨f, g⟩, ⟨hc, h1, h2⟩, w, hw, hwg, ho⟩ := h
  have hO : orderedLifts (passOf f) (passOf g) x := by
    have := ordered_of_core (pass_lifts hc.lf) (pass_lifts hc.lg) hc
    rwa [← h1, ← h2] at this
  obtain ⟨hH, n, o, hn⟩ := held_spec hO.1
  have hH' : (heldLift x.1).lifts x.1 := hH
  have hn' : (heldLift x.1).pos = deck n ∘ f ∘ o := hn
  have hR := rel_spec (A := x.1) (B := x.2) (a := heldLift x.1) (b := (passOf g).translate n)
    (ordered_of_core hH' (N77_5FinPrd.Fgo.lift_shift hO.2.1 n) (by rw [hn']; exact (hc.trans n).time o (OrderIso.refl ℝ)))
  have pb := N77_5Tips.properLine_of_line hR.1.2.1.1
  have pg := N77_5Tips.properLine_of_line (N77_5FinPrd.Fgo.lift_shift hO.2.1 n).1
  have cm : ∀ y : ℂ, deck 1 (deck n y) = deck n (deck 1 y) := fun y => by rw [N29_5Fin.deck_add, N29_5Fin.deck_add, add_comm]
  have r0 : deck n w ∈ range (heldLift x.1).pos ↔ w ∈ range (passOf f).pos := by
    rw [hn']
    constructor
    · rintro ⟨s, hs⟩; exact ⟨o s, N77_5Tips.deck_injective n hs⟩
    · rintro ⟨s, rfl⟩; exact ⟨o.symm s, by simp [passOf]⟩
  have r1 : deck n w ∈ range ((heldLift x.1).translate 1).pos ↔ w ∈ range ((passOf f).translate 1).pos := by
    show deck n w ∈ range (deck 1 ∘ (heldLift x.1).pos) ↔ _
    rw [hn']
    constructor
    · rintro ⟨s, hs⟩; exact ⟨o s, N77_5Tips.deck_injective n (by rw [← hs]; exact (cm _).symm)⟩
    · rintro ⟨s, rfl⟩; exact ⟨o.symm s, by simpa [passOf, Passage.translate] using cm (f s)⟩
  refine ⟨deck n w, by rw [N77_5Tips.exp_deck, hw], ?_, ?_⟩
  · refine N77_5Tips.mem_line_of_packed pb ?_
    rw [hR.2]
    obtain ⟨t, rfl⟩ := hwg
    exact N77_5Tips.packed_mem_line pg t
  · unfold One; rw [r0, r1]; exact ho

theorem held_bad {z : ℂ} {x : DirectedPair} (ho : orderedLifts (heldLift x.1) (relativeLift (heldLift x.1) x.2) x)
    (h : Bad z (heldLift x.1) (relativeLift (heldLift x.1) x.2)) : BadL z x := by
  have hc := core_of_ordered ho
  exact ⟨(⟨_, hc.lf.cont⟩, ⟨_, hc.lg.cont⟩), ⟨hc, (pack_eq ho.1 (OrderIso.refl ℝ)).symm, (pack_eq ho.2.1 (OrderIso.refl ℝ)).symm⟩, h⟩

/-- An event which is measurable up to null sets and holds under the conditional laws holds almost surely. -/
theorem ae_of_given {μ : Measure DirectedPair} [IsProbabilityMeasure μ] {κ : Curve → Measure Curve} (h : Given μ Prod.fst Prod.snd κ)
    {Q : DirectedPair → Prop} (hQ : NullMeasurableSet {x | Q x} μ) (ha : ∀ᵐ X ∂μ.map Prod.fst, ∀ᵐ Y ∂κ X, ¬ Q (X, Y)) : ∀ᵐ x ∂μ, ¬ Q x := by
  obtain ⟨L, hL, hLK, hPG⟩ := N1_1.map_pair_eq_compProd h
  have hid : μ.map (fun x : DirectedPair => (x.1, x.2)) = μ := Measure.map_id
  rw [hid] at hPG
  obtain ⟨N, hN, hNm, hNe⟩ := hQ.exists_measurable_subset_ae_eq
  have h0 : μ N = 0 := by
    rw [hPG]
    refine measure_eq_zero_iff_ae_notMem.2 ((Measure.ae_compProd_iff hNm.compl).2 ?_)
    filter_upwards [ha, hLK] with X a1 a2
    rw [a2]
    filter_upwards [a1] with Y hY h1 using hY (hN h1)
  rw [ae_iff]
  simp only [not_not]
  rw [← measure_congr hNe]; exact h0

/-- **The null event.** -/
theorem null_event (p : PairParameters) (hp : p.good) (P : Measure DirectedPair) (hP : OrderedResampling p P) {X : Type} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] (R : Curve → X) (T : Set Curve) (hR : AEMeasurable (fun x : DirectedPair => R x.1) P)
    (hT : NullMeasurableSet {x : DirectedPair | x.1 ∈ T} P) (K : Kernel X DirectedPair) [IsMarkovKernel K]
    (hK : (((P.restrict {x | x.1 ∈ T}).map fun x => R x.1) ⊗ₘ K) =
      (P.restrict {x | x.1 ∈ T}).map fun x => (R x.1, x)) :
    ∀ᵐ w ∂((P.restrict {x | x.1 ∈ T}).map fun x => R x.1), ∀ z : ℂ, z ≠ 0 → ∀ᵐ x ∂K w,
      orderedLifts (heldLift x.1) (relativeLift (heldLift x.1) x.2) x → ¬ Bad z (heldLift x.1) (relativeLift (heldLift x.1) x.2) := by
  have := hP.1
  filter_upwards [Flw.cond_data P hP.2.2.1 R T hR hT K hK] with w hw z hz
  obtain ⟨κ, hκ, hae⟩ := hw
  have h1 := ae_of_given hκ ((ana_bad z).null (K w)) (by
    filter_upwards [hae, hκ.2.2.2.1] with X hX hpr
    filter_upwards [no_bad p hp hX hz] with Y hY hb
    exact hY.2 (bad_held hb))
  filter_upwards [h1] with x hx ho hb using hx (held_bad ho hb)

end IGBlueprint.Lib.N77_5FinPrd.Cln
