import IGBlueprint.Lib.N48_4FinCae
import IGBlueprint.Lib.N48_4FinSel
import IGBlueprint.Lib.N28_2P3HlpTail

/-!
# Node 48.4: the strip path is measurable

`Low`: the sheet of the strip path in every section. `low_meas`: the sheet is read from the walls and the ray at countably many times
(`sheet_uniq`), so the strip path is measurable in the field.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N29_1 (ProperLine)

variable {K : ℝ}

/-- The strip path in every section is the lift on the sheet `n + j`. -/
def Low (K : ℝ) (h : WPField (sd (dual K)).r) (x : PlaneRay) (n : ℤ) : Prop := ∀ j : ℤ,
  let g := shift h.rep (j * (sd (dual K)).r)
  concatenates K (sd (dual K)) g (lft (n + j) x) ∧ ∀ Y, concatenates K (sd (dual K)) g Y → Y = lft (n + j) x

theorem Cat.low {h : WPField (sd (dual K)).r} {x : PlaneRay} (H : Cat K h x) : ∃ n, Low K h x n := by
  obtain ⟨n, hn⟩ := H
  obtain ⟨m, hm⟩ := N40_4Fin.sector_shift (sd (dual K)) h
  refine ⟨n - m, fun j => ?_⟩
  have h1 := hn (j - m)
  have e : shift (sectorField (sd (dual K)) h) (((j - m : ℤ) : ℝ) * (sd (dual K)).r) = shift h.rep (j * (sd (dual K)).r) := by
    rw [hm, N25_2Pin.shift_shift]; congr 1; push_cast; ring
  have e2 : n + (j - m) = n - m + j := by ring
  rw [e2] at h1
  simp only [e] at h1
  exact h1

theorem Low.eq {h : WPField (sd (dual K)).r} {x : PlaneRay} {n : ℤ} (H : Low K h x n) (j : ℤ) :
    lowStrip K (sd (dual K)) (shift h.rep (j * (sd (dual K)).r)) = lft (n + j) x :=
  (H j).2 _ (Classical.epsilon_spec ⟨_, (H j).1⟩)

theorem Low.eq0 {h : WPField (sd (dual K)).r} {x : PlaneRay} {n : ℤ} (H : Low K h x n) :
    lowStrip K (sd (dual K)) h.rep = lft n x := by
  have := H.eq 0
  rwa [Int.cast_zero, zero_mul, N25_2Pin.shift_zero, add_zero] at this

theorem isClosed_onLog (X : Curve) : IsClosed X.onLog := by
  have hc : Continuous packed := (OnePoint.continuous_coe.comp continuous_pk).congr fun z => (packed_eq z).symm
  exact (N37_3.isCompact_trace X).isClosed.preimage hc

theorem Fac.range {x : PlaneRay} (F : Fac x) (n : ℤ) : (lft n x).onLog = range (deck n ∘ fun s => -x.tipLog s) := by
  have hre : Complex.re ∘ (deck n ∘ fun s => -x.tipLog s) = fun s => -(x.tipLog s).re := funext fun s => by
    show (deck n (-x.tipLog s)).re = _
    rw [deck_reE, Complex.neg_re]
  refine strip_log ((deck_cont n).comp F.cont.neg) ?_ ?_
  · show Tendsto (Complex.re ∘ (deck n ∘ fun s => -x.tipLog s)) _ _
    rw [hre]; exact tendsto_neg_atBot_atTop.comp F.lo
  · show Tendsto (Complex.re ∘ (deck n ∘ fun s => -x.tipLog s)) _ _
    rw [hre]; exact tendsto_neg_atTop_atBot.comp F.hi

/-- The sheet on which the ray contains both walls. -/
def Sel (a c : ℝ → ℂ) (x : PlaneRay) (n : ℤ) : Prop := Nr a (deck n ∘ fun s => -x.tipLog s) ∧ Nr c (deck n ∘ fun s => -x.tipLog s)

theorem Low.sel {h : WPField (sd (dual K)).r} {x : PlaneRay} {n : ℤ} (H : Low K h x n) (F : Fac x)
    (hT : N40_4Fin.Two (N40_3Fin.wl (sd (dual K)) (π / 2) h.rep) (N40_3Fin.wl (sd (dual K)) (3 * π / 2) h.rep)) (m : ℤ) :
    Sel (N40_3Fin.wl (sd (dual K)) (π / 2) h.rep) (N40_3Fin.wl (sd (dual K)) (3 * π / 2) h.rep) x m ↔ m = n := by
  have h1 := (H 0).1
  simp only [Int.cast_zero, zero_mul, N25_2Pin.shift_zero, add_zero] at h1
  obtain ⟨b1, b2, b3, b4⟩ := walls_on h1.2.1 (isClosed_onLog _)
  rw [F.range n] at b1 b2 b3 b4
  have hcl : ∀ m : ℤ, IsClosed (Set.range (deck m ∘ fun s => -x.tipLog s)) := fun m => F.range m ▸ isClosed_onLog _
  have hct : ∀ m : ℤ, Continuous (deck m ∘ fun s => -x.tipLog s) := fun m => (deck_cont m).comp F.cont.neg
  unfold Sel
  rw [near_iff hT.lo.cont (hct m) (hcl m), near_iff hT.up.cont (hct m) (hcl m)]
  constructor
  · rintro ⟨c1, c2⟩
    exact sheet_uniq hT.lo hT.up hT.le hT.next b3 b4 c1 c2
  · rintro rfl; exact ⟨b1, b2⟩

/-- The lifts are measurable in the ray. -/
theorem lft_meas {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → PlaneRay} (hX : AEMeasurable X P) (hF : ∀ᵐ x ∂P, Fac (X x)) (n : ℤ) :
    AEMeasurable (fun x => lft n (X x)) P := by
  have h1 : ∀ s : ℝ, AEMeasurable (fun x => (X x).tipLog s) P := fun s => by
    refine ⟨fun x => N40_4Fin.tl s (hX.mk X x), (N40_4Fin.measurable_tl s).comp hX.measurable_mk, ?_⟩
    filter_upwards [hF, hX.ae_eq_mk] with x a1 a2
    rw [← a2]
    exact ((Classical.choose_spec (N29_2.exists_measurable_tipLog_at s)).2 _ a1.gen (by rw [← a1.exp s]; exact Complex.exp_ne_zero _)).symm
  refine N28_2P3.aemeas_curve (E := fun t x => pt (stp (fun s => deck n (-(X x).tipLog s)) t)) (fun u => ?_) ?_
  · refine OnePoint.continuous_coe.measurable.comp_aemeasurable ?_
    unfold stp
    split_ifs
    · exact aemeasurable_const
    · exact (continuous_pk.comp ((deck_cont n).comp continuous_neg)).measurable.comp_aemeasurable (h1 _)
    · exact aemeasurable_const
  · filter_upwards [hF] with x F
    have hre : Complex.re ∘ (fun s => deck n (-(X x).tipLog s)) = fun s => -((X x).tipLog s).re := funext fun s => by
      show (deck n (-(X x).tipLog s)).re = _
      rw [deck_reE, Complex.neg_re]
    have h2 := stp_cont (S := fun s => deck n (-(X x).tipLog s)) ((deck_cont n).comp F.cont.neg)
      (hre ▸ tendsto_neg_atBot_atTop.comp F.lo) (hre ▸ tendsto_neg_atTop_atBot.comp F.hi)
    exact OnePoint.continuous_coe.comp (continuousOn_iff_continuous_domRestrict.1 h2)

/-- **The strip path is measurable.** -/
theorem low_meas (hK : narrow K) {X : WPField (sd (dual K)).r → PlaneRay} (hX : AEMeasurable X (wpField (sd (dual K)).r))
    (hF : ∀ᵐ h ∂wpField (sd (dual K)).r, Fac (X h)) (hL : ∀ᵐ h ∂wpField (sd (dual K)).r, ∃ n, Low K h (X h) n) :
    AEMeasurable (fun h : WPField (sd (dual K)).r => lowStrip K (sd (dual K)) h.rep) (wpField (sd (dual K)).r) := by
  have hp := sector_flow hK
  have hw : ∀ (θ s : ℝ), AEMeasurable (fun h : WPField (sd (dual K)).r => N40_3Fin.wl (sd (dual K)) θ h.rep s) (wpField (sd (dual K)).r) := fun θ s => by
    have h1 := (N40_2Rep.originRay_spec hp.2.2.1 (N40_2Rep.sector_q_lt hp) θ).1
    refine ⟨fun x => N40_4Fin.tl s (h1.mk _ x), (N40_4Fin.measurable_tl s).comp h1.measurable_mk, ?_⟩
    filter_upwards [h1.ae_eq_mk, N40_4Fin.ae_origin_line hp θ] with x a1 a2
    rw [← a1, N40_4Fin.wl_eq a2.1, N40_4Fin.tl_eq a2.1]
  have ht : ∀ s : ℝ, AEMeasurable (fun x => (X x).tipLog s) (wpField (sd (dual K)).r) := fun s => by
    refine ⟨fun x => N40_4Fin.tl s (hX.mk X x), (N40_4Fin.measurable_tl s).comp hX.measurable_mk, ?_⟩
    filter_upwards [hF, hX.ae_eq_mk] with x a1 a2
    rw [← a2]
    exact ((Classical.choose_spec (N29_2.exists_measurable_tipLog_at s)).2 _ a1.gen (by rw [← a1.exp s]; exact Complex.exp_ne_zero _)).symm
  set A : ℤ → Set (WPField (sd (dual K)).r) := fun n =>
    {h | Sel (N40_3Fin.wl (sd (dual K)) (π / 2) h.rep) (N40_3Fin.wl (sd (dual K)) (3 * π / 2) h.rep) (X h) n} with hA
  have hN : ∀ n θ, NullMeasurableSet {h : WPField (sd (dual K)).r | Nr (N40_3Fin.wl (sd (dual K)) θ h.rep) (deck n ∘ fun s => -(X h).tipLog s)}
      (wpField (sd (dual K)).r) := fun n θ => by
    unfold Nr
    rw [ofPred_forall]
    refine .iInter fun q => ?_
    rw [ofPred_forall]
    refine .iInter fun m => ?_
    rw [ofPred_exists]
    refine .iUnion fun s => ?_
    refine nullMeasurableSet_lt (AEMeasurable.norm ((hw θ q).sub ?_)) aemeasurable_const
    exact ((deck_cont n).comp continuous_neg).measurable.comp_aemeasurable (ht s)
  have hAm : ∀ n, NullMeasurableSet (A n) (wpField (sd (dual K)).r) := fun n => (hN n _).inter (hN n _)
  have hsel : ∀ᵐ h ∂wpField (sd (dual K)).r, ∃ n, Low K h (X h) n ∧ ∀ m, h ∈ A m ↔ m = n := by
    filter_upwards [hF, hL, N40_4Fin.ae_two hp] with h a1 ⟨n, a2⟩ a3
    exact ⟨n, a2, fun m => a2.sel a1 a3 m⟩
  have h3 : ∀ n, AEMeasurable (fun h : WPField (sd (dual K)).r => lowStrip K (sd (dual K)) h.rep) ((wpField (sd (dual K)).r).restrict (A n)) := fun n => by
    refine ((lft_meas hX hF n).mono_measure Measure.restrict_le_self).congr ?_
    refine (ae_restrict_iff'₀ (hAm n)).2 ?_
    filter_upwards [hsel] with h ⟨m, a1, a2⟩ a3
    rw [(a2 n).1 a3, a1.eq0]
  have h4 := aemeasurable_iUnion_iff.2 h3
  rwa [Measure.restrict_eq_self_of_ae_mem] at h4
  filter_upwards [hsel] with h ⟨n, _, a2⟩
  exact mem_iUnion.2 ⟨n, (a2 n).2 rfl⟩

end IGBlueprint.Lib.N48_4Fin
