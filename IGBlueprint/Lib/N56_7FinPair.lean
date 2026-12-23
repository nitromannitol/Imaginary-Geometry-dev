import IGBlueprint.Lib.N56_7FinChord
import IGBlueprint.Lib.N38_3FinRadStep
import IGBlueprint.Lib.N38_3FinWin
import IGBlueprint.Lib.N38_3FinFul
import IGBlueprint.Lib.N38_6FinCount
import IGBlueprint.Lib.N23_1Final
import IGBlueprint.Lib.N14_2Chord
import IGBlueprint.Lib.N4_6LiftDense

/-!
# Node 56.7: no repeated real point, read from the driver

`NoDbl w u`: the driver `w` has a trace which visits no real point other than `0` twice. `pair_none`: this holds for the chord
with one force at `0⁺`, for `q < 4` since the chord is simple (23.1) and for `4 < q < 8` by `chord_once`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE
open QuantumZipper.RS (CPath canonBM)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_1Fin (Vis Many)
open IGBlueprint.Lib.N38_3Fin (Pair exists_stage ae_path_of_chordal)
open IGBlueprint.Lib.N15_1 (tauI tau_lt_one tau_strictMono tau_inv)

attribute [-instance] curveTopology

/-- The driver has a trace which visits no real point other than `0` twice. -/
def NoDbl (w _u : ℝ≥0 → ℝ) : Prop :=
  ∃ η : ℝ≥0 → ℂ, IsGeneratingTrace w ⊤ η ∧ Continuous w ∧
    ∀ (s t : ℝ≥0) (x : ℝ), x ≠ 0 → η s = x → η t = x → s = t

/-- The chord visits no real point other than `0` twice. -/
def Clean (c : Curve) : Prop := ∀ x : ℝ, x ≠ 0 → ¬ Many c 2 (realPt x)

/-- Two times at a real point are two visits of the path. -/
theorem many_of_times {a : Stage} (h : a ∈ StrongMarkov.GoodSt) {s t : ℝ≥0} (hst : s < t) {x : ℝ} (hs : a.η s = x)
    (ht : a.η t = x) : Many a.path 2 (realPt x) := by
  obtain ⟨hg, hl, hc, h0⟩ := h
  obtain ⟨m, hm, him⟩ := _root_.IGBlueprint.Lib.N4_6LiftDense.exists_interior_between hg hc.1 h0 hst (by rw [hl]; exact ENNReal.coe_lt_top)
  have hgood := PathMeasurable.good_of_generated hg
  have hval : ∀ y : ℝ≥0, PathMeasurable.raw a (tauI y) = pt (a.η y) := fun y => by
    rw [PathMeasurable.raw_apply, ite_eq_left hgood]
    unfold Stage.fromTime
    rw [ite_eq_left (tau_lt_one y)]
    congr 2
    have h1 : (tauI y : ℝ) / (1 - tauI y) = y := tau_inv y.2
    rw [h1, Real.toNNReal_coe]
  have hne : pt (a.η m) ≠ realPt x := fun he => by
    have h1 : a.η m = x := OnePoint.coe_injective he
    rw [h1] at him
    exact absurd him (by show ¬ 0 < (x : ℂ).im; simp)
  rw [PathMeasurable.path_eq_raw hgood, N38_1Fin.many_ofRaw]
  refine ⟨_, N38_1Fin.sdist_pos hne.symm, fun n => if n = 0 then tauI s else if n = 1 then tauI m else tauI t,
    monotone_nat_of_le_succ fun n => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rcases n with _ | _ | n
    · simpa using tau_strictMono.monotone hm.1.le
    · simpa using tau_strictMono.monotone hm.2.le
    · simp
  · interval_cases i
    · simp only [mul_zero, ite_true]; rw [hval, hs]; rfl
    · simp only [mul_one, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false]; rw [hval, ht]; rfl
  · obtain rfl : i = 0 := by omega
    simp only [mul_zero, zero_add, one_ne_zero, ite_false, ite_true]
    rw [hval]

/-- **A property of the chord gives the property of the driver.** -/
theorem pair_of_clean {q ρ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (h : ∀ᵐ c ∂chordal q (.one .right 0 ρ), Clean c) :
    Pair q ρ NoDbl := by
  intro ν hν
  obtain ⟨Y, hY, hlaw, hae⟩ := exists_stage hq hρ hν
  filter_upwards [hae, ae_path_of_chordal hY hlaw (hae.mono fun _ h => h.1) h] with f h1 h2
  obtain ⟨⟨hg, hl, hc, h0⟩, hW⟩ := h1
  refine ⟨(Y f).η, ?_, ?_, fun s t x hx hs ht => ?_⟩
  · have h5 := hg.1
    rwa [hl, hW] at h5
  · rw [← hW]; exact hc.1
  · by_contra hne
    rcases lt_or_gt_of_ne hne with h3 | h3
    · exact h2 x hx (many_of_times ⟨hg, hl, hc, h0⟩ h3 hs ht)
    · exact h2 x hx (many_of_times ⟨hg, hl, hc, h0⟩ h3 ht hs)

theorem clean_flow {q ρ : ℝ} (hq : flowing q) (hρ : -2 < ρ) : ∀ᵐ c ∂chordal q (.one .right 0 ρ), Clean c := by
  have h := ((N23_1Fin.n23_1 ⟨q, ρ, 0⟩ ⟨hq.1, hρ⟩ hq.2).2.2.1 .right 0 (Or.inl rfl)).1
  filter_upwards [h] with c hc x _ hm
  obtain ⟨a, b, ⟨a1, a2⟩, ⟨b1, b2⟩, hab⟩ := one_lt_encard_iff.1 (N38_5Fin.one_lt_visits hm)
  exact hab (hc.1 a1 b1 (a2.trans b2.symm))

theorem clean_narrow {q ρ : ℝ} (hq : narrow q) (hρ : crit q < ρ) : ∀ᵐ c ∂chordal q (.one .right 0 ρ), Clean c := by
  have h0 : 0 < q := by linarith [hq.1]
  have h1 := chord_once hq (N17_1Fin.crit_lt hq) hρ
  have e : adjLaw q 0 ρ = chordal q (.one .right 0 ρ) := N14_2.one_pair h0 .right ρ
  rwa [e] at h1

/-- **The driver of the chord with one force.** -/
theorem pair_none {q ρ : ℝ} (hq : (flowing q ∧ -2 < ρ) ∨ (narrow q ∧ crit q < ρ)) : Pair q ρ NoDbl := by
  rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact pair_of_clean h1.1 h2 (clean_flow h1 h2)
  · have := N38_4Fin.crit_gt h1
    exact pair_of_clean (by linarith [h1.1]) (by linarith) (clean_narrow h1 h2)

end IGBlueprint.Lib.N56_7Fin
