import IGBlueprint.Lib.N37_4FinBnkPlaA
import IGBlueprint.Lib.N37_4FinTipBrs

/-!
# Node 37.4, `PlaneMeet`: one fibre of the first ray

`RdGood`: the field in the chart is flat, and the curve which is read from it is on the closed second ray. It does not depend on the branches
(`rdGood_brs`). `fib_meets`: for a fixed first ray and an index which fits, almost surely `RdGood` holds.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_7Fin (Clean Fine)
open IGBlueprint.Lib.N29_8Fin (FibreData)
open QuantumZipper (H)

/-- The field in the chart `Φ`, without its additive constant. -/
def rawF (p : Seed) (A : Window) (Φ L : ℂ → ℂ) (α : ℂ → ℝ) (g : PlaneField) : Fld A := pullAdd A Φ (brn p L α) g

/-- The field in the chart is flat, and the curve which is read from it is on the closed curve `η`, inside of the half-plane. -/
def RdGood (p : Seed) (θ : Fin 2 → ℝ) (i : Cix) (G : Fld i.N.middle.inside → Curve) (Φ L : ℂ → ℂ) (α : ℂ → ℝ) (g : PlaneField) (η : ℝ → ℂ) : Prop :=
  pin p.q i.N.middle.inside (rawF p i.N.middle.inside Φ L α g - regular i.N.middle.inside (adjD p.q (wl p θ) (wr p θ))) ∈ Vn p.q i.N.middle.inside ∧
    ∀ s : ℚ, (s : ℝ) ∈ Icc (0 : ℝ) 1 → ∀ z ∈ H, (G (pinA p.q (wl p θ) (wr p θ) i.N.middle.inside (rawF p i.N.middle.inside Φ L α g))).run s = pt z →
      Φ z ∈ closure (range η)

theorem shift_sub {U : Window} (h k : Fld U) (c : ℝ) : shift h c - k = shift (h - k) c := by unfold shift; abel

/-- The constant of the field does not matter. -/
theorem pinA_shift {q l r : ℝ} {A : Window} (hA : Rim A) {ζ : Fld A} (h : pin q A (ζ - regular A (adjD q l r)) ∈ Vn q A) (c : ℝ) :
    pin q A (shift ζ c - regular A (adjD q l r)) = pin q A (ζ - regular A (adjD q l r)) ∧ pinA q l r A (shift ζ c) = pinA q l r A ζ := by
  have h1 : pin q A (shift ζ c - regular A (adjD q l r)) = pin q A (ζ - regular A (adjD q l r)) := by
    rw [shift_sub]; exact pin_shift' hA h c
  exact ⟨h1, by unfold pinA; rw [h1]⟩

variable {p : Seed} {θ : Fin 2 → ℝ} {i : Cix} {G : Fld i.N.middle.inside → Curve} {Φ L L' : ℂ → ℂ} {α α' : ℂ → ℝ} {η : ℝ → ℂ}

theorem rawF_brs (hi : i.Ok) (hd : DifferentiableOn ℂ Φ H) (hj : InjOn Φ H) (hB : Brs Φ L α) (hB' : Brs Φ L' α') (g : PlaneField) :
    ∃ c : ℝ, rawF p i.N.middle.inside Φ L' α' g = shift (rawF p i.N.middle.inside Φ L α g) c := by
  have hM : points i.N.middle.inside ⊆ H := N4_1.inside_le_hWin hi.valid.2.1
  obtain ⟨κ, hκ⟩ := hB.diff (p := p) hB'
  refine ⟨κ, ?_⟩
  unfold rawF
  rw [← N28_2P3.pullAdd_const (U := ⊤) (hd.mono hM) (hj.mono hM) (fun _ _ => trivial) (hB.cont.mono hM) κ g]
  exact N4_6FieldRead.pullAdd_congr_on g (fun z _ => rfl) fun z hz => hκ z (hM hz)

/-- **The branches do not matter.** -/
theorem rdGood_brs (hi : i.Ok) (hd : DifferentiableOn ℂ Φ H) (hj : InjOn Φ H) (hB : Brs Φ L α) (hB' : Brs Φ L' α') {g : PlaneField}
    (h : RdGood p θ i G Φ L α g η) : RdGood p θ i G Φ L' α' g η := by
  obtain ⟨c, hc⟩ := rawF_brs (p := p) hi hd hj hB hB' g
  obtain ⟨h1, h2⟩ := pinA_shift (rim_cap hi.valid.2.1) h.1 c
  unfold RdGood
  rw [hc, h1, h2]
  exact h

/-- **One fibre and one index.** -/
theorem fib_meets (hLF : LensFit) (hp : p.good) (hk : p.q < 4) (hσ : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ))
    (hw : (Word.adjacent (wl p θ) (wr p θ)).ready) (hi : i.Ok) (hG : atOpening i.N p.q (Word.adjacent (wl p θ) (wr p θ)) G)
    {Ω : Type} [MeasurableSpace Ω] {κ : Measure Ω} {a : PlaneRay} {b : Ω → PlaneRay} {g : Ω → PlaneField} {D : ℚ → Ω → PlaneField}
    (F : FibreData κ p (θ 0) (θ 1) a b g D) {c : Passage}
    (hc : logPartition (sheets p (θ 0) a.sequence 0) c (sheets p (θ 0) a.sequence 1)) (hf : i.Fits a) (hB : Brs (i.phi a) L α) :
    ∀ᵐ x ∂κ, RdGood p θ i G (i.phi a) L α (g x) (b x).η := by
  have ln : Ln a := ⟨F.clean.fine, F.clean.below⟩
  obtain ⟨s₀, t₀, L₀⟩ := ln.last i.t
  obtain ⟨l, N', χ, β, hl, hs, -, hN', hA, hβ, hm, hpr⟩ := hLF ln hc hi hf hw L₀
  have hN := hi.valid
  have h1 := rd_half hp.1 hw hN hN' hA hβ hm hG
  have h2 := F.law l hl
  have h3 : (Word.adjacent (wl p θ) (wr p θ)).field p.q = (coneHeights p ((θ 1 - θ 0) * p.σ)).law :=
    N29_8Fin.cone_field hp ((θ 1 - θ 0) * p.σ)
  rw [h3, ← h2.2] at h1
  filter_upwards [ae_of_ae_map h2.1 h1, N29_8Fib.fibre_graph hp hk hσ F l hl hs, F.pair] with x ⟨a1, a2⟩ a3 a4
  obtain ⟨c, hcc⟩ := raw_eq (p := p) (φ := θ 1) hN F.clean hl hA hB hpr (g x)
  set κ₀ := coordField i.N.middle.inside (localCoord χ) β (chi p.q) (l.field p (θ 1) (g x)) with hκ₀
  have hR := rim_cap hN.2.1
  have a5 := pin_self hR a1
  obtain ⟨b1, b2⟩ := pinA_shift hR (a5.symm ▸ a1) c
  have b3 : pinA p.q (wl p θ) (wr p θ) i.N.middle.inside κ₀ = κ₀ := by unfold pinA; rw [a5, sub_add_cancel]
  unfold RdGood
  rw [show rawF p i.N.middle.inside (i.phi a) L α (g x) = shift κ₀ c from hcc, b1, b2, b3, a5]
  refine ⟨a1, fun s hs z hz hr => ?_⟩
  obtain ⟨d1, d2, d3⟩ := a2 s hs z hz hr
  rw [← hpr z (N4_1.middle_subset_outer hN d1)]
  refine subset_closure (pair_hit a4 hl d2 ?_)
  rw [a3]; exact d3

end IGBlueprint.Lib.N37_4Fin
