import IGBlueprint.Lib.N11_4SchLeg
import IGBlueprint.Lib.N11_4ScaLan
import IGBlueprint.Lib.N7_3GeomBase
import IGBlueprint.Lib.N62_7FinFac
import IGBlueprint.Lib.N63_1FinJon
import IGBlueprint.Lib.N12_2FinCut

/-! # Node 11.4, strokes: the way along the flank goes on

`lane_order`, `lane_bed`: taken over (`N11_4SscHul`, `N11_4SscSup`, which lie above `N11_4SchTop`). `onward_leg`: the way along the flank from
`r₀` to `r₁ ≥ r₀` is `Onward`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_4Sch (leg fp leg_facts)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd)
open IGBlueprint.Lib.N11_4Sdp (Lane)

section
variable {a : End} {s : Side} {η x : Curve} {t : Side} {φ : SphereMap} {V : Region}

/-- **The clock of the flank is that of the line.** -/
theorem lane_order (L : Lane a s η x t φ V) {r v : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) {t₀ t₁ : ℝ} (h0 : t₀ ∈ unitInterval) (h1 : t₁ ∈ unitInterval)
    (e0 : (a.outward η).run t₀ = φ (realPt (t.sign * r))) (e1 : (a.outward η).run t₁ = φ (realPt (t.sign * v))) : t₀ ≤ t₁ ↔ r ≤ v := by
  have hs : (a.outward η).Simple := N12_2Fin.out_simple L.simple
  have sq : ∀ c : ℝ, t.sign * (t.sign * c) = c := fun c => by cases t <;> simp [Side.sign]
  have on : ∀ {c : ℝ}, 0 ≤ c → ∃ τ ∈ unitInterval, (alongRay t).run τ = realPt (t.sign * c) := fun {c} hc => by
    have : realPt (t.sign * c) ∈ (alongRay t).trace := by
      rw [N7_3Fin.alongRay_trace]; exact Or.inr ⟨_, (show 0 ≤ t.sign * (t.sign * c) by rw [sq]; exact hc), rfl⟩
    exact this
  have cl : (alongRay t).trace ⊆ closure half := by rw [N10_7Fin.rim_trace]; exact N9_3Fin.rim_sub t
  obtain ⟨κ, hκ, hrun⟩ := N62_7Fin.map_clock (N7_3Fin.alongRay_simple t) (L.chart.2.mono cl)
  rw [L.wall] at hrun
  obtain ⟨τ₀, a0, b0⟩ := on hr
  obtain ⟨τ₁, a1, b1⟩ := on hv
  have k0 : t₀ = κ τ₀ := hs h0 (hκ.maps a0) (by rw [e0, hrun _ a0, b0])
  have k1 : t₁ = κ τ₁ := hs h1 (hκ.maps a1) (by rw [e1, hrun _ a1, b1])
  constructor
  · intro h
    by_contra hn
    rw [not_le] at hn
    have h2 := (N63_1Fin.ray_lt a1 a0 b1 b0).2 (by rwa [sq, sq])
    have h3 : t₁ ≤ t₀ := by rw [k0, k1]; exact hκ.mono a1 a0 h2.le
    have h4 : φ (realPt (t.sign * r)) = φ (realPt (t.sign * v)) := by rw [← e0, ← e1, le_antisymm h h3]
    have h5 := N7_3Fin.realPt_inj (L.inj (N7_3Fin.realPt_mem _) (N7_3Fin.realPt_mem _) h4)
    exact hn.ne' (mul_left_cancel₀ (N7_3Fin.sign_ne t) h5)
  · intro h
    rw [k0, k1]
    refine hκ.mono a0 a1 (not_lt.1 fun h2 => ?_)
    have := (N63_1Fin.ray_lt a1 a0 b1 b0).1 h2
    rw [sq, sq] at this
    exact not_le.2 this h

end

variable {A : Scheme} {Φ : Strand A}

/-- The chart of the pass is the chart of a lane. -/
theorem lane_bed {x y : Curve} {w : Wall} {φ φ' : SphereMap} {t : Side} {V : Region} (hx : Middle x) (B : BedOf Φ x y w φ)
    (L : Lane Φ.a Φ.s (flk Φ x y Φ.s) x t φ' V) : Lane Φ.a Φ.s (flk Φ default y Φ.s) x (sd Φ) φ (φ '' half) := by
  have e : ∀ x, flk Φ x y Φ.s = N11_4Sdp.eta Φ.i Φ.s y := fun x => ite_eq_left rfl
  rw [e] at L ⊢
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · obtain ⟨-, rfl⟩ := B.up hi
    exact N11_4Sca.lane₁ hi hx
  · obtain ⟨a, v, hB, -, rfl⟩ := B.down hi
    have ey : N11_4Sdp.eta Φ.i Φ.s y = y := by unfold N11_4Sdp.eta; rw [hi]; rfl
    exact N11_4Sca.lane₂ hi hx hB (ey ▸ L.simple) (ey ▸ L.chord)

/-- **The way along the flank goes on.** -/
theorem onward_leg {x y : Curve} {w : Wall} {φ φ' : SphereMap} {t : Side} {V : Region} (hx : Middle x) (B : BedOf Φ x y w φ)
    (L : Lane Φ.a Φ.s (flk Φ x y Φ.s) x t φ' V) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ ≤ r₁) : N11_4Sdm.Onward Φ y (leg (sd Φ) φ r₀ r₁) := by
  have L := lane_bed hx B L
  obtain ⟨l1, -, l2⟩ := leg_facts (sd Φ) L.chart.2 r₀ r₁
  intro t₀ ht₀ t₁ ht₁ e1 e2
  rw [l1] at e1
  rw [l2 h] at e2
  obtain ⟨v, hv, e2⟩ := e2
  exact (lane_order L h0 (h0.trans hv.1) ht₀ ht₁ e1 e2.symm).2 hv.1

end IGBlueprint.Lib.N11_4Shw
