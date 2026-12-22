import IGBlueprint.Lib.N43_5FinFlg
import IGBlueprint.Lib.N7_3FinJoin

/-!
# Node 43.5: the kernel after a wrong landing

`core`: the record `(cod, r)` of the ray and the second stage has a kernel, which is a Poisson word off the whole arm; and `r` is a
function of the ray and the stopped second stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR measurable_encR measurable_decR decR_encR)
open IGBlueprint.Lib.N42_1Fin (RC)

variable {K : ℝ} {w : Word} {z : ℂ}

/-- The whole arm of the positive colour after a wrong landing. -/
def whole2 (a : ArmInput) : Curve := a.first.join (a.slit.tail a)

theorem off_join {a b : Curve} (h : a.finish = b.start) : off (a.join b) = H \ (a.finiteTrace ∪ b.finiteTrace) := by
  unfold off
  congr 1
  ext x
  show pt x ∈ (a.join b).trace ↔ pt x ∈ a.trace ∨ pt x ∈ b.trace
  rw [N7_3Fin.trace_join h]; rfl

/-- What is known of the record at `h` after a wrong landing. -/
structure Core (K : ℝ) (w : Word) (z : ℂ) (h : HField) (ρ : RC) (M : HField) : Prop where
  dom : H \ remP w z (cod K w z h, ρ) = off (whole2 (inp K w z h))
  piece : poissonPieces (dual K) (off (whole2 (inp K w z h))) M
  second : (N42_1Fin.decR ρ).1 = (inp K w z h).slit.second (inp K w z h)
  full : ρ = fullR K w z (cod K w z h) ((inp K w z h).slit.second (inp K w z h))

theorem core (h25 : R25.Repaired25_6) (h27 : type_of% @IGBlueprint.n27_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) :
    ∃ r M, RecAt K w z ⊤ r M ∧ ∀ᵐ h ∂(w.unsigned K).law, cod K w z h ∈ ES w z → Core K w z h (r h) (M h) := by
  have hF := ae_facts h25 h27 hK hw hz
  obtain ⟨r, M, R, hp⟩ := second_kernel h25 h27 hK hw hz
  have := R.prob
  obtain ⟨M₀, hM₀⟩ := exists_first h25 h27 hK hw hz
  obtain ⟨Y, V, τ, G, Rp⟩ := exists_rep h25 h27 hK hw hz
  refine ⟨r, M, R, ?_⟩
  filter_upwards [hF, hp, R.stop, ae_flag hK hw hz hF hM₀ Rp] with h f a1 a2 a3 hE
  obtain ⟨σ, s⟩ := a2 hE
  have hσ : σ = (inp K w z h).slit.hit (inp K w z h) := by
    have := s.time
    rw [min_eq_right le_top] at this
    exact ENNReal.coe_injective this
  have h1 : (N42_1Fin.decR (r h)).1 = (inp K w z h).slit.second (inp K w z h) := by
    rw [s.cut, hσ, f.stage hE]; rfl
  have h2 : (crv w z (cod K w z h, r h)).1 = (inp K w z h).first := by unfold crv; rw [f.dec]; rfl
  have h3 : (crv w z (cod K w z h, r h)).2 = (inp K w z h).slit.tail (inp K w z h) := by
    have e0 : (crv w z (cod K w z h, r h)).2 = (N42_1Fin.decR (r h)).1.path.map (lS z (cod K w z h)).chart := ite_eq_left hE
    rw [e0, h1, f.slit]; rfl
  have h4 : H \ remP w z (cod K w z h, r h) = off (whole2 (inp K w z h)) := by
    unfold whole2
    rw [off_join (f.sec hE).start.symm, ← h2, ← h3]; rfl
  refine ⟨h4, h4 ▸ a1.2 hE, h1, ?_⟩
  have h5 := rec_eq s (a3 hE)
  rwa [h1] at h5

end IGBlueprint.Lib.N43_5Fin
