import IGBlueprint.Lib.N4_6FlaredCap

/-! A nested family is obtained by varying the original semicircle radius
under one fixed flaring homeomorphism. All three bases remain flat, and the
nested separation is exactly the original semicircular separation. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric

namespace IGBlueprint.Lib.N4_6FlaredNest

open IGBlueprint IGBlueprint.Lib.N4_6Flare IGBlueprint.Lib.N4_6FlaredCap IGBlueprint.Lib.N6_3Nest

/-- Increasing the radius with the same flaring map preserves nesting. -/
theorem flaredCap_within {c m h ρ R : ℝ} (hm : 0 ≤ m) (hh : 0 < h) (hρ : 0 < ρ) (hR : ρ < R) :
    (flaredCap c m h ρ hm hh).within (flaredCap c m h R hm hh) := by
  have hbase := semiCap_within hρ hR
  let F := (flareHomeo c m h hm hh).onePointCongr
  refine ⟨by change c-R < c-ρ; linarith,by change c+ρ < c+R; linarith,?_,?_⟩
  · change onSphere (flaredWindow c m h ρ hm hh) ⊆ onSphere (flaredWindow c m h R hm hh)
    rw [flaredWindow_sphere,flaredWindow_sphere]
    exact image_mono hbase.2.2.1
  · change Disjoint (closure (onSphere (flaredWindow c m h ρ hm hh))) (flaredArc c m h R).trace
    rw [flaredWindow_sphere,flaredArc_trace hm hh (hρ.trans hR),← F.image_closure]
    exact disjoint_image_of_injective F.injective hbase.2.2.2

/-- A receiving nest from one shared flaring map and three nested radii. -/
def flaredNest (c m h ρ R S : ℝ) (hm : 0 ≤ m) (hh : 0 < h) : Nest :=
  ⟨flaredCap c m h ρ hm hh,flaredCap c m h R hm hh,flaredCap c m h S hm hh⟩

theorem flaredNest_valid {c m h ρ R S : ℝ} (hm : 0 ≤ m) (hh : 0 < h) (hc₁ : c-ρ < 0)
    (hc₂ : 0 < c+ρ) (hR : ρ < R) (hS : R < S) : (flaredNest c m h ρ R S hm hh).valid := by
  have hρ : 0 < ρ := by linarith
  exact ⟨flaredCap_valid hm hh hc₁ hc₂,flaredCap_valid hm hh (by linarith) (by linarith),
    flaredCap_valid hm hh (by linarith) (by linarith),flaredCap_within hm hh hρ hR,
    flaredCap_within hm hh (hρ.trans hR) hS⟩

end IGBlueprint.Lib.N4_6FlaredNest
