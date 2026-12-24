import IGBlueprint.Lib.N11_4TrimFirstSep
import IGBlueprint.Lib.N11_4TrimWord

/-!
# Node 11.4: the far mark of one side of a chord

One more than the last time at which the side of the chord is off the closed cap at the far end lies beyond every such time, and there the
side is in the far window.  The statements are written out, so that the file which defines the far mark can import this one.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Complex Metric
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : MidChord}

/-- A side of a chord ends in every closed cap at the far end. -/
theorem side_eventually_cap (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (s : Side) (d : ℝ) :
    ∀ᶠ w in atTop, x.d.f (realPt (s.sign * w)) ∈ closure (J₁.e.near d) := by
  have hsg : |s.sign| = 1 := by
    cases s <;> simp [Side.sign]
  have hcl : ∀ y : ℝ, realPt y ∈ closure half := fun y => N1_1.pt_mem_cl (by simp)
  have lim : Tendsto (fun r : ℝ => realPt (s.sign * r)) atTop (𝓝 (pole : Sph)) := by
    have h1 : Tendsto (fun r : ℝ => ((s.sign * r : ℝ) : ℂ)) atTop (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_id.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      rw [norm_real, Real.norm_eq_abs, abs_mul, hsg, one_mul, abs_of_nonneg hr]
      rfl
    exact OnePoint.tendsto_coe_infty.comp h1
  have hpole : (pole : Sph) ∈ closure half := by
    have h := mem_closure_of_tendsto lim (Eventually.of_forall fun r => hcl _)
    rwa [closure_closure] at h
  have lim' : Tendsto (fun r : ℝ => realPt (s.sign * r)) atTop (𝓝[closure half] pole) :=
    tendsto_nhdsWithin_iff.2 ⟨lim, Eventually.of_forall fun r => hcl _⟩
  have hv : x.d.f pole = J₁.e.turn (pt 0) := ok.goal
  have t : Tendsto (fun r : ℝ => x.d.f (realPt (s.sign * r))) atTop (𝓝 (J₁.e.turn (pt 0))) :=
    hv ▸ (ok.good.2.1.2 pole hpole).tendsto.comp lim'
  filter_upwards [t.eventually ((isOpen_endNear J₁.e d).mem_nhds (turn_pt0_near J₁.e d))] with r hr
  exact subset_closure hr

private theorem bdd_off_cap (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (s : Side) :
    BddAbove {w | 0 ≤ w ∧ x.d.f (realPt (s.sign * w)) ∉ closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L))} := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (side_eventually_cap ok s (x.D₁ - 9 / 2 * J₁.L))
  refine ⟨a, fun w hw => ?_⟩
  by_contra h
  exact hw.2 (ha w (le_of_lt (lt_of_not_ge h)))

/-- **The far mark** is positive, and there the side of the chord is in the far window. -/
theorem far_mark_raw (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (s : Side) :
    0 < sSup {w | 0 ≤ w ∧ x.d.f (realPt (s.sign * w)) ∉ closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L))} + 1 ∧
      x.d.f (realPt (s.sign * (sSup {w | 0 ≤ w ∧ x.d.f (realPt (s.sign * w)) ∉ closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L))} + 1))) ∈
        farWin J₁ (trim J₀ J₁ κ x) := by
  set S := {w | 0 ≤ w ∧ x.d.f (realPt (s.sign * w)) ∉ closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L))} with hS
  have h0 : 0 ≤ sSup S := Real.sSup_nonneg fun w hw => hw.1
  refine ⟨by linarith, ?_⟩
  have hL := E.ok₁.pos
  have cap : x.d.f (realPt (s.sign * (sSup S + 1))) ∈ closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L)) := by
    by_contra h
    have : sSup S + 1 ∈ S := ⟨by linarith, h⟩
    have := le_csSup (bdd_off_cap ok s) this
    linarith
  exact closure_near_sub J₁.e (d' := x.D₁ - 12 * J₁.L) (by linarith) cap

/-- A time at which the side of the chord is off the closed cap is before the far mark. -/
theorem far_mark_le_raw (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (s : Side) (w : ℝ) (hw : 0 ≤ w)
    (off : x.d.f (realPt (s.sign * w)) ∉ closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L))) :
    w ≤ sSup {w | 0 ≤ w ∧ x.d.f (realPt (s.sign * w)) ∉ closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L))} + 1 := by
  have := le_csSup (bdd_off_cap ok s) (a := w) ⟨hw, off⟩
  linarith

end IGBlueprint.Lib.N11_4

#print axioms IGBlueprint.Lib.N11_4.far_mark_raw
#print axioms IGBlueprint.Lib.N11_4.far_mark_le_raw
