import IGBlueprint.Lib.N11_4SgsSee
import IGBlueprint.Lib.N11_4SgsOff
import IGBlueprint.Lib.N11_4SdgTop

/-!
# Node 11.4: `GoodStepW` over the corrected `SeeStep`

`goodStepW_of`: `N11_4Sdg.goodStepW` with `SeeStepR` in place of `SeeStep`; the hypothesis at the first end is one of `GoodStepW`. `goodStepW_rest`: with
`seeStepR` and `offStep` put in; `EnvStep`, `DetStep`, `CodeStep`, `LawStep` remain.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sgs

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdg
open IGBlueprint.Lib.N11_4Sdj (Geo)
open IGBlueprint.Lib.N11_4Sdp (resX resY goodV view_good)
open Strand (Based)

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ}

theorem exists_bed' (E : EnvStep) (S : SeeStepR) (D : DetStep) (C : CodeStep) (hk : ordinary Φ.k) (hp : Φ.p.valid)
    (h1 : Φ.p.one = none) (G : Geo Φ) (hD : 40 * Φ.L < Φ.D) (B₀ : Based Φ.p Φ.L A Φ.a Φ.J₀) (B₁ : Based Φ.p Φ.L A Φ.b Φ.J₁) (ok : Φ.OK Dm)
    (hb : N11_4Sde.Boxed Φ.i Φ.b Φ.u) : ∃ T G₀ w φ κ₀, Bed Φ T G₀ w φ κ₀ := by
  obtain ⟨G₀, w, φ, f, aG₀, mw, mf, hE, hBed⟩ := E Φ hk hp h1 G hD
  obtain ⟨T, aT, hT, hSeen⟩ := S Φ Dm hk hp h1 G hD B₀ B₁ ok hb
  have bed : ∀ v ∈ goodV Φ G₀, BedOf Φ (resX v) (resY Φ.i v) (w v) (φ v) ∧ EqOn (φ v) (fun p => f (v, p)) (closure half) := fun v hv => by
    have h := hBed _ _ hv.2.2.1 hv.1 hv.2.1 (res_dummy v)
    rwa [view_good hv] at h
  obtain ⟨aC, κ₀, fκ, hκ⟩ := arrival_ker (Φ := Φ) D C hk (box_ok B₁ hb).1 (sd Φ) (ana_goodV G aG₀) mw mf fun v hv =>
    ⟨(bed v hv).1.valid, (bed v hv).1.cht, (bed v hv).2⟩
  exact ⟨T, G₀, w, φ, κ₀, hE, fun x y a b c d => (hBed x y a b c d).1, aT, hT, hSeen, aC, fκ, hκ⟩

/-- **`GoodStepW` from its six parts, with the corrected `SeeStep`.** -/
theorem goodStepW_of {i : Bool} {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) (E : EnvStep) (S : SeeStepR) (O : OffStep)
    (D : DetStep) (C : CodeStep) (L : LawStep) : GoodStepW i k p := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L₀ hL A hA J₀ J₁ hB₀ hB₁ s hb
  refine ⟨80 * L₀, fun Cp D' D₀ D₁ => ?_⟩
  intro Φ ok
  have hv : ∀ e, (A e).valid Φ.p e Φ.L := hA.used.1.redraw.1
  have G : Geo Φ := N11_4Sdc.geo_of hv hB₀ hB₁ le_rfl ok
  have hD : 40 * Φ.L < Φ.D := by
    have h2 : 80 * L₀ ≤ D' := ok.deep
    show 40 * L₀ < D'
    linarith
  obtain ⟨T, G₀, w, φ, κ₀, X⟩ := exists_bed' (Φ := Φ) E S D C hk hp h1 G hD hB₀ hB₁ ok hb
  have := X.fin
  exact ⟨κ₀.comap rd meas_rd, goods Φ T (goodV Φ G₀) w φ, inferInstance, X.anaT.inter (X.anaC.preimage meas_rd),
    X.laws O L hk hp G hD hB₀ hB₁ ok hb, X.place hk hB₁.at_⟩

/-- **What remains of `GoodStepW`.** -/
theorem goodStepW_rest {i : Bool} {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) (E : EnvStep)
    (D : DetStep) (C : CodeStep) (L : LawStep) : GoodStepW i k p :=
  goodStepW_of hk hp h1 E seeStepR offStep D C L

end IGBlueprint.Lib.N11_4Sgs

end
