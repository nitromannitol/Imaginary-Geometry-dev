import IGBlueprint.Lib.N11_4SgcTop
import IGBlueprint.Lib.N11_4SgeRoot
import IGBlueprint.Lib.N11_4SgdTop
import IGBlueprint.Lib.N11_4SgsSee
import IGBlueprint.Lib.N11_4SglTop

/-! # Node 11.4, the walk side: what remains of `GoodStepW`

`goodStepW_last`: **`GoodStepW` from `LawStepP` alone.** The other five parts are put in: `envStep`, `seeStepR`, `offStep`, `detStep`, `codeStepB`
(`SeeStep`, `CodeStep`, `LawStep` in their corrected texts). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdg
open IGBlueprint.Lib.N11_4Sdj (Geo)
open IGBlueprint.Lib.N11_4Sdp (resX resY goodV view_good)
open Strand (Based)

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ}

theorem exists_bed_all (hk : ordinary Φ.k) (hp : Φ.p.valid) (h1 : Φ.p.one = none) (G : Geo Φ) (hD : 40 * Φ.L < Φ.D)
    (B₀ : Based Φ.p Φ.L A Φ.a Φ.J₀) (B₁ : Based Φ.p Φ.L A Φ.b Φ.J₁) (ok : Φ.OK Dm)
    (hb : N11_4Sde.Boxed Φ.i Φ.b Φ.u) : ∃ T G₀ w φ κ₀, Bed Φ T G₀ w φ κ₀ := by
  obtain ⟨G₀, w, φ, f, aG₀, mw, mf, hE, hBed⟩ := N11_4Sge.envStep Φ hk hp h1 G hD
  obtain ⟨T, aT, hT, hSeen⟩ := N11_4Sgs.seeStepR Φ Dm hk hp h1 G hD B₀ B₁ ok hb
  have bed : ∀ v ∈ goodV Φ G₀, BedOf Φ (resX v) (resY Φ.i v) (w v) (φ v) ∧ EqOn (φ v) (fun p => f (v, p)) (closure half) := fun v hv => by
    have h := hBed _ _ hv.2.2.1 hv.1 hv.2.1 (res_dummy v)
    rwa [view_good hv] at h
  obtain ⟨aC, κ₀, fκ, hκ⟩ := arrival_kerB (Φ := Φ) N11_4Sgd.detStep hk (box_ok B₁ hb).2.1 (box_ok B₁ hb).1 (sd Φ) (ana_goodV G aG₀) mw mf fun v hv =>
    ⟨(bed v hv).1.valid, (bed v hv).1.cht, (bed v hv).2⟩
  exact ⟨T, G₀, w, φ, κ₀, hE, fun x y a b c d => (hBed x y a b c d).1, aT, hT, hSeen, aC, fκ, hκ⟩

/-- **What remains of `GoodStepW`**: the Markov property `LawStepP`. -/
theorem goodStepW_last {i : Bool} {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) (L : N11_4Sgl.LawStepP) :
    GoodStepW i k p := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L₀ hL A hA J₀ J₁ hB₀ hB₁ s hb
  refine ⟨80 * L₀, fun Cp D' D₀ D₁ => ?_⟩
  intro Φ ok
  have hv : ∀ e, (A e).valid Φ.p e Φ.L := hA.used.1.redraw.1
  have G : Geo Φ := N11_4Sdc.geo_of hv hB₀ hB₁ le_rfl ok
  have hD : 40 * Φ.L < Φ.D := by
    have h2 : 80 * L₀ ≤ D' := ok.deep
    show 40 * L₀ < D'
    linarith
  obtain ⟨T, G₀, w, φ, κ₀, X⟩ := exists_bed_all (Φ := Φ) hk hp h1 G hD hB₀ hB₁ ok hb
  have := X.fin
  exact ⟨κ₀.comap rd meas_rd, goods Φ T (goodV Φ G₀) w φ, inferInstance, X.anaT.inter (X.anaC.preimage meas_rd),
    N11_4Sgl.laws X N11_4Sgs.offStep L hk hp G hD hB₀ hB₁ ok hb, X.place hk hB₁.at_⟩

end IGBlueprint.Lib.N11_4Sgc
