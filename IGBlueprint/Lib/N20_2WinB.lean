import IGBlueprint.Lib.N20_2Win
import IGBlueprint.Lib.ChartStop

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal Real ENNReal

/-! # Node 20.2: landing in the window evolution (IG.tex 8693-8697)

The window evolution (`WinHyp.isSLEEvolutionUpTo_right`) runs up to the clock at the pole exit,
through the collisions of the force point with the driver: `GapOn` lets the gap reach `0` on a
null set of times. With the good stop `T3` of `ChartStop`, `ae_landing_of_stop` gives, for
`ρ ≤ q/2 − 4`: almost surely every generating trace of the window driver is at the force point
`xr` at the first contact time before the window lifetime (`WinHyp.ae_land_right`). -/

namespace IGBlueprint.Lib.N20_2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartIto
  IGBlueprint.Lib.ChartInst

theorem xL_one_right_eq (x ρ : ℝ) :
    (Word.one .right x ρ).xL = (![] : Fin 0 → ℝ) := funext fun i => i.elim0

theorem ρL_one_right_eq (x ρ : ℝ) :
    (Word.one .right x ρ).ρL = (![] : Fin 0 → ℝ) := funext fun i => i.elim0

theorem xR_one_right_eq (x ρ : ℝ) : (Word.one .right x ρ).xR = ![x] := by
  funext i
  rcases i with ⟨k, hk⟩
  have h1 : (Word.one .right x ρ).right.length = 1 := rfl
  obtain rfl : k = 0 := by omega
  rfl

theorem ρR_one_right_eq (x ρ : ℝ) : (Word.one .right x ρ).ρR = ![ρ] := by
  funext i
  rcases i with ⟨k, hk⟩
  have h1 : (Word.one .right x ρ).right.length = 1 := rfl
  obtain rfl : k = 0 := by omega
  rfl

namespace WinHyp

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {q μ ρ : ℝ} {p : Prm} {cap : ℝ≥0} {a0 : Ω → ℝ} {w g β βt : ℝ≥0 → Ω → ℝ} {m : ℝ} {G : Set Ω}

/-- **Landing in the window evolution, right word.** -/
theorem ae_land_right (h : ChartInst.WinHyp 𝓗 P q μ ρ p cap a0 w g β βt m G)
    [IsProbabilityMeasure P] (hland : RightLanding q ρ) (hρ : -2 < ρ) (hPG : ∀ᵐ ω ∂P, ω ∈ G)
    (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    (hgap : ∀ ω ∈ G, GapOn (rp w ω) (rp g ω) (S2 p w G cap ω))
    (hpos : ∀ ω ∈ G, 0 < Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0)) {xr : ℝ}
    (hxr : 0 < xr) (hx : ∀ ω ∈ G, Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xr) :
    ∀ᵐ ω ∂P, ∀ τc : ℝ≥0, (τc : ℝ≥0∞) < τE p cap a0 w G ω →
      VE q ρ p cap a0 w g βt G τc ω = WE q ρ p cap a0 w g βt G τc ω →
      (∀ v < τc, VE q ρ p cap a0 w g βt G v ω ≠ WE q ρ p cap a0 w g βt G v ω) →
      ∀ η : ℝ≥0 → ℂ, IsGeneratingTrace (fun t => WE q ρ p cap a0 w g βt G t ω)
        (τE p cap a0 w G ω) η → η τc = xr := by
  have hE := h.isSLEEvolutionUpTo_right hρ hPG hgap hpos hx
  have hE' : Sec2.IsSLEEvolutionUpTo q (Word.one .right xr ρ).xL (Word.one .right xr ρ).xR
      (Word.one .right xr ρ).ρL (Word.one .right xr ρ).ρR P
      (Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono)
      (WE q ρ p cap a0 w g βt G) ![] (fun _ => VE q ρ p cap a0 w g βt G)
      (BE q ρ p cap a0 w g βt G) (τE p cap a0 w G) := by
    rw [xL_one_right_eq, xR_one_right_eq, ρL_one_right_eq, ρR_one_right_eq]
    exact hE
  have hgood0 : ∀ᵐ ω ∂P, Sec2.Assembly2.GoodWord (![] : Fin 0 → ℝ) ![ρ]
      (Sec2.Assembly2.contWord (WE q ρ p cap a0 w g βt G) ![]
        (fun _ => VE q ρ p cap a0 w g βt G) (T3 p cap a0 w G) ω) := by
    filter_upwards [hPG] with ω hω
    have hcp := h.clockPath (βt := βt) hω (hgap ω hω) (hpos ω hω).ne'
    have hd := hcp.Wh_le_Vh (hpos ω hω) (h.S3_mem hcap hy4 hω)
    have hd' := h.VE_sub_WE_T3 hcap hy4 hω
    refine ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0,
      fun a b _ => by rw [Subsingleton.elim a b], fun i => ?_⟩, not_threshold_one hρ _ _ _⟩
    simp only [Sec2.Assembly2.contWord]
    rw [hd']
    linarith
  have hgood : ∀ᵐ ω ∂P, Sec2.Assembly2.GoodWord (Word.one .right xr ρ).ρL
      (Word.one .right xr ρ).ρR
      (Sec2.Assembly2.contWord (WE q ρ p cap a0 w g βt G) ![]
        (fun _ => VE q ρ p cap a0 w g βt G) (T3 p cap a0 w G) ω) := by
    rw [ρL_one_right_eq, ρR_one_right_eq]
    exact hgood0
  have hTτ : ∀ᵐ ω ∂P, (T3 p cap a0 w G ω : ℝ≥0∞) < τE p cap a0 w G ω := by
    filter_upwards [hPG] with ω hω using h.T3_lt_τE hcap hy4 hω
  exact ae_landing_of_stop h.hq hxr hland hE' (h.isStoppingTime_T3_aug hcap hy4)
    (h.T3_pos hcap hy4) hTτ hgood Nat.one_pos

end WinHyp

end IGBlueprint.Lib.N20_2
