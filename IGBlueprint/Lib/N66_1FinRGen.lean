import IGBlueprint.Lib.N66_1FinRInt
import IGBlueprint.Lib.N66_1FinRFla
import IGBlueprint.Lib.N66_1FinRWin
import IGBlueprint.Lib.N66_1FinRWal

/-!
# Node 66.1, `ReadStep`: the value at a genuine point

`Cel.gen`: near a real point of the cell which goes to the real line in the first lap, the outward field in the chart of the cell has the value of the outward field at the image.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin

variable {Z : BankPair} {X : Curve} {C : Chamber} {d : RoundCell} {u : ℂ} {s : Side} {x : ℝ} {φ : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {ω : HField}

theorem chart_small {c : Passage} {σ : Side} {τ r q : ℝ} {Φ : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {α : ℂ → ℝ} {ρ : ℝ → ℝ} (S : SideChart c σ τ r Φ L α ρ) (hq : 0 < q) (h : q ≤ r) :
    SideChart c σ τ q Φ L α ρ := by
  have hs : Ioo (-q) q ⊆ Ioo (-r) r := fun y hy => ⟨by linarith [hy.1], hy.2.trans_le h⟩
  exact ⟨hq, S.cont.mono (base_mono' h), S.inj.mono (base_mono' h), S.diff.mono (half_mono h), N27_4Fin.PairLift.mono' S.pair (base_mono' h), fun z hz => S.diag z (half_mono h hz), S.at_,
    S.time.mono hs, S.mono.mono hs, fun y hy => S.mem y (hs hy)⟩

/-- **The value at a genuine point.** -/
theorem Cel.gen (c : Cel Z X C d u) (Q : Clk Z d s φ) (hS : Sec Z d s a) (B : Bnk u (Z s) a) (hx : x ∈ s.ray)
    (hr : ∀ᶠ y in 𝓝 x, ∃ p : ℝ, d.f (realPt y) = realPt p ∧ InLap s 0 p) {χ v : ℝ} {J : Set ℝ} (hJ : IsOpen J) (hv : boundaryValue ω J v)
    (hxJ : (value (coverOut u (d.f (realPt x)))).re ∈ J) :
    ∃ r > 0, boundaryValue (coordField hWin (gc d u) (d.projected u).arg χ ω) (Ioo (x - r) (x + r)) v := by
  have hx0 : 0 < |x| := by rw [← ray_abs hx]; exact hx
  obtain ⟨ε, hε, hεr⟩ := Metric.eventually_nhds_iff.1 hr
  obtain ⟨S₀, hm₀⟩ := cell_chart (a := a) c.gst c.pair Q hx 0
  set ρ := min ε |x| with hρ
  have hρ0 : 0 < ρ := lt_min hε hx0
  have hle : ρ ≤ |x| := min_le_right _ _
  have S := chart_small S₀ hρ0 hle
  have hm : MapsTo (fun z : ℂ => localCoord d.f (x + z)) (halfDisk ρ) H := hm₀.mono_left (half_mono hle)
  have hs : ∀ y ∈ Ioo (-ρ) ρ, y ∈ Ioo (-|x|) |x| := fun y hy => ⟨by linarith [hy.1], hy.2.trans_le hle⟩
  have D := c.disc Q hx
  -- the real points
  have hp : ∀ y ∈ Ioo (-ρ) ρ, ∃ p : ℝ, d.f (pt ((x : ℂ) + (y : ℝ))) = realPt p ∧ InLap s 0 p := fun y hy => by
    have := hεr (y := x + y) (by
      rw [Real.dist_eq, add_sub_cancel_left]
      exact (abs_lt.2 hy).trans_le (min_le_left _ _))
    rwa [show realPt (x + y) = pt ((x : ℂ) + (y : ℝ)) by rw [← Complex.ofReal_add]; rfl] at this
  have hΦp : ∀ y ∈ Ioo (-ρ) ρ, ∃ p : ℝ, localCoord d.f ((x : ℂ) + (y : ℝ)) = (p : ℂ) ∧ InLap s 0 p := fun y hy => by
    obtain ⟨p, h1, h2⟩ := hp y hy
    exact ⟨p, by show value (d.f (pt _)) = _; rw [h1]; rfl, h2⟩
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith, hρ0⟩
  -- the argument in the half-plane of the cover
  have hα : Lift (halfDisk ρ) (fun z : ℂ => localCoord d.f (x + z)) fun z => d.arg (x + z) := by
    refine ⟨c.arg.1.comp (by fun_prop) fun z hz => half_up hz, fun z hz => ?_⟩
    have h1 := c.arg.2 _ (half_up (x := x) hz)
    rw [show deriv (fun z : ℂ => localCoord d.f (x + z)) z = deriv (localCoord d.f) (x + z) from deriv_comp_const_add _ (x : ℂ) z]
    exact h1
  have hl1 : Tendsto (fun z : ℂ => d.arg (x + z)) (𝓝[halfDisk ρ] ((0 : ℝ) : ℂ)) (𝓝 0) := by
    refine turn_flat B S hm hα (fun y hy => ?_) (fun y hy => ?_) fun y hy y' hy' h => sec_tm Q hS hx (hs y hy) (hs y' hy') h
    · obtain ⟨p, h1, -⟩ := hΦp y hy
      show (localCoord d.f _).im = 0
      rw [h1]; exact Complex.ofReal_im p
    · obtain ⟨p, h1, h2⟩ := hΦp y hy
      show 0 < s.sign * (localCoord d.f _).re
      rw [h1]; exact h2.side
  -- the argument of the cover
  have hl2 : Tendsto (fun z : ℂ => coverArgument (localCoord d.f (x + z))) (𝓝[halfDisk ρ] ((0 : ℝ) : ℂ)) (𝓝 0) := by
    obtain ⟨p, h1, h2⟩ := hΦp 0 h0
    have h3 := h2.tendsto
    rw [show -(s.sign * (((0 : ℕ) : ℝ) * (2 * π))) = 0 by simp] at h3
    refine h3.comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => hm hz⟩)
    have h4 := (S.cont _ (mem_base h0)).mono half_base
    rw [ContinuousWithinAt, h1] at h4
    exact h4
  have hl : Tendsto (fun z : ℂ => (d.projected u).arg (x + z)) (𝓝[halfDisk ρ] ((0 : ℝ) : ℂ)) (𝓝 0) := by
    have h1 := hl1.add hl2
    rw [add_zero] at h1
    exact h1.congr' (eventually_mem_nhdsWithin.mono fun z hz => (c.argp (half_up hz)).symm)
  obtain ⟨r, hr, h⟩ := flat_read (χ := χ) hJ hv hρ0 (D.cont.mono (base_mono' hle)) (D.diff.mono (half_mono hle)) (D.inj.mono (half_mono hle)) (D.up.mono_left (half_mono hle))
    (fun y hy => by
      obtain ⟨p, h1, h2⟩ := hp y hy
      obtain ⟨q, hq, -, -, h3⟩ := cov_win c.hu h2
      have h4 := ((h3 _ (mem_ball_self hq)).2.1).1 (Complex.ofReal_im p)
      show (value (coverOut u (d.f (pt _)))).im = 0
      rw [h1]; exact h4)
    (by
      show (value (coverOut u (d.f (pt ((x : ℂ) + ((0 : ℝ) : ℂ)))))).re ∈ J
      rw [Complex.ofReal_zero, add_zero]; exact hxJ)
    ⟨D.lift.1.mono (half_mono hle), fun z hz => D.lift.2 z (half_mono hle hz)⟩ hl
  exact ⟨r, hr.1, c.back h⟩

end IGBlueprint.Lib.N66_1Fin
