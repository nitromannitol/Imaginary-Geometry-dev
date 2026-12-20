import IGBlueprint.Lib.N20_2Force
import IGBlueprint.Lib.N20_1
import IGBlueprint.Lib.RadWinC

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

/-! # Node 20.2: the reduction of the low case to one separation

For `ρ ≤ crit q` the printed proof (IG.tex 8690-8701) ends with a time `t` at which the initial
force point `p = cis (w + π)` lies outside the closure of the target domain. This file shows that
this one separation gives all three clauses of node 20.2 (`conclusion_of_sep`), and that together
with `force_of_crit_lt` it gives node 20.2 for every `ρ > -2` (`n20_2_of_lowSep`).

* The neighbourhood is `N = (closure (r.dom t))ᶜ`.
* Clause 1: for `s ≥ t` the tip lies in `closure (r.dom s) ⊆ closure (r.dom t)`
  (`N20_2.radialTip_mem_closure`, `N20_2.radialDomain_anti`).
* Clause 2 is empty: `ρ ≤ crit q < avoid q`.

The last step of the printed low case, path by path (`not_mem_closure_add`, `lowSep_path`): at
the landing time `τ` the tip is `p`; if the closed inverse at `τ` takes the value `p` only at the
driver point (one active access) and the restarted target domain at time `u` keeps its closure out
of a ball about the restarted driver point (screening), then `p` is outside the closure of the
target domain at `τ + u`.

Landing read through a Schramm–Wilson window (`radialTip_eq_of_chord`): if the chordal trace of a
window at the chart time of `τ` is the chart image of `p`, the radial tip at `τ` is `p`. -/

namespace IGBlueprint.Lib.N20_2

open IGBlueprint IGBlueprint.Lib

/-- The separation statement of the low case. -/
def LowSep (q ρ μ w : ℝ) : Prop :=
  ∀ᵐ r ∂OneRadial q ρ μ w π, ∃ t : ℝ≥0, cis (w + π) ∉ closure (r.dom t)

theorem crit_lt_avoid (q : ℝ) : crit q < avoid q := by
  unfold crit avoid; linarith

/-- **One separation gives the three clauses**, path by path. -/
theorem conclusion_of_sep {r : Radial} (hg : ∀ t, diskGenerated r.W t) {ρ q w : ℝ}
    (hρ : ρ < avoid q) {t : ℝ≥0} (ht : cis (w + π) ∉ closure (r.dom t)) :
    ∃ N ∈ 𝓝 (cis (w + π)),
      (∀ᶠ s in atTop, r.tip s ∉ N) ∧
      (avoid q ≤ ρ → Disjoint N (range r.tip)) ∧
      (ρ < avoid q → ∃ t, Disjoint N (closure (r.dom t))) := by
  refine ⟨(closure (r.dom t))ᶜ, isClosed_closure.isOpen_compl.mem_nhds ht, ?_,
    fun h => absurd h (not_le.2 hρ), fun _ => ⟨t, disjoint_compl_left⟩⟩
  refine eventually_atTop.2 ⟨t, fun s hs hN => hN ?_⟩
  exact closure_mono (radialDomain_anti hs) (radialTip_mem_closure (hg s))

/-- **Node 20.2 from the separation of the low case.** -/
theorem n20_2_of_lowSep {q ρ μ w : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hlow : ρ ≤ crit q → LowSep q ρ μ w) :
    ∀ᵐ r ∂OneRadial q ρ μ w π, ∃ N ∈ 𝓝 (cis (w + π)),
      (∀ᶠ t in atTop, r.tip t ∉ N) ∧
      (avoid q ≤ ρ → Disjoint N (range r.tip)) ∧
      (ρ < avoid q → ∃ t, Disjoint N (closure (r.dom t))) := by
  by_cases hc : crit q < ρ
  · exact force_of_crit_lt hq hρ hc
  have hle : ρ ≤ crit q := le_of_not_gt hc
  have hx : π ∈ Icc 0 (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hv := ChartInst.ae_valid_radial (μ := μ) (w := w) hq hρ hx
  unfold OneRadial at hv
  filter_upwards [hv, hlow hle] with r hr ⟨t, ht⟩
  have hg : ∀ t, diskGenerated r.W t := fun t => hr.2.2 t (by rw [hr.1]; exact ENNReal.coe_lt_top)
  exact conclusion_of_sep hg (hle.trans_lt (crit_lt_avoid q)) ht

section Screen

open IGBlueprint.Lib.RadSew

variable {W : Angle}

/-- **The closed inverse takes the screened compact set away from `p`.** -/
theorem not_mem_closure_add (hW : Continuous W) {s u : ℝ≥0}
    (hcs : ContinuousOn (radialInv W s) (closure D)) {p : ℂ}
    (hacc : ∀ ζ ∈ closure D, radialInv W s ζ = p → ζ = cis (W s)) {ε : ℝ} (hε : 0 < ε)
    (hscr : Disjoint (closure (radialDomain (shiftW W s) u)) (Metric.ball (cis (W s)) ε)) :
    p ∉ closure (radialDomain W (s + u)) := by
  have hsub : closure (radialDomain (shiftW W s) u) ⊆ closure D :=
    closure_mono N20_1.radialDomain_subset
  have hK : IsCompact (radialInv W s '' closure (radialDomain (shiftW W s) u)) :=
    N20_1.isCompact_closure_radialDomain.image_of_continuousOn (hcs.mono hsub)
  rw [N20_1.radialDomain_add hW]
  intro hp
  obtain ⟨ζ, hζ, hζp⟩ := closure_minimal (image_mono subset_closure) hK.isClosed hp
  have h := hacc ζ (hsub hζ) hζp
  exact Set.disjoint_left.1 hscr hζ (h ▸ Metric.mem_ball_self hε)

/-- **The low case, path by path.** Landing at `p` at time `τ`, one access to the tip, and
screening after the restart at `τ` separate `p` from a later target closure. -/
theorem lowSep_path (hW : Continuous W) {τ : ℝ≥0} (hg : diskGenerated W τ) {p : ℂ}
    (hland : radialTip W τ = p)
    (hacc : ∀ ζ ∈ closure D, radialInv W τ ζ = radialTip W τ → ζ = cis (W τ))
    (hscr : ∃ u : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧
      Disjoint (closure (radialDomain (shiftW W τ) u)) (Metric.ball (cis (W τ)) ε)) :
    ∃ t : ℝ≥0, p ∉ closure (radialDomain W t) := by
  obtain ⟨u, ε, hε, hd⟩ := hscr
  exact ⟨τ + u, not_mem_closure_add hW hg.1 (fun ζ hζ h => hacc ζ hζ (h.trans hland.symm)) hε hd⟩

end Screen

section Window

open IGBlueprint.Lib.SW

/-- **Landing through a window.** The chordal trace of a Schramm–Wilson window at the chart time of
`t` is the chart image of `p`: then the radial tip at `t` is `p`. -/
theorem radialTip_eq_of_chord {W : Angle} {T : ℝ} {θ A C u : ℝ → ℝ} (hw : IsWindow W T θ A C u)
    (hc0 : chordDriver A C θ W u T 0 = 0) {η : ℝ → ℂ}
    (hη : InteractingSLE.IsLoewnerTraceLT (chordDriver A C θ W u T) (u T) η)
    (hηc : ContinuousOn η (Icc 0 (u T))) {t : ℝ≥0} (ht : (t : ℝ) ≤ T) {p : ℂ}
    (hp : cis (θ 0) - p ≠ 0) (hland : η (u t) = mob (A 0) (C 0) (cis (θ 0)) p) :
    radialTip W t = p := by
  rw [hw.radialTip_eq hc0 hη hηc ht, hland]
  exact mobInv_mob (hw.A_pos 0 ⟨le_rfl, hw.nonneg⟩).ne' (cis_ne_zero _) hp

end Window

end IGBlueprint.Lib.N20_2
