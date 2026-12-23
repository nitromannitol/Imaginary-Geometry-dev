import IGBlueprint.Lib.N72_8FinGorTwB
import IGBlueprint.Lib.N25_6FinRed
import IGBlueprint.Lib.N61_3FinRed

/-!
# Node 72.8, `TwinStep`: the coordinate change between two tips in two planes

The coordinate change `P = fB⁻¹ ∘ ψ ∘ fA` on the zone of the tip: it fixes the tip (`bri_zero`) and the free ray (`bri_ray`), its turn is zero at free points (`bri_flat`),
and it carries the field of the second sample to that of the first one (`bri_field`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (RH isOpen_uh)
open QuantumZipper (Hbar)

variable {ψ : ℂ → ℂ} {α : ℂ → ℝ} {y r x x' : ℝ} {σ : Side} {T T' : Set ℂ} {fA fB : ℂ → ℂ} {θA θB : ℂ → ℝ}

/-- The coordinate change. -/
abbrev chg (ψ fA fB : ℂ → ℂ) : ℂ → ℂ := N59_1Fin.trans (ψ ∘ fA) fB

/-- Its turn. -/
def chgTurn (ψ : ℂ → ℂ) (α : ℂ → ℝ) (fA fB : ℂ → ℂ) (θA θB : ℂ → ℝ) (z : ℂ) : ℝ := (α (fA z) + θA z) - θB (chg ψ fA fB z)

variable (h : Bri ψ α y r) (hA : Tip 0 σ T x fA θA) (hB : Tip 0 σ T' x' fB θB) (hx : (x : ℂ) ∈ ball (y : ℂ) r) (hxx : ψ x = x')
  (hT : ∀ z ∈ ball (y : ℂ) r, z ∈ Hbar → (z ∈ T ↔ ψ z ∈ T'))
include h hA hB hx hxx hT

/-- **The coordinate change on the free ray.** -/
theorem bri_ray (hr : ∀ v : ℝ, (v : ℂ) ∈ ball (y : ℂ) r → 0 < σ.sign * (ψ v).re) {p : ℝ} (hp : p ∈ σ.ray) (hpU : (p : ℂ) ∈ zone fA y r) :
    chg ψ fA fB p = ((chg ψ fA fB p).re : ℂ) ∧ (chg ψ fA fB p).re ∈ σ.ray := by
  have hU := bri_over h hA hB hx hxx hT
  have hL := bri_loc h hA.plate
  have h1 := real_of (loc_trans_real hL hB.plate hU hpU)
  refine ⟨h1, ?_⟩
  set v := (chg ψ fA fB p).re
  have hb := zone_up hpU (real_mem p)
  have h2 : fB v = ψ (fA p) := by rw [← h1]; exact loc_trans_eq hL hB.plate hU hpU (real_mem p)
  have h3 : fB v ∉ T' := fun h' => hA.free p hp ((hT _ hb (hA.plate.maps (real_mem p))).2 (h2 ▸ h'))
  obtain ⟨h4, h5, h6⟩ := hB.free_real h3
  rcases side_cases σ h4 with h7 | ⟨s, h7, h8⟩
  · exact h7
  · exfalso
    have h9 := h6 s h7
    have h10 := real_of (hA.im_ray hp)
    rw [h10] at hb
    have := hr _ hb
    rw [← h10, ← h2] at this
    rw [h8, sub_zero] at h9; linarith

/-- **The coordinate change fixes the tip.** -/
theorem bri_zero (hr : ∀ v : ℝ, (v : ℂ) ∈ ball (y : ℂ) r → 0 < σ.sign * (ψ v).re) : chg ψ fA fB 0 = 0 := by
  have hU := bri_over h hA hB hx hxx hT
  have hL := bri_loc h hA.plate
  have h0U : (0 : ℂ) ∈ zone fA y r := zone_zero (by rw [hA.tip]; exact hx)
  have h0U' : ((0 : ℝ) : ℂ) ∈ zone fA y r := by rwa [Complex.ofReal_zero]
  have h1 := real_of (loc_trans_real hL hB.plate hU h0U')
  rw [Complex.ofReal_zero] at h1
  show N59_1Fin.trans (ψ ∘ fA) fB 0 = 0
  set v := (N59_1Fin.trans (ψ ∘ fA) fB 0).re with hv
  have h2 : fB v = x' := by
    rw [← h1, loc_trans_eq hL hB.plate hU h0U (by have := real_mem 0; rwa [Complex.ofReal_zero] at this)]
    show ψ (fA 0) = x'
    rw [hA.tip, hxx]
  have h3 : v ∉ σ.ray := fun h => hB.free v h (h2 ▸ hB.mem)
  have h4 : 0 ≤ σ.sign * v := by
    have hc : ContinuousAt (N59_1Fin.trans (ψ ∘ fA) fB) 0 := ((loc_trans_diff hL hB.plate hU).differentiableAt (hU.isOpen.mem_nhds h0U)).continuousAt
    have h5 : Tendsto (fun s : ℝ => ((σ.sign * s : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun s : ℝ => ((σ.sign * s : ℝ) : ℂ) := by fun_prop
      have := this.tendsto 0
      rw [mul_zero, Complex.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h6 : Tendsto (fun s : ℝ => σ.sign * (N59_1Fin.trans (ψ ∘ fA) fB ((σ.sign * s : ℝ) : ℂ)).re) (𝓝[>] 0) (𝓝 (σ.sign * v)) :=
      ((Complex.continuous_re.tendsto _).comp (hc.tendsto.comp h5)).const_mul _
    refine ge_of_tendsto h6 ?_
    filter_upwards [h5.eventually (hU.isOpen.mem_nhds h0U), self_mem_nhdsWithin] with s hs hs'
    exact (le_of_lt (bri_ray h hA hB hx hxx hT hr (ray_of σ hs') hs).2)
  have h5 : σ.sign * v = 0 := le_antisymm (not_lt.1 h3) h4
  have h6 : v = 0 := by
    rcases mul_eq_zero.1 h5 with h | h
    · cases σ <;> simp [Side.sign] at h
    · exact h
  rw [h1, h6, Complex.ofReal_zero]

/-- **No turn at free points close to the tip.** -/
theorem bri_flat (hr : ∀ v : ℝ, (v : ℂ) ∈ ball (y : ℂ) r → 0 < σ.sign * (ψ v).re) {p : ℝ} (hp : p ∈ σ.ray) (hpU : (p : ℂ) ∈ zone fA y r) :
    Tendsto (chgTurn ψ α fA fB θA θB) (𝓝[H] (p : ℂ)) (𝓝 0) := by
  have hU := bri_over h hA hB hx hxx hT
  have hL := bri_loc h hA.plate
  have nz : ∀ {w : ℝ}, w ∈ σ.ray → w ≠ 0 := fun {w} h1 h2 => by
    rw [h2] at h1; exact absurd (show (0 : ℝ) < σ.sign * 0 from h1) (by simp)
  have h1 := hA.flat p (nz hp) (hA.free p hp)
  obtain ⟨h2, h3⟩ := bri_ray h hA hB hx hxx hT hr hp hpU
  have h4 := hB.flat _ (nz h3) (hB.free _ h3)
  rw [← h2] at h4
  have h5 : Tendsto (chg ψ fA fB) (𝓝[H] (p : ℂ)) (𝓝[H] (chg ψ fA fB p)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (((loc_trans_diff hL hB.plate hU).differentiableAt (hU.isOpen.mem_nhds hpU)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.isOpen.mem_nhds hpU)] with z hz hz'
      exact trans_mem hU hz' hz
  have h6 : Tendsto (fun z => α (fA z)) (𝓝[H] (p : ℂ)) (𝓝 0) := by
    have h7 := real_of (hA.im_ray hp)
    have h8 := zone_up hpU (real_mem p)
    rw [h7] at h8
    refine (h.flat _ h8).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · rw [← h7]; exact tendsto_real hA.plate p
    · filter_upwards [self_mem_nhdsWithin] with z hz using hA.plate.up hz
  have := (h6.add h1).sub (h4.comp h5)
  rwa [add_zero, sub_zero] at this

/-- **The fields.** -/
theorem bri_field {k : ℝ} {gA gB : HField}
    (hg : restrictField (win (H ∩ ball (y : ℂ) r)) gA = coordField (win (H ∩ ball (y : ℂ) r)) ψ α (chi k) gB) :
    restrictField (upWin (zone_open hA.plate (y := y) (ρ := r))) (coordField hWin fA θA (chi k) gA) =
      coordField (upWin (zone_open hA.plate (y := y) (ρ := r))) (chg ψ fA fB) (chgTurn ψ α fA fB θA θB) (chi k) (coordField hWin fB θB (chi k) gB) := by
  have hU := bri_over h hA hB hx hxx hT
  have hL := bri_loc h hA.plate
  set V := upWin (zone_open hA.plate (y := y) (ρ := r)) with hV
  set W := win (H ∩ ball (y : ℂ) r) with hW
  have pW : points W = H ∩ ball (y : ℂ) r := N61_3Fin.pts isOpen_ball
  have hle : V ≤ hWin := fun z hz => hz.2
  have sV : points V ⊆ H := fun z (hz : z ∈ zone fA y r ∩ H) => hz.2
  have hm : MapsTo fA (points V) (points W) := fun z (hz : z ∈ zone fA y r ∩ H) => by
    rw [pW]; exact ⟨hA.plate.up hz.2, zone_up hz.1 (H_sub hz.2)⟩
  have wh : W ≤ hWin := N61_3Fin.win_sub isOpen_ball
  have c1 : ContinuousOn (fun z => -chi k * θA z) (points V) := continuousOn_const.mul (hA.plate.lift.1.mono sV)
  have e1 : restrictField V (coordField hWin fA θA (chi k) gA) = pullAdd V fA (fun z => -chi k * θA z) gA :=
    N21_2.restrictField_pullAdd (U := hWin) hle hA.plate.hol hA.plate.inj hA.plate.up (continuousOn_const.mul hA.plate.lift.1) gA
  have e2 : pullAdd V fA (fun z => -chi k * θA z) gA = coordField V fA θA (chi k) (coordField W ψ α (chi k) gB) := by
    rw [← hg]
    exact (N25_6Fin.pullAdd_restr (hA.plate.hol.mono sV) (hA.plate.inj.mono sV) hm wh c1 gA).symm
  have pr : points W ⊆ ball (y : ℂ) r := by rw [pW]; exact inter_subset_right
  have lW : ContinuousOn α (points W) := h.lift.1.mono (by rw [pW]; exact fun z hz => ⟨hz.2, hz.1⟩)
  have mW : MapsTo ψ (points W) (points hWin) := fun z hz => h.up z (pr hz) (by rw [pW] at hz; exact hz.1)
  have e3 : coordField V fA θA (chi k) (coordField W ψ α (chi k) gB) = coordField V (ψ ∘ fA) (fun z => α (fA z) + θA z) (chi k) gB :=
    N14_1.coordField_comp_on (U := hWin) (V := W) (W := V) (chi k) (h.diff.mono pr) (h.inj.mono pr) mW lW
      (hA.plate.hol.mono sV) (hA.plate.inj.mono sV) hm (hA.plate.lift.1.mono sV) (fun _ _ => rfl) (fun _ _ => rfl) gB
  rw [e1, e2, e3]
  have hl := loc_trans_lift hL hB.plate hU
  exact (N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := V) (chi k) hB.plate.hol hB.plate.inj hB.plate.up hB.plate.lift.1
    ((loc_trans_diff hL hB.plate hU).mono fun z (hz : z ∈ zone fA y r ∩ H) => hz.1)
    ((loc_trans_inj hL hB.plate hU).mono fun z (hz : z ∈ zone fA y r ∩ H) => hz.1) (fun z (hz : z ∈ zone fA y r ∩ H) => trans_mem hU hz.1 hz.2) hl.1
    (fun z (hz : z ∈ zone fA y r ∩ H) => loc_trans_eq hL hB.plate hU hz.1 (H_sub hz.2)) (fun z _ => by dsimp only; ring) gB).symm

end IGBlueprint.Lib.N72_8Fin
