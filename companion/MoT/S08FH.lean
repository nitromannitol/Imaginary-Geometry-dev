import MoT.S08FG
import MoT.S08FC
import MoT.S08FF

/-!
# Piece 8f, part H: the disk

`chart_disk`: the chart cut at `m(v)` and the displacement `m(v) - m(v + r)` are Borel functions of the driver after `v`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped Real NNReal

namespace MoT.S08F
open Anc7 Anc8 S08E

variable {a : PlaneRay} {l : ℝ → ℂ} {s₀ u₀ s₁ u₁ : ℝ} {Ψ : ℂ → ℂ} {x₁ x₂ : ℝ → ℝ} {v : ℝ} {F : ℂ → ℂ}

/-- What is read from the driver after a cut. -/
theorem read_cut (C : Cut a l s₀ u₀ s₁ u₁ Ψ x₁ x₂ v) {p : C(ℝ≥0, ℂ × ℝ)} (hp : ∀ s : ℝ≥0, v + s ≤ max s₁ u₁ → p s = Sk08.aheadD a v s) :
    (∀ θ ≤ 1, eD p θ = (a.inward v).tip (θ * (max s₁ u₁ - v).toNNReal)) ∧ VD p = cis (a.v v) ∧
      ∀ r : ℝ≥0, v + r ≤ max s₁ u₁ → ∀ z ∈ D, invD p r z = (a.inward v).inv r z := by
  have hτ : v + ((max s₁ u₁ - v).toNNReal : ℝ) = max s₁ u₁ := Cut.coe_rest C.mem.2.le
  have hle : ∀ s : ℝ≥0, s ≤ (max s₁ u₁ - v).toNNReal ↔ v + s ≤ max s₁ u₁ := fun s => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sub_nonneg.2 C.mem.2.le), le_sub_iff_add_le']
  have h1 : max s₁ u₁ ∈ S08C.repeatTimes a.η := C.gap.right
  rw [S08C.repeatTimes_eq C.ln] at h1
  have h0 : ∀ s < (max s₁ u₁ - v).toNNReal, a.X (v + s) ∈ Ioo 0 (2 * π) := fun s hs => by
    have hs' : v + (s : ℝ) < max s₁ u₁ := by
      have := NNReal.coe_lt_coe.2 hs
      rw [Real.coe_toNNReal _ (sub_nonneg.2 C.mem.2.le)] at this; linarith
    exact N29_6Fin.fresh_X C.good fun u hu => C.fresh ⟨C.mem.1.trans_le (by linarith [s.coe_nonneg]), hs'⟩ hu
  obtain ⟨-, h2, h3, h4⟩ := readD C.gen (v := v) (τ := (max s₁ u₁ - v).toNNReal) (by rw [hτ]; exact h1) h0
    (p := p) fun s hs => hp s ((hle s).1 hs)
  exact ⟨h2, h3, fun r hr z hz => h4 r ((hle r).2 hr) z hz⟩

/-- The chart at a later cut, brought back. -/
theorem spec_back (C : Cut a l s₀ u₀ s₁ u₁ Ψ x₁ x₂ v) {r : ℝ≥0} {F' : ℂ → ℂ}
    (hF : ∀ z ∈ S, F' z ∈ D ∧ rayChart a (-(v + r)) (F' z) = Complex.exp (Ψ z)) :
    ∀ z ∈ S, (a.inward v).inv r (F' z) ∈ D ∧ rayChart a (-v) ((a.inward v).inv r (F' z)) = Complex.exp (Ψ z) := by
  have hst := N28_1Fin.step_at C.gen v r
  have hgen : diskGenerated (a.inward v).W r := hst.1
  refine fun z hz => ⟨?_, ?_⟩
  · have h2 : (a.inward v).inv r (F' z) ∈ (a.inward v).dom r := hgen.2.2.1.mapsTo (hF z hz).1
    have h4 : (a.inward v).dom r ⊆ D := by
      show radialDomain (a.inward v).W r ⊆ D
      rw [hgen.2.2.2.2.2]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
    exact h4 h2
  · rw [← (hF z hz).2, Cut.rayChart_eq, Cut.rayChart_eq, hst.2.2 (F' z) (subset_closure (hF z hz).1)]

section Read
variable {Γ Γ' : Par × ℂ → ℂ}
  (H : ∀ (e : C(ℝ≥0, ℂ)) (V : ℂ) (F : ℂ → ℂ), Good D betaD e V F → ∀ z ∈ S, Γ ((e, V), z) = F z ∧ Γ' ((e, V), F z) = z)
include H

/-- The reading applied to a chart. -/
theorem disk_key (C : Cut a l s₀ u₀ s₁ u₁ Ψ x₁ x₂ v) {p : C(ℝ≥0, ℂ × ℝ)} (hp : ∀ s : ℝ≥0, v + s ≤ max s₁ u₁ → p s = Sk08.aheadD a v s)
    {F : ℂ → ℂ} (hF : ∀ z ∈ S, F z ∈ D ∧ rayChart a (-v) (F z) = Complex.exp (Ψ z)) {z : ℂ} (hz : z ∈ S) :
    Γ ((eD p, VD p), z) = F (z + cutCoord x₁ x₂ s₁ u₁ v) ∧ Γ' ((eD p, VD p), F (z + cutCoord x₁ x₂ s₁ u₁ v)) = z := by
  obtain ⟨h1, h2, -⟩ := read_cut C hp
  rw [h2]
  exact H (eD p) _ _ (goodD (C.chart_of hF) C h1) z hz

/-- The displacement of the cut. -/
theorem disk_move (C : Cut a l s₀ u₀ s₁ u₁ Ψ x₁ x₂ v) {p : C(ℝ≥0, ℂ × ℝ)} (hp : ∀ s : ℝ≥0, v + s ≤ max s₁ u₁ → p s = Sk08.aheadD a v s)
    {r : ℝ≥0} (hr : v + r < max s₁ u₁) {z₀ : ℂ} (hz₀ : z₀ ∈ S) :
    cutCoord x₁ x₂ s₁ u₁ v - cutCoord x₁ x₂ s₁ u₁ (v + r) =
      -(Γ' ((eD p, VD p), invD p r (Γ ((eD (shf p r), VD (shf p r)), z₀))) - z₀).re := by
  have C' : Cut a l s₀ u₀ s₁ u₁ Ψ x₁ x₂ (v + r) := ⟨C.ln, C.cont, C.exp, C.cons, C.ch, C.mem.1.trans_le (by linarith [r.coe_nonneg]), hr⟩
  obtain ⟨F', h1, h2, h3, h4⟩ := C'.exists_F
  have hF' : ∀ z ∈ S, F' z ∈ D ∧ rayChart a (-(v + r)) (F' z) = Complex.exp (Ψ z) := fun z hz =>
    ⟨h3 hz, Chart.rayChart_val ⟨h1, h2, h3, h4⟩ hz⟩
  have hp' : ∀ s : ℝ≥0, v + r + s ≤ max s₁ u₁ → shf p r s = Sk08.aheadD a (v + r) s := fun s hs => by
    show p (r + s) = _
    rw [hp (r + s) (by push_cast; linarith)]
    simp only [Sk08.aheadD, NNReal.coe_add, add_assoc]
  have e1 := (disk_key H C' hp' hF' hz₀).1
  generalize cutCoord x₁ x₂ s₁ u₁ (v + r) = m' at e1 ⊢
  have hD : F' (z₀ + m') ∈ D := h3 (add_mem_S m' hz₀)
  have key := fun z (hz : z ∈ S) => (disk_key H C hp (spec_back C hF') hz).2
  generalize cutCoord x₁ x₂ s₁ u₁ v = m at key ⊢
  have e2 := key (z₀ + ((m' - m : ℝ) : ℂ)) (add_mem_S _ hz₀)
  rw [show z₀ + ((m' - m : ℝ) : ℂ) + (m : ℂ) = z₀ + m' by push_cast; ring] at e2
  rw [e1, (read_cut C hp).2.2 r hr.le _ hD, e2, add_sub_cancel_left, Complex.ofReal_re]; ring

end Read

attribute [local irreducible] eD VD invD shf

theorem measurable_GD {Γ : Par × ℂ → ℂ} (hΓ : Measurable Γ) : Measurable fun x : C(ℝ≥0, ℂ × ℝ) × ℂ => Γ ((eD x.1, VD x.1), x.2) :=
  hΓ.comp (((measurable_eD.prodMk measurable_VD).comp measurable_fst).prodMk measurable_snd)

theorem measurable_JD {Γ Γ' : Par × ℂ → ℂ} (hΓ : Measurable Γ) (hΓ' : Measurable Γ') (z₀ : ℂ) : Measurable fun x : C(ℝ≥0, ℂ × ℝ) × ℝ≥0 =>
    -(Γ' ((eD x.1, VD x.1), invD x.1 x.2 (Γ ((eD (shf x.1 x.2), VD (shf x.1 x.2)), z₀))) - z₀).re := by
  have hq : Measurable fun p => (eD p, VD p) := measurable_eD.prodMk measurable_VD
  have h1 : Measurable fun x : C(ℝ≥0, ℂ × ℝ) × ℝ≥0 => Γ ((eD (shf x.1 x.2), VD (shf x.1 x.2)), z₀) :=
    hΓ.comp ((hq.comp measurable_shf).prodMk measurable_const)
  have h2 : Measurable fun x : C(ℝ≥0, ℂ × ℝ) × ℝ≥0 => invD x.1 x.2 (Γ ((eD (shf x.1 x.2), VD (shf x.1 x.2)), z₀)) :=
    measurable_invD.comp (measurable_fst.prodMk (measurable_snd.prodMk h1))
  exact (Complex.measurable_re.comp ((hΓ'.comp ((hq.comp measurable_fst).prodMk h2)).sub_const z₀)).neg

/-- **The disk case.** -/
theorem chart_disk : ∃ (G : C(ℝ≥0, ℂ × ℝ) × ℂ → ℂ) (J : C(ℝ≥0, ℂ × ℝ) × ℝ≥0 → ℝ), Measurable G ∧ Measurable J ∧
    ∀ {a : PlaneRay} {l : ℝ → ℂ} {s₀ u₀ s₁ u₁ : ℝ} {Ψ : ℂ → ℂ} {x₁ x₂ : ℝ → ℝ} {v : ℝ}, Cut a l s₀ u₀ s₁ u₁ Ψ x₁ x₂ v →
      ∀ p : C(ℝ≥0, ℂ × ℝ), (∀ s : ℝ≥0, v + s ≤ max s₁ u₁ → p s = Sk08.aheadD a v s) →
        (∀ F : ℂ → ℂ, (∀ z ∈ S, F z ∈ D ∧ rayChart a (-v) (F z) = Complex.exp (Ψ z)) →
          ∀ z ∈ S, F (z + cutCoord x₁ x₂ s₁ u₁ v) = G (p, z)) ∧
        ∀ r : ℝ≥0, v + r < max s₁ u₁ → cutCoord x₁ x₂ s₁ u₁ v - cutCoord x₁ x₂ s₁ u₁ (v + r) = J (p, r) := by
  have hne : D ≠ univ := fun h => by
    have : (2 : ℂ) ∈ D := h ▸ mem_univ _
    rw [D, mem_ball_zero_iff] at this; norm_num at this
  obtain ⟨Γ, Γ', hΓ, hΓ', H⟩ := exists_reading (O := D) isOpen_ball measurable_betaD hne
  exact ⟨_, _, measurable_GD hΓ, measurable_JD hΓ hΓ' (((0 : ℝ) : ℂ) + (π / 2 : ℝ) * Complex.I), fun C p hp =>
    ⟨fun F hF z hz => (disk_key H C hp hF hz).1.symm, fun r hr => disk_move H C hp hr (mid_mem 0)⟩⟩

end MoT.S08F
