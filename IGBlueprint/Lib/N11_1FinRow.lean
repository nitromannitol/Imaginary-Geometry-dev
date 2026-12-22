import IGBlueprint.Lib.N11_1FinGeo
import IGBlueprint.Lib.N11_1FinLoc

/-! # Node 11.1: all gates in one map -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Filter Topology Set Function Metric
open IGBlueprint.Lib.N11_1FinCov
open IGBlueprint.Lib.N11_1FinRail

namespace IGBlueprint.Lib.N11_1FinGeo

variable {n : ℕ} {P P' : Partition n} {N N' : ℕ} {B B' δ δ' : ℝ}

/-- All gates, the gate `i` being placed at `10 i`. -/
def rw' (P : Partition n) (z : ℂ) : ℂ :=
  open scoped Classical in
  if h : ∃ i : Fin n, |z.re - 10 * i| < 4 then gf P h.choose (z - (10 * (h.choose : ℝ) : ℝ)) else 0

theorem rw'_eq (P : Partition n) {i : Fin n} {z : ℂ} (hz : |z.re - 10 * i| < 4) :
    rw' P z = gf P i (z - (10 * (i : ℝ) : ℝ)) := by
  have h : ∃ i : Fin n, |z.re - 10 * i| < 4 := ⟨i, hz⟩
  have e : h.choose = i := cell_unique (h.choose_spec.trans (by norm_num)) (hz.trans (by norm_num))
  unfold rw'
  rw [dite_eq_left h, e]

theorem sh_box {i : Fin n} {z : ℂ} : z - ((10 * (i : ℝ) : ℝ) : ℂ) ∈ box J 0 1 ↔
    |z.re - 10 * i| < 4 ∧ z.im ∈ Ioo 0 1 := by
  simp only [box, mem_setOf_eq, mem_J, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im, sub_zero]

theorem mem_cells_box {z : ℂ} : z ∈ box (cells n 4) 0 1 ↔
    ∃ i : Fin n, z - ((10 * (i : ℝ) : ℝ) : ℂ) ∈ box J 0 1 := by
  simp only [sh_box]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨i, hi⟩ := mem_cells.1 h1
    exact ⟨i, hi, h2⟩
  · rintro ⟨i, h1, h2⟩
    exact ⟨mem_cells.2 ⟨i, h1⟩, h2⟩

theorem gp_disj (h : P.valid N B δ) {i j : Fin n} (hij : i ≠ j) {z w : ℂ} (hz : z ∈ box J 0 1)
    (hw : w ∈ box J 0 1) : gf P i z ≠ gf P j w := fun e => by
  have h1 : gp P i z = gp P j w := by
    rw [← nc_gf h i hz, e, nc_gf h j hw]
  refine disjoint_left.1 (h.2.2.2.1 i j hij)
    (mem_image_of_mem _ (withRails_eq ▸ box_tall hz)) ⟨w, withRails_eq ▸ box_tall hw, ?_⟩
  rw [gate_pt h i (box_tall hz), gate_pt h j (box_tall hw), h1]

/-- The row of gates is a gated map of every open part of the domain that contains the gates. -/
theorem row_gated (h : P.valid N B δ) {D : Set ℂ} (hD : D ⊆ dm P.d)
    (hG : ∀ i, ∀ z ∈ box J 0 1, gf P i z ∈ D) : Gated (cells n 4) 1 (rw' P) D where
  openA := isOpen_cells n 4
  pos := one_pos
  diff := fun z hz => by
    obtain ⟨i, hi⟩ := mem_cells_box.1 hz
    have h1 := (gf_diff h i).differentiableAt ((isOpen_box isOpen_J 0 1).mem_nhds hi)
    have h2 : DifferentiableAt ℂ (fun z => gf P i (z - ((10 * (i : ℝ) : ℝ) : ℂ))) z :=
      h1.comp (x := z) (f := fun z => z - ((10 * (i : ℝ) : ℝ) : ℂ)) (g := gf P i)
        (differentiableAt_id.sub_const _)
    refine (h2.congr_of_eventuallyEq ?_).differentiableWithinAt
    have h3 : {w : ℂ | |w.re - 10 * i| < 4} ∈ 𝓝 z := by
      refine IsOpen.mem_nhds ?_ (sh_box.1 hi).1
      exact isOpen_lt ((Complex.continuous_re.sub continuous_const).abs) continuous_const
    filter_upwards [h3] with w hw using rw'_eq P hw
  inj := fun z hz w hw e => by
    obtain ⟨i, hi⟩ := mem_cells_box.1 hz
    obtain ⟨j, hj⟩ := mem_cells_box.1 hw
    rw [rw'_eq P (sh_box.1 hi).1, rw'_eq P (sh_box.1 hj).1] at e
    by_cases hij : i = j
    · subst hij
      have h1 := congrArg (nc P.d) e
      rw [nc_gf h i hi, nc_gf h i hj] at h1
      exact sub_left_injective ((gp_rail h i).inj (box_tall hi) (box_tall hj) h1)
    · exact absurd e (gp_disj h hij hi hj)
  maps := fun z hz => by
    obtain ⟨i, hi⟩ := mem_cells_box.1 hz
    rw [rw'_eq P (sh_box.1 hi).1]
    exact hG i _ hi
  rail := fun p hp hr K hK hKc => by
    obtain ⟨i, hi⟩ := mem_cells.1 hp
    set s : ℂ := ((10 * (i : ℝ) : ℝ) : ℂ) with hs
    have h1 : (p - s).re ∈ J := by
      rw [mem_J, Complex.sub_re, hs, Complex.ofReal_re]
      exact hi
    have h2 : (p - s).im = p.im := by rw [Complex.sub_im, hs, Complex.ofReal_im, sub_zero]
    have hb := (gate_gt h i).gated
    have h3 := hb.rail (p - s) (by rw [cell_zero]; exact h1) (by rw [h2]; exact hr) K (hK.trans hD) hKc
    have h4 : Tendsto (fun z => z - s) (𝓝[box (cells n 4) 0 1] p) (𝓝[box (cell 0) 0 1] (p - s)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((continuous_id.sub continuous_const).tendsto p).mono_left
        nhdsWithin_le_nhds, ?_⟩
      have h5 : {w : ℂ | |w.re - 10 * i| < 4} ∈ 𝓝 p := by
        refine IsOpen.mem_nhds ?_ hi
        exact isOpen_lt ((Complex.continuous_re.sub continuous_const).abs) continuous_const
      filter_upwards [nhdsWithin_le_nhds h5, self_mem_nhdsWithin] with w hw hw'
      rw [cell_zero]
      exact sh_box.2 ⟨hw, hw'.2⟩
    have h5 : {w : ℂ | |w.re - 10 * i| < 4} ∈ 𝓝 p := by
      refine IsOpen.mem_nhds ?_ hi
      exact isOpen_lt ((Complex.continuous_re.sub continuous_const).abs) continuous_const
    filter_upwards [h4.eventually h3, nhdsWithin_le_nhds h5] with w hw hw'
    rw [rw'_eq P hw']
    exact hw

theorem cpt_box (i : Fin n) : N11_1FinCov.cpt (i : ℝ) - ((10 * (i : ℝ) : ℝ) : ℂ) = rCenter := by
  apply Complex.ext <;> simp [N11_1FinCov.cpt, rCenter]

theorem cpt_near (i : Fin n) : |(N11_1FinCov.cpt (i : ℝ)).re - 10 * i| < 4 := by
  simp [N11_1FinCov.cpt]

theorem rw'_cpt (P : Partition n) (i : Fin n) : rw' P (N11_1FinCov.cpt (i : ℝ)) = gf P i rCenter := by
  rw [rw'_eq P (cpt_near i), cpt_box]

theorem rw'_deriv (P : Partition n) (i : Fin n) :
    deriv (rw' P) (N11_1FinCov.cpt (i : ℝ)) = deriv (gf P i) rCenter := by
  have h3 : {w : ℂ | |w.re - 10 * i| < 4} ∈ 𝓝 (N11_1FinCov.cpt (i : ℝ)) := by
    refine IsOpen.mem_nhds ?_ (cpt_near i)
    exact isOpen_lt ((Complex.continuous_re.sub continuous_const).abs) continuous_const
  have h1 : rw' P =ᶠ[𝓝 (N11_1FinCov.cpt (i : ℝ))]
      fun z => gf P i (z - ((10 * (i : ℝ) : ℝ) : ℂ)) := by
    filter_upwards [h3] with w hw using rw'_eq P hw
  rw [h1.deriv_eq, deriv_comp_sub_const, cpt_box]

theorem rw'_size (h : P.valid N B δ) (i : Fin n) :
    δ ≤ ‖deriv (rw' P) (N11_1FinCov.cpt (i : ℝ))‖ / ‖rw' P (N11_1FinCov.cpt (i : ℝ))‖ := by
  rw [rw'_deriv, rw'_cpt]
  exact gate_size h i

/-- Partitions with the same places have the same row. -/
theorem gf_congr (h : ∀ i, EqOn (P.place i) (P'.place i) withRails) (i : Fin n) {z : ℂ}
    (hz : z ∈ box J 0 1) : gf P i z = gf P' i z :=
  congrArg value (h i (withRails_eq ▸ box_tall hz))

theorem rw'_congr (h : ∀ i, EqOn (P.place i) (P'.place i) withRails) {z : ℂ}
    (hz : z ∈ box (cells n 4) 0 1) : rw' P z = rw' P' z := by
  obtain ⟨i, hi⟩ := mem_cells_box.1 hz
  rw [rw'_eq P (sh_box.1 hi).1, rw'_eq P' (sh_box.1 hi).1, gf_congr h i hi]

end IGBlueprint.Lib.N11_1FinGeo
