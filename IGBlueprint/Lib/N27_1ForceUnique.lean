import IGBlueprint.Lib.N21_3InteriorDerivative
import IGBlueprint.Lib.N27_1TipRead

/-! Node 27.1 (board draft, igc-c2): **the force transport is unique while the separator stays
interior.**

Lib `N21_3.hasDerivAt_force_of_interior` derives `V' = cot (X/2)` for admissible rays wherever
`X ∈ (0, 2π)`, with `X = V − U`. For two admissible rays with the same driver `U` on `[a, b]`, both
separators interior there and equal `V a`, the difference `D = V' − V` has derivative
`cot (X'/2) − cot (X/2)`. That derivative has the sign opposite to `D`, because `cot` is strictly
decreasing on `(0, π)` (`cot_half_anti`). So `D ≡ 0` (`V_eq_of_interior`). No Lipschitz bound is
needed: this is a one-sided comparison argument.

With `TipRead.U_eq_of_prefix` this gives the interior case of the (G2-class) force transport:
`X` at the end of an interior interval is a function of the path up to it and of `X` at its start
(`X_eq_of_prefix_interior`). The remaining (1b) residue is the boundary case `X ∈ {0, 2π}`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace ForceUnique

/-- `cot (·/2)` is strictly decreasing on `(0, 2π)`. -/
theorem cot_half_anti {x y : ℝ} (hx : x ∈ Ioo 0 fullTurn) (hy : y ∈ Ioo 0 fullTurn) (hxy : x < y) :
    Real.cot (y / 2) < Real.cot (x / 2) := by
  have hx1 : 0 < x / 2 := by linarith [hx.1]
  have hy2 : y / 2 < Real.pi := by
    have h := hy.2
    unfold fullTurn at h
    linarith
  have hsx : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi hx1 (by linarith)
  have hsy : 0 < Real.sin (y / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hy2
  have hsd : 0 < Real.sin (y / 2 - x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_lt_div_iff₀ hsy hsx]
  rw [Real.sin_sub] at hsd
  nlinarith

/-- **One-sided comparison.** -/
theorem V_le_of_interior {e e' : PlaneRay} (he : e.admissible) (he' : e'.admissible) {a b : ℝ}
    (hU : EqOn e.U e'.U (Icc a b)) (hX : ∀ t ∈ Icc a b, e.X t ∈ Ioo 0 fullTurn)
    (hX' : ∀ t ∈ Icc a b, e'.X t ∈ Ioo 0 fullTurn) (h0 : e'.V a ≤ e.V a) :
    ∀ t ∈ Icc a b, e'.V t ≤ e.V t := by
  have hd : ∀ t ∈ Icc a b, HasDerivAt (fun u => e'.V u - e.V u)
      (Real.cot (e'.X t / 2) - Real.cot (e.X t / 2)) t := fun t ht =>
    (N21_3.hasDerivAt_force_of_interior he' (hX' t ht)).sub
      (N21_3.hasDerivAt_force_of_interior he (hX t ht))
  have hcont : ContinuousOn (fun u => e'.V u - e.V u) (Icc a b) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  intro t ht
  by_contra hlt
  push_neg at hlt
  have hDt : 0 < e'.V t - e.V t := by linarith
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = Icc a t ∩ (fun u => e'.V u - e.V u) ⁻¹' Iic 0 := ⟨_, rfl⟩
  have hSsub : S ⊆ Icc a t := by
    rw [hS]
    exact inter_subset_left
  have haS : a ∈ S := by
    rw [hS]
    refine ⟨⟨le_rfl, ht.1⟩, ?_⟩
    show e'.V a - e.V a ≤ 0
    linarith
  have hSc : IsClosed S := by
    rw [hS]
    exact (hcont.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic
  have hbdd : BddAbove S := bddAbove_Icc.mono hSsub
  have hsS : sSup S ∈ S := hSc.csSup_mem ⟨a, haS⟩ hbdd
  have has : a ≤ sSup S := (hSsub hsS).1
  have hst : sSup S ≤ t := (hSsub hsS).2
  have hS2 : S ⊆ (fun u => e'.V u - e.V u) ⁻¹' Iic 0 := by
    rw [hS]
    exact inter_subset_right
  have hDs : e'.V (sSup S) - e.V (sSup S) ≤ 0 := hS2 hsS
  have hpos : ∀ u ∈ Ioc (sSup S) t, 0 < e'.V u - e.V u := by
    intro u hu
    by_contra hle
    push_neg at hle
    have huS : u ∈ S := by
      rw [hS]
      exact ⟨⟨le_trans has hu.1.le, hu.2⟩, hle⟩
    have := le_csSup hbdd huS
    linarith [hu.1]
  have hsab : Icc (sSup S) t ⊆ Icc a b := Icc_subset_Icc has ht.2
  have hanti : AntitoneOn (fun u => e'.V u - e.V u) (Icc (sSup S) t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc (sSup S) t) (hcont.mono hsab)
    · intro u hu
      rw [interior_Icc] at hu
      exact (hd u (hsab (Ioo_subset_Icc_self hu))).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu' := hsab (Ioo_subset_Icc_self hu)
      rw [(hd u hu').deriv]
      have hDu := hpos u ⟨hu.1, hu.2.le⟩
      have hXlt : e.X u < e'.X u := by
        have hV : e'.V u - e.V u = e'.X u - e.X u := by
          unfold PlaneRay.V
          rw [hU hu']
          ring
        linarith
      have := cot_half_anti (hX u hu') (hX' u hu') hXlt
      linarith
  have h2 : e'.V t - e.V t ≤ e'.V (sSup S) - e.V (sSup S) := hanti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  linarith

/-- **The force point is unique while both separators are interior.** -/
theorem V_eq_of_interior {e e' : PlaneRay} (he : e.admissible) (he' : e'.admissible) {a b : ℝ}
    (hU : EqOn e.U e'.U (Icc a b)) (hX : ∀ t ∈ Icc a b, e.X t ∈ Ioo 0 fullTurn)
    (hX' : ∀ t ∈ Icc a b, e'.X t ∈ Ioo 0 fullTurn) (h0 : e.V a = e'.V a) :
    EqOn e.V e'.V (Icc a b) := fun t ht =>
  le_antisymm (V_le_of_interior he' he (fun u hu => (hU hu).symm) hX' hX h0.le t ht)
    (V_le_of_interior he he' hU hX hX' h0.ge t ht)

/-- **Interior force transport from the prefix.** For admissible normalized generated rays with
the same path up to `T ≥ 0`, separators interior on `[a, T]` (`0 ≤ a`) and equal separators at
`a`, the separators agree on `[a, T]`. -/
theorem X_eq_of_prefix_interior {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated)
    (he : e.admissible) (he' : e'.admissible) {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T)
    (h : EqOn e.η e'.η (Iic T)) (hX : ∀ t ∈ Icc a T, e.X t ∈ Ioo 0 fullTurn)
    (hX' : ∀ t ∈ Icc a T, e'.X t ∈ Ioo 0 fullTurn) (h0 : e.X a = e'.X a) :
    EqOn e.X e'.X (Icc a T) := by
  have hT : 0 ≤ T := le_trans ha haT
  have hUe := TipRead.U_eq_of_prefix hg hg' he.1 he'.1 hT h
  have hU : EqOn e.U e'.U (Icc a T) := fun u hu => hUe (mem_Iic.2 hu.2)
  have hV0 : e.V a = e'.V a := by
    unfold PlaneRay.V
    rw [hU ⟨le_rfl, haT⟩, h0]
  have hV := V_eq_of_interior he he' hU hX hX' hV0
  intro u hu
  have h1 := hV hu
  unfold PlaneRay.V at h1
  rw [hU hu] at h1
  linarith

end ForceUnique

end IGBlueprint.Lib.N27_1
