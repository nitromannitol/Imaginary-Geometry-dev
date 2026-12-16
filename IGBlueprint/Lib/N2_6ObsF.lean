import IGBlueprint.Lib.N2_6ObsB

/-!
# Node 2.6: the derivative of the observable along the coordinates

`partialFst_obs`: the directional derivative of `obs` in the coordinates `(Γ, VL, VR)` along
`v`, as the plain chain-rule expression (`dR`, `dL` for one right / left offset term).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Finset

namespace IGBlueprint.Lib.N2_6

variable {nL nR : ℕ} (D : ObsData nL nR)

/-- The derivative of one right offset term. -/
def dR (z : Co nL nR × ℝ) (v : Co nL nR) (i : Fin nR) : ℝ :=
  |D.ρ i| / 2 * (2 * (((v.2.2 D.iP - v.2.2 i) * (oP D z - oM D z) -
    (oP D z - z.1.2.2 i) * (v.2.2 D.iP - v.2.1 D.jM)) / (oP D z - oM D z) ^ 2 / 2 * D.p *
      (((oP D z - z.1.2.2 i) / (oP D z - oM D z) + D.η) / 2) ^ (D.p - 1)))

/-- The derivative of one left offset term. -/
def dL (z : Co nL nR × ℝ) (v : Co nL nR) (j : Fin nL) : ℝ :=
  |D.l j| / 2 * (1 + D.θ) * (-(((v.2.1 j - v.2.1 D.jM) * (oP D z - oM D z) -
    (z.1.2.1 j - oM D z) * (v.2.2 D.iP - v.2.1 D.jM)) / (oP D z - oM D z) ^ 2) / (1 + D.θ) *
      D.p * ((1 - (z.1.2.1 j - oM D z) / (oP D z - oM D z)) / (1 + D.θ)) ^ (D.p - 1))

theorem line_coord {z : Co nL nR × ℝ} {v : Co nL nR} (f : Co nL nR × ℝ → ℝ) (a b : ℝ)
    (hf : ∀ t : ℝ, f (z.1 + t • v, z.2) = a + t * b) :
    HasDerivAt (fun t : ℝ => f (z.1 + t • v, z.2)) b 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a
  rw [one_mul] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall hf)

theorem partialFst_obs (hθ : 0 < D.θ) {z : Co nL nR × ℝ} (hz : z ∈ obsRegion D)
    (v : Co nL nR) :
    InteractingSLE.Ito.partialFst (obs D) z v =
      ((v.2.2 D.iP - v.1) * (oP D z - oM D z) - (oP D z - oW D z) *
        (v.2.2 D.iP - v.2.1 D.jM)) / (oP D z - oM D z) ^ 2 * D.p *
          ((oP D z - oW D z) / (oP D z - oM D z)) ^ (D.p - 1) +
        ∑ i, dR D z v i - ∑ j, dL D z v j +
        D.k * ((v.2.2 D.iP - v.2.1 D.jM) / (oP D z - oM D z)) := by
  obtain ⟨hGp, hNp, hRp, hLp⟩ := hz
  have hG0 : oP D z - oM D z ≠ 0 := hGp.ne'
  have hX0 : (oP D z - oW D z) / (oP D z - oM D z) ≠ 0 := (div_pos hNp hGp).ne'
  have hRb : ∀ i, ((oP D z - z.1.2.2 i) / (oP D z - oM D z) + D.η) / 2 ≠ 0 := by
    intro i
    have e : (oP D z - z.1.2.2 i) / (oP D z - oM D z) + D.η =
        (oP D z - z.1.2.2 i + D.η * oG D z) / oG D z := by
      unfold oG
      field_simp
    rw [e]
    exact (half_pos (div_pos (hRp i) hGp)).ne'
  have hLb : ∀ j, (1 - (z.1.2.1 j - oM D z) / (oP D z - oM D z)) / (1 + D.θ) ≠ 0 := by
    intro j
    have e : 1 - (z.1.2.1 j - oM D z) / (oP D z - oM D z) =
        (oP D z - z.1.2.1 j) / (oP D z - oM D z) := by
      field_simp
      ring
    rw [e]
    exact (div_pos (div_pos (hLp j) hGp) (by linarith)).ne'
  refine InteractingSLE.Ito.partialFst_eq_of_hasDerivAt
    ((contDiffAt_obs D hθ (n := 1) ⟨hGp, hNp, hRp, hLp⟩).differentiableAt one_ne_zero) ?_
  have hP := line_coord (z := z) (v := v) (oP D) (oP D z) (v.2.2 D.iP) (fun t => by simp [oP])
  have hM := line_coord (z := z) (v := v) (oM D) (oM D z) (v.2.1 D.jM) (fun t => by simp [oM])
  have hW := line_coord (z := z) (v := v) (oW D) (oW D z) v.1 (fun t => by
    simp only [oW, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    ring)
  have hu0 : ((z.1 + (0 : ℝ) • v, z.2) : Co nL nR × ℝ) = z := by simp
  have hG0' : oP D (z.1 + (0 : ℝ) • v, z.2) - oM D (z.1 + (0 : ℝ) • v, z.2) ≠ 0 := by
    rw [hu0]
    exact hG0
  have hX0' : (oP D (z.1 + (0 : ℝ) • v, z.2) - oW D (z.1 + (0 : ℝ) • v, z.2)) /
      (oP D (z.1 + (0 : ℝ) • v, z.2) - oM D (z.1 + (0 : ℝ) • v, z.2)) ≠ 0 := by
    rw [hu0]
    exact hX0
  have hRb' : ∀ i, ((oP D (z.1 + (0 : ℝ) • v, z.2) - (z.1 + (0 : ℝ) • v, z.2).1.2.2 i) /
      (oP D (z.1 + (0 : ℝ) • v, z.2) - oM D (z.1 + (0 : ℝ) • v, z.2)) + D.η) / 2 ≠ 0 := by
    intro i
    rw [hu0]
    exact hRb i
  have hLb' : ∀ j, (1 - ((z.1 + (0 : ℝ) • v, z.2).1.2.1 j - oM D (z.1 + (0 : ℝ) • v, z.2)) /
      (oP D (z.1 + (0 : ℝ) • v, z.2) - oM D (z.1 + (0 : ℝ) • v, z.2))) / (1 + D.θ) ≠ 0 := by
    intro j
    rw [hu0]
    exact hLb j
  have hG := hP.sub hM
  have hN := hP.sub hW
  have hX := (hN.div hG hG0').rpow_const (p := D.p) (Or.inl hX0')
  have hRs : ∀ i ∈ (univ : Finset (Fin nR)), HasDerivAt (fun t : ℝ =>
      |D.ρ i| / 2 * (2 * (((oP D (z.1 + t • v, z.2) - (z.1 + t • v, z.2).1.2.2 i) /
        (oP D (z.1 + t • v, z.2) - oM D (z.1 + t • v, z.2)) + D.η) / 2) ^ D.p))
      (dR D z v i) 0 := by
    intro i _
    have hRi := line_coord (z := z) (v := v) (fun z : Co nL nR × ℝ => z.1.2.2 i) (z.1.2.2 i)
      (v.2.2 i) (fun t => by simp)
    have h := (((((hP.sub hRi).div hG hG0').add_const D.η).div_const 2).rpow_const (p := D.p)
        (Or.inl (hRb' i))).const_mul 2 |>.const_mul (|D.ρ i| / 2)
    refine h.congr_deriv ?_
    simp only [dR, Pi.sub_apply, Pi.div_apply, hu0, zero_smul, add_zero]
    try ring
  have hLs : ∀ j ∈ (univ : Finset (Fin nL)), HasDerivAt (fun t : ℝ =>
      |D.l j| / 2 * (1 + D.θ) * (((1 - ((z.1 + t • v, z.2).1.2.1 j - oM D (z.1 + t • v, z.2)) /
        (oP D (z.1 + t • v, z.2) - oM D (z.1 + t • v, z.2))) / (1 + D.θ)) ^ D.p))
      (dL D z v j) 0 := by
    intro j _
    have hLj := line_coord (z := z) (v := v) (fun z : Co nL nR × ℝ => z.1.2.1 j) (z.1.2.1 j)
      (v.2.1 j) (fun t => by simp)
    have h := ((((hLj.sub hM).div hG hG0').const_sub 1).div_const (1 + D.θ)).rpow_const
        (p := D.p) (Or.inl (hLb' j)) |>.const_mul (|D.l j| / 2 * (1 + D.θ))
    refine h.congr_deriv ?_
    simp only [dL, Pi.sub_apply, Pi.div_apply, hu0, zero_smul, add_zero]
    try ring
  have hlog := (hG.log hG0').const_mul D.k
  have hall := ((hX.add (HasDerivAt.sum hRs)).sub (HasDerivAt.sum hLs)).add hlog
  refine (hall.congr_of_eventuallyEq (f₁ := fun t : ℝ => obs D (z.1 + t • v, z.2))
    (Eventually.of_forall fun t => by
      show obs D (z.1 + t • v, z.2) = _
      simp only [obs, oN, oG, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Finset.sum_apply])).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.div_apply, hu0, zero_smul, add_zero]
  try ring

end IGBlueprint.Lib.N2_6
