import IGBlueprint.Lib.N2_6ObsF

/-!
# Node 2.6: the generator of the observable is nonpositive

`lam D z` is the time density of the coordinates `(Γ, VL, VR)` at the state `z`:
`dΓ = Σ ρ/(W - V) dt`, `dV = 2/(V - W) dt`. The generator
`itoGen (obs D) z (lam D z) = ∂_Λ obs · lam + ½ ∂²_y obs` is the left side of `drift_le`
(`itoGen_obs_le`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Finset

namespace IGBlueprint.Lib.N2_6

/-! ### Plain identities -/

theorem alg_right {r p B P W M0 R : ℝ} (hN : P - W ≠ 0) (hM : W - M0 ≠ 0) (hG : P - M0 ≠ 0)
    (hD : R - W ≠ 0) :
    |r| / 2 * (2 * (((2 / (P - W) - 2 / (R - W)) * (P - M0) -
      (P - R) * (2 / (P - W) - 2 / (M0 - W))) / (P - M0) ^ 2 / 2 * p * B)) =
    |r| / 2 * (p * B * ((2 / (P - W) - 2 / (R - W)) / (P - M0) -
      (P - R) / (P - M0) * (2 / (P - W) + 2 / (W - M0)) / (P - M0))) := by
  have hM' : M0 - W ≠ 0 := fun h => hM (by linarith)
  field_simp
  ring

theorem alg_left {l p θ C P W M0 L : ℝ} (hN : P - W ≠ 0) (hM : W - M0 ≠ 0) (hG : P - M0 ≠ 0)
    (hD : W - L ≠ 0) (hθ : 1 + θ ≠ 0) :
    |l| / 2 * (1 + θ) * (-(((2 / (L - W) - 2 / (M0 - W)) * (P - M0) -
      (L - M0) * (2 / (P - W) - 2 / (M0 - W))) / (P - M0) ^ 2) / (1 + θ) * p * C) =
    -(|l| / 2 * (p * C * ((2 / (W - M0) - 2 / (W - L)) / (P - M0) -
      (L - M0) / (P - M0) * (2 / (P - W) + 2 / (W - M0)) / (P - M0)))) := by
  have hM' : M0 - W ≠ 0 := fun h => hM (by linarith)
  have hD' : L - W ≠ 0 := fun h => hD (by linarith)
  field_simp
  ring

theorem alg_main {p Y P W M0 SL SR cR cL : ℝ} (hN : P - W ≠ 0) (hM : W - M0 ≠ 0)
    (hG : P - M0 ≠ 0) :
    ((2 / (P - W) - (SL - SR)) * (P - M0) - (P - W) * (2 / (P - W) - 2 / (M0 - W))) /
        (P - M0) ^ 2 * p * Y =
      p * Y * (((2 + cR) / (P - W) - (2 + cL) / (W - M0)) / (P - M0)) +
        (p * Y / (P - M0) * SR - p * Y / ((P - M0) * (P - W)) * cR) +
        (-(p * Y / (P - M0) * SL) + p * Y / ((P - M0) * (W - M0)) * cL) := by
  have hM' : M0 - W ≠ 0 := fun h => hM (by linarith)
  field_simp
  ring

theorem alg_k {k P W M0 : ℝ} (hN : P - W ≠ 0) (hM : W - M0 ≠ 0) (hG : P - M0 ≠ 0) :
    k * ((2 / (P - W) - 2 / (M0 - W)) / (P - M0)) = k * (2 / ((P - W) * (W - M0))) := by
  have hM' : M0 - W ≠ 0 := fun h => hM (by linarith)
  have hG' : P - M0 = (P - W) + (W - M0) := by ring
  congr 1
  field_simp
  ring

variable {nL nR : ℕ} (D : ObsData nL nR)

/-- The time density of the coordinates at a state. -/
def lam (z : Co nL nR × ℝ) : Co nL nR :=
  (∑ j, D.l j / (oW D z - z.1.2.1 j) + ∑ i, D.ρ i / (oW D z - z.1.2.2 i),
    fun j => 2 / (z.1.2.1 j - oW D z), fun i => 2 / (z.1.2.2 i - oW D z))

/-- **The generator of the observable is nonpositive.** -/
theorem itoGen_obs_le (hq : 0 < D.q) (hp : 0 < D.p) (hp1 : D.p ≤ 1) (hη : 0 < D.η)
    (hθ : 0 < D.θ)
    (hpA : D.p < 1 - 2 * (2 + ∑ i, D.ρ i) / D.q) (hB : 0 < 2 * (2 + ∑ j, D.l j) / D.q)
    (hJ : 0 < nL)
    (hθl : ∀ j, 4 * |D.l j| * (nL : ℝ) ≤
      D.θ * (D.q * min (1 - 2 * (2 + ∑ i, D.ρ i) / D.q - D.p) (2 * (2 + ∑ j, D.l j) / D.q)))
    (hk : D.k = D.q * D.p *
      min (1 - 2 * (2 + ∑ i, D.ρ i) / D.q - D.p) (2 * (2 + ∑ j, D.l j) / D.q) / 8)
    {z : Co nL nR × ℝ} (hz : z ∈ obsRegion D) (hMW : oM D z < oW D z)
    (hηx : D.η ≤ oN D z / oG D z)
    (hR : ∀ i, oW D z < z.1.2.2 i ∧ z.1.2.2 i ≤ oP D z)
    (hL : ∀ j, z.1.2.1 j < oW D z ∧ oM D z ≤ z.1.2.1 j) :
    InteractingSLE.Ito.itoGen (obs D) z (lam D z) ≤ 0 := by
  have hNp : 0 < oP D z - oW D z := hz.2.1
  have hGp : 0 < oP D z - oM D z := hz.1
  have hMp : 0 < oW D z - oM D z := sub_pos.2 hMW
  have hN0 := hNp.ne'
  have hG0 := hGp.ne'
  have hM0 := hMp.ne'
  have hd := drift_le (q := D.q) (p := D.p) (η := D.η) (θ := D.θ) (N := oP D z - oW D z)
    (M := oW D z - oM D z) (G := oP D z - oM D z)
    (x := (oP D z - oW D z) / (oP D z - oM D z)) D.ρ (fun i => z.1.2.2 i - oW D z)
    (fun i => (oP D z - z.1.2.2 i) / (oP D z - oM D z)) D.l (fun j => oW D z - z.1.2.1 j)
    (fun j => (z.1.2.1 j - oM D z) / (oP D z - oM D z)) hq hp hp1 hη hNp hMp hθ hpA hB
    (by rw [Fintype.card_fin]; exact hJ) (fun j => by rw [Fintype.card_fin]; exact hθl j)
    (by ring) rfl (fun i => by ring) (fun j => by ring) hηx
    (fun i => sub_pos.2 (hR i).1) (fun i => by linarith [(hR i).2])
    (fun j => sub_pos.2 (hL j).1) (fun j => by linarith [(hL j).2])
  refine le_of_eq_of_le ?_ hd
  -- the offset terms
  have hPd : z.1.2.2 D.iP = oP D z := rfl
  have hMd : z.1.2.1 D.jM = oM D z := rfl
  have hRterm : ∀ i, dR D z (lam D z) i =
      |D.ρ i| / 2 * (D.p * (((oP D z - z.1.2.2 i) / (oP D z - oM D z) + D.η) / 2) ^ (D.p - 1) *
        ((2 / (oP D z - oW D z) - 2 / (z.1.2.2 i - oW D z)) / (oP D z - oM D z) -
          (oP D z - z.1.2.2 i) / (oP D z - oM D z) *
            (2 / (oP D z - oW D z) + 2 / (oW D z - oM D z)) / (oP D z - oM D z))) := by
    intro i
    simp only [dR, lam, hPd, hMd]
    linear_combination alg_right (r := D.ρ i) (p := D.p)
      (B := (((oP D z - z.1.2.2 i) / (oP D z - oM D z) + D.η) / 2) ^ (D.p - 1))
      (P := oP D z) (W := oW D z) (M0 := oM D z) (R := z.1.2.2 i) hN0 hM0 hG0
      (sub_pos.2 (hR i).1).ne'
  have hLterm : ∀ j, dL D z (lam D z) j =
      -(|D.l j| / 2 * (D.p * ((1 - (z.1.2.1 j - oM D z) / (oP D z - oM D z)) / (1 + D.θ)) ^
        (D.p - 1) * ((2 / (oW D z - oM D z) - 2 / (oW D z - z.1.2.1 j)) / (oP D z - oM D z) -
          (z.1.2.1 j - oM D z) / (oP D z - oM D z) *
            (2 / (oP D z - oW D z) + 2 / (oW D z - oM D z)) / (oP D z - oM D z)))) := by
    intro j
    simp only [dL, lam, hPd, hMd]
    linear_combination alg_left (l := D.l j) (p := D.p) (θ := D.θ)
      (C := ((1 - (z.1.2.1 j - oM D z) / (oP D z - oM D z)) / (1 + D.θ)) ^ (D.p - 1))
      (P := oP D z) (W := oW D z) (M0 := oM D z) (L := z.1.2.1 j) hN0 hM0 hG0
      (sub_pos.2 (hL j).1).ne' (by linarith)
  -- the main part
  have hv1R : ∑ i, D.ρ i / (oW D z - z.1.2.2 i) = -∑ i, D.ρ i / (z.1.2.2 i - oW D z) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show oW D z - z.1.2.2 i = -(z.1.2.2 i - oW D z) by ring, div_neg]
  have hv1 : (lam D z).1 = ∑ j, D.l j / (oW D z - z.1.2.1 j) -
      ∑ i, D.ρ i / (z.1.2.2 i - oW D z) := by
    show ∑ j, D.l j / (oW D z - z.1.2.1 j) + ∑ i, D.ρ i / (oW D z - z.1.2.2 i) = _
    rw [hv1R]
    ring
  have hvP : (lam D z).2.2 D.iP = 2 / (oP D z - oW D z) := rfl
  have hvM : (lam D z).2.1 D.jM = 2 / (oM D z - oW D z) := rfl
  have hRsum : ∑ i, D.p * ((oP D z - oW D z) / (oP D z - oM D z)) ^ (D.p - 1) *
      (D.ρ i * (1 / (z.1.2.2 i - oW D z) - 1 / (oP D z - oW D z)) / (oP D z - oM D z)) =
      D.p * ((oP D z - oW D z) / (oP D z - oM D z)) ^ (D.p - 1) / (oP D z - oM D z) *
          ∑ i, D.ρ i / (z.1.2.2 i - oW D z) -
        D.p * ((oP D z - oW D z) / (oP D z - oM D z)) ^ (D.p - 1) /
          ((oP D z - oM D z) * (oP D z - oW D z)) * ∑ i, D.ρ i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [div_eq_mul_inv, mul_inv]; ring
  have hLsum : ∑ j, -(D.p * ((oP D z - oW D z) / (oP D z - oM D z)) ^ (D.p - 1) *
      (D.l j * (1 / (oW D z - z.1.2.1 j) - 1 / (oW D z - oM D z)) / (oP D z - oM D z))) =
      -(D.p * ((oP D z - oW D z) / (oP D z - oM D z)) ^ (D.p - 1) / (oP D z - oM D z) *
          ∑ j, D.l j / (oW D z - z.1.2.1 j)) +
        D.p * ((oP D z - oW D z) / (oP D z - oM D z)) ^ (D.p - 1) /
          ((oP D z - oM D z) * (oW D z - oM D z)) * ∑ j, D.l j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [div_eq_mul_inv, mul_inv]; ring
  unfold InteractingSLE.Ito.itoGen
  rw [partialFst_obs D hθ hz, partialSndSnd_obs D hq.le hθ hz,
    Finset.sum_congr rfl (fun i _ => hRterm i), Finset.sum_congr rfl (fun j _ => hLterm j),
    Finset.sum_neg_distrib, hv1, hvP, hvM, hk,
    show oN D z = oP D z - oW D z from rfl, show oG D z = oP D z - oM D z from rfl]
  linear_combination alg_main (p := D.p)
      (Y := ((oP D z - oW D z) / (oP D z - oM D z)) ^ (D.p - 1)) (P := oP D z) (W := oW D z)
      (M0 := oM D z) (SL := ∑ j, D.l j / (oW D z - z.1.2.1 j))
      (SR := ∑ i, D.ρ i / (z.1.2.2 i - oW D z)) (cR := ∑ i, D.ρ i) (cL := ∑ j, D.l j)
      hN0 hM0 hG0 - hRsum - hLsum +
    alg_k (k := D.q * D.p *
      min (1 - 2 * (2 + ∑ i, D.ρ i) / D.q - D.p) (2 * (2 + ∑ j, D.l j) / D.q) / 8)
      hN0 hM0 hG0

end IGBlueprint.Lib.N2_6
