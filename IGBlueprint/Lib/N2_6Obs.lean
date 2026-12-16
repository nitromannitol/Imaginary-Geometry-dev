import IGBlueprint.Lib.N2_6Drift
import InteractingSLE.Spec.Ito.Observable

/-!
# Node 2.6: the observable on the coordinates of a run

Coordinates `Λ = (Γ, VL, VR)` with `Γ = W - √q B` (absolutely continuous), and `B = y`. So
`W = Γ + √q y`. With an outer right mark `V₊ = VR iP` and a left companion `V₋ = VL jM`,
`N = V₊ - W`, `G = V₊ - V₋`,

`obs = (N/G)^p + Σ_i (|ρ_i|/2) · 2((δ_i/G + η)/2)^p
        - Σ_j (|l_j|/2)(1+θ) ((1 - ε_j/G)/(1+θ))^p + k log G`,

`δ_i = V₊ - VR i`, `ε_j = VL j - V₋`. It is smooth on the open region `obsRegion`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Finset

namespace IGBlueprint.Lib.N2_6

/-- Coordinates `(Γ, VL, VR)`. -/
abbrev Co (nL nR : ℕ) := ℝ × (Fin nL → ℝ) × (Fin nR → ℝ)

/-- The parameters of the observable. -/
structure ObsData (nL nR : ℕ) where
  q : ℝ
  p : ℝ
  η : ℝ
  θ : ℝ
  k : ℝ
  ρ : Fin nR → ℝ
  l : Fin nL → ℝ
  iP : Fin nR
  jM : Fin nL

variable {nL nR : ℕ} (D : ObsData nL nR)

def oW (z : Co nL nR × ℝ) : ℝ := z.1.1 + Real.sqrt D.q * z.2
def oP (z : Co nL nR × ℝ) : ℝ := z.1.2.2 D.iP
def oM (z : Co nL nR × ℝ) : ℝ := z.1.2.1 D.jM
def oG (z : Co nL nR × ℝ) : ℝ := oP D z - oM D z
def oN (z : Co nL nR × ℝ) : ℝ := oP D z - oW D z

/-- The observable. -/
def obs (z : Co nL nR × ℝ) : ℝ :=
  (oN D z / oG D z) ^ D.p +
    ∑ i, |D.ρ i| / 2 * (2 * (((oP D z - z.1.2.2 i) / oG D z + D.η) / 2) ^ D.p) -
    ∑ j, |D.l j| / 2 * (1 + D.θ) *
      (((1 - (z.1.2.1 j - oM D z) / oG D z) / (1 + D.θ)) ^ D.p) +
    D.k * Real.log (oG D z)

/-- The open region of smoothness. -/
def obsRegion : Set (Co nL nR × ℝ) :=
  {z | 0 < oG D z ∧ 0 < oN D z ∧ (∀ i, 0 < oP D z - z.1.2.2 i + D.η * oG D z) ∧
    ∀ j, 0 < oP D z - z.1.2.1 j}

section Smooth

variable {n : WithTop ℕ∞}

theorem contDiff_VL (j : Fin nL) : ContDiff ℝ n fun z : Co nL nR × ℝ => z.1.2.1 j :=
  (contDiff_apply ℝ ℝ j).comp contDiff_fst.snd.fst

theorem contDiff_VR (i : Fin nR) : ContDiff ℝ n fun z : Co nL nR × ℝ => z.1.2.2 i :=
  (contDiff_apply ℝ ℝ i).comp contDiff_fst.snd.snd

theorem contDiff_oW : ContDiff ℝ n (oW D) :=
  contDiff_fst.fst.add (contDiff_const.mul contDiff_snd)

theorem contDiff_oP : ContDiff ℝ n (oP D) := contDiff_VR D.iP

theorem contDiff_oM : ContDiff ℝ n (oM D) := contDiff_VL D.jM

theorem contDiff_oG : ContDiff ℝ n (oG D) := (contDiff_oP D).sub (contDiff_oM D)

theorem contDiff_oN : ContDiff ℝ n (oN D) := (contDiff_oP D).sub (contDiff_oW D)

theorem isOpen_obsRegion : IsOpen (obsRegion D) := by
  have h : obsRegion D = {z | 0 < oG D z} ∩ {z | 0 < oN D z} ∩
      (⋂ i, {z : Co nL nR × ℝ | 0 < oP D z - z.1.2.2 i + D.η * oG D z}) ∩
      ⋂ j, {z : Co nL nR × ℝ | 0 < oP D z - z.1.2.1 j} := by
    ext z
    simp [obsRegion, and_assoc]
  rw [h]
  refine (((isOpen_lt continuous_const (contDiff_oG D (n := 0)).continuous).inter
    (isOpen_lt continuous_const (contDiff_oN D (n := 0)).continuous)).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_)).inter
    (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const ?_)
  · exact (((contDiff_oP D (n := 0)).sub (contDiff_VR i)).add
      (contDiff_const.mul (contDiff_oG D))).continuous
  · exact ((contDiff_oP D (n := 0)).sub (contDiff_VL j)).continuous

theorem contDiffAt_obs (hθ : 0 < D.θ) {z : Co nL nR × ℝ} (hz : z ∈ obsRegion D) :
    ContDiffAt ℝ n (obs D) z := by
  obtain ⟨hG, hN, hR, hL⟩ := hz
  have hG' := (contDiff_oG D (n := n)).contDiffAt (x := z)
  have h1 : ContDiffAt ℝ n (fun z => (oN D z / oG D z) ^ D.p) z :=
    (((contDiff_oN D).contDiffAt).div hG' hG.ne').rpow_const_of_ne
      (div_pos hN hG).ne'
  have h2 : ∀ i ∈ (univ : Finset (Fin nR)), ContDiffAt ℝ n (fun z : Co nL nR × ℝ =>
      |D.ρ i| / 2 * (2 * (((oP D z - z.1.2.2 i) / oG D z + D.η) / 2) ^ D.p)) z := by
    intro i _
    have hb : 0 < ((oP D z - z.1.2.2 i) / oG D z + D.η) / 2 := by
      have e : (oP D z - z.1.2.2 i) / oG D z + D.η =
          (oP D z - z.1.2.2 i + D.η * oG D z) / oG D z := by
        field_simp
      rw [e]
      exact half_pos (div_pos (hR i) hG)
    exact contDiffAt_const.mul (contDiffAt_const.mul
      ((((((contDiff_oP D).sub (contDiff_VR i)).contDiffAt).div hG' hG.ne').add
        contDiffAt_const).div_const 2 |>.rpow_const_of_ne hb.ne'))
  have h3 : ∀ j ∈ (univ : Finset (Fin nL)), ContDiffAt ℝ n (fun z : Co nL nR × ℝ =>
      |D.l j| / 2 * (1 + D.θ) *
        (((1 - (z.1.2.1 j - oM D z) / oG D z) / (1 + D.θ)) ^ D.p)) z := by
    intro j _
    have hb : 0 < (1 - (z.1.2.1 j - oM D z) / oG D z) / (1 + D.θ) := by
      have e : 1 - (z.1.2.1 j - oM D z) / oG D z = (oP D z - z.1.2.1 j) / oG D z := by
        rw [oG]
        rw [oG] at hG
        field_simp
        ring
      rw [e]
      exact div_pos (div_pos (hL j) hG) (by linarith)
    exact contDiffAt_const.mul
      ((((contDiffAt_const.sub ((((contDiff_VL j).sub (contDiff_oM D)).contDiffAt).div hG'
        hG.ne')).div_const (1 + D.θ))).rpow_const_of_ne hb.ne')
  have h4 : ContDiffAt ℝ n (fun z => D.k * Real.log (oG D z)) z :=
    contDiffAt_const.mul (hG'.log hG.ne')
  exact ((h1.add (ContDiffAt.sum h2)).sub (ContDiffAt.sum h3)).add h4

theorem contDiffOn_obs (hθ : 0 < D.θ) : ContDiffOn ℝ 3 (obs D) (obsRegion D) :=
  fun _ hz => (contDiffAt_obs D hθ hz).contDiffWithinAt

end Smooth

end IGBlueprint.Lib.N2_6
