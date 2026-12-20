/-
Copyright (c) 2026 InteractingSLE contributors. All rights reserved.
Adapted from InteractingSLE.Spec.Supplement.G12LowObs to the
decreasing barrier in the nonpositive terminal drift regime.
-/
import IGBlueprint.Lib.N4_3Barrier
import InteractingSLE.Spec.Supplement.G12LowObs

set_option autoImplicit false
noncomputable section
open InteractingSLE InteractingSLE.Supp7 InteractingSLE.Supp7.G12Low
namespace IGBlueprint.Lib.N4_3

open Set Filter Topology Finset Real
open scoped NNReal
open G12 (GCoord gDriftLin gDriftLin₀ g12Dens offY onY rhoY)

variable {nL nR : ℕ}

def freshObs (κ : ℝ) (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (k j₀ : Fin nR)
    (α : ℝ) (p : GCoord nL nR × ℝ) : ℝ :=
  barrier α (log (lowO κ xL xR ρL ρR k p) - log (lowE k j₀ p))
variable (κ : ℝ) (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (k j₀ : Fin nR)
  (α : ℝ)

theorem contDiffOn_freshObs {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (freshObs κ xL xR ρL ρR k j₀ α) (lowRegion κ xL xR ρL ρR k j₀) := by
  have h1 : ContDiffOn ℝ n (fun p => log (lowO κ xL xR ρL ρR k p) - log (lowE k j₀ p))
      (lowRegion κ xL xR ρL ρR k j₀) :=
    ((contDiff_lowO κ xL xR ρL ρR k).contDiffOn.log fun p hp => hp.1.ne').sub
      ((contDiff_lowE k j₀).contDiffOn.log fun p hp => hp.2.ne')
  exact (smooth_barrier α).comp_contDiffOn h1

theorem contDiffAt_freshObs {n : WithTop ℕ∞} {p : GCoord nL nR × ℝ} (hp : p ∈ lowRegion κ xL xR ρL ρR k j₀) :
    ContDiffAt ℝ n (freshObs κ xL xR ρL ρR k j₀ α) p :=
  (contDiffOn_freshObs κ xL xR ρL ρR k j₀ α).contDiffAt ((isOpen_lowRegion κ xL xR ρL ρR k j₀).mem_nhds hp)

theorem partialFst_freshObs {p : GCoord nL nR × ℝ} (hp : p ∈ lowRegion κ xL xR ρL ρR k j₀) (v : GCoord nL nR) :
    Ito.partialFst (freshObs κ xL xR ρL ρR k j₀ α) p v =
      slope α (log (lowO κ xL xR ρL ρR k p) - log (lowE k j₀ p)) *
        ((v.2.1 k - gDriftLin₀ ρL ρR v) / lowO κ xL xR ρL ρR k p - (v.2.1 j₀ - v.2.1 k) / lowE k j₀ p) := by
  have hd : DifferentiableAt ℝ (freshObs κ xL xR ρL ρR k j₀ α) p :=
    (contDiffAt_freshObs κ xL xR ρL ρR k j₀ α (n := 1) hp).differentiableAt (by norm_num)
  refine Ito.partialFst_eq_of_hasDerivAt hd ?_
  set o := lowO κ xL xR ρL ρR k p
  set e := lowE k j₀ p
  have hline : (fun t : ℝ => freshObs κ xL xR ρL ρR k j₀ α (p.1 + t • v, p.2)) = fun t =>
      barrier α (log (o + t * (v.2.1 k - gDriftLin₀ ρL ρR v)) - log (e + t * (v.2.1 j₀ - v.2.1 k))) := by
    funext t
    simp only [freshObs, lowO, lowE, o, e, gDriftLin_add_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 2
    · congr 1; ring
    · congr 1; ring
  rw [hline]
  set d := v.2.1 k - gDriftLin₀ ρL ρR v
  set d' := v.2.1 j₀ - v.2.1 k
  have hin : HasDerivAt (fun t : ℝ => log (o + t * d) - log (e + t * d')) (d / o - d' / e) 0 :=
    (G12.hasDerivAt_log_add_mul hp.1.ne').sub (G12.hasDerivAt_log_add_mul hp.2.ne')
  have h := (barrier_deriv α (log (o + 0 * d) - log (e + 0 * d'))).comp 0 hin
  simp only [zero_mul, add_zero] at h
  exact h

theorem hasDerivAt_freshObs_snd {p : GCoord nL nR × ℝ} (hp : p ∈ lowRegion κ xL xR ρL ρR k j₀) :
    HasDerivAt (fun y : ℝ => freshObs κ xL xR ρL ρR k j₀ α (p.1, y))
      (slope α (log (lowO κ xL xR ρL ρR k p) - log (lowE k j₀ p)) *
        (-Real.sqrt κ / lowO κ xL xR ρL ρR k p)) p.2 := by
  have h1 : HasDerivAt (fun y : ℝ => lowO κ xL xR ρL ρR k (p.1, y)) (-(Real.sqrt κ * 1)) p.2 := by
    exact (((hasDerivAt_id' p.2).const_mul (Real.sqrt κ)).add_const (gDriftLin xL xR ρL ρR p.1)).const_sub
      (p.1.2.1 k)
  have h2 : HasDerivAt (fun y : ℝ => log (lowO κ xL xR ρL ρR k (p.1, y)) - log (lowE k j₀ (p.1, y)))
      (-(Real.sqrt κ * 1) / lowO κ xL xR ρL ρR k p) p.2 := by
    have := (h1.log (by simpa using hp.1.ne')).sub_const (log (lowE k j₀ p))
    simpa only [lowE] using this
  have h := (barrier_deriv α _).comp p.2 h2
  refine h.congr_deriv ?_
  simp only [mul_one, neg_div]

theorem partialSnd_freshObs {p : GCoord nL nR × ℝ} (hp : p ∈ lowRegion κ xL xR ρL ρR k j₀) :
    Ito.partialSnd (freshObs κ xL xR ρL ρR k j₀ α) p =
      slope α (log (lowO κ xL xR ρL ρR k p) - log (lowE k j₀ p)) *
        (-Real.sqrt κ / lowO κ xL xR ρL ρR k p) :=
  Ito.partialSnd_eq_of_hasDerivAt ((contDiffAt_freshObs κ xL xR ρL ρR k j₀ α (n := 1) hp).differentiableAt
    (by norm_num)) (hasDerivAt_freshObs_snd κ xL xR ρL ρR k j₀ α hp)

theorem partialSndSnd_freshObs (hκ : 0 ≤ κ) {p : GCoord nL nR × ℝ} (hp : p ∈ lowRegion κ xL xR ρL ρR k j₀) :
    Ito.partialSndSnd (freshObs κ xL xR ρL ρR k j₀ α) p =
      κ * (curvature α (log (lowO κ xL xR ρL ρR k p) - log (lowE k j₀ p)) -
        slope α (log (lowO κ xL xR ρL ρR k p) - log (lowE k j₀ p))) / lowO κ xL xR ρL ρR k p ^ 2 := by
  set c := p.1.2.1 k - gDriftLin xL xR ρL ρR p.1 with hc
  set e := lowE k j₀ p with he
  have hline : ContinuousAt (fun y : ℝ => ((p.1, y) : GCoord nL nR × ℝ)) p.2 :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hev : ∀ᶠ y in 𝓝 p.2, ((p.1, y) : GCoord nL nR × ℝ) ∈ lowRegion κ xL xR ρL ρR k j₀ :=
    hline.eventually ((isOpen_lowRegion κ xL xR ρL ρR k j₀).mem_nhds (by simpa using hp))
  have ho : ∀ y : ℝ, lowO κ xL xR ρL ρR k (p.1, y) = c - Real.sqrt κ * y := fun y => by
    simp only [lowO, hc]; ring
  have heq : ∀ y : ℝ, lowE k j₀ (p.1, y) = e := fun y => rfl
  set g : ℝ → ℝ := fun y => slope α (log (c - Real.sqrt κ * y) - log e) *
    (-Real.sqrt κ / (c - Real.sqrt κ * y)) with hg
  have hop : lowO κ xL xR ρL ρR k p = c - Real.sqrt κ * p.2 := by rw [← ho]
  have hne : c - Real.sqrt κ * p.2 ≠ 0 := by rw [← hop]; exact hp.1.ne'
  refine Ito.partialSndSnd_eq_of_hasDerivAt (contDiffAt_freshObs κ xL xR ρL ρR k j₀ α hp) (g := g)
    (hev.mono fun y hy => ?_) ?_
  · rw [partialSnd_freshObs κ xL xR ρL ρR k j₀ α hy, ho, heq]
  · have h1 : HasDerivAt (fun y : ℝ => c - Real.sqrt κ * y) (-(Real.sqrt κ * 1)) p.2 :=
      ((hasDerivAt_id p.2).const_mul (Real.sqrt κ)).const_sub c
    have hY : HasDerivAt (fun y : ℝ => log (c - Real.sqrt κ * y) - log e)
        (-(Real.sqrt κ * 1) / (c - Real.sqrt κ * p.2)) p.2 := (h1.log hne).sub_const _
    have hA := (slope_deriv α _).comp p.2 hY
    have hB : HasDerivAt (fun y : ℝ => -Real.sqrt κ / (c - Real.sqrt κ * y))
        (-(-(-(Real.sqrt κ * 1)) / (c - Real.sqrt κ * p.2) ^ 2) * Real.sqrt κ) p.2 := by
      have := (h1.inv hne).const_mul (-Real.sqrt κ)
      refine this.congr_deriv ?_
      ring
    have h := hA.mul hB
    refine h.congr_deriv ?_
    rw [hop]
    have hs : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ
    simp only [Function.comp_apply]
    field_simp
    rw [hs]
    ring

theorem itoGen_freshObs (hκ : 0 ≤ κ) {p : GCoord nL nR × ℝ} (hp : p ∈ lowRegion κ xL xR ρL ρR k j₀)
    (v : GCoord nL nR) :
    Ito.itoGen (freshObs κ xL xR ρL ρR k j₀ α) p v =
      slope α (log (lowO κ xL xR ρL ρR k p) - log (lowE k j₀ p)) *
        ((v.2.1 k - gDriftLin₀ ρL ρR v) / lowO κ xL xR ρL ρR k p - (v.2.1 j₀ - v.2.1 k) / lowE k j₀ p) +
      1 / 2 * (κ * (curvature α (log (lowO κ xL xR ρL ρR k p) - log (lowE k j₀ p)) -
        slope α (log (lowO κ xL xR ρL ρR k p) - log (lowE k j₀ p))) / lowO κ xL xR ρL ρR k p ^ 2) := by
  rw [Ito.itoGen, partialFst_freshObs κ xL xR ρL ρR k j₀ α hp,
    partialSndSnd_freshObs κ xL xR ρL ρR k j₀ α hκ hp]

theorem itoGen_freshObs_dens (hκ : 0 ≤ κ) (S : ℝ) {vL : Fin nL → ℝ} {vR : Fin nR → ℝ} {T b w : ℝ}
    (hw : w = Real.sqrt κ * b + gDriftLin xL xR ρL ρR (vL, vR, T)) (ho : 0 < vR k - w)
    (he : 0 < vR j₀ - vR k) (hgrp : ∀ j, xR j = xR j₀ → vR j = vR j₀) :
    Ito.itoGen (freshObs κ xL xR ρL ρR k j₀ α) ((vL, vR, T), b) (g12Dens j₀ w vL vR) =
      generator κ (lowBm κ S) (lowBp κ S (rhoY xR ρR j₀)) α (log (vR k - w) - log (vR j₀ - vR k)) /
          (vR k - w) ^ 2 -
        slope α (log (vR k - w) - log (vR j₀ - vR k)) *
          ((∑ i, ρL i / (w - vL i)) + ∑ j, (ρR j - lowRefW xR ρR k j₀ S j) / (w - vR j)) / (vR k - w) := by
  have hO : lowO κ xL xR ρL ρR k ((vL, vR, T), b) = vR k - w := by simp only [lowO, hw]
  have hE : lowE k j₀ (((vL, vR, T), b) : GCoord nL nR × ℝ) = vR j₀ - vR k := rfl
  have hp : (((vL, vR, T), b) : GCoord nL nR × ℝ) ∈ lowRegion κ xL xR ρL ρR k j₀ := by
    refine ⟨?_, ?_⟩
    · rw [hO]; exact ho
    · rw [hE]; exact he
  rw [itoGen_freshObs κ xL xR ρL ρR k j₀ α hκ hp, hO, hE, gDriftLin₀_g12Dens]
  have hsub : ∑ j, (ρR j - lowRefW xR ρR k j₀ S j) / (w - vR j) =
      (∑ j, ρR j / (w - vR j)) - (S / (w - vR k) + rhoY xR ρR j₀ / (w - vR j₀)) := by
    rw [← sum_lowRefW_div xR ρR k j₀ S hgrp, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => sub_div _ _ _
  rw [hsub]
  simp only [g12Dens]
  have ho' : vR k - w ≠ 0 := ho.ne'
  have he' : vR j₀ - vR k ≠ 0 := he.ne'
  have hu' : vR j₀ - w ≠ 0 := by linarith
  have hwk : w - vR k ≠ 0 := by linarith
  have hwj : w - vR j₀ ≠ 0 := by linarith
  have hexp : exp (-(log (vR k - w) - log (vR j₀ - vR k))) = (vR j₀ - vR k) / (vR k - w) := by
    rw [neg_sub, exp_sub, exp_log he, exp_log ho]
  unfold generator lowDrift lowBm lowBp
  rw [hexp]
  have hd : 1 + (vR j₀ - vR k) / (vR k - w) ≠ 0 := by
    have : 0 < (vR j₀ - vR k) / (vR k - w) := div_pos he ho
    linarith
  field_simp
  ring

theorem budget_le_itoGen_freshObs (hκ : 0 < κ) {S : ℝ} (hS : lowBm κ S < 0) (hbp : lowBp κ S (rhoY xR ρR j₀) ≤ 0)
    {vL : Fin nL → ℝ} {vR : Fin nR → ℝ} {T b w : ℝ}
    (hw : w = Real.sqrt κ * b + gDriftLin xL xR ρL ρR (vL, vR, T)) (ho : 0 < vR k - w)
    (he : 0 < vR j₀ - vR k) (hgrp : ∀ j, xR j = xR j₀ → vR j = vR j₀) :
    (4 * (vR j₀ - vR k) / ((vR j₀ - w) ^ 2 * (vR k - w)) + 4 * (vR j₀ - vR k) / (vR j₀ - w) ^ 3) /
          (2 * cost κ (lowBm κ S)) -
        ((∑ i, ρL i / (w - vL i)) + ∑ j, (ρR j - lowRefW xR ρR k j₀ S j) / (w - vR j)) ^ 2 / κ ≤
      Ito.itoGen (freshObs κ xL xR ρL ρR k j₀ (rate κ (lowBm κ S))) ((vL, vR, T), b) (g12Dens j₀ w vL vR) := by
  set bm := lowBm κ S with hbmdef
  set bp := lowBp κ S (rhoY xR ρR j₀) with hbpdef
  have hbm : bm < 0 := hS
  set α := rate κ bm
  rw [itoGen_freshObs_dens κ xL xR ρL ρR k j₀ α hκ.le S hw ho he hgrp]
  set o := vR k - w with hodef
  set e := vR j₀ - vR k with hedef
  have hu : vR j₀ - w = o + e := by rw [hodef, hedef]; ring
  rw [hu]
  set D := (∑ i, ρL i / (w - vL i)) + ∑ j, (ρR j - lowRefW xR ρR k j₀ S j) / (w - vR j)
  have h1 := generator_energy hκ hbm hbp (log o - log e) ho D
  have h2 := budget_le_generator hκ hbm hbp ho he
  have hc3 : 0 < cost κ bm := cost_pos hκ hbm
  set G := generator κ bm bp α (log o - log e)
  have h3 : (4 * e / ((o + e) ^ 2 * o) + 4 * e / (o + e) ^ 3) / (2 * cost κ bm) ≤ G / (2 * o ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2' : 4 * e / ((o + e) ^ 2 * o) + 4 * e / (o + e) ^ 3 ≤ cost κ bm * (G / o ^ 2) := h2
    have : cost κ bm * (G / o ^ 2) * (2 * o ^ 2) = G * (2 * cost κ bm) := by
      field_simp
    nlinarith [mul_le_mul_of_nonneg_right h2' (show (0 : ℝ) ≤ 2 * o ^ 2 by positivity)]
  linarith

end IGBlueprint.Lib.N4_3
