import IGBlueprint.Lib.N2_6Gen

/-!
# Node 9.4, both terminal totals at most `-2`: the two-sided test function

The test function is `c₁ x^p + c₂ (1-x)^p`: `c₁` times the observable of node 2.6
plus `c₂` times the observable of the mirrored data. This file computes the
generator of one observable, the mirror coordinates, the sign of the main drift
and the generator of the sum.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Finset
open InteractingSLE.Ito (itoGen partialFst partialSndSnd)

namespace IGBlueprint.Lib.N9_4

open IGBlueprint.Lib.N2_6

variable {nL nR : ℕ}

/-! ### One observable -/

/-- The drift of `x ^ p` from the two outer marks. -/
def mainDrift (D : ObsData nL nR) (z : Co nL nR × ℝ) : ℝ :=
  D.p * (oN D z / oG D z) ^ (D.p - 1) *
      (((2 + ∑ i, D.ρ i) / oN D z - (2 + ∑ j, D.l j) / (oW D z - oM D z)) / oG D z) +
    D.q / 2 * (D.p * (D.p - 1) * (oN D z / oG D z) ^ (D.p - 2)) / oG D z ^ 2

/-- The generator of the observable as the main drift, the corrections of the marks
and the logarithmic term. -/
theorem itoGen_obs_eq (D : ObsData nL nR) (hq : 0 < D.q) (hθ : 0 < D.θ)
    {z : Co nL nR × ℝ} (hz : z ∈ obsRegion D) (hMW : oM D z < oW D z)
    (hR : ∀ i, oW D z < z.1.2.2 i) (hL : ∀ j, z.1.2.1 j < oW D z) :
    itoGen (obs D) z (N2_6.lam D z) = mainDrift D z +
      (∑ i, D.p * (oN D z / oG D z) ^ (D.p - 1) *
          (D.ρ i * (1 / (z.1.2.2 i - oW D z) - 1 / oN D z) / oG D z)) +
      (∑ j, -(D.p * (oN D z / oG D z) ^ (D.p - 1) *
          (D.l j * (1 / (oW D z - z.1.2.1 j) - 1 / (oW D z - oM D z)) / oG D z))) +
      (∑ i, |D.ρ i| / 2 * (D.p * (((oP D z - z.1.2.2 i) / oG D z + D.η) / 2) ^ (D.p - 1) *
        ((2 / oN D z - 2 / (z.1.2.2 i - oW D z)) / oG D z -
          (oP D z - z.1.2.2 i) / oG D z *
            (2 / oN D z + 2 / (oW D z - oM D z)) / oG D z))) +
      (∑ j, |D.l j| / 2 * (D.p * ((1 - (z.1.2.1 j - oM D z) / oG D z) / (1 + D.θ)) ^ (D.p - 1) *
        ((2 / (oW D z - oM D z) - 2 / (oW D z - z.1.2.1 j)) / oG D z -
          (z.1.2.1 j - oM D z) / oG D z *
            (2 / oN D z + 2 / (oW D z - oM D z)) / oG D z))) +
      D.k * (2 / (oN D z * (oW D z - oM D z))) := by
  have hNp : 0 < oP D z - oW D z := hz.2.1
  have hGp : 0 < oP D z - oM D z := hz.1
  have hMp : 0 < oW D z - oM D z := sub_pos.2 hMW
  have hN0 := hNp.ne'
  have hG0 := hGp.ne'
  have hM0 := hMp.ne'
  unfold mainDrift
  rw [show oN D z = oP D z - oW D z from rfl, show oG D z = oP D z - oM D z from rfl]
  -- the offset terms
  have hPd : z.1.2.2 D.iP = oP D z := rfl
  have hMd : z.1.2.1 D.jM = oM D z := rfl
  have hRterm : ∀ i, dR D z (N2_6.lam D z) i =
      |D.ρ i| / 2 * (D.p * (((oP D z - z.1.2.2 i) / (oP D z - oM D z) + D.η) / 2) ^ (D.p - 1) *
        ((2 / (oP D z - oW D z) - 2 / (z.1.2.2 i - oW D z)) / (oP D z - oM D z) -
          (oP D z - z.1.2.2 i) / (oP D z - oM D z) *
            (2 / (oP D z - oW D z) + 2 / (oW D z - oM D z)) / (oP D z - oM D z))) := by
    intro i
    simp only [dR, N2_6.lam, hPd, hMd]
    linear_combination alg_right (r := D.ρ i) (p := D.p)
      (B := (((oP D z - z.1.2.2 i) / (oP D z - oM D z) + D.η) / 2) ^ (D.p - 1))
      (P := oP D z) (W := oW D z) (M0 := oM D z) (R := z.1.2.2 i) hN0 hM0 hG0
      (sub_pos.2 (hR i)).ne'
  have hLterm : ∀ j, dL D z (N2_6.lam D z) j =
      -(|D.l j| / 2 * (D.p * ((1 - (z.1.2.1 j - oM D z) / (oP D z - oM D z)) / (1 + D.θ)) ^
        (D.p - 1) * ((2 / (oW D z - oM D z) - 2 / (oW D z - z.1.2.1 j)) / (oP D z - oM D z) -
          (z.1.2.1 j - oM D z) / (oP D z - oM D z) *
            (2 / (oP D z - oW D z) + 2 / (oW D z - oM D z)) / (oP D z - oM D z)))) := by
    intro j
    simp only [dL, N2_6.lam, hPd, hMd]
    linear_combination alg_left (l := D.l j) (p := D.p) (θ := D.θ)
      (C := ((1 - (z.1.2.1 j - oM D z) / (oP D z - oM D z)) / (1 + D.θ)) ^ (D.p - 1))
      (P := oP D z) (W := oW D z) (M0 := oM D z) (L := z.1.2.1 j) hN0 hM0 hG0
      (sub_pos.2 (hL j)).ne' (by linarith)
  -- the main part
  have hv1R : ∑ i, D.ρ i / (oW D z - z.1.2.2 i) = -∑ i, D.ρ i / (z.1.2.2 i - oW D z) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show oW D z - z.1.2.2 i = -(z.1.2.2 i - oW D z) by ring, div_neg]
  have hv1 : (N2_6.lam D z).1 = ∑ j, D.l j / (oW D z - z.1.2.1 j) -
      ∑ i, D.ρ i / (z.1.2.2 i - oW D z) := by
    show ∑ j, D.l j / (oW D z - z.1.2.1 j) + ∑ i, D.ρ i / (oW D z - z.1.2.2 i) = _
    rw [hv1R]
    ring
  have hvP : (N2_6.lam D z).2.2 D.iP = 2 / (oP D z - oW D z) := rfl
  have hvM : (N2_6.lam D z).2.1 D.jM = 2 / (oM D z - oW D z) := rfl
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
    Finset.sum_neg_distrib, hv1, hvP, hvM,
    show oN D z = oP D z - oW D z from rfl, show oG D z = oP D z - oM D z from rfl]
  linear_combination alg_main (p := D.p)
      (Y := ((oP D z - oW D z) / (oP D z - oM D z)) ^ (D.p - 1)) (P := oP D z) (W := oW D z)
      (M0 := oM D z) (SL := ∑ j, D.l j / (oW D z - z.1.2.1 j))
      (SR := ∑ i, D.ρ i / (z.1.2.2 i - oW D z)) (cR := ∑ i, D.ρ i) (cL := ∑ j, D.l j)
      hN0 hM0 hG0 - hRsum - hLsum + alg_k (k := D.k) hN0 hM0 hG0

/-- The corrections of the marks use at most `q p m / 4` of the reserve. -/
theorem itoGen_obs_le_main (D : ObsData nL nR) {m : ℝ} (hq : 0 < D.q) (hp : 0 < D.p)
    (hp1 : D.p ≤ 1) (hη : 0 < D.η) (hθ : 0 < D.θ) (hm : 0 < m) (hJ : 0 < nL)
    (hθl : ∀ j, 4 * |D.l j| * (nL : ℝ) ≤ D.θ * (D.q * m))
    {z : Co nL nR × ℝ} (hz : z ∈ obsRegion D) (hMW : oM D z < oW D z)
    (hηx : D.η ≤ oN D z / oG D z)
    (hR : ∀ i, oW D z < z.1.2.2 i ∧ z.1.2.2 i ≤ oP D z)
    (hL : ∀ j, z.1.2.1 j < oW D z ∧ oM D z ≤ z.1.2.1 j) :
    itoGen (obs D) z (N2_6.lam D z) ≤ mainDrift D z +
      D.q * D.p / 4 * (oN D z / oG D z) ^ (D.p - 1) * m / (oN D z * (oW D z - oM D z)) +
      D.k * (2 / (oN D z * (oW D z - oM D z))) := by
  have hN : 0 < oN D z := hz.2.1
  have hG : 0 < oG D z := hz.1
  have hM : 0 < oW D z - oM D z := sub_pos.2 hMW
  have hGe : oG D z = oN D z + (oW D z - oM D z) := by
    unfold oG oN
    ring
  rw [itoGen_obs_eq D hq hθ hz hMW (fun i => (hR i).1) fun j => (hL j).1]
  have E2 : ∑ i, D.p * (oN D z / oG D z) ^ (D.p - 1) *
        (D.ρ i * (1 / (z.1.2.2 i - oW D z) - 1 / oN D z) / oG D z) +
      ∑ i, |D.ρ i| / 2 * (D.p * (((oP D z - z.1.2.2 i) / oG D z + D.η) / 2) ^ (D.p - 1) *
        ((2 / oN D z - 2 / (z.1.2.2 i - oW D z)) / oG D z -
          (oP D z - z.1.2.2 i) / oG D z *
            (2 / oN D z + 2 / (oW D z - oM D z)) / oG D z)) ≤ 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun i _ => ?_
    have hD : 0 < z.1.2.2 i - oW D z := sub_pos.2 (hR i).1
    have hDN : z.1.2.2 i - oW D z ≤ oN D z := sub_le_sub_right (hR i).2 _
    have h := right_term_le (ρ := D.ρ i) (G' := 2 / oN D z + 2 / (oW D z - oM D z)) hp hp1 hη
      hG hD hDN hηx (by positivity)
    have e : oN D z - (z.1.2.2 i - oW D z) = oP D z - z.1.2.2 i := by
      unfold oN
      ring
    rwa [e] at h
  have E3 := left_sum_le (N := oN D z) (M := oW D z - oM D z) (br := m) D.l
    (fun j => oW D z - z.1.2.1 j) hq hp hp1 hN hM hθ hm le_rfl
    (by rw [Fintype.card_fin]; exact hJ) (fun j => by rw [Fintype.card_fin]; exact hθl j)
    (fun j => sub_pos.2 (hL j).1) (fun j => sub_le_sub_left (hL j).2 _)
  have e : ∀ j, (1 - (oW D z - oM D z - (oW D z - z.1.2.1 j)) / (oN D z + (oW D z - oM D z))) =
      1 - (z.1.2.1 j - oM D z) / oG D z := by
    intro j
    rw [hGe]
    ring
  have e' : ∀ j, oW D z - oM D z - (oW D z - z.1.2.1 j) = z.1.2.1 j - oM D z := fun j => by ring
  simp only [e, e', ← hGe] at E3
  linarith

/-! ### The mirror -/

/-- The mirror of the coordinates `(Γ, VL, VR)`. -/
def mirCo (nL nR : ℕ) : Co nL nR ≃L[ℝ] Co nR nL :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr
    ((ContinuousLinearEquiv.prodComm ℝ (Fin nL → ℝ) (Fin nR → ℝ)).trans
      (ContinuousLinearEquiv.neg ℝ))

/-- The mirror of a state. -/
def mir (nL nR : ℕ) : (Co nL nR × ℝ) ≃L[ℝ] (Co nR nL × ℝ) :=
  (mirCo nL nR).prodCongr (ContinuousLinearEquiv.neg ℝ)

@[simp] theorem mir_fst (z : Co nL nR × ℝ) : (mir nL nR z).1 = mirCo nL nR z.1 := rfl
@[simp] theorem mir_snd (z : Co nL nR × ℝ) : (mir nL nR z).2 = -z.2 := rfl
@[simp] theorem mirCo_fst (v : Co nL nR) : (mirCo nL nR v).1 = -v.1 := rfl
@[simp] theorem mirCo_left (v : Co nL nR) (i : Fin nR) : (mirCo nL nR v).2.1 i = -v.2.2 i := rfl
@[simp] theorem mirCo_right (v : Co nL nR) (j : Fin nL) : (mirCo nL nR v).2.2 j = -v.2.1 j := rfl

/-- The generator commutes with the mirror. -/
theorem itoGen_comp_mir (f : Co nR nL × ℝ → ℝ) (z : Co nL nR × ℝ) (v : Co nL nR) :
    itoGen (f ∘ mir nL nR) z v = itoGen f (mir nL nR z) (mirCo nL nR v) := by
  set L := mir nL nR with hL
  have h1 : fderiv ℝ (f ∘ L) =
      (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)).symm ∘ (fderiv ℝ f ∘ L) := by
    funext x
    rw [L.comp_right_fderiv]
    rfl
  have h2 : ∀ u w, fderiv ℝ (fderiv ℝ (f ∘ L)) z u w =
      fderiv ℝ (fderiv ℝ f) (L z) (L u) (L w) := by
    intro u w
    rw [h1, (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)).symm.comp_fderiv, L.comp_right_fderiv]
    rfl
  have e1 : L (v, 0) = (mirCo nL nR v, 0) := by
    refine Prod.ext rfl ?_
    show -(0 : ℝ) = 0
    exact neg_zero
  have e2 : L (0, 1) = -((0 : Co nR nL), (1 : ℝ)) := by
    refine Prod.ext ?_ rfl
    show mirCo nL nR 0 = -0
    rw [map_zero, neg_zero]
  unfold InteractingSLE.Ito.itoGen InteractingSLE.Ito.partialSndSnd
  rw [InteractingSLE.Ito.partialFst_apply, InteractingSLE.Ito.partialFst_apply,
    L.comp_right_fderiv, h2, e2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, e1, map_neg,
    ContinuousLinearMap.neg_apply, neg_neg]

/-- The generator is linear where the functions are smooth. -/
theorem itoGen_lin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E × ℝ → ℝ}
    {U : Set (E × ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) (hg : ContDiffOn ℝ 3 g U)
    (a b : ℝ) {z : E × ℝ} (hz : z ∈ U) (v : E) :
    itoGen (fun x => a * f x + b * g x) z v = a * itoGen f z v + b * itoGen g z v := by
  have hfd : ∀ x ∈ U, DifferentiableAt ℝ f x := fun x hx =>
    (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hgd : ∀ x ∈ U, DifferentiableAt ℝ g x := fun x hx =>
    (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have h1 : ∀ x ∈ U, fderiv ℝ (fun y => a * f y + b * g y) x =
      a • fderiv ℝ f x + b • fderiv ℝ g x := fun x hx =>
    (((hfd x hx).hasFDerivAt.const_mul a).add ((hgd x hx).hasFDerivAt.const_mul b)).fderiv
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 2) (by norm_num)).differentiableAt
      (by norm_num)
  have hg2 : DifferentiableAt ℝ (fderiv ℝ g) z :=
    ((hg.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 2) (by norm_num)).differentiableAt
      (by norm_num)
  have h2 : fderiv ℝ (fderiv ℝ fun y => a * f y + b * g y) z =
      a • fderiv ℝ (fderiv ℝ f) z + b • fderiv ℝ (fderiv ℝ g) z := by
    have he : fderiv ℝ (fun y => a * f y + b * g y) =ᶠ[𝓝 z]
        fun x => a • fderiv ℝ f x + b • fderiv ℝ g x :=
      Filter.eventually_of_mem (hU.mem_nhds hz) h1
    rw [he.fderiv_eq]
    exact ((hf2.hasFDerivAt.const_smul a).add (hg2.hasFDerivAt.const_smul b)).fderiv
  unfold InteractingSLE.Ito.itoGen InteractingSLE.Ito.partialSndSnd
  rw [InteractingSLE.Ito.partialFst_apply, InteractingSLE.Ito.partialFst_apply,
    InteractingSLE.Ito.partialFst_apply, h1 z hz, h2]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-! ### The sign of the main drift -/

/-- The main drifts of `c₁ x^p` and `c₂ (1-x)^p` together are below the reserve. -/
theorem two_sided_sign {q p x a b N M G : ℝ} (hq : 0 < q) (hp : 0 < p) (hp1 : p < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx0 : 0 < x) (hx1 : x < 1) (hN : 0 < N) (hM : 0 < M)
    (hG : G = N + M) (hx : x = N / G) :
    let s := (1 - p) / 2
    let X := (a + s) / (a + b + 2 * s)
    let c₁ := X ^ (1 - p)
    let c₂ := (1 - X) ^ (1 - p)
    c₁ * (p * x ^ (p - 1) * ((-(q * a / 2) / N - -(q * b / 2) / M) / G) +
          q / 2 * (p * (p - 1) * x ^ (p - 2)) / G ^ 2) +
      c₂ * (p * (1 - x) ^ (p - 1) * ((-(q * b / 2) / M - -(q * a / 2) / N) / G) +
          q / 2 * (p * (p - 1) * (1 - x) ^ (p - 2)) / G ^ 2) ≤
      -(q * p * s / (2 * (N * M))) * (c₁ * x ^ (p - 1) + c₂ * (1 - x) ^ (p - 1)) := by
  intro s X c₁ c₂
  have hs : 0 < s := by simp only [s]; linarith
  have hden : 0 < a + b + 2 * s := by linarith
  have hX0 : 0 < X := div_pos (by linarith) hden
  have hX1 : X < 1 := (div_lt_one hden).2 (by linarith)
  have h1X : 0 < 1 - X := by linarith
  have h1x : 0 < 1 - x := by linarith
  have hG0 : 0 < G := by rw [hG]; linarith
  have hNx : N = x * G := by rw [hx]; field_simp
  have hMx : M = (1 - x) * G := by
    have : M = G - N := by rw [hG]; ring
    rw [this, hNx]
    ring
  -- the two factors have the same sign
  have hsign : 0 ≤ ((a + s) * (1 - x) - (b + s) * x) *
      (c₁ * x ^ (p - 1) - c₂ * (1 - x) ^ (p - 1)) := by
    have e1 : (a + s) * (1 - x) - (b + s) * x = (a + b + 2 * s) * (X - x) := by
      simp only [X]
      field_simp
      ring
    have e2 : ∀ u v : ℝ, 0 < u → 0 < v → u ^ (1 - p) * v ^ (p - 1) = (v / u) ^ (p - 1) := by
      intro u v hu hv
      rw [Real.div_rpow hv.le hu.le, show (1 - p) = -(p - 1) by ring, Real.rpow_neg hu.le]
      ring
    have e3 : c₁ * x ^ (p - 1) = (x / X) ^ (p - 1) := e2 X x hX0 hx0
    have e4 : c₂ * (1 - x) ^ (p - 1) = ((1 - x) / (1 - X)) ^ (p - 1) := e2 _ _ h1X h1x
    rw [e1, e3, e4]
    have hp' : p - 1 ≤ 0 := by linarith
    rcases le_total x X with h | h
    · have h1 : 1 ≤ (x / X) ^ (p - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
        (div_pos hx0 hX0) ((div_le_one hX0).2 h) hp'
      have h2 : ((1 - x) / (1 - X)) ^ (p - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div h1X).2 (by linarith)) hp'
      exact mul_nonneg (mul_nonneg hden.le (by linarith)) (by linarith)
    · have h1 : (x / X) ^ (p - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div hX0).2 h) hp'
      have h2 : 1 ≤ ((1 - x) / (1 - X)) ^ (p - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
        (div_pos h1x h1X) ((div_le_one h1X).2 (by linarith)) hp'
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos hden.le (by linarith)) (by linarith)
  have hr : ∀ u : ℝ, 0 < u → u ^ (p - 2) = u ^ (p - 1) / u := fun u hu => by
    rw [show p - 2 = (p - 1) - 1 by ring, Real.rpow_sub_one hu.ne']
  have key : c₁ * (p * x ^ (p - 1) * ((-(q * a / 2) / N - -(q * b / 2) / M) / G) +
          q / 2 * (p * (p - 1) * x ^ (p - 2)) / G ^ 2) +
      c₂ * (p * (1 - x) ^ (p - 1) * ((-(q * b / 2) / M - -(q * a / 2) / N) / G) +
          q / 2 * (p * (p - 1) * (1 - x) ^ (p - 2)) / G ^ 2) =
      -(q * p / (2 * (N * M))) *
        (((a + s) * (1 - x) - (b + s) * x) * (c₁ * x ^ (p - 1) - c₂ * (1 - x) ^ (p - 1)) +
          s * (c₁ * x ^ (p - 1) + c₂ * (1 - x) ^ (p - 1))) := by
    rw [hr x hx0, hr _ h1x]
    generalize x ^ (p - 1) = y
    generalize (1 - x) ^ (p - 1) = y'
    rw [hNx, hMx]
    have := hx0.ne'
    have := h1x.ne'
    have := hG0.ne'
    simp only [s]
    field_simp
    ring
  rw [key]
  have hc : 0 ≤ q * p / (2 * (N * M)) := by positivity
  have h := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (a := s *
    (c₁ * x ^ (p - 1) + c₂ * (1 - x) ^ (p - 1))) hsign) hc
  have e : -(q * p * s / (2 * (N * M))) * (c₁ * x ^ (p - 1) + c₂ * (1 - x) ^ (p - 1)) =
      -(q * p / (2 * (N * M)) * (s * (c₁ * x ^ (p - 1) + c₂ * (1 - x) ^ (p - 1)))) := by ring
  rw [e, neg_mul]
  exact neg_le_neg h

end IGBlueprint.Lib.N9_4
