import IGBlueprint.Lib.N2_6Drift
import IGBlueprint.Lib.N2_6Gen

/-!
# Node 10.5: the weighted power test for a killing right total

IG.tex 4335-4347. Scale `b = 1`; the right extreme `V₊` is the outer right force process, the left
extreme `V₋` the image of the seed `0⁻`, so every left mark is outside `[V₋, V₊]`. With
`N = V₊ - W`, `M = W - V₋`, `G = N + M`, `x = N/G` and the right offsets of node 2.6, put
`Y = x^p + Σ_i (|ρ_i|/2)·2((δ_i/G + η)/2)^p + a` and test with `Φ = G^ε Y`.

* `abel_ge`: summation by parts. If every superlevel sum of the weights is at least `t ≤ 0`, then
  `Σ l_j a_j ≥ t · A` for values `0 ≤ a_j ≤ A`.
* `effLeft_ge`: the effective left weight `o = Σ_j l_j M/D_j` (the left drift is `o/M`) lies above
  the least left cumulative, so `o ≥ q/2 - 2` on a protected side (`q ≤ 4`).
* `wdrift_le`: for `Σ ρ ≤ -2` and `o ≥ q/2 - 2` the main drift of `x^p` is at most
  `-(qp(1-p)/2)/(NM)`, the right offsets absorb their corrections (`N2_6.right_term_le`), and the
  weight `G^ε` adds `ε Y · 2/(NM)`, absorbed for small `ε`. So `Φ` has nonpositive drift.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_5

/-! ### Summation by parts -/

/-- **Summation by parts**: superlevel sums at least `t ≤ 0` give `Σ l_j a_j ≥ t A`. -/
theorem abel_ge {ι : Type*} [DecidableEq ι] (l : ι → ℝ) {t : ℝ} (ht : t ≤ 0) :
    ∀ (n : ℕ) (S : Finset ι), S.card = n → ∀ (a : ι → ℝ) (A : ℝ), 0 ≤ A →
      (∀ j ∈ S, 0 ≤ a j) → (∀ j ∈ S, a j ≤ A) →
      (∀ s : ℝ, 0 < s → t ≤ ∑ j ∈ S.filter (fun j => s ≤ a j), l j) →
      t * A ≤ ∑ j ∈ S, l j * a j := by
  intro n
  induction n with
  | zero =>
    intro S hS a A hA _ _ _
    rw [Finset.card_eq_zero.1 hS, Finset.sum_empty]
    nlinarith
  | succ n ih =>
    intro S hS a A hA ha0 haA hcum
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨m, hm, hmin⟩ := S.exists_min_image a hne
    set b : ι → ℝ := fun j => a j - a m with hb
    have hsplit : ∑ j ∈ S, l j * a j = a m * ∑ j ∈ S, l j + ∑ j ∈ S.erase m, l j * b j := by
      have h1 : ∑ j ∈ S, l j * a j = ∑ j ∈ S, (a m * l j + l j * b j) :=
        Finset.sum_congr rfl fun j _ => by simp only [hb]; ring
      rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.add_sum_erase S (fun j => l j * b j) hm]
      simp [hb]
    -- the bottom layer
    have hbot : a m * t ≤ a m * ∑ j ∈ S, l j := by
      rcases (ha0 m hm).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · refine mul_le_mul_of_nonneg_left ?_ hpos.le
        have h := hcum (a m) hpos
        rwa [Finset.filter_true_of_mem fun j hj => hmin j hj] at h
    -- the rest, by induction
    have hcard : (S.erase m).card = n := by rw [Finset.card_erase_of_mem hm]; omega
    have hrest := ih (S.erase m) hcard b (A - a m) (by linarith [haA m hm])
      (fun j hj => by simp only [hb]; linarith [hmin j (Finset.mem_of_mem_erase hj)])
      (fun j hj => by simp only [hb]; linarith [haA j (Finset.mem_of_mem_erase hj)])
      (fun s hs => by
        have e : (S.erase m).filter (fun j => s ≤ b j) =
            S.filter (fun j => a m + s ≤ a j) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_erase, hb]
          constructor
          · rintro ⟨⟨-, hj⟩, h⟩; exact ⟨hj, by linarith⟩
          · rintro ⟨hj, h⟩
            exact ⟨⟨fun e => by subst e; linarith, hj⟩, by linarith⟩
        rw [e]
        exact hcum _ (by linarith [ha0 m hm]))
    rw [hsplit]
    nlinarith

/-- **The effective left weight** `o = Σ_j l_j M/D_j` is at least `t ≤ 0` when every sum of the
weights of the marks within some distance is at least `t`. -/
theorem effLeft_ge {ι : Type*} [Fintype ι] (l D : ι → ℝ) {t M : ℝ} (ht : t ≤ 0) (hM : 0 < M)
    (hD : ∀ j, M ≤ D j)
    (hcum : ∀ r : ℝ, t ≤ ∑ j ∈ Finset.univ.filter (fun j => D j ≤ r), l j) :
    t ≤ ∑ j, l j * (M / D j) := by
  classical
  have hDp : ∀ j, 0 < D j := fun j => hM.trans_le (hD j)
  have h := abel_ge l ht _ Finset.univ rfl (fun j => M / D j) 1 zero_le_one
    (fun j _ => (div_pos hM (hDp j)).le)
    (fun j _ => (div_le_one (hDp j)).2 (hD j))
    (fun s hs => by
      have e : Finset.univ.filter (fun j => s ≤ M / D j) =
          Finset.univ.filter (fun j => D j ≤ M / s) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [le_div_iff₀ (hDp j), le_div_iff₀ hs, mul_comm]
      rw [e]
      exact hcum _)
  simpa using h

/-! ### The drift of the weighted test -/

/-- **The weighted test has nonpositive drift** (free variables). `SL = Σ_j l_j/D_j` is the
left drift of the driver; `M · SL ≥ q/2 - 2` is `effLeft_ge`. -/
theorem wdrift_le {ιR : Type*} [Fintype ιR] {q p η ε a N M G x SL : ℝ} (ρ DR eR : ιR → ℝ)
    (hq : 0 < q) (hp : 0 < p) (hp1 : p < 1) (hη : 0 < η) (hη1 : η ≤ 1) (hN : 0 < N)
    (hM : 0 < M) (hc : ∑ i, ρ i ≤ -2) (ho : q / 2 - 2 ≤ M * SL) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hεY : ε * (1 + ∑ i, |ρ i| + a) * 4 ≤ q * p * (1 - p))
    (hGe : G = N + M) (hxe : x = N / G) (heR : ∀ i, eR i = (N - DR i) / G) (hηx : η ≤ x)
    (hDR : ∀ i, 0 < DR i) (hDRN : ∀ i, DR i ≤ N) :
    p * x ^ (p - 1) * (((2 + ∑ i, ρ i) / N - 2 / M) / G) - p * x ^ (p - 1) / G * SL +
        q / 2 * (p * (p - 1) * x ^ (p - 2)) / G ^ 2 +
      ∑ i, p * x ^ (p - 1) * (ρ i * (1 / DR i - 1 / N) / G) +
      ∑ i, |ρ i| / 2 * (p * ((eR i + η) / 2) ^ (p - 1) *
        ((2 / N - 2 / DR i) / G - eR i * (2 / N + 2 / M) / G)) +
      ε * (x ^ p + ∑ i, |ρ i| / 2 * (2 * ((eR i + η) / 2) ^ p) + a) * (2 / (N * M)) ≤ 0 := by
  subst hGe hxe
  simp only [heR]
  set c := ∑ i, ρ i with hcdef
  set o := M * SL with hodef
  have hG : 0 < N + M := add_pos hN hM
  have hx0 : 0 < N / (N + M) := div_pos hN hG
  have hx1 : N / (N + M) ≤ 1 := (div_le_one hG).2 (by linarith)
  have hy : 1 ≤ (N / (N + M)) ^ (p - 1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx0 hx1 (by linarith)
  have hNM : 0 < N * M := mul_pos hN hM
  have hG' : 0 ≤ 2 / N + 2 / M := by positivity
  -- the main part, with the effective left weight
  have hSL : p * (N / (N + M)) ^ (p - 1) * (((2 + c) / N - 2 / M) / (N + M)) -
      p * (N / (N + M)) ^ (p - 1) / (N + M) * SL =
      p * (N / (N + M)) ^ (p - 1) * (((2 + c) / N - (2 + o) / M) / (N + M)) := by
    rw [hodef]
    field_simp
    ring
  have hjac := N2_6.jacobi_drift (c := c) (o := o) (p := p) hq.ne' hN hM
  set br := (1 - 2 * (2 + c) / q - p) * (1 - N / (N + M)) + 2 * (2 + o) / q * (N / (N + M))
    with hbrdef
  have hA : 1 - p ≤ 1 - 2 * (2 + c) / q - p := by
    have : 2 * (2 + c) / q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hq.le
    linarith
  have hB : 1 ≤ 2 * (2 + o) / q := by
    rw [le_div_iff₀ hq]
    linarith
  have hbr : 1 - p ≤ br := by
    nlinarith [mul_le_mul_of_nonneg_right hA (sub_nonneg.2 hx1),
      mul_le_mul_of_nonneg_right hB hx0.le]
  have hyb : 1 - p ≤ (N / (N + M)) ^ (p - 1) * br := by
    nlinarith [mul_nonneg (sub_nonneg.2 hy) (le_trans (by linarith : (0 : ℝ) ≤ 1 - p) hbr)]
  -- the right offsets
  have E2 : ∑ i, p * (N / (N + M)) ^ (p - 1) * (ρ i * (1 / DR i - 1 / N) / (N + M)) +
      ∑ i, |ρ i| / 2 * (p * (((N - DR i) / (N + M) + η) / 2) ^ (p - 1) *
        ((2 / N - 2 / DR i) / (N + M) - (N - DR i) / (N + M) * (2 / N + 2 / M) / (N + M))) ≤
        0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun i _ => ?_
    have h := N2_6.right_term_le (ρ := ρ i) hp hp1.le hη hG (hDR i) (hDRN i) hηx hG'
    linear_combination h
  -- the weight
  have hYb : (N / (N + M)) ^ p + ∑ i, |ρ i| / 2 * (2 * (((N - DR i) / (N + M) + η) / 2) ^ p) +
      a ≤ 1 + ∑ i, |ρ i| + a := by
    have h1 : (N / (N + M)) ^ p ≤ 1 := Real.rpow_le_one hx0.le hx1 hp.le
    have h2 : ∑ i, |ρ i| / 2 * (2 * (((N - DR i) / (N + M) + η) / 2) ^ p) ≤ ∑ i, |ρ i| := by
      refine Finset.sum_le_sum fun i _ => ?_
      have he0 : 0 ≤ (N - DR i) / (N + M) := div_nonneg (by linarith [hDRN i]) hG.le
      have he1 : (N - DR i) / (N + M) ≤ N / (N + M) :=
        div_le_div_of_nonneg_right (by linarith [hDR i]) hG.le
      have hb1 : ((N - DR i) / (N + M) + η) / 2 ≤ 1 := by linarith
      have hb0 : 0 ≤ ((N - DR i) / (N + M) + η) / 2 := by linarith
      have := Real.rpow_le_one hb0 hb1 hp.le
      nlinarith [abs_nonneg (ρ i)]
    linarith
  have hY0 : 0 ≤ (N / (N + M)) ^ p +
      ∑ i, |ρ i| / 2 * (2 * (((N - DR i) / (N + M) + η) / 2) ^ p) + a := by
    have h1 : 0 ≤ (N / (N + M)) ^ p := Real.rpow_nonneg hx0.le _
    have h2 : 0 ≤ ∑ i, |ρ i| / 2 * (2 * (((N - DR i) / (N + M) + η) / 2) ^ p) :=
      Finset.sum_nonneg fun i _ => by
        have : 0 ≤ ((N - DR i) / (N + M) + η) / 2 := by
          have := div_nonneg (by linarith [hDRN i] : (0 : ℝ) ≤ N - DR i) hG.le
          linarith
        have := Real.rpow_nonneg this p
        positivity
    linarith
  have E3 : ε * ((N / (N + M)) ^ p +
      ∑ i, |ρ i| / 2 * (2 * (((N - DR i) / (N + M) + η) / 2) ^ p) + a) * (2 / (N * M)) ≤
      q * p * (1 - p) / 4 * (2 / (N * M)) := by
    have h1 := mul_le_mul_of_nonneg_left hYb hε
    have h2 : 0 ≤ 2 / (N * M) := by positivity
    have h3 : ε * (1 + ∑ i, |ρ i| + a) ≤ q * p * (1 - p) / 4 := by linarith
    exact mul_le_mul_of_nonneg_right (h1.trans h3) h2
  have E4 : -(q * p / (2 * (N * M))) * ((N / (N + M)) ^ (p - 1) * br) +
      q * p * (1 - p) / 4 * (2 / (N * M)) ≤ 0 := by
    have e : -(q * p / (2 * (N * M))) * ((N / (N + M)) ^ (p - 1) * br) +
        q * p * (1 - p) / 4 * (2 / (N * M)) =
        q * p / (2 * (N * M)) * ((1 - p) - (N / (N + M)) ^ (p - 1) * br) := by
      field_simp
      ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  linear_combination hSL + hjac + E2 + E3 + E4

/-! ### Derivatives along lines -/

section Lines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E × ℝ → ℝ} {z : E × ℝ}

theorem hasDerivAt_line (hF : DifferentiableAt ℝ F z) (v : E) :
    HasDerivAt (fun t : ℝ => F (z.1 + t • v, z.2)) (InteractingSLE.Ito.partialFst F z v) 0 := by
  have hline : HasDerivAt (fun t : ℝ => ((z.1 + t • v, z.2) : E × ℝ)) ((v, 0) : E × ℝ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => z.1 + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z.1
    exact h1.prodMk (hasDerivAt_const 0 z.2)
  have h := (show HasFDerivAt F (fderiv ℝ F z) (z.1 + (0 : ℝ) • v, z.2) by
    simpa using hF.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hline
  rw [InteractingSLE.Ito.partialFst_apply]
  simpa [Function.comp_def] using h

theorem hasDerivAt_vert (hF : DifferentiableAt ℝ F z) :
    HasDerivAt (fun y : ℝ => F (z.1, y)) (InteractingSLE.Ito.partialSnd F z) z.2 := by
  have hline : HasDerivAt (fun y : ℝ => ((z.1, y) : E × ℝ)) ((0, 1) : E × ℝ) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  exact (show HasFDerivAt F (fderiv ℝ F z) (z.1, z.2) from hF.hasFDerivAt).comp_hasDerivAt
    z.2 hline

theorem hasDerivAt_partialSnd (hF : ContDiffAt ℝ 2 F z) :
    HasDerivAt (fun y : ℝ => InteractingSLE.Ito.partialSnd F (z.1, y))
      (InteractingSLE.Ito.partialSndSnd F z) z.2 := by
  have hF1 : ContDiffAt ℝ 1 (fderiv ℝ F) z := hF.fderiv_right (by norm_num)
  have hD : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) z) (z.1, z.2) :=
    (hF1.differentiableAt (by norm_num)).hasFDerivAt
  have hline : HasDerivAt (fun y : ℝ => ((z.1, y) : E × ℝ)) ((0, 1) : E × ℝ) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  have hc := (hD.comp_hasDerivAt z.2 hline).clm_apply (hasDerivAt_const z.2 ((0, 1) : E × ℝ))
  simp only [Function.comp_def, map_zero, add_zero] at hc
  exact hc

end Lines

/-! ### The generator of the weighted test -/

section Weighted

open N2_6

variable {nL nR : ℕ} (D : ObsData nL nR)

/-- **The weighted test** `G^ε (obs + a)`. -/
def wobs (ε a : ℝ) (z : Co nL nR × ℝ) : ℝ := oG D z ^ ε * (obs D z + a)

theorem contDiffAt_wobs {ε a : ℝ} (hθ : 0 < D.θ) {z : Co nL nR × ℝ} (hz : z ∈ obsRegion D) :
    ContDiffAt ℝ 2 (wobs D ε a) z :=
  ((contDiff_oG D).contDiffAt.rpow_const_of_ne hz.1.ne').mul
    ((contDiffAt_obs D hθ hz).add contDiffAt_const)

/-- **The generator of the weighted test.** -/
theorem itoGen_wobs {ε a : ℝ} (hθ : 0 < D.θ) {z : Co nL nR × ℝ} (hz : z ∈ obsRegion D)
    (v : Co nL nR) :
    InteractingSLE.Ito.itoGen (wobs D ε a) z v =
      oG D z ^ ε * InteractingSLE.Ito.itoGen (obs D) z v +
        ε * oG D z ^ (ε - 1) * (v.2.2 D.iP - v.2.1 D.jM) * (obs D z + a) := by
  have hdiff : DifferentiableAt ℝ (obs D) z :=
    (contDiffAt_obs D hθ (n := 1) hz).differentiableAt one_ne_zero
  -- the first-order part
  have hFst : InteractingSLE.Ito.partialFst (wobs D ε a) z v =
      oG D z ^ ε * InteractingSLE.Ito.partialFst (obs D) z v +
        ε * oG D z ^ (ε - 1) * (v.2.2 D.iP - v.2.1 D.jM) * (obs D z + a) := by
    refine InteractingSLE.Ito.partialFst_eq_of_hasDerivAt
      ((contDiffAt_wobs D hθ hz).differentiableAt (by norm_num)) ?_
    have hOG := N2_6.line_coord (z := z) (v := v) (oG D) (oG D z) (v.2.2 D.iP - v.2.1 D.jM)
      (fun t => by
        simp only [oG, oP, oM, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring)
    have hG := hOG.rpow_const (p := ε)
      (Or.inl (by simp only [zero_smul, add_zero, Prod.mk.eta]; exact hz.1.ne'))
    have hO := (hasDerivAt_line hdiff v).add_const a
    have h := hG.mul hO
    refine h.congr_deriv ?_
    simp only [zero_smul, add_zero, Prod.mk.eta]
    ring
  -- the second-order part
  have hSnd : InteractingSLE.Ito.partialSndSnd (wobs D ε a) z =
      oG D z ^ ε * InteractingSLE.Ito.partialSndSnd (obs D) z := by
    refine InteractingSLE.Ito.partialSndSnd_eq_of_hasDerivAt (contDiffAt_wobs D hθ hz)
      (g := fun y => oG D z ^ ε * InteractingSLE.Ito.partialSnd (obs D) (z.1, y)) ?_
      ((hasDerivAt_partialSnd (contDiffAt_obs D hθ hz)).const_mul _)
    have hopen : ∀ᶠ y in nhds z.2, ((z.1, y) : Co nL nR × ℝ) ∈ obsRegion D := by
      have hc : Continuous fun y : ℝ => ((z.1, y) : Co nL nR × ℝ) :=
        continuous_const.prodMk continuous_id
      exact hc.continuousAt.preimage_mem_nhds ((isOpen_obsRegion D).mem_nhds hz)
    filter_upwards [hopen] with y hy
    have hd1 : DifferentiableAt ℝ (obs D) (z.1, y) :=
      (contDiffAt_obs D hθ (n := 1) hy).differentiableAt one_ne_zero
    refine InteractingSLE.Ito.partialSnd_eq_of_hasDerivAt
      ((contDiffAt_wobs D hθ hy).differentiableAt (by norm_num)) ?_
    exact ((hasDerivAt_vert hd1).add_const a).const_mul (oG D z ^ ε)
  unfold InteractingSLE.Ito.itoGen
  rw [hFst, hSnd]
  ring

/-- The time density of the coordinates with left weights `lL` (the actual ones: in the test the
left offset weights `D.l` are zero). -/
def lamA (lL : Fin nL → ℝ) (z : Co nL nR × ℝ) : Co nL nR :=
  (∑ j, lL j / (oW D z - z.1.2.1 j) + ∑ i, D.ρ i / (oW D z - z.1.2.2 i),
    fun j => 2 / (z.1.2.1 j - oW D z), fun i => 2 / (z.1.2.2 i - oW D z))

/-- **The weighted test has nonpositive generator** at a state with the right marks inside
`(W, V₊]`, for a killing right total and an effective left weight at least `q/2 - 2`. -/
theorem itoGen_wobs_le {ε a : ℝ} (lL : Fin nL → ℝ) (hl0 : D.l = 0) (hk0 : D.k = 0)
    (hq : 0 < D.q) (hp : 0 < D.p) (hp1 : D.p < 1) (hη : 0 < D.η) (hη1 : D.η ≤ 1)
    (hθ : 0 < D.θ) (hc : ∑ i, D.ρ i ≤ -2) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hεY : ε * (1 + ∑ i, |D.ρ i| + a) * 4 ≤ D.q * D.p * (1 - D.p))
    {z : Co nL nR × ℝ} (hz : z ∈ obsRegion D) (hMW : oM D z < oW D z)
    (hηx : D.η ≤ oN D z / oG D z) (hR : ∀ i, oW D z < z.1.2.2 i ∧ z.1.2.2 i ≤ oP D z)
    (ho : D.q / 2 - 2 ≤ (oW D z - oM D z) * ∑ j, lL j / (oW D z - z.1.2.1 j)) :
    InteractingSLE.Ito.itoGen (wobs D ε a) z (lamA D lL z) ≤ 0 := by
  have hNp : 0 < oP D z - oW D z := hz.2.1
  have hGp : 0 < oP D z - oM D z := hz.1
  have hMp : 0 < oW D z - oM D z := sub_pos.2 hMW
  have hN0 := hNp.ne'
  have hG0 := hGp.ne'
  have hM0 := hMp.ne'
  have hd := wdrift_le (q := D.q) (p := D.p) (η := D.η) (ε := ε) (a := a)
    (N := oP D z - oW D z) (M := oW D z - oM D z) (G := oP D z - oM D z)
    (x := (oP D z - oW D z) / (oP D z - oM D z))
    (SL := ∑ j, lL j / (oW D z - z.1.2.1 j)) D.ρ (fun i => z.1.2.2 i - oW D z)
    (fun i => (oP D z - z.1.2.2 i) / (oP D z - oM D z)) hq hp hp1 hη hη1 hNp hMp hc ho ha hε
    hεY (by ring) rfl (fun i => by ring) hηx (fun i => sub_pos.2 (hR i).1)
    (fun i => by linarith [(hR i).2])
  have hPd : z.1.2.2 D.iP = oP D z := rfl
  have hMd : z.1.2.1 D.jM = oM D z := rfl
  have hRterm : ∀ i, dR D z (lamA D lL z) i =
      |D.ρ i| / 2 * (D.p * (((oP D z - z.1.2.2 i) / (oP D z - oM D z) + D.η) / 2) ^ (D.p - 1) *
        ((2 / (oP D z - oW D z) - 2 / (z.1.2.2 i - oW D z)) / (oP D z - oM D z) -
          (oP D z - z.1.2.2 i) / (oP D z - oM D z) *
            (2 / (oP D z - oW D z) + 2 / (oW D z - oM D z)) / (oP D z - oM D z))) := by
    intro i
    simp only [dR, lamA, hPd, hMd]
    linear_combination N2_6.alg_right (r := D.ρ i) (p := D.p)
      (B := (((oP D z - z.1.2.2 i) / (oP D z - oM D z) + D.η) / 2) ^ (D.p - 1))
      (P := oP D z) (W := oW D z) (M0 := oM D z) (R := z.1.2.2 i) hN0 hM0 hG0
      (sub_pos.2 (hR i).1).ne'
  have hLterm : ∀ j, dL D z (lamA D lL z) j = 0 := fun j => by simp [dL, hl0]
  have hv1R : ∑ i, D.ρ i / (oW D z - z.1.2.2 i) = -∑ i, D.ρ i / (z.1.2.2 i - oW D z) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show oW D z - z.1.2.2 i = -(z.1.2.2 i - oW D z) by ring, div_neg]
  have hv1 : (lamA D lL z).1 = ∑ j, lL j / (oW D z - z.1.2.1 j) -
      ∑ i, D.ρ i / (z.1.2.2 i - oW D z) := by
    show ∑ j, lL j / (oW D z - z.1.2.1 j) + ∑ i, D.ρ i / (oW D z - z.1.2.2 i) = _
    rw [hv1R]
    ring
  have hvP : (lamA D lL z).2.2 D.iP = 2 / (oP D z - oW D z) := rfl
  have hvM : (lamA D lL z).2.1 D.jM = 2 / (oM D z - oW D z) := rfl
  have hRsum : ∑ i, D.p * ((oP D z - oW D z) / (oP D z - oM D z)) ^ (D.p - 1) *
      (D.ρ i * (1 / (z.1.2.2 i - oW D z) - 1 / (oP D z - oW D z)) / (oP D z - oM D z)) =
      D.p * ((oP D z - oW D z) / (oP D z - oM D z)) ^ (D.p - 1) / (oP D z - oM D z) *
          ∑ i, D.ρ i / (z.1.2.2 i - oW D z) -
        D.p * ((oP D z - oW D z) / (oP D z - oM D z)) ^ (D.p - 1) /
          ((oP D z - oM D z) * (oP D z - oW D z)) * ∑ i, D.ρ i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [div_eq_mul_inv, mul_inv]; ring
  have hobs : obs D z = ((oP D z - oW D z) / (oP D z - oM D z)) ^ D.p +
      ∑ i, |D.ρ i| / 2 * (2 * (((oP D z - z.1.2.2 i) / (oP D z - oM D z) + D.η) / 2) ^ D.p) := by
    simp [obs, hl0, hk0, oN, oG]
  have hw : (2 / (oP D z - oW D z) - 2 / (oM D z - oW D z)) / (oP D z - oM D z) =
      2 / ((oP D z - oW D z) * (oW D z - oM D z)) := by
    have hM' : oM D z - oW D z ≠ 0 := fun h => hM0 (by linarith)
    field_simp
    ring
  have key : InteractingSLE.Ito.itoGen (obs D) z (lamA D lL z) +
      ε * (((lamA D lL z).2.2 D.iP - (lamA D lL z).2.1 D.jM) / oG D z) * (obs D z + a) =
      D.p * ((oP D z - oW D z) / (oP D z - oM D z)) ^ (D.p - 1) *
          (((2 + ∑ i, D.ρ i) / (oP D z - oW D z) - 2 / (oW D z - oM D z)) /
            (oP D z - oM D z)) -
        D.p * ((oP D z - oW D z) / (oP D z - oM D z)) ^ (D.p - 1) / (oP D z - oM D z) *
          ∑ j, lL j / (oW D z - z.1.2.1 j) +
        D.q / 2 * (D.p * (D.p - 1) * ((oP D z - oW D z) / (oP D z - oM D z)) ^ (D.p - 2)) /
          (oP D z - oM D z) ^ 2 +
      ∑ i, D.p * ((oP D z - oW D z) / (oP D z - oM D z)) ^ (D.p - 1) *
        (D.ρ i * (1 / (z.1.2.2 i - oW D z) - 1 / (oP D z - oW D z)) / (oP D z - oM D z)) +
      ∑ i, |D.ρ i| / 2 * (D.p * (((oP D z - z.1.2.2 i) / (oP D z - oM D z) + D.η) / 2) ^
        (D.p - 1) * ((2 / (oP D z - oW D z) - 2 / (z.1.2.2 i - oW D z)) / (oP D z - oM D z) -
          (oP D z - z.1.2.2 i) / (oP D z - oM D z) *
            (2 / (oP D z - oW D z) + 2 / (oW D z - oM D z)) / (oP D z - oM D z))) +
      ε * (((oP D z - oW D z) / (oP D z - oM D z)) ^ D.p +
        ∑ i, |D.ρ i| / 2 * (2 * (((oP D z - z.1.2.2 i) / (oP D z - oM D z) + D.η) / 2) ^ D.p) +
          a) * (2 / ((oP D z - oW D z) * (oW D z - oM D z))) := by
    unfold InteractingSLE.Ito.itoGen
    rw [partialFst_obs D hθ hz, partialSndSnd_obs D hq.le hθ hz,
      Finset.sum_congr rfl (fun i _ => hRterm i), Finset.sum_congr rfl (fun j _ => hLterm j),
      Finset.sum_const_zero, hv1, hvP, hvM, hk0, hobs,
      show oN D z = oP D z - oW D z from rfl, show oG D z = oP D z - oM D z from rfl, ← hw]
    linear_combination N2_6.alg_main (p := D.p)
      (Y := ((oP D z - oW D z) / (oP D z - oM D z)) ^ (D.p - 1)) (P := oP D z) (W := oW D z)
      (M0 := oM D z) (SL := ∑ j, lL j / (oW D z - z.1.2.1 j))
      (SR := ∑ i, D.ρ i / (z.1.2.2 i - oW D z)) (cR := ∑ i, D.ρ i) (cL := 0)
      hN0 hM0 hG0 - hRsum
  rw [itoGen_wobs D hθ hz, Real.rpow_sub_one hz.1.ne']
  have e : oG D z ^ ε * InteractingSLE.Ito.itoGen (obs D) z (lamA D lL z) +
      ε * (oG D z ^ ε / oG D z) * ((lamA D lL z).2.2 D.iP - (lamA D lL z).2.1 D.jM) *
        (obs D z + a) =
      oG D z ^ ε * (InteractingSLE.Ito.itoGen (obs D) z (lamA D lL z) +
        ε * (((lamA D lL z).2.2 D.iP - (lamA D lL z).2.1 D.jM) / oG D z) * (obs D z + a)) := by
    ring
  rw [e, key]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hz.1.le _) hd

end Weighted

end IGBlueprint.Lib.N10_5
