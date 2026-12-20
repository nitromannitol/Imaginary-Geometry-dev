import IGBlueprint.Lib.N10_1Abel
import IGBlueprint.Lib.N10_1Obs
import IGBlueprint.Lib.N6_2Runs

/-!
# Node 10.1: from the marks to the coefficient bounds

IG.tex 3579-3582. On a path of the integrated evolution of an ordered word:

* `coincide_x`: two right marks at the same position have the same image before the lifetime
  (the flow `y ↦ 2/(y - W)` is decreasing on `(W, ∞)`; `BesselDom.eq_of_flow`);
* `vR_mono_x`, `vL_anti_x`: the images are monotone in the position of the mark (the side
  ordering `monotone_vR` along the indices, and `coincide_x` for ties; the left side by
  reflection);
* `q_bound`, `p_bound`: the weighted mark sums with weights `U/(V_i - W)` and `V/(W - VL_j)` are
  bounded through the cumulative sums (`sum_weight_ge`, `sum_weight_le`);
* `q_bound_path`, `p_bound_path`: the same on a path at a time before the lifetime;
* `cq_eq`, `cp_eq`, `cZ_frac`: the coefficients `cq`, `cp` and the ratio `Z/(N+Z)` of the
  observable `phi` in these terms.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_1

/-! ### Weighted sums at one time -/

/-- **The right coefficient** `q = Σ ρ_i U/(V_i - W) ≥ r - C U/(P₂ - W)`. -/
theorem q_bound {n : ℕ} (x ρ V : Fin n → ℝ) {W R P₂ X r m : ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hVx : ∀ i j, x i ≤ x j → V i ≤ V j) (hV0 : ∀ i, x i = 0 → V i = R)
    (hRV : ∀ i, R ≤ V i) (hWR : W < R) (hX : 0 < X) (hP : ∀ i, X ≤ x i → P₂ ≤ V i)
    (hRP : R ≤ P₂)
    (hr : ∀ z, 0 ≤ z → z < X → r ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≤ z), ρ i)
    (hm : ∀ z, X ≤ z → m ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≤ z), ρ i) :
    r - max (r - m) 0 * ((R - W) / (P₂ - W)) ≤ ∑ i, ρ i * ((R - W) / (V i - W)) := by
  have hU : 0 ≤ R - W := by linarith
  have hVW : ∀ i, 0 < V i - W := fun i => by linarith [hRV i]
  refine sum_weight_ge x (fun i => (R - W) / (V i - W)) ρ hx0 ?_ ?_ ?_ ?_ hX ?_ ?_ hr hm
  · intro i j hij
    exact div_le_div_of_nonneg_left hU (hVW i) (by linarith [hVx i j hij])
  · intro i hi
    show (R - W) / (V i - W) = 1
    rw [hV0 i hi]
    exact div_self (by linarith)
  · intro i
    exact div_nonneg hU (hVW i).le
  · intro i
    exact (div_le_one (hVW i)).2 (by linarith [hRV i])
  · exact div_nonneg hU (by linarith)
  · intro i hi
    exact div_le_div_of_nonneg_left hU (by linarith) (by linarith [hP i hi])

/-- **The left coefficient** `p = Σ ρ_j V/(W - VL_j) ≤ B`. -/
theorem p_bound {n : ℕ} (y ρ V : Fin n → ℝ) {W L B : ℝ} (hy0 : ∀ i, 0 ≤ y i)
    (hVy : ∀ i j, y i ≤ y j → V j ≤ V i) (hV0 : ∀ i, y i = 0 → V i = L)
    (hVL : ∀ i, V i ≤ L) (hLW : L < W)
    (hB : ∀ z, 0 ≤ z → ∑ i ∈ Finset.univ.filter (fun i => y i ≤ z), ρ i ≤ B) :
    ∑ i, ρ i * ((W - L) / (W - V i)) ≤ B := by
  have hU : 0 ≤ W - L := by linarith
  have hVW : ∀ i, 0 < W - V i := fun i => by linarith [hVL i]
  refine sum_weight_le y (fun i => (W - L) / (W - V i)) ρ hy0 ?_ ?_ ?_ ?_ hB
  · intro i j hij
    exact div_le_div_of_nonneg_left hU (hVW i) (by linarith [hVy i j hij])
  · intro i hi
    show (W - L) / (W - V i) = 1
    rw [hV0 i hi]
    exact div_self (by linarith)
  · intro i
    exact div_nonneg hU (hVW i).le
  · intro i
    exact (div_le_one (hVW i)).2 (by linarith [hVL i])

/-! ### On a path -/

section Path

variable {a : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
  {ρR : Fin nR → ℝ} {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ}
  {b : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}

/-- Two right marks at the same position have the same image before the lifetime. -/
theorem coincide_x (hp : InteractingSLE.IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ)
    {T : ℝ≥0} (hT : (T : ℝ≥0∞) < ζ) {i j : Fin nR} (hij : i ≤ j) (hx : xR i = xR j) :
    ∀ t : ℝ≥0, t ≤ T → vR j t = vR i t := by
  obtain ⟨-, -, -, -, -, hvc, -, -, hwv, hmono, -, hiR, -, -, hveq, -, hcol, -⟩ := hp
  have hTt : ∀ t : ℝ≥0, t ≤ T → (t : ℝ≥0∞) < ζ := fun t ht =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht) hT
  refine BesselDom.eq_of_flow (x := xR i) (W := w) (N6_2Runs.contOn_Icc (hvc i) hT)
    (N6_2Runs.contOn_Icc (hvc j) hT) (N6_2Runs.int_two_div (hiR T hT i))
    (N6_2Runs.int_two_div (hiR T hT j)) ?_ ?_ ?_ fun t ht => hmono t (hTt t ht) hij
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hcol i)] with s hs hsI
    have hne : w s.toNNReal ≠ vR i s.toNNReal :=
      fun h => hs ⟨hsI.1, N6_2Runs.lt_of_mem hT hsI, h⟩
    exact sub_pos.2 (lt_of_le_of_ne (hwv _ (N6_2Runs.lt_of_mem hT hsI) i) hne)
  · intro t ht
    rw [hveq t (hTt t ht) i]
  · intro t ht
    rw [hveq t (hTt t ht) j, hx]

/-- The right images are monotone in the position of the mark. -/
theorem vR_mono_x (hp : InteractingSLE.IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ)
    (hxo : Monotone xR) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ) {i j : Fin nR} (hx : xR i ≤ xR j) :
    vR i t ≤ vR j t := by
  have hmono := (id hp).2.2.2.2.2.2.2.2.2.1
  rcases lt_or_eq_of_le hx with h | h
  · have hij : i ≤ j := by
      by_contra hc
      exact absurd (hxo (not_le.1 hc).le) (not_le.2 h)
    exact hmono t ht hij
  · rcases le_total i j with hij | hij
    · exact hmono t ht hij
    · exact (coincide_x hp ht hij h.symm t le_rfl).le

/-- The left images are antitone in the distance `-xL` of the mark. -/
theorem vL_anti_x (hp : InteractingSLE.IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ)
    (hxa : Antitone xL) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ) {i j : Fin nL}
    (hx : -xL i ≤ -xL j) : vL j t ≤ vL i t := by
  have h := vR_mono_x hp.reflect (fun c d hcd => by
      simp only [Pi.neg_apply]
      exact neg_le_neg (hxa hcd)) ht (i := i) (j := j) (by
      simp only [Pi.neg_apply]
      exact hx)
  simp only [Pi.neg_apply, neg_le_neg_iff] at h
  exact h

/-- **The right coefficient on a path.** `i0` is a right mark at `0` (image `R`), `i2` a right
mark at `X` (image `P₂`). -/
theorem q_bound_path (hp : InteractingSLE.IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ)
    (hxo : Monotone xR) (hx0 : ∀ i, 0 ≤ xR i) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ)
    {i0 i2 : Fin nR} {X r m : ℝ} (hi0 : xR i0 = 0) (hi2 : xR i2 = X) (hX : 0 < X)
    (hWR : w t < vR i0 t)
    (hr : ∀ z, 0 ≤ z → z < X → r ≤ ∑ i ∈ Finset.univ.filter (fun i => xR i ≤ z), ρR i)
    (hm : ∀ z, X ≤ z → m ≤ ∑ i ∈ Finset.univ.filter (fun i => xR i ≤ z), ρR i) :
    r - max (r - m) 0 * ((vR i0 t - w t) / (vR i2 t - w t)) ≤
      ∑ i, ρR i * ((vR i0 t - w t) / (vR i t - w t)) :=
  q_bound xR ρR (fun i => vR i t) (W := w t) (R := vR i0 t) (P₂ := vR i2 t) (X := X) (r := r)
    (m := m) hx0 (fun i j h => vR_mono_x hp hxo ht h)
    (fun i hi => le_antisymm (vR_mono_x hp hxo ht (le_of_eq (by rw [hi, hi0])))
      (vR_mono_x hp hxo ht (le_of_eq (by rw [hi, hi0]))))
    (fun i => vR_mono_x hp hxo ht (by rw [hi0]; exact hx0 i)) hWR hX
    (fun i hi => vR_mono_x hp hxo ht (by rw [hi2]; exact hi))
    (vR_mono_x hp hxo ht (by rw [hi0, hi2]; exact hX.le)) hr hm

/-- **The left coefficient on a path.** `j0` is a left mark at `0` (image `L`). -/
theorem p_bound_path (hp : InteractingSLE.IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ)
    (hxa : Antitone xL) (hx0 : ∀ j, xL j ≤ 0) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ) {j0 : Fin nL}
    {B : ℝ} (hj0 : xL j0 = 0) (hLW : vL j0 t < w t)
    (hB : ∀ z, 0 ≤ z → ∑ j ∈ Finset.univ.filter (fun j => -xL j ≤ z), ρL j ≤ B) :
    ∑ j, ρL j * ((w t - vL j0 t) / (w t - vL j t)) ≤ B :=
  p_bound (fun j => -xL j) ρL (fun j => vL j t) (W := w t) (L := vL j0 t) (B := B)
    (fun j => by linarith [hx0 j])
    (fun i j h => vL_anti_x hp hxa ht h)
    (fun j hj => le_antisymm (vL_anti_x hp hxa ht (le_of_eq (by rw [hj0]; simpa using hj.symm)))
      (vL_anti_x hp hxa ht (le_of_eq (by rw [hj0]; simpa using hj))))
    (fun j => vL_anti_x hp hxa ht (by rw [hj0, neg_zero]; linarith [hx0 j])) hLW hB

end Path

/-! ### The coefficients of the observable -/

variable {nL nR : ℕ} (K : CapObs nL nR)

theorem cq_eq (z : Pt nL nR) :
    cq K z = ∑ i, K.ρR i * ((cR K z - cW K z) / (z.1.1.2.2 i - cW K z)) := by
  unfold cq SR
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show cW K z - z.1.1.2.2 i = -(z.1.1.2.2 i - cW K z) by ring, div_neg]
  ring

theorem cp_eq (z : Pt nL nR) :
    cp K z = ∑ j, K.ρL j * ((cW K z - cL K z) / (cW K z - z.1.1.2.1 j)) := by
  unfold cp SL
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem cZ_frac {z : Pt nL nR} (hz : z ∈ capRegion K) :
    cZ K z / (cN K z + cZ K z) = (cR K z - cW K z) / (c2 K z - cW K z) := by
  have hH : cH K z ≠ 0 := hz.2.1.ne'
  have hNZ : cN K z + cZ K z = (c2 K z - cW K z) / cH K z := by
    unfold cN cZ
    rw [← add_div]
    congr 1
    ring
  rw [hNZ]
  unfold cZ
  rw [div_div_div_cancel_right₀ hH]

end IGBlueprint.Lib.N10_1
