import IGBlueprint.Lib.SemimartItoE

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace IGBlueprint.Lib.Semimart

/-! # Brackets of Itô processes: one step

For `U = itoProc F`, `V = itoProc G` the bracket density is
`brGen F G x α = ∑ᵢⱼ αᵢⱼ ∂ᵢF(x) ∂ⱼG(x)`. On one cell, `ΔU = DF(X_p) ΔM + E_F` with
`|E_F| ≤ 2c₂‖ΔM‖² + c₄ Δ` (`ItoData.abs_dU_sub_le`), hence
`|ΔU ΔV − DF ΔM · DG ΔM| ≤ c₅ d² ∑ᵢ |ΔMⁱ|³ + 2 C c₄ Δ ‖ΔM‖ + 2 c₄² Δ²`
(`ItoData.abs_prod_err_le`). -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The bracket density of `F(X)` and `G(X)`. -/
def brGen (F G : (ι → ℝ) → ℝ) (x : ι → ℝ) (α : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, α i j * (D1 F x i * D1 G x j)

theorem abs_taylor1_le {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) {C : ℝ} (hC : 0 ≤ C)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hLip : ∀ x y, ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ ≤ C * ‖x - y‖)
    (x w : ι → ℝ) :
    |F (x + w) - F x - fderiv ℝ F x w| ≤ (1 / 2) * C * ‖w‖ ^ 2 + C * ‖w‖ ^ 3 := by
  have hT := QuantumZipper.Dynkin.taylor2_bound hF hC hLip x w
  rw [QuantumZipper.Dynkin.iteratedFDeriv_two_vec] at hT
  have hB : |fderiv ℝ (fderiv ℝ F) x w w| ≤ C * ‖w‖ ^ 2 := by
    have h1 := abs_bilin_le (fderiv ℝ (fderiv ℝ F) x) w w
    have h2 : ‖fderiv ℝ (fderiv ℝ F) x‖ * ‖w‖ * ‖w‖ ≤ C * ‖w‖ * ‖w‖ := by
      have := hD2 x
      gcongr
    nlinarith
  have h2 : |(1 / 2) * fderiv ℝ (fderiv ℝ F) x w w| ≤ (1 / 2) * (C * ‖w‖ ^ 2) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left hB (by norm_num)
  have e : F (x + w) - F x - fderiv ℝ F x w =
      (F (x + w) - F x - fderiv ℝ F x w - (1 / 2) * fderiv ℝ (fderiv ℝ F) x w w) +
        (1 / 2) * fderiv ℝ (fderiv ℝ F) x w w := by ring
  rw [e]
  calc _ ≤ |F (x + w) - F x - fderiv ℝ F x w - (1 / 2) * fderiv ℝ (fderiv ℝ F) x w w| +
        |(1 / 2) * fderiv ℝ (fderiv ℝ F) x w w| := abs_add_le _ _
    _ ≤ C * ‖w‖ ^ 3 + (1 / 2) * (C * ‖w‖ ^ 2) := add_le_add hT h2
    _ = _ := by ring

theorem abs_fderiv_apply_le {F : (ι → ℝ) → ℝ} {C : ℝ} (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C)
    (x m : ι → ℝ) : |fderiv ℝ F x m| ≤ C * ‖m‖ := by
  have := (fderiv ℝ F x).le_opNorm m
  rw [Real.norm_eq_abs] at this
  exact this.trans (mul_le_mul_of_nonneg_right (hD1 x) (norm_nonneg _))

theorem fderiv_mul_fderiv (F G : (ι → ℝ) → ℝ) (x m : ι → ℝ) :
    fderiv ℝ F x m * fderiv ℝ G x m = ∑ i, ∑ j, (D1 F x i * D1 G x j) * (m i * m j) := by
  rw [clm_apply_eq_sum (fderiv ℝ F x), clm_apply_eq_sum (fderiv ℝ G x), Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [D1]
  ring

/-- An elementary bound for products of perturbed linear terms. -/
theorem abs_prod_sub_le {LF LG EF EG B q E : ℝ} (hLF : |LF| ≤ B * q) (hLG : |LG| ≤ B * q)
    (hEF : |EF| ≤ E) (hEG : |EG| ≤ E) :
    |(LF + EF) * (LG + EG) - LF * LG| ≤ 2 * B * q * E + E ^ 2 := by
  have e : (LF + EF) * (LG + EG) - LF * LG = LF * EG + EF * LG + EF * EG := by ring
  rw [e]
  have h1 : |LF * EG| ≤ B * q * E := by
    rw [abs_mul]; exact mul_le_mul hLF hEG (abs_nonneg _) ((abs_nonneg _).trans hLF)
  have h2 : |EF * LG| ≤ B * q * E := by
    rw [abs_mul, mul_comm]; exact mul_le_mul hLG hEF (abs_nonneg _) ((abs_nonneg _).trans hLG)
  have h3 : |EF * EG| ≤ E ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hEF hEG (abs_nonneg _) ((abs_nonneg _).trans hEF)
  calc _ ≤ |LF * EG + EF * LG| + |EF * EG| := abs_add_le _ _
    _ ≤ |LF * EG| + |EF * LG| + |EF * EG| := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

theorem prod_err_arith {C K c2 c4 qn δ D S E : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hc2 : 0 ≤ c2)
    (hc4 : 0 ≤ c4) (hq0 : 0 ≤ qn) (hqK : qn ≤ 2 * K) (hS : qn ^ 3 ≤ D * S)
    (hE : E = 2 * c2 * qn ^ 2 + c4 * δ) :
    2 * C * qn * E + E ^ 2 ≤
      (4 * C * c2 + 16 * K * c2 ^ 2) * D * S + 2 * C * c4 * (δ * qn) + 2 * c4 ^ 2 * δ ^ 2 := by
  subst hE
  have e1 : 2 * C * qn * (2 * c2 * qn ^ 2 + c4 * δ) =
      4 * C * c2 * qn ^ 3 + 2 * C * c4 * (δ * qn) := by ring
  have e2 : (2 * c2 * qn ^ 2 + c4 * δ) ^ 2 ≤ 8 * c2 ^ 2 * qn ^ 4 + 2 * c4 ^ 2 * δ ^ 2 := by
    nlinarith [sq_nonneg (2 * c2 * qn ^ 2 - c4 * δ)]
  have h4 : qn ^ 4 ≤ 2 * K * qn ^ 3 := by
    have : qn ^ 4 = qn * qn ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hqK (by positivity)
  have e3 : 8 * c2 ^ 2 * qn ^ 4 ≤ 16 * K * c2 ^ 2 * qn ^ 3 := by
    have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 8 * c2 ^ 2)
    linarith
  have e4 : (4 * C * c2 + 16 * K * c2 ^ 2) * qn ^ 3 ≤ (4 * C * c2 + 16 * K * c2 ^ 2) * (D * S) :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  have e5 : (4 * C * c2 + 16 * K * c2 ^ 2) * (D * S) = (4 * C * c2 + 16 * K * c2 ^ 2) * D * S := by
    ring
  linarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

namespace ItoData

variable {X : ℝ≥0 → Ω → ι → ℝ} {M : ι → ℝ≥0 → Ω → ℝ} {b : ι → ℝ → Ω → ℝ}
  {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ} (h : ItoData P 𝓕 X M b a K)
include h

theorem abs_itoProc_le {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) {C : ℝ} (hC : 0 ≤ C)
    (hF0 : ∀ x, |F x| ≤ C) (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C) (r : ℝ≥0) (ω : Ω) :
    |itoProc F X b a r ω| ≤
      C + C * K * (r : ℝ) * ((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2) := by
  unfold itoProc
  have := h.abs_genInt_le hF hC hD1 hD2 (show (0 : ℝ≥0) ≤ r from bot_le) ω
  simp only [NNReal.coe_zero, sub_zero] at this
  exact (abs_sub _ _).trans (add_le_add (hF0 _) this)

theorem itoProc_sub {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) {C : ℝ} (hC : 0 ≤ C)
    (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (p q : ℝ≥0) (ω : Ω) :
    itoProc F X b a q ω - itoProc F X b a p ω =
      F (X q ω) - F (X p ω) - genInt F X b a p q ω := by
  rw [← h.genInt_sub hF hC hD1 hD2 p q ω]
  unfold itoProc
  ring

/-- **The increment of an Itô process is linear in `ΔM` up to a small error.** -/
theorem abs_dU_sub_le {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) {C : ℝ} (hC : 0 ≤ C)
    (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hLip : ∀ x y, ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ ≤ C * ‖x - y‖)
    {p q : ℝ≥0} (hpq : p ≤ q) {T : ℝ} (hT : (q : ℝ) - p ≤ T) (ω : Ω) :
    |(itoProc F X b a q ω - itoProc F X b a p ω) -
        fderiv ℝ F (X p ω) (Mv M q ω - Mv M p ω)| ≤
      2 * ((1 / 2) * C + C * (2 * K + K * T)) * ‖Mv M q ω - Mv M p ω‖ ^ 2 +
      (2 * ((1 / 2) * C + C * (2 * K + K * T)) * K ^ 2 * T +
        C * K * (1 + (Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2)) * ((q : ℝ) - p) := by
  have hK := h.K_nonneg
  have hδ : 0 ≤ (q : ℝ) - p := sub_nonneg.2 (NNReal.coe_le_coe.2 hpq)
  have hT0 : 0 ≤ T := hδ.trans hT
  rw [h.itoProc_sub hF hC hD1 hD2 p q ω, h.X_succ p q ω]
  set m := Mv M q ω - Mv M p ω with hm
  set d := Dv b q ω - Dv b p ω with hd
  set δ := (q : ℝ) - p with hδdef
  have hdδ : ‖d‖ ≤ K * δ := h.norm_Dv_sub_le hpq ω
  have hmK : ‖m‖ ≤ 2 * K := h.norm_Mv_sub_le p q ω
  have hw : ‖m + d‖ ≤ 2 * K + K * T :=
    (norm_add_le m d).trans (add_le_add hmK (hdδ.trans (mul_le_mul_of_nonneg_left hT hK)))
  have htay := abs_taylor1_le hF hC hD2 hLip (X p ω) (m + d)
  have hcube : C * ‖m + d‖ ^ 3 ≤ C * (2 * K + K * T) * ‖m + d‖ ^ 2 := by
    have : ‖m + d‖ ^ 3 = ‖m + d‖ * ‖m + d‖ ^ 2 := by ring
    rw [this, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC) (sq_nonneg _)
  have hsq : ‖m + d‖ ^ 2 ≤ 2 * ‖m‖ ^ 2 + 2 * (K ^ 2 * T * δ) := by
    have h1 : ‖m + d‖ ^ 2 ≤ (‖m‖ + ‖d‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le m d) 2
    have h2 : ‖d‖ ^ 2 ≤ K ^ 2 * T * δ := by
      have : ‖d‖ ^ 2 ≤ (K * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdδ 2
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg K) hδ) (sub_nonneg.2 hT)]
    nlinarith [sq_nonneg (‖m‖ - ‖d‖)]
  have hlin : |fderiv ℝ F (X p ω) d| ≤ C * (K * δ) :=
    (abs_fderiv_apply_le hD1 _ d).trans (mul_le_mul_of_nonneg_left hdδ hC)
  have hgen : |genInt F X b a p q ω| ≤
      C * K * δ * ((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2) :=
    h.abs_genInt_le hF hC hD1 hD2 hpq ω
  have e : F (X p ω + (m + d)) - F (X p ω) - genInt F X b a p q ω - fderiv ℝ F (X p ω) m =
      (F (X p ω + (m + d)) - F (X p ω) - fderiv ℝ F (X p ω) (m + d)) +
        fderiv ℝ F (X p ω) d - genInt F X b a p q ω := by
    rw [map_add]; ring
  rw [e]
  have hc2 : 0 ≤ (1 / 2) * C + C * (2 * K + K * T) := by positivity
  calc _ ≤ |F (X p ω + (m + d)) - F (X p ω) - fderiv ℝ F (X p ω) (m + d)| +
        |fderiv ℝ F (X p ω) d| + |genInt F X b a p q ω| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ ((1 / 2) * C + C * (2 * K + K * T)) * ‖m + d‖ ^ 2 + C * (K * δ) +
        C * K * δ * ((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2) := by
        have : (1 / 2) * C * ‖m + d‖ ^ 2 + C * ‖m + d‖ ^ 3 ≤
            ((1 / 2) * C + C * (2 * K + K * T)) * ‖m + d‖ ^ 2 := by nlinarith
        linarith
    _ ≤ ((1 / 2) * C + C * (2 * K + K * T)) * (2 * ‖m‖ ^ 2 + 2 * (K ^ 2 * T * δ)) +
        C * (K * δ) + C * K * δ * ((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2) := by
        gcongr
    _ = _ := by ring

/-- **One step of the bracket.** -/
theorem abs_prod_err_le {F G : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (hG : ContDiff ℝ 3 G)
    {C : ℝ} (hC : 0 ≤ C)
    (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hLip : ∀ x y, ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ ≤ C * ‖x - y‖)
    (hD1' : ∀ x, ‖fderiv ℝ G x‖ ≤ C) (hD2' : ∀ x, ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ C)
    (hLip' : ∀ x y, ‖iteratedFDeriv ℝ 2 G x - iteratedFDeriv ℝ 2 G y‖ ≤ C * ‖x - y‖)
    {p q : ℝ≥0} (hpq : p ≤ q) {T : ℝ} (hT : (q : ℝ) - p ≤ T) (ω : Ω) :
    let c2 := (1 / 2) * C + C * (2 * K + K * T)
    let c4 := 2 * c2 * K ^ 2 * T + C * K * (1 + (Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2)
    |(itoProc F X b a q ω - itoProc F X b a p ω) * (itoProc G X b a q ω - itoProc G X b a p ω) -
        fderiv ℝ F (X p ω) (Mv M q ω - Mv M p ω) * fderiv ℝ G (X p ω) (Mv M q ω - Mv M p ω)| ≤
      (4 * C * c2 + 16 * K * c2 ^ 2) * (Fintype.card ι : ℝ) ^ 2 *
          ∑ i, |M i q ω - M i p ω| ^ 3 +
        2 * C * c4 * (((q : ℝ) - p) * ‖Mv M q ω - Mv M p ω‖) +
        2 * c4 ^ 2 * ((q : ℝ) - p) ^ 2 := by
  intro c2 c4
  have hK := h.K_nonneg
  have hδ : 0 ≤ (q : ℝ) - p := sub_nonneg.2 (NNReal.coe_le_coe.2 hpq)
  have hT0 : 0 ≤ T := hδ.trans hT
  have hc2 : 0 ≤ c2 := by positivity
  have hc4 : 0 ≤ c4 := by positivity
  have hEF := h.abs_dU_sub_le hF hC hD1 hD2 hLip hpq hT ω
  have hEG := h.abs_dU_sub_le hG hC hD1' hD2' hLip' hpq hT ω
  have key := abs_prod_sub_le (abs_fderiv_apply_le hD1 (X p ω) (Mv M q ω - Mv M p ω))
    (abs_fderiv_apply_le hD1' (X p ω) (Mv M q ω - Mv M p ω)) hEF hEG
  have ecan : ∀ x y : ℝ, x + (y - x) = y := fun x y => by ring
  simp only [ecan] at key
  refine key.trans ?_
  have hcube : ‖Mv M q ω - Mv M p ω‖ ^ 3 ≤
      (Fintype.card ι : ℝ) ^ 2 * ∑ i, |M i q ω - M i p ω| ^ 3 :=
    norm_cube_le (Mv M q ω - Mv M p ω)
  exact prod_err_arith hC hK hc2 hc4 (norm_nonneg (Mv M q ω - Mv M p ω))
    (h.norm_Mv_sub_le p q ω) hcube (δ := (q : ℝ) - p) rfl

end ItoData

end IGBlueprint.Lib.Semimart
