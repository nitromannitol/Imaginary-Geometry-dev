import IGBlueprint.Lib.ExtMillerWuIto

/-!
# Miller–Wu, boundary dimension: the martingale of a power function
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE InteractingSLE.Ito InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

section det

variable {w T V : ℝ → ℝ} {δ x y t : ℝ}

theorem Reg.V_le (hp : Pth w T V) (hδ : 0 < δ) (hx : 0 < x) (h : Reg w δ x t) {s : ℝ}
    (hs : s ∈ Icc 0 t) : V s ≤ x + 2 * s / δ := by
  have h1 := h.T_lt hp hδ hx hs
  rw [h.eq hp.wc hδ hs, hp.w_eq s hs.1] at h1
  have h2 : ∫ u in (0 : ℝ)..s, 2 / fl w δ x u ≤ ∫ _ in (0 : ℝ)..s, 2 / δ :=
    intervalIntegral.integral_mono_on hs.1 (ii_of_cont (cont_inv hp.wc hδ x) _ _)
      (ii_of_cont continuous_const _ _) fun u _ =>
        div_le_div_of_nonneg_left zero_le_two hδ (le_fl w δ x u)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
  have : s * (2 / δ) = 2 * s / δ := by ring
  linarith

theorem Pth.V_nonneg (hp : Pth w T V) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ V s := by
  rw [hp.V_eq s hs]
  exact intervalIntegral.integral_nonneg hs fun u _ => div_nonneg zero_le_two (hp.Tnn u)

/-- The primitive of a density bounded by `C₁ + C₂ (2/T)`. -/
theorem Pth.int_norm_Lam_le (hp : Pth w T V) (hδ : 0 < δ) (e : Ex) (ρ x y : ℝ) {s : ℝ}
    (hs : 0 ≤ s) : ∫ u in (0 : ℝ)..s, ‖Lam e ρ w T δ x y u‖ ≤
      ((|e.a₁| + |e.a₂| + |e.e₃|) * (2 / (δ * δ)) + 2 / δ) * s +
      ((|e.q| + |e.e₂|) / δ + |ρ| / 2) * V s := by
  refine (intervalIntegral.integral_mono_on hs (hp.ii_Lam hδ e ρ x y hs).norm
    ((ii_of_cont continuous_const _ _).add ((hp.int s hs).const_mul _))
    fun u _ => hp.norm_Lam_le hδ e ρ x y u).trans ?_
  rw [intervalIntegral.integral_add (ii_of_cont continuous_const _ _) ((hp.int s hs).const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hp.V_eq s hs, sub_zero,
    smul_eq_mul, mul_comm s]

/-- The compact set of the localization. -/
def Kset (r δ R : ℝ) : Set (Co × ℝ) :=
  {P | ‖P‖ ≤ R ∧ δ ≤ P.1.2.1 - r * P.2 ∧ δ ≤ P.1.2.2 - r * P.2}

theorem isCompact_Kset (r δ R : ℝ) : IsCompact (Kset r δ R) := by
  have h1 : Continuous fun P : Co × ℝ => P.1.2.1 - r * P.2 := by fun_prop
  have h2 : Continuous fun P : Co × ℝ => P.1.2.2 - r * P.2 := by fun_prop
  have hc : IsClosed (Kset r δ R) := (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_le continuous_const h1).inter (isClosed_le continuous_const h2))
  refine (isCompact_closedBall (0 : Co × ℝ) R).of_isClosed_subset hc fun P hP => ?_
  rw [mem_closedBall_zero_iff]
  exact hP.1

end det

variable {κ ρ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B T V : ℝ≥0 → Ω → ℝ} {δ : ℝ} {N : ℝ≥0} {x y : ℝ} {τ : Ω → ℝ≥0}

/-- The drift of the power function. -/
def dU (κ ρ : ℝ) (e : Ex) (w T : ℝ → ℝ) (δ x y s : ℝ) : ℝ :=
  UU e w T δ x y s * KK κ ρ e (T s) (fl w δ x s) (fl w δ y s)

/-- **The power function minus its drift is a martingale up to the localizing time.** -/
theorem Sys.mart (h : Sys κ ρ P 𝓕 B T V) (hδ : 0 < δ) (hx : 0 < x) (hxy : x < y)
    (hτ : Loc 𝓕 B T V δ N x τ) (e : Ex) :
    Martingale (fun (t : ℝ≥0) ω => UU e (dr T V ω) (rd T ω) δ x y (min t (τ ω) : ℝ≥0) -
      ∫ s in (0 : ℝ)..(min t (τ ω) : ℝ≥0), dU κ ρ e (dr T V ω) (rd T ω) δ x y s) 𝓕 P := by
  set C₁ := (|e.a₁| + |e.a₂| + |e.e₃|) * (2 / (δ * δ)) + 2 / δ with hC₁
  set C₂ := (|e.q| + |e.e₂|) / δ + |ρ| / 2 with hC₂
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  set V₀ := x + 2 * (N : ℝ) / δ with hV₀
  set Kb := C₁ * N + C₂ * V₀ with hKb
  set L0 : Co := (ell0 e x y, x, y) with hL0
  set Λ : ℝ≥0 → Ω → Co := fun t ω => L0 + ∫ s in (0 : ℝ)..t, Lam e ρ (dr T V ω) (rd T ω) δ x y s
    with hΛ
  have hV : ∀ ω (t : ℝ≥0), t ≤ τ ω → rd V ω t ≤ V₀ := fun ω t ht => by
    refine ((hτ.reg ω).V_le (h.pth ω) hδ hx ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩).trans ?_
    have : (t : ℝ) ≤ N := NNReal.coe_le_coe.2 (ht.trans (hτ.le ω))
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this zero_le_two) hδ.le
    simp only [hV₀]; linarith
  have hKb' : ∀ ω (t : ℝ≥0), t ≤ τ ω →
      ∫ s in (0 : ℝ)..t, ‖Lam e ρ (dr T V ω) (rd T ω) δ x y s‖ ≤ Kb := fun ω t ht => by
    refine ((h.pth ω).int_norm_Lam_le hδ e ρ x y t.coe_nonneg).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (ht.trans (hτ.le ω))) hC₁0
    · exact mul_le_mul_of_nonneg_left (hV ω t ht) hC₂0
  have hr : √κ ^ 2 = κ := Real.sq_sqrt h.hκ.le
  -- the coordinates on the localized interval
  have hco : ∀ ω (t : ℝ≥0), t ≤ τ ω →
      (Λ t ω).2.1 - √κ * B t ω = fl (dr T V ω) δ x t ∧
      (Λ t ω).2.2 - √κ * B t ω = fl (dr T V ω) δ y t := fun ω t ht => by
    have hp := h.pth ω
    have hm : (t : ℝ) ∈ Icc (0 : ℝ) (τ ω) := ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩
    have e1 : dr T V ω t = √κ * B t ω - ρ / 2 * V t ω := by
      simp only [dr, rd, Real.toNNReal_coe, h.rel t ω]; ring
    have e2 : rd V ω t = V t ω := by simp [rd]
    have hy := (hτ.reg ω).up hp.wc hδ hxy.le
    simp only [hΛ, hp.int_Lam hδ e ρ x y t.coe_nonneg, hL0, Prod.mk_add_mk]
    rw [hp.int_z hδ ρ x t.coe_nonneg, hp.int_z hδ ρ y t.coe_nonneg,
      (hτ.reg ω).eq hp.wc hδ hm, hy.eq hp.wc hδ hm, e1, e2]
    constructor <;> ring
  have hPhi : ∀ ω (t : ℝ≥0), t ≤ τ ω →
      Phi (√κ) e.p e.e₁ (Λ t ω, B t ω) = UU e (dr T V ω) (rd T ω) δ x y t := fun ω t ht => by
    obtain ⟨h1, h2⟩ := hco ω t ht
    rw [Phi, UU]
    simp only [h1, h2]
    simp only [hΛ, (h.pth ω).int_Lam hδ e ρ x y t.coe_nonneg, hL0, Prod.mk_add_mk]
  have hK : ∀ ω (t : ℝ≥0), t ≤ τ ω →
      (Λ t ω, B t ω) ∈ Kset (√κ) δ (‖L0‖ + Kb + N) := fun ω t ht => by
    obtain ⟨h1, h2⟩ := hco ω t ht
    refine ⟨?_, h1 ▸ le_fl _ _ _ _, h2 ▸ le_fl _ _ _ _⟩
    have b1 : ‖Λ t ω‖ ≤ ‖L0‖ + Kb := (norm_add_le _ _).trans (add_le_add le_rfl
      ((intervalIntegral.norm_integral_le_integral_norm t.coe_nonneg).trans (hKb' ω t ht)))
    have b2 : ‖B t ω‖ ≤ N := hτ.Bb ω t ht
    have h3 : 0 ≤ ‖L0‖ + Kb := (norm_nonneg _).trans b1
    exact max_le (b1.trans (le_add_of_nonneg_right N.coe_nonneg)) (b2.trans (by linarith))
  have hKU : Kset (√κ) δ (‖L0‖ + Kb + N) ⊆ Upos (√κ) := fun P hP =>
    ⟨hδ.trans_le hP.2.1, hδ.trans_le hP.2.2⟩
  have hΛc : ∀ (f : Ω → ℝ → ℝ), (∀ ω (s : ℝ), 0 ≤ s → IntervalIntegrable (f ω) volume 0 s) →
      (∀ t : ℝ≥0, Measurable[𝓕 t] fun ω => ∫ s in (0 : ℝ)..t, f ω s) → ∀ t : ℝ≥0,
      Measurable[𝓕 t] fun ω => ∫ s in (0 : ℝ)..(min t (τ ω) : ℝ≥0), f ω s := by
    intro f hf hfm t
    refine (Semimart.stronglyAdapted_stop (f := fun t ω => ∫ s in (0 : ℝ)..(t : ℝ≥0), f ω s)
      (fun t => (hfm t).stronglyMeasurable) (fun ω => ?_) hτ.st t).measurable
    rw [← continuousOn_univ]
    have := InteractingSLE.OneForce.continuousOn_primitive (ζ := ⊤) (g := f ω)
      fun t _ => hf ω t t.coe_nonneg
    exact this.mono fun t _ => ENNReal.coe_lt_top
  have hΛm : ∀ t, Measurable[𝓕 t] fun ω => Λ (min t (τ ω)) ω := fun t => by
    have a1 := hΛc _ (fun ω s hs => (h.pth ω).ii_lamL hδ e x y hs) (h.lamL_adapted hδ e x y) t
    have a2 := hΛc _ (fun ω s hs => (h.pth ω).ii_z hδ ρ x hs) (h.z_adapted hδ x) t
    have a3 := hΛc _ (fun ω s hs => (h.pth ω).ii_z hδ ρ y hs) (h.z_adapted hδ y) t
    have : (fun ω => Λ (min t (τ ω)) ω) = fun ω => L0 +
        (∫ s in (0 : ℝ)..(min t (τ ω) : ℝ≥0), lamL e (dr T V ω) (rd T ω) δ x y s,
        ∫ s in (0 : ℝ)..(min t (τ ω) : ℝ≥0), (2 / fl (dr T V ω) δ x s + ρ / rd T ω s),
        ∫ s in (0 : ℝ)..(min t (τ ω) : ℝ≥0), (2 / fl (dr T V ω) δ y s + ρ / rd T ω s)) := by
      funext ω
      simp only [hΛ]
      rw [(h.pth ω).int_Lam hδ e ρ x y (min t (τ ω)).coe_nonneg]
    rw [this]
    exact (a1.prodMk (a2.prodMk a3)).const_add L0
  have hM := martingale_itoLocalized h.bm h.Bc (isOpen_Upos (√κ)) (contDiffOn_Phi (√κ) e.p e.e₁)
    (isCompact_Kset (√κ) δ (‖L0‖ + Kb + N)) hKU hτ.st (Λ := Λ)
    (lam := fun s ω => Lam e ρ (dr T V ω) (rd T ω) δ x y s) hΛm
    (fun ω => (h.pth ω).ii_Lam hδ e ρ x y (τ ω).coe_nonneg)
    (fun ω t _ => by simp [hΛ]) (fun ω => hKb' ω _ le_rfl) hK
  have hfun : (fun (t : ℝ≥0) ω => UU e (dr T V ω) (rd T ω) δ x y (min t (τ ω) : ℝ≥0) -
      ∫ s in (0 : ℝ)..(min t (τ ω) : ℝ≥0), dU κ ρ e (dr T V ω) (rd T ω) δ x y s) =
      fun t ω => Phi (√κ) e.p e.e₁ (Λ (min t (τ ω)) ω, B (min t (τ ω)) ω) -
        ∫ s in (0 : ℝ)..(min t (τ ω) : ℝ≥0), itoGen (Phi (√κ) e.p e.e₁)
          (Λ s.toNNReal ω, B s.toNNReal ω) (Lam e ρ (dr T V ω) (rd T ω) δ x y s) := by
    funext t ω
    rw [hPhi ω _ (min_le_right _ _)]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (min t (τ ω)).coe_nonneg] at hs
    have hsτ : s.toNNReal ≤ τ ω :=
      (Real.toNNReal_le_iff_le_coe.2 hs.2).trans (min_le_right _ _)
    obtain ⟨h1, h2⟩ := hco ω _ hsτ
    have hs' : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.1
    rw [hs'] at h1 h2
    show dU κ ρ e (dr T V ω) (rd T ω) δ x y s = _
    rw [itoGen_Phi (hKU (hK ω _ hsτ)), hPhi ω _ hsτ, hs', dU]
    simp only [h1, h2, hr, Lam, lamL, KK]
  rw [hfun]
  exact hM

end IGBlueprint.Lib.ExtMillerWu
