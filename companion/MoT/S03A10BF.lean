import MoT.S03A10BE
import MoT.S03S2AB

/-!
# 3.A10c, part F: tests cut off at radius `2^{-k}` at the marks

`cutT φ k p` is `φ` times a smooth function which vanishes near the marks `p` and is one off their disks of radius `2·2^{-k}` ("tests cut off
inside radius `2^{-j}` with uniformly bounded cutoffs"). `cut_tendsto`: if the field is small on small bumps at the marks, then in every
similarity chart the values on the cut tests tend to the value on `φ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.S03A10B

open MoT.Anc MoT.Sk03 MoT.S03S2 MoT.S03A3

/-- A smooth bump, one on the unit disk, zero off the disk of radius two. -/
def bmp : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The bump at `q` at the scale `2^{-k}`. -/
def eta (k : ℕ) (q w : ℂ) : ℝ := bmp ((2 : ℝ) ^ k • (w - q))

theorem eta_smooth (k : ℕ) (q : ℂ) : ContDiff ℝ ∞ (eta k q) :=
  bmp.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun w : ℂ => (2 : ℝ) ^ k • (w - q))

/-- Bounded by one, Lipschitz with constant `M`. -/
def BL (M : ℝ) (f : ℂ → ℝ) : Prop := (∀ w, |f w| ≤ 1) ∧ ∀ w w', |f w - f w'| ≤ M * ‖w - w'‖

theorem mul_diff {A B M N : ℝ} {f g : ℂ → ℝ} (hA : ∀ w, |f w| ≤ A) (hB : ∀ w, |g w| ≤ B) (hf : ∀ w w', |f w - f w'| ≤ M * ‖w - w'‖)
    (hg : ∀ w w', |g w - g w'| ≤ N * ‖w - w'‖) (w w' : ℂ) : |f w * g w - f w' * g w'| ≤ (M * B + A * N) * ‖w - w'‖ := by
  have e : f w * g w - f w' * g w' = (f w - f w') * g w + f w' * (g w - g w') := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul (hf w w') (hB w) (abs_nonneg _) ((abs_nonneg _).trans (hf w w'))
  have h2 := mul_le_mul (hA w') (hg w w') (abs_nonneg _) ((abs_nonneg _).trans (hA w'))
  linarith

theorem BL.prod {ι : Type} {M : ℝ} {f : ι → ℂ → ℝ} (s : Finset ι) (h : ∀ i ∈ s, BL M (f i)) :
    BL (s.card * M) fun w => ∏ i ∈ s, f i w := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => by simp, fun _ _ => by simp⟩
  | insert a s ha ih =>
    have h1 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h2 := h a (Finset.mem_insert_self _ _)
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine ⟨fun w => ?_, fun w w' => ?_⟩
    · rw [abs_mul]; simpa using mul_le_mul (h2.1 w) (h1.1 w) (abs_nonneg _) zero_le_one
    · refine (mul_diff h2.1 h1.1 h2.2 h1.2 w w').trans (le_of_eq ?_)
      push_cast; ring

theorem eta_bl : ∃ K : ℝ, 0 ≤ K ∧ ∀ k q, BL (K * 2 ^ k) (eta k q) ∧ BL (K * 2 ^ k) fun w => 1 - eta k q w := by
  obtain ⟨K, hK⟩ := (bmp.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport bmp.hasCompactSupport one_ne_zero
  refine ⟨K, K.2, fun k q => ?_⟩
  have h1 : ∀ w, 0 ≤ eta k q w ∧ eta k q w ≤ 1 := fun w => ⟨bmp.nonneg, bmp.le_one⟩
  have h2 : ∀ w w', |eta k q w - eta k q w'| ≤ K * 2 ^ k * ‖w - w'‖ := fun w w' => by
    have h3 := hK.dist_le_mul ((2 : ℝ) ^ k • (w - q)) ((2 : ℝ) ^ k • (w' - q))
    rw [Real.dist_eq, dist_eq_norm, ← smul_sub, norm_smul, sub_sub_sub_cancel_right, Real.norm_of_nonneg (by positivity)] at h3
    rw [mul_assoc]; exact h3
  refine ⟨⟨fun w => abs_le.2 ⟨by linarith [(h1 w).1], (h1 w).2⟩, h2⟩,
    ⟨fun w => abs_le.2 ⟨by linarith [(h1 w).2], by linarith [(h1 w).1]⟩, fun w w' => ?_⟩⟩
  rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact h2 w w'

theorem eta_off {k : ℕ} {q w : ℂ} (h : 2 * ((2 : ℝ) ^ k)⁻¹ < ‖w - q‖) : eta k q w = 0 := by
  refine bmp.zero_of_le_dist ?_
  show (2 : ℝ) ≤ dist _ _
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have := mul_le_mul_of_nonneg_left h.le h2.le
  rwa [mul_left_comm, mul_inv_cancel₀ h2.ne', mul_one] at this

theorem eta_one {k : ℕ} {q w : ℂ} (h : w ∈ Metric.ball q ((2 : ℝ) ^ k)⁻¹) : eta k q w = 1 := by
  refine bmp.one_of_mem_closedBall ?_
  show dist _ _ ≤ (1 : ℝ)
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  rw [Metric.mem_ball, dist_eq_norm] at h
  have := mul_le_mul_of_nonneg_left h.le h2.le
  rwa [mul_inv_cancel₀ h2.ne'] at this

variable {n : ℕ}

/-- The cutoff at the marks. -/
def zeta (k : ℕ) (p : Fin n → ℂ) (w : ℂ) : ℝ := ∏ i, (1 - eta k (p i) w)

theorem zeta_smooth (k : ℕ) (p : Fin n → ℂ) : ContDiff ℝ ∞ (zeta k p) :=
  contDiff_prod fun i _ => contDiff_const.sub (eta_smooth k (p i))

/-- The test cut off at the marks. -/
def cutT (φ : PlaneTest) (k : ℕ) (p : Fin n → ℂ) : PlaneTest := InteractingSLE.Sobolev.mulTest φ (zeta_smooth k p)

theorem cutT_supp (φ : PlaneTest) (k : ℕ) (p : Fin n → ℂ) : tsupport (cutT φ k p) ⊆ points (offMarks p) := by
  rw [S03S2A.points_offMarks]
  rintro w hw ⟨i, rfl⟩
  have h2 : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ := by positivity
  refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hw
  filter_upwards [Metric.ball_mem_nhds (p i) h2] with z hz
  show φ z * zeta k p z = 0
  rw [zeta, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [eta_one hz, sub_self]), mul_zero]

/-- The part which is discarded at the mark `i`. -/
theorem piece_smooth (k : ℕ) (p : Fin n → ℂ) (i : Fin n) :
    ContDiff ℝ ∞ fun w => eta k (p i) w * ∏ j ∈ Finset.univ with j < i, (1 - eta k (p j) w) :=
  (eta_smooth k (p i)).mul (contDiff_prod fun j _ => contDiff_const.sub (eta_smooth k (p j)))

def piece (φ : PlaneTest) (k : ℕ) (p : Fin n → ℂ) (i : Fin n) : PlaneTest := InteractingSLE.Sobolev.mulTest φ (piece_smooth k p i)

theorem cut_add (φ : PlaneTest) (k : ℕ) (p : Fin n → ℂ) (f : PlaneField) : f (cutT φ k p) = f φ - ∑ i, f (piece φ k p i) := by
  rw [← map_sum, ← map_sub]
  congr 1
  ext w
  have h1 := Finset.prod_one_sub_ordered (Finset.univ : Finset (Fin n)) fun i => eta k (p i) w
  show φ w * zeta k p w = φ w - (∑ i, piece φ k p i) w
  have h2 : ∀ s : Finset (Fin n), (∑ i ∈ s, piece φ k p i) w = ∑ i ∈ s, piece φ k p i w := fun s => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  rw [h2, zeta, h1, mul_sub, mul_one, Finset.mul_sum]
  rfl

/-- The discarded parts are bumps of size `2·2^{-k}` and of bounded height. -/
theorem piece_bump (φ : PlaneTest) (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (k : ℕ) (p : Fin n → ℂ) (i : Fin n),
    IsBump (p i) (2 * ((2 : ℝ) ^ k)⁻¹) A (piece φ k p i) := by
  obtain ⟨K, hK, hb⟩ := eta_bl
  obtain ⟨A₀, hA₀⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  obtain ⟨K₀, hK₀⟩ := (φ.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ _ by norm_cast)).lipschitzWith_of_hasCompactSupport
    φ.hasCompactSupport one_ne_zero
  have hA0 : 0 ≤ A₀ := (norm_nonneg _).trans (hA₀ 0)
  have hK0 : (0 : ℝ) ≤ K₀ := K₀.2
  refine ⟨A₀ + 2 * (K₀ + A₀ * ((n + 1) * K)), by positivity, fun k p i => ?_⟩
  have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have h1 : BL ((n + 1) * K * 2 ^ k) fun w => eta k (p i) w * ∏ j ∈ Finset.univ with j < i, (1 - eta k (p j) w) := by
    have h3 := BL.prod (Finset.univ.filter fun j => j < i) (f := fun j w => 1 - eta k (p j) w) fun j _ => (hb k (p j)).2
    have h4 := (hb k (p i)).1
    have hcard : (((Finset.univ : Finset (Fin n)).filter fun j => j < i).card : ℝ) ≤ n := by
      have := Finset.card_le_univ ((Finset.univ : Finset (Fin n)).filter fun j => j < i)
      rw [Fintype.card_fin] at this; exact_mod_cast this
    refine ⟨fun w => ?_, fun w w' => (mul_diff h4.1 h3.1 h4.2 h3.2 w w').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    · rw [abs_mul]; simpa using mul_le_mul (h4.1 w) (h3.1 w) (abs_nonneg _) zero_le_one
    · have h5 : 0 ≤ K * 2 ^ k := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hcard h5]
  have hnn : 0 ≤ 2 * (K₀ + A₀ * ((n + 1) * K)) := by positivity
  refine ⟨fun w hw => ?_, fun w => ?_, fun w w' => ?_⟩
  · show φ w * (eta k (p i) w * _) = 0
    rw [eta_off hw, zero_mul, mul_zero]
  · show |φ w * _| ≤ _
    rw [abs_mul]
    have := mul_le_mul (hA₀ w) (h1.1 w) (abs_nonneg _) hA0
    rw [Real.norm_eq_abs] at this
    linarith
  · have hl : ∀ w w', |φ w - φ w'| ≤ K₀ * ‖w - w'‖ := fun w w' => by
      have := hK₀.dist_le_mul w w'; rwa [Real.dist_eq, dist_eq_norm] at this
    refine (mul_diff (fun w => hA₀ w) h1.1 hl h1.2 w w').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have e : (A₀ + 2 * (K₀ + A₀ * ((n + 1) * K))) / (2 * ((2 : ℝ) ^ k)⁻¹) = A₀ * 2 ^ k / 2 + (K₀ + A₀ * ((n + 1) * K)) * 2 ^ k := by
      field_simp
    rw [e]
    have h6 : (K₀ : ℝ) * 1 ≤ K₀ * 2 ^ k := mul_le_mul_of_nonneg_left h2 hK0
    have h7 : 0 ≤ A₀ * 2 ^ k / 2 := by positivity
    nlinarith

/-- Small bumps at a mark, in a similarity chart. -/
theorem van_chg (γ : ℝ) {q : ℂ} {r : ℝ} (hr : 0 < r) {h : PlaneField} (hv : Van q (restrictField (ballW q r) h)) {a : ℂ} (ha : a ≠ 0)
    (b : ℂ) {A : ℝ} (hA : 0 ≤ A) {ψ : ℕ → PlaneTest} {ρ : ℕ → ℝ} (hρ0 : ∀ k, 0 < ρ k) (hρ : Tendsto ρ atTop (𝓝 0))
    (hb : ∀ k, IsBump ((q - b) / a) (ρ k) A (ψ k)) : Tendsto (fun k => chg γ ⊤ (simil a b) h (ψ k)) atTop (𝓝 0) := by
  have hc : Conf (simil a b) ⊤ ⊤ := S03S2A.simil_conf ha b fun _ _ => trivial
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  choose χ hχ _ using fun k => Lib.N21_2Fin.exists_push hc.diff hc.inj hc.maps (ψ k)
  have hval : ∀ k w, χ k w = (‖a‖ ^ 2)⁻¹ * ψ k ((w - b) / a) := fun k w => by
    have h1 := (hχ k).val ((w - b) / a) trivial
    rw [S03S2A.simil_back ha, (S03S2A.simil_deriv a b _).deriv] at h1
    rw [← h1]; field_simp
  set M := (‖a‖ ^ 2)⁻¹ * A + 1 with hM
  have hM0 : 0 < M := by positivity
  have hsc : ∀ w w' : ℂ, ‖(w - b) / a - (w' - b) / a‖ = ‖w - w'‖ / ‖a‖ := fun w w' => by
    rw [← sub_div, norm_div, sub_sub_sub_cancel_right]
  have hbχ : ∀ k, IsBump q (‖a‖ * ρ k) 1 (M⁻¹ • χ k : PlaneTest) := fun k => by
    have hv' : ∀ w, (M⁻¹ • χ k : PlaneTest) w = M⁻¹ * ((‖a‖ ^ 2)⁻¹ * ψ k ((w - b) / a)) := fun w => by rw [← hval]; rfl
    have hMA : M⁻¹ * ((‖a‖ ^ 2)⁻¹ * A) ≤ 1 := by rw [inv_mul_le_iff₀ hM0]; linarith
    refine ⟨fun w hw => ?_, fun w => ?_, fun w w' => ?_⟩
    · rw [hv', (hb k).supp _ (by rw [hsc, lt_div_iff₀ hna, mul_comm]; exact hw), mul_zero, mul_zero]
    · rw [hv', abs_mul, abs_mul, abs_of_pos (inv_pos.2 hM0), abs_of_nonneg (by positivity : 0 ≤ (‖a‖ ^ 2)⁻¹)]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hb k).bdd _) (by positivity)) (by positivity)).trans hMA
    · rw [hv', hv', ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hM0), abs_of_nonneg (by positivity : 0 ≤ (‖a‖ ^ 2)⁻¹)]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hb k).lip _ _) (by positivity)) (by positivity)).trans ?_
      rw [hsc]
      have hρk := hρ0 k
      calc M⁻¹ * ((‖a‖ ^ 2)⁻¹ * (A / ρ k * (‖w - w'‖ / ‖a‖))) = M⁻¹ * ((‖a‖ ^ 2)⁻¹ * A) * (1 / (‖a‖ * ρ k) * ‖w - w'‖) := by
            field_simp
        _ ≤ 1 * (1 / (‖a‖ * ρ k) * ‖w - w'‖) := mul_le_mul_of_nonneg_right hMA (by positivity)
        _ = _ := one_mul _
  have hrule : ∀ k, chg γ ⊤ (simil a b) h (ψ k) = h (χ k) + Q γ * Real.log ‖a‖ * ∫ z, ψ k z := fun k => by
    unfold chg
    rw [(hχ k).apply hc.diff hc.inj hc.maps (hc.corr_cont γ), ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [corr, (S03S2A.simil_deriv a b z).deriv]
  have hρ' : Tendsto (fun k => ‖a‖ * ρ k) atTop (𝓝 0) := by simpa using hρ.const_mul ‖a‖
  have h1 : Tendsto (fun k => h (χ k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop']
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hε hM0)
    obtain ⟨l, hl⟩ := hv m
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hρ'.eventually (gt_mem_nhds (lt_min hr (Nat.one_div_pos_of_nat (α := ℝ) (n := l)))))
    refine ⟨N, fun k hk => ?_⟩
    have hk1 := hN k hk.le
    set θ : PlaneTest := M⁻¹ • χ k with hθ
    have hsupp : tsupport θ ⊆ points (ballW q r) := by
      refine (closure_minimal (fun w hw => ?_) Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_ball (hk1.trans_le (min_le_left _ _)))
      by_contra hn
      refine hw ((hbχ k).supp w ?_)
      have : ¬ dist w q ≤ ‖a‖ * ρ k := hn
      rw [dist_eq_norm] at this; exact not_le.1 this
    have hco : (asTest (ballW q r) θ : ℂ → ℝ) = θ := funext (Lib.N2_3.asTest_val θ hsupp)
    have h2 := hl (asTest (ballW q r) θ) _ (mul_pos hna (hρ0 k)) (hk1.trans_le (min_le_right _ _)).le (by rw [hco]; exact hbχ k)
    have h3 : asTest ⊤ (asTest (ballW q r) θ) = θ := by
      ext w; rw [S03F1.asTest_apply le_top, hco]
    rw [S03F1.restrict_eval le_top, h3] at h2
    have h4 : h (χ k) = M * h θ := by
      rw [hθ, map_smul, smul_eq_mul, mul_inv_cancel_left₀ hM0.ne']
    rw [dist_zero_right, Real.norm_eq_abs, h4, abs_mul, abs_of_pos hM0]
    calc M * |h θ| ≤ M * (1 / ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left h2 hM0.le
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hm hM0
      _ = ε := by field_simp
  have h2 : Tendsto (fun k => ∫ z, ψ k z) atTop (𝓝 0) := by
    have hle : ∀ k, ‖∫ z, ψ k z‖ ≤ A * (ρ k ^ 2 * π) := fun k => by
      have h3 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Metric.closedBall ((q - b) / a) (ρ k)) (f := ψ k) (C := A)
        (isCompact_closedBall _ _).measure_lt_top fun w _ => (hb k).bdd w
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => (hb k).supp w (by
        have : ¬ dist w ((q - b) / a) ≤ ρ k := hw
        rw [dist_eq_norm] at this; exact not_le.1 this)] at h3
      refine h3.trans (le_of_eq ?_)
      rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (hρ0 k).le]
      rfl
    refine squeeze_zero_norm hle ?_
    have := ((hρ.pow 2).mul_const π).const_mul A
    simpa using this
  have h3 := h1.add (h2.const_mul (Q γ * Real.log ‖a‖))
  rw [mul_zero, add_zero] at h3
  exact h3.congr fun k => (hrule k).symm

/-- **The cut tests give back the value**, in every similarity chart. -/
theorem cut_tendsto (γ : ℝ) {p : Fin n → ℂ} {h : PlaneField} (hv : ∀ i, ∃ r > 0, Van (p i) (restrictField (ballW (p i) r) h))
    {a : ℂ} (ha : a ≠ 0) (b : ℂ) (φ : PlaneTest) :
    Tendsto (fun k => chg γ ⊤ (simil a b) h (cutT φ k (backMarks a b p))) atTop (𝓝 (chg γ ⊤ (simil a b) h φ)) := by
  obtain ⟨A, hA, hb⟩ := piece_bump φ n
  have hρ : Tendsto (fun k : ℕ => 2 * ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))).const_mul 2
    simpa using this
  have h1 : Tendsto (fun k => ∑ i, chg γ ⊤ (simil a b) h (piece φ k (backMarks a b p) i)) atTop (𝓝 (∑ _i : Fin n, 0)) :=
    tendsto_finsetSum _ fun i _ => by
      obtain ⟨r, hr, hvi⟩ := hv i
      exact van_chg γ hr hvi ha b hA (fun k => by positivity) hρ fun k => hb k (backMarks a b p) i
  simp only [cut_add]
  simpa using tendsto_const_nhds.sub h1

end MoT.S03A10B
