import MoT.S06O2K
import MoT.S06O2C
import MoT.S03F1B

/-!
# O2, part D: the pairings of a Gaussian field on the strip with `f(x) q(y)`; the dyadic pieces
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-! ## From the variance to the law -/

theorem subG_of_pair {K : ℂ → ℂ → ℝ} {H : Ω → Fld quantumStrip} (hH : S03F1.IsGauss quantumStrip K P H)
    (φ : Test quantumStrip) {s : ℝ} (hs : S03F1.pair K φ φ ≤ s ^ 2) : SubG P (fun ω => H ω φ) s := by
  have := hH.prob
  have hm : AEMeasurable (fun ω => H ω φ) P := (S03F1.measurable_eval φ).comp_aemeasurable hH.meas
  have h1 : ∀ t : ℝ, ∫ ω, cis (t * H ω φ) ∂P = charGaussian 0 (t ^ 2 * S03F1.pair K φ φ) := fun t => by
    have h2 := hH.char (t • φ)
    have h3 : S03F1.pair K (t • φ : Test quantumStrip) (t • φ : Test quantumStrip) = t ^ 2 * S03F1.pair K φ φ := by
      unfold S03F1.pair
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show ∫ w, K z w * (t * φ z) * (t * φ w) = t ^ 2 * ∫ w, K z w * φ z * φ w
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      show K z w * (t * φ z) * (t * φ w) = t ^ 2 * (K z w * φ z * φ w)
      ring
    rw [h3] at h2
    rw [← h2]
    simp only [map_smul, smul_eq_mul]
  obtain ⟨h2, h3⟩ := S03F1.law_of_char hm h1
  exact ⟨hm, _, by rw [Real.coe_toNNReal _ h2]; exact hs, h3⟩

theorem SubG.sq {X : Ω → ℝ} {s : ℝ} (h : SubG P X s) : MemLp X 2 P ∧ ∫ ω, X ω ^ 2 ∂P ≤ s ^ 2 := by
  obtain ⟨hm, v, hv, hl⟩ := h
  have h1 := S03F1.moments_of_law hm v.2 (V := v) (by rw [hl]; simp)
  exact ⟨h1.1, h1.2.2.le.trans hv⟩

/-- The pairing with a difference of tests. -/
theorem subG_sub {K : ℂ → ℂ → ℝ} {H : Ω → Fld quantumStrip} (hH : S03F1.IsGauss quantumStrip K P H)
    (φ ψ : Test quantumStrip) {s : ℝ} (h1 : SubG P (fun ω => H ω φ) s) (h2 : SubG P (fun ω => H ω ψ) s) :
    SubG P (fun ω => H ω φ - H ω ψ) (2 * s) := by
  have := hH.prob
  have h0 := subG_of_pair hH (φ - ψ) (s := √(S03F1.pair K (φ - ψ : Test quantumStrip) (φ - ψ : Test quantumStrip)))
  have e : (fun ω => H ω (φ - ψ)) = fun ω => H ω φ - H ω ψ := by funext ω; exact map_sub _ _ _
  rw [e] at h0
  by_cases hp : 0 ≤ S03F1.pair K (φ - ψ : Test quantumStrip) (φ - ψ : Test quantumStrip)
  · obtain ⟨hm, v, hv, hl⟩ := h0 (Real.sq_sqrt hp).ge
    refine ⟨hm, v, ?_, hl⟩
    have h3 := S03F1.moments_of_law hm v.2 (V := v) (by rw [hl]; simp)
    rw [← h3.2.2]
    calc ∫ ω, (H ω φ - H ω ψ) ^ 2 ∂P ≤ ∫ ω, (2 * (H ω φ) ^ 2 + 2 * (H ω ψ) ^ 2) ∂P := by
          refine integral_mono h3.1.integrable_sq ((h1.sq.1.integrable_sq.const_mul 2).add (h2.sq.1.integrable_sq.const_mul 2))
            fun ω => ?_
          show (H ω φ - H ω ψ) ^ 2 ≤ 2 * (H ω φ) ^ 2 + 2 * (H ω ψ) ^ 2
          nlinarith [sq_nonneg (H ω φ + H ω ψ)]
      _ = 2 * ∫ ω, (H ω φ) ^ 2 ∂P + 2 * ∫ ω, (H ω ψ) ^ 2 ∂P := by
          rw [integral_add (h1.sq.1.integrable_sq.const_mul 2) (h2.sq.1.integrable_sq.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ (2 * s) ^ 2 := by linarith [h1.sq.2, h2.sq.2]
  · obtain ⟨hm, v, hv, hl⟩ := subG_of_pair hH (φ - ψ) (s := 0) (by linarith)
    rw [e] at hm hl
    exact ⟨hm, v, hv.trans (by rw [zero_pow two_ne_zero]; positivity), hl⟩

/-! ## Averages and differences of averages -/

/-- The constant for `|x| ≤ R`. -/
def lam (C R : ℝ) : ℝ := C * Real.exp (C * R) * (I₀ + 1)

theorem lam_pos {C R : ℝ} (hC : 1 ≤ C) : 0 < lam C R := by
  have := I₀_nonneg
  unfold lam; positivity

theorem rho_near (a : ℕ) {x R t : ℝ} (hx : |x| + 1 ≤ R) (h : rho a (x - t) ≠ 0) : |t| ≤ R := by
  have h1 := rho_supp_le a h
  have h2 := abs_sub_abs_le_abs_sub t x
  rw [abs_sub_comm, abs_of_pos h1.1] at h2
  linarith

section
variable {K : ℂ → ℂ → ℝ} {C θ : ℝ} {H : Ω → Fld quantumStrip}

theorem subG_avg (hK : Rough K C θ) (hH : S03F1.IsGauss quantumStrip K P H) {q : ℝ → ℝ} (hq : Ver q) {e : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hqe : Thin q e) (a : ℕ) {x R : ℝ} (hR : 1 ≤ R) (hx : |x| + 1 ≤ R) {s : ℝ}
    (hs : C * R * e ^ (1 / 8 : ℝ) * (I₀ + 1) ≤ s ^ 2) :
    SubG P (fun ω => H ω (prodTest (fun t => rho a (x - t)) q)) s := by
  have hC : 0 ≤ C * R := mul_nonneg (by linarith [hK.one_le]) (by linarith)
  refine subG_of_pair hH _ (le_trans ?_ hs)
  refine (hK.pair_le ((fam_rho a).hor x) hq he he1 hqe hR (fun t ht => rho_near a hx ht) hC
    fun p hp hne => hK.inner_avg a hR hx hp hne).trans ?_
  have : 0 ≤ C * R * e ^ (1 / 8 : ℝ) := by positivity
  nlinarith

theorem subG_dif (hK : Rough K C θ) (hH : S03F1.IsGauss quantumStrip K P H) {q : ℝ → ℝ} (hq : Ver q) {e : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hqe : Thin q e) (a b : ℕ) {x x' R τ : ℝ} (hR : 1 ≤ R) (hx : |x| + 1 ≤ R)
    (hx' : |x'| + 1 ≤ R) (hτ : |x - x'| + |((2 : ℝ) ^ a)⁻¹ - (2 ^ b)⁻¹| ≤ τ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {s : ℝ}
    (hs : lam C R * τ ^ θ * e ^ (1 / 8 : ℝ) ≤ s ^ 2) :
    SubG P (fun ω => H ω (prodTest (dif a b x x') q)) s := by
  have hC : 0 ≤ C * Real.exp (C * R) * τ ^ θ := by have := hK.one_le; positivity
  refine subG_of_pair hH _ (le_trans ?_ hs)
  refine (hK.pair_le (hor_dif a b x x') hq he he1 hqe hR (fun t ht => ?_) hC
    fun p hp hne => hK.inner_dif a b hR hx hx' hτ hτ0 hτ1 hp hne).trans ?_
  · by_cases h1 : rho a (x - t) = 0
    · refine rho_near b hx' fun h2 => ht ?_
      show rho a (x - t) - rho b (x' - t) = 0
      rw [h1, h2, sub_zero]
    · exact rho_near a hx h1
  · have : 0 ≤ C * Real.exp (C * R) * τ ^ θ * e ^ (1 / 8 : ℝ) := by positivity
    unfold lam
    nlinarith

end

/-! ## Dyadic pieces -/

/-- `ρ_0`, and `ρ_i - ρ_{i-1}` for `i ≥ 1`. -/
def dr (i : ℕ) (x t : ℝ) : ℝ := if i = 0 then rho 0 (x - t) else dif i (i - 1) x x t

/-- `χ_0`, and `χ_l - χ_{l-1}` for `l ≥ 1`, times the wave. -/
def dc (n l : ℕ) (y : ℝ) : ℝ := (if l = 0 then chi 0 y else chi l y - chi (l - 1) y) * wave n y

/-- The dyadic piece of the approximate coefficient. -/
def piece (n i l : ℕ) (h : Fld quantumStrip) (x : ℝ) : ℝ := h (prodTest (dr i x) (dc n l))

theorem ver_dc (n l : ℕ) : Ver (dc n l) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have : dc n 0 = fun y => chi 0 y * wave n y := by funext y; simp [dc]
    rw [this]; exact ver_chi 0 n
  · have : dc n l = fun y => chi l y * wave n y - chi (l - 1) y * wave n y := by
      funext y; simp only [dc, ite_eq_right hl.ne']; ring
    rw [this]; exact (ver_chi l n).sub (ver_chi (l - 1) n)

/-- The depth of the piece. -/
def ed (l : ℕ) : ℝ := (1 / 2) ^ (l - 1)

theorem ed_pos (l : ℕ) : 0 < ed l := by unfold ed; positivity
theorem ed_le_one (l : ℕ) : ed l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem thin_dc (n l : ℕ) : Thin (dc n l) (ed l) := by
  refine ⟨fun y => ?_, fun y hy h => ?_⟩
  · unfold dc
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (abs_wave_le n y)).trans ?_
    split_ifs
    · rw [abs_of_nonneg (chi_nonneg 0 y)]; exact chi_le_one 0 y
    · rw [abs_le]; constructor <;> linarith [chi_nonneg l y, chi_le_one l y, chi_nonneg (l - 1) y, chi_le_one (l - 1) y]
  · by_contra hlt
    rw [not_le] at hlt
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · exact absurd hlt (not_lt.2 (by simpa [ed] using dep_le_one y))
    · have h2 : dep y ≤ min y (π - y) := min_le_right _ _
      have h3 := h2.trans (min_le_left _ _)
      have h4 := h2.trans (min_le_right _ _)
      have h5 : ((1 : ℝ) / 2) ^ l ≤ ed l := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le _ _)
      refine h ?_
      unfold dc
      rw [ite_eq_right hl.ne', chi_one l (by linarith) (by linarith),
        chi_one (l - 1) (hlt.le.trans h3) (by unfold ed at hlt; linarith), sub_self, zero_mul]

theorem hor_dr (i : ℕ) (x : ℝ) : Hor (dr i x) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have : dr 0 x = fun t => rho 0 (x - t) := by funext t; simp [dr]
    rw [this]; exact (fam_rho 0).hor x
  · have : dr i x = dif i (i - 1) x x := by funext t; simp only [dr, ite_eq_right hi.ne']
    rw [this]; exact hor_dif _ _ _ _

theorem piece_zero (n l : ℕ) (h : Fld quantumStrip) (x : ℝ) :
    piece n 0 l h x = h (prodTest (fun t => rho 0 (x - t)) (dc n l)) := by
  have : dr 0 x = fun t => rho 0 (x - t) := by funext t; simp [dr]
  rw [piece, this]

theorem piece_succ (n i l : ℕ) (h : Fld quantumStrip) (x : ℝ) :
    piece n (i + 1) l h x = h (prodTest (fun t => rho (i + 1) (x - t)) (dc n l)) - h (prodTest (fun t => rho i (x - t)) (dc n l)) := by
  have : dr (i + 1) x = fun t => rho (i + 1) (x - t) - rho i (x - t) := by funext t; simp [dr, dif]
  rw [piece, this, prodTest_sub_left ((fam_rho _).hor x) ((fam_rho _).hor x) (ver_dc n l), map_sub]

theorem continuous_piece (n i l : ℕ) (h : Fld quantumStrip) : Continuous (piece n i l h) := by
  cases i with
  | zero => rw [show piece n 0 l h = _ from funext (piece_zero n l h)]; exact continuous_fam (fam_rho 0) (ver_dc n l) h
  | succ i =>
    rw [show piece n (i + 1) l h = _ from funext (piece_succ n i l h)]
    exact (continuous_fam (fam_rho _) (ver_dc n l) h).sub (continuous_fam (fam_rho _) (ver_dc n l) h)

theorem sum_piece_left (n k l : ℕ) (h : Fld quantumStrip) (x : ℝ) :
    ∑ i ∈ Finset.range (k + 1), piece n i l h x = h (prodTest (fun t => rho k (x - t)) (dc n l)) := by
  induction k with
  | zero => rw [zero_add, Finset.sum_range_one, piece_zero]
  | succ k ih => rw [Finset.sum_range_succ, ih, piece_succ]; ring

theorem pre_eq_sum (n k l : ℕ) (h : Fld quantumStrip) (x : ℝ) :
    pre n k l h x = ∑ j ∈ Finset.range (l + 1), ∑ i ∈ Finset.range (k + 1), piece n i j h x := by
  simp_rw [sum_piece_left]
  induction l with
  | zero =>
    rw [zero_add, Finset.sum_range_one, pre_eq]
    congr 2
  | succ l ih =>
    rw [Finset.sum_range_succ, ← ih, pre_eq, pre_eq]
    have h1 : dc n (l + 1) = fun y => chi (l + 1) y * wave n y - chi l y * wave n y := by
      funext y; simp only [dc, ite_eq_right (Nat.succ_ne_zero l), Nat.add_sub_cancel]; ring
    rw [h1, prodTest_sub_right ((fam_rho k).hor x) (ver_chi _ n) (ver_chi _ n), map_sub]; ring

/-! ## Summable pieces give convergence -/

theorem tail_small {a : ℕ → ℝ≥0∞} (ha : ∑' i, a i ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ k', ∑ i ∈ Finset.Ico (k + 1) (k' + 1), a i ≤ ENNReal.ofReal ε := by
  have h1 := ENNReal.tendsto_sum_nat_add a ha
  have h2 := (ENNReal.tendsto_nhds_zero.1 h1) (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h2
  refine ⟨N, fun k hk k' => le_trans ?_ (hN (k + 1) (by omega))⟩
  rw [Finset.sum_Ico_eq_sum_range]
  simp_rw [add_comm (k + 1)]
  exact ENNReal.sum_le_tsum _

theorem tame_of_sum {h : Fld quantumStrip} {n : ℕ} {j : ℤ}
    (hs : ∑' l : ℕ, ∑' i : ℕ, bandSup (piece n i l h) j ≠ ∞) : Tame h n j := fun m => by
  have hs' : ∑' i : ℕ, ∑' l : ℕ, bandSup (piece n i l h) j ≠ ∞ := by rwa [ENNReal.tsum_comm]
  have hε : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  obtain ⟨N, hN⟩ := tail_small hs' hε
  obtain ⟨N', hN'⟩ := tail_small hs hε
  have hle : ∀ i l, ∀ x ∈ Icc (j : ℝ) (j + 1), ‖piece n i l h x‖ₑ ≤ bandSup (piece n i l h) j := fun i l x hx =>
    le_iSup₂ (f := fun x (_ : x ∈ Icc (j : ℝ) (j + 1)) => ‖piece n i l h x‖ₑ) x hx
  have key : ∀ (a : ℝ) , ‖a‖ₑ ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) → |a| ≤ 1 / ((m : ℝ) + 1) := fun a h => by
    rwa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hε.le] at h
  have h1 : ∀ k ≥ N, ∀ k' ≥ k, ∀ l, ∀ x ∈ Icc (j : ℝ) (j + 1), |pre n k' l h x - pre n k l h x| ≤ 1 / ((m : ℝ) + 1) :=
    fun k hk k' hkk l x hx => key _ <| by
      have e : pre n k' l h x - pre n k l h x =
          ∑ i ∈ Finset.Ico (k + 1) (k' + 1), ∑ j ∈ Finset.range (l + 1), piece n i j h x := by
        rw [pre_eq_sum, pre_eq_sum, Finset.sum_comm, Finset.sum_comm (s := Finset.range (l + 1)),
          Finset.sum_Ico_eq_sub _ (by omega)]
      rw [e]
      refine (enorm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (hN k hk k'))
      exact (enorm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => hle i l x hx).trans (ENNReal.sum_le_tsum _))
  have h2 : ∀ l ≥ N', ∀ l' ≥ l, ∀ k, ∀ x ∈ Icc (j : ℝ) (j + 1), |pre n k l' h x - pre n k l h x| ≤ 1 / ((m : ℝ) + 1) :=
    fun l hl l' hll k x hx => key _ <| by
      have e : pre n k l' h x - pre n k l h x =
          ∑ j ∈ Finset.Ico (l + 1) (l' + 1), ∑ i ∈ Finset.range (k + 1), piece n i j h x := by
        rw [pre_eq_sum, pre_eq_sum, Finset.sum_Ico_eq_sub _ (by omega)]
      rw [e]
      refine (enorm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (hN' l hl l'))
      exact (enorm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hle k i x hx).trans (ENNReal.sum_le_tsum _))
  refine ⟨max N N', fun k hk k' hk' l x hx => ?_, fun l hl l' hl' k x hx => ?_⟩
  · rcases le_total k k' with hkk | hkk
    · rw [abs_sub_comm]; exact h1 k (le_of_max_le_left hk) k' hkk l x hx
    · exact h1 k' (le_of_max_le_left hk') k hkk l x hx
  · rcases le_total l l' with hll | hll
    · rw [abs_sub_comm]; exact h2 l (le_of_max_le_right hl) l' hll k x hx
    · exact h2 l' (le_of_max_le_right hl') l hll k x hx

end MoT.S06O2
