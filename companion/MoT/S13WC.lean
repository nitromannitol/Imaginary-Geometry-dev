import MoT.S13WB
import MoT.S04L5A
import MoT.S03A6B
import MoT.S04L4F

/-!
# 13.W, part C: the length near the root, uniformly in the drift

`tailSum γ d N`: the bound of the length up to `e^{-N}` by unit bands. Its mean tends to zero as `N → ∞`, uniformly for `0 ≤ d ≤ 1`
(`tail_mean`; text (4.3) `eq:Rdecay` with `λ = γ/2`, and the mean of a unit band of the lateral field, 3.A6b).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13W

open MoT.Anc S04L4

variable {γ : ℝ}

/-- The largest value of `e^{-(γ/2) R}` on `[n, n+1]`. -/
def supR (γ d : ℝ) (n : ℕ) (b : Fin 3 → HalfPath) : ℝ≥0∞ :=
  ⨆ t ∈ Icc (n : ℝ≥0) (n + 1), ENNReal.ofReal (Real.exp (-(γ / 2) * condPos 2 d b t))

/-- The left length of the unit band number `n` of the lateral field. -/
def bandL (γ : ℝ) (n : ℕ) (Y : HField) : ℝ≥0∞ :=
  bankLen γ (latField γ Y) .left (Icc (Real.exp (-((n : ℝ) + 1))) (Real.exp (-((n : ℝ) + 1) + 1)))

def tailSum (γ d : ℝ) (N : ℕ) (p : TwoSided × HField) : ℝ≥0∞ := ∑' j : ℕ, supR γ d (j + N) p.1.2.1 * bandL γ (j + N) p.2

theorem measurable_latField (γ : ℝ) : Measurable (latField γ : HField → HField) := by
  have h0 : Tme (0 : C(ℝ, ℝ)) := by
    show LocallyIntegrable fun _ : ℂ => (0 : ℝ)
    exact locallyIntegrable_const 0
  have e : (latField γ : HField → HField) = fun Y => fieldOf γ ((0 : C(ℝ, ℝ)), Y) := funext fun Y => (ite_eq_left h0).symm
  rw [e]; exact (measurable_fieldOf γ).comp measurable_prodMk_left

theorem measurable_bandL (γ : ℝ) (n : ℕ) : Measurable (bandL γ n) := by
  have h1 : Measurable (qLen γ) := by
    have := ((S03A2M.choice_borel γ).2 hWin {0}ᶜ flat0).1
    have e : (edgeLen γ {0}ᶜ : HField → Measure ℝ) = qLen γ := funext fun h => edgeLen_half γ _ h
    rwa [e] at this
  have hm : Measurable fun x : ℝ => Side.left.sign * x := measurable_const_mul _
  have e : bandL γ n = fun Y => qLen γ (latField γ Y)
      ((fun x : ℝ => Side.left.sign * x) ⁻¹' (Icc (Real.exp (-((n : ℝ) + 1))) (Real.exp (-((n : ℝ) + 1) + 1)) ∩ Ioi 0)) := by
    funext Y
    unfold bandL bankLen
    rw [Measure.restrict_apply measurableSet_Icc, Measure.map_apply hm (measurableSet_Icc.inter measurableSet_Ioi)]
  rw [e]
  exact (Measure.measurable_coe (hm (measurableSet_Icc.inter measurableSet_Ioi))).comp (h1.comp (measurable_latField γ))

theorem measurable_supR (γ d : ℝ) (n : ℕ) : Measurable (supR γ d n) := S04L5A.measurable_sup_exp 2 d (γ / 2) _

theorem measurable_term (γ d : ℝ) (n : ℕ) : Measurable fun p : TwoSided × HField => supR γ d n p.1.2.1 * bandL γ n p.2 :=
  ((measurable_supR γ d n).comp measurable_fst.snd.fst).mul ((measurable_bandL γ n).comp measurable_snd)

theorem measurable_tailSum (γ d : ℝ) (N : ℕ) : Measurable (tailSum γ d N) := Measurable.tsum fun j => measurable_term γ d (j + N)

/-- **The mean of the tail**, uniformly in the drift. -/
theorem tail_mean (hγ : γ ∈ Ioo 0 2) : ∃ θ : ℕ → ℝ≥0∞, Tendsto θ atTop (𝓝 0) ∧
    ∀ d ∈ Icc (0 : ℝ) 1, ∀ N, ∫⁻ p, tailSum γ d N p ∂fieldSample hWin latH ≤ θ N := by
  obtain ⟨K, hK⟩ := S04L5A.decay_uniform (v := 2) (lam := γ / 2) two_pos (by linarith [hγ.1]) 1
  obtain ⟨C, hC, hband⟩ := (S03A6B.band_moments hγ).2.2
  set g : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (K * (1 + (n : ℝ)) ^ (-(3 / 2) : ℝ)) * C
  have hg : ∑' n, g n ≠ ⊤ := by
    rw [ENNReal.tsum_mul_right]
    refine (ENNReal.mul_lt_top ?_ hC).ne
    refine Summable.tsum_ofReal_lt_top (Summable.mul_left K ?_)
    have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num : (-(3 / 2) : ℝ) < -1))
    exact h.congr fun n => by push_cast; rw [add_comm]
  refine ⟨fun N => ∑' j, g (j + N), ENNReal.tendsto_sum_nat_add g hg, fun d hd N => ?_⟩
  unfold tailSum
  rw [lintegral_tsum fun j => (measurable_term γ d (j + N)).aemeasurable]
  refine ENNReal.tsum_le_tsum fun j => ?_
  have q2 : MeasurePreserving (fun b : TwoSided => b.2.1) twoSided (Measure.pi fun _ : Fin 3 => wiener) :=
    measurePreserving_fst.comp measurePreserving_snd
  unfold fieldSample
  rw [lintegral_prod_mul (f := fun b : TwoSided => supR γ d (j + N) b.2.1) ((measurable_supR γ d _).comp q2.measurable).aemeasurable
    (measurable_bandL γ _).aemeasurable, q2.lintegral_comp (measurable_supR γ d _)]
  exact mul_le_mul' (hK d hd (j + N)) (hband .left _)

/-- The interval `(0, e^{-N}]` is covered by the unit bands from the number `N` on. -/
theorem cover (N : ℕ) : Ioc 0 (Real.exp (-(N : ℝ))) ⊆
    ⋃ j : ℕ, Icc (Real.exp (-(((j + N : ℕ) : ℝ) + 1))) (Real.exp (-(((j + N : ℕ) : ℝ) + 1) + 1)) := by
  intro r hr
  have hl : Real.log r ≤ -(N : ℝ) := (Real.log_le_iff_le_exp hr.1).2 hr.2
  have h0 : 0 ≤ -Real.log r - N := by linarith
  refine mem_iUnion.2 ⟨⌊-Real.log r - N⌋₊, (Real.le_log_iff_exp_le hr.1).1 ?_, (Real.log_le_iff_le_exp hr.1).1 ?_⟩
  · push_cast; linarith [Nat.lt_floor_add_one (-Real.log r - N)]
  · push_cast; linarith [Nat.floor_le h0]

/-- On the event of the Weyl rule the length up to `e^{-N}` is at most the sum over the bands. -/
theorem tail_le {d : ℝ} {p : TwoSided × HField} (h0 : p.1.1 0 = 0) (N : ℕ)
    (hw : bankLen γ (radField γ (two (hp 2 d p.1)) p.2) .left =
      (bankLen γ (latField γ p.2) .left).withDensity fun r => ENNReal.ofReal (Real.exp (γ / 2 * two (hp 2 d p.1) (Real.log r)))) :
    bankLen γ (radField γ (two (hp 2 d p.1)) p.2) .left (Ioc 0 (Real.exp (-(N : ℝ)))) ≤ tailSum γ d N p := by
  refine (measure_mono (cover N)).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j => ?_))
  set n := j + N
  rw [hw, withDensity_apply _ measurableSet_Icc]
  refine (setLIntegral_mono (g := fun _ => supR γ d n p.1.2.1) measurable_const fun r hr => ?_).trans
    (by rw [setLIntegral_const]; exact le_rfl)
  have hr0 : 0 < r := (Real.exp_pos _).trans_le hr.1
  have h1 : -((n : ℝ) + 1) ≤ Real.log r := (Real.le_log_iff_exp_le hr0).2 hr.1
  have h2 : Real.log r ≤ -((n : ℝ) + 1) + 1 := (Real.log_le_iff_le_exp hr0).2 hr.2
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : ((-Real.log r).toNNReal : ℝ) = -Real.log r := Real.coe_toNNReal _ (by linarith)
  have hp0 : (hp 2 d p.1).1 0 = 0 := by
    show 0 + √2 * p.1.1 0 + d * ((0 : ℝ≥0) : ℝ) = 0
    rw [h0]; simp
  have h3 : two (hp 2 d p.1) (Real.log r) = -condPos 2 d p.1.2.1 (-Real.log r).toNNReal := two_nonpos hp0 (by linarith)
  have hs : (-Real.log r).toNNReal ∈ Icc (n : ℝ≥0) (n + 1) := by
    constructor
    · rw [← NNReal.coe_le_coe, e, NNReal.coe_natCast]; linarith
    · rw [← NNReal.coe_le_coe, e]; push_cast; linarith
  rw [h3]
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (t : ℝ≥0) (_ : t ∈ Icc (n : ℝ≥0) (n + 1)) =>
    ENNReal.ofReal (Real.exp (-(γ / 2) * condPos 2 d p.1.2.1 t))) _ hs)
  congr 2; ring

/-- Two radial paths which differ by at most `e` on the logarithms of `(e^{-N}, r]`. -/
theorem band_le {μ : Measure ℝ} {f g : C(ℝ, ℝ)} {lam e : ℝ} (hl : 0 ≤ lam) {B : Set ℝ} (hB : MeasurableSet B)
    (h : ∀ r ∈ B, f (Real.log r) ≤ g (Real.log r) + e) :
    (μ.withDensity fun r => ENNReal.ofReal (Real.exp (lam * f (Real.log r)))) B ≤
      ENNReal.ofReal (Real.exp (lam * e)) * (μ.withDensity fun r => ENNReal.ofReal (Real.exp (lam * g (Real.log r)))) B := by
  rw [withDensity_apply _ hB, withDensity_apply _ hB, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hB fun r hr => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  nlinarith [mul_le_mul_of_nonneg_left (h r hr) hl]

end MoT.S13W
