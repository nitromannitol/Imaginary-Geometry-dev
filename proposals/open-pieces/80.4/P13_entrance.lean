import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeas
import IGBlueprint.Lib.N5_4PrefixLanding
import IGBlueprint.Lib.N21_2Projective
import IGBlueprint.Lib.N27_1PrefixState
import QuantumZipper.Proofs.Probability.BMExistence
import QuantumZipper.Proofs.Probability.BrownianPathMeas
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData













/-! # Root of node 80.4 (writer x3)

Everything above this line is a copy of `board2/x2/BlockQ2.lean` behind some extra imports. -/

/-! ### Entrance laws of Brownian motion: the facts behind piece `Entrance`

`C n` is the state at the time `u n ↓ 0`. The increments `D j = C j - C (j+1)` are, at every level `M`, independent of
`C M` and have the law of Brownian increments. The proof goes in four steps: the states converge almost everywhere
(Gaussian bounds compare what happens on `{|C K| ≤ r}` with the finite set `{|C 0| ≤ 1}`); the first `N` increments are
independent of all states from `N` on, hence of the limit; the law of the limit is finite on bounded sets; so limit and
increments have the product law. -/

namespace IGBlueprint.Piece

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

section Gauss

variable {S : Type} [MeasurableSpace S] {P0 : Measure S} [IsProbabilityMeasure P0]

lemma entrance_gauss_upper {T : S → ℝ} {τ : ℝ≥0} (hτ : τ ≠ 0) (hT : HasLaw T (gaussianReal 0 τ) P0) (y r : ℝ) :
    P0 {ω | |y + T ω| ≤ r} ≤ ENNReal.ofReal (2 * Real.exp (-(max (|y| - r) 0) ^ 2 / (2 * τ))) := by
  have hτ0 : (0 : ℝ) < τ := by exact_mod_cast pos_iff_ne_zero.2 hτ
  rcases le_or_gt (|y|) r with h | h
  · rw [max_eq_right (by linarith)]
    refine prob_le_one.trans ?_
    norm_num
  rw [max_eq_left (by linarith)]
  set a := |y| - r with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have key : ∀ (X : S → ℝ), HasLaw X (gaussianReal 0 τ) P0 →
      P0 {ω | a ≤ X ω} ≤ ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * τ))) := by
    intro X hX
    have hint : Integrable (fun ω => Real.exp (a / τ * X ω)) P0 := by
      have h1 := integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := τ) (a / τ)
      rw [← hX.map_eq] at h1
      exact h1.comp_aemeasurable hX.aemeasurable
    have h2 := measure_ge_le_exp_mul_mgf (μ := P0) (X := X) a (t := a / τ) (by positivity) hint
    rw [mgf_gaussianReal hX] at h2
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (h2.trans (le_of_eq ?_))
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hneg : HasLaw (fun ω => -T ω) (gaussianReal 0 τ) P0 := by
    have := gaussianReal_neg hT
    rwa [neg_zero] at this
  rcases le_or_gt 0 y with hy | hy
  · refine (measure_mono ?_).trans ((key _ hneg).trans (ENNReal.ofReal_le_ofReal ?_))
    · intro ω hω
      have := (abs_le.1 (show |y + T ω| ≤ r from hω)).2
      rw [mem_setOf_eq, ha, abs_of_nonneg hy]
      linarith
    · linarith [Real.exp_pos (-a ^ 2 / (2 * τ))]
  · refine (measure_mono ?_).trans ((key _ hT).trans (ENNReal.ofReal_le_ofReal ?_))
    · intro ω hω
      have := (abs_le.1 (show |y + T ω| ≤ r from hω)).1
      rw [mem_setOf_eq, ha, abs_of_neg hy]
      linarith
    · linarith [Real.exp_pos (-a ^ 2 / (2 * τ))]

lemma entrance_gauss_lower {Z : S → ℝ} {s : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 s) P0) {lo hi : ℝ} (hlo : 0 < lo)
    (h1 : lo ≤ s) (h2 : (s : ℝ) ≤ hi) (y : ℝ) :
    ENNReal.ofReal (2 / Real.sqrt (2 * π * hi) * Real.exp (-(|y| + 1) ^ 2 / (2 * lo))) ≤
      P0 {ω | |y + Z ω| ≤ 1} := by
  have hs : s ≠ 0 := by
    rintro rfl
    simp at h1
    linarith
  have hs0 : (0 : ℝ) < s := lt_of_lt_of_le hlo h1
  have e : P0 {ω | |y + Z ω| ≤ 1} = gaussianReal 0 s (Icc (-1 - y) (1 - y)) := by
    rw [← hZ.map_eq, Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Icc]
    congr 1
    ext ω
    simp only [mem_setOf_eq, mem_preimage, mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [e, gaussianReal_apply 0 hs]
  set k := (Real.sqrt (2 * π * hi))⁻¹ * Real.exp (-(|y| + 1) ^ 2 / (2 * lo)) with hk
  have hpt : ∀ x ∈ Icc (-1 - y) (1 - y), ENNReal.ofReal k ≤ gaussianPDF 0 s x := by
    intro x hx
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal, sub_zero, hk]
    have hxy : |x| ≤ |y| + 1 := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, le_abs_self y, neg_abs_le y]
    have hsq : x ^ 2 ≤ (|y| + 1) ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg _) hxy 2
    refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    · refine inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt ?_)
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    · rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div₀ (sq_nonneg _) hsq (by positivity) (by linarith)
  refine le_trans (le_of_eq ?_) (setLIntegral_mono (measurable_gaussianPDF 0 s) hpt)
  rw [setLIntegral_const, Real.volume_Icc, show 1 - y - (-1 - y) = 2 by ring,
    ← ENNReal.ofReal_mul (by rw [hk]; positivity)]
  congr 1
  rw [hk]
  ring

lemma entrance_exp_le {u0 a r : ℝ} (hu0 : 0 < u0) (ha : 0 ≤ a) (hr : 0 ≤ r) :
    Real.exp (-(max (a - r) 0) ^ 2 / u0) ≤
      Real.exp ((3 * (r + 2) ^ 2 + 1) / u0) * Real.exp (-2 * (a + 1) ^ 2 / (3 * u0)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have e : (3 * (r + 2) ^ 2 + 1) / u0 + -2 * (a + 1) ^ 2 / (3 * u0) =
      (3 * (r + 2) ^ 2 + 1 - 2 * (a + 1) ^ 2 / 3) / u0 := by
    field_simp
    ring
  rw [e, div_le_div_iff_of_pos_right hu0]
  rcases le_total a r with h | h
  · rw [max_eq_right (by linarith)]
    have : (a + 1) ^ 2 ≤ (r + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  · rw [max_eq_left (by linarith)]
    nlinarith [sq_nonneg (a - 3 * r - 2)]

/-- The comparison behind the convergence: an event of probability `P0 F` together with `|y + T| ≤ r`, where the
variance of `T` is at most a quarter of `u0`, costs at most a constant times `√(P0 F)` times `P0 (|y + Z| ≤ 1)`. -/
lemma entrance_compare {u0 r : ℝ} (hu0 : 0 < u0) (hr : 0 ≤ r) {T Z : S → ℝ} {τ s : ℝ≥0} (hτ : τ ≠ 0)
    (hτ4 : (τ : ℝ) ≤ u0 / 4) (hs : 3 * u0 / 4 ≤ (s : ℝ)) (hs1 : (s : ℝ) ≤ u0)
    (hT : HasLaw T (gaussianReal 0 τ) P0) (hZ : HasLaw Z (gaussianReal 0 s) P0) (F : Set S) (y : ℝ) :
    P0 (F ∩ {ω | |y + T ω| ≤ r}) ≤ (P0 F) ^ (1 / 2 : ℝ) *
      (ENNReal.ofReal (Real.sqrt 2 * Real.exp ((3 * (r + 2) ^ 2 + 1) / u0) * (Real.sqrt (2 * π * u0) / 2)) *
        P0 {ω | |y + Z ω| ≤ 1}) := by
  set E := {ω | |y + T ω| ≤ r} with hE
  have h1 : P0 (F ∩ E) ≤ (P0 F) ^ (1 / 2 : ℝ) * (P0 E) ^ (1 / 2 : ℝ) := by
    have e : P0 (F ∩ E) = (P0 (F ∩ E)) ^ (1 / 2 : ℝ) * (P0 (F ∩ E)) ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    rw [e]
    exact mul_le_mul' (ENNReal.rpow_le_rpow (measure_mono inter_subset_left) (by norm_num))
      (ENNReal.rpow_le_rpow (measure_mono inter_subset_right) (by norm_num))
  refine h1.trans (mul_le_mul' le_rfl ?_)
  set m := max (|y| - r) 0 with hm
  set Q := Real.exp ((3 * (r + 2) ^ 2 + 1) / u0) with hQ
  set L := Real.exp (-2 * (|y| + 1) ^ 2 / (3 * u0)) with hL
  have hτ0 : (0 : ℝ) < τ := by exact_mod_cast pos_iff_ne_zero.2 hτ
  have h2 : P0 E ≤ ENNReal.ofReal ((Real.sqrt 2 * Real.exp (-m ^ 2 / u0)) ^ 2) := by
    refine (entrance_gauss_upper hτ hT y r).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have : (2 : ℕ) * (-m ^ 2 / u0) = -m ^ 2 / (u0 / 2) := by
      field_simp
      ring
    rw [this, ← hm, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have h3 : (P0 E) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt 2 * Q * L) := by
    refine (ENNReal.rpow_le_rpow h2 (by norm_num)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (entrance_exp_le hu0 (abs_nonneg y) hr) (Real.sqrt_nonneg _)
  have h4 := entrance_gauss_lower hZ (lo := 3 * u0 / 4) (hi := u0) (by positivity) hs hs1 y
  have e4 : Real.exp (-(|y| + 1) ^ 2 / (2 * (3 * u0 / 4))) = L := by
    rw [hL]
    congr 1
    field_simp
    ring
  rw [e4] at h4
  refine h3.trans (le_trans (le_of_eq ?_) (mul_le_mul' le_rfl h4))
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have : Real.sqrt (2 * π * u0) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp

end Gauss

/-! ### The entrance law -/

structure EntranceData where
  Ω : Type
  mΩ : MeasurableSpace Ω
  R : Measure Ω
  C : ℕ → Ω → ℝ
  u : ℕ → ℝ
  S : Type
  mS : MeasurableSpace S
  P0 : Measure S
  prob : IsProbabilityMeasure P0
  B : ℝ≥0 → S → ℝ
  brown : IsBrownianReal B P0
  u_pos : ∀ n, 0 < u n
  u_anti : StrictAnti u
  u_lim : Tendsto u atTop (𝓝 0)
  meas : ∀ n, Measurable (C n)
  fin : ∀ c : ℝ, R {x | |C 0 x| ≤ c} < ⊤
  law : ∀ n (f : ℝ × (Fin n → ℝ) → ℝ≥0∞), Measurable f →
    ∫⁻ x, f (C n x, fun i => C i x - C (i+1) x) ∂R =
      ∫⁻ x, ∫⁻ y, f (C n x, y) ∂(Measure.pi fun i : Fin n => gaussianReal 0 (u i - u (i+1)).toNNReal) ∂R

namespace EntranceData

variable (E : EntranceData)

attribute [instance] EntranceData.mΩ EntranceData.mS EntranceData.prob

/-- The Brownian motion at the time `u n`, in a measurable version. -/
noncomputable def Y (n : ℕ) : E.S → ℝ :=
  (E.brown.toIsPreBrownianReal.aemeasurable (E.u n).toNNReal).mk _

noncomputable def W (ω : E.S) (j : ℕ) : ℝ := E.Y j ω - E.Y (j+1) ω

noncomputable def D (x : E.Ω) (j : ℕ) : ℝ := E.C j x - E.C (j+1) x

lemma measurable_Y (n : ℕ) : Measurable (E.Y n) :=
  (E.brown.toIsPreBrownianReal.aemeasurable (E.u n).toNNReal).measurable_mk

lemma ae_Y : ∀ᵐ ω ∂E.P0, ∀ n, E.Y n ω = E.B (E.u n).toNNReal ω :=
  ae_all_iff.2 fun n => (E.brown.toIsPreBrownianReal.aemeasurable (E.u n).toNNReal).ae_eq_mk.symm

lemma measurable_W_apply (j : ℕ) : Measurable (fun ω => E.W ω j) := (E.measurable_Y j).sub (E.measurable_Y (j+1))

lemma measurable_W : Measurable E.W := Measurable.of_eval E.measurable_W_apply

lemma measurable_D : Measurable E.D := Measurable.of_eval fun j => (E.meas j).sub (E.meas (j+1))

lemma sum_D (x : E.Ω) {a b : ℕ} (h : a ≤ b) : ∑ j ∈ Finset.Ico a b, E.D x j = E.C a x - E.C b x := by
  have := Finset.sum_Ico_sub (fun j => E.C j x) h
  simp only [D]
  rw [← neg_inj, ← Finset.sum_neg_distrib]
  simp only [neg_sub]
  exact this

lemma sum_W (ω : E.S) {a b : ℕ} (h : a ≤ b) : ∑ j ∈ Finset.Ico a b, E.W ω j = E.Y a ω - E.Y b ω := by
  have := Finset.sum_Ico_sub (fun j => E.Y j ω) h
  simp only [W]
  rw [← neg_inj, ← Finset.sum_neg_distrib]
  simp only [neg_sub]
  exact this

lemma Y_tendsto : ∀ᵐ ω ∂E.P0, Tendsto (fun n => E.Y n ω) atTop (𝓝 0) := by
  have hw : Tendsto (fun n => (E.u n).toNNReal) atTop (𝓝 0) := by
    have := (continuous_real_toNNReal.tendsto 0).comp E.u_lim
    rwa [Real.toNNReal_zero] at this
  filter_upwards [E.brown.tendsto_nhds_zero, E.ae_Y] with ω h1 h2
  simp only [h2]
  exact h1.comp hw

lemma law_sub {a b : ℕ} (h : a ≤ b) :
    HasLaw (fun ω => E.Y a ω - E.Y b ω) (gaussianReal 0 (E.u a - E.u b).toNNReal) E.P0 := by
  have hle : E.u b ≤ E.u a := E.u_anti.antitone h
  have h1 := E.brown.toIsPreBrownianReal.hasLaw_sub (E.u a).toNNReal (E.u b).toNNReal
  have e : nndist (E.u a).toNNReal.1 (E.u b).toNNReal.1 = (E.u a - E.u b).toNNReal := by
    ext
    rw [coe_nndist, Real.dist_eq]
    change |((E.u a).toNNReal : ℝ) - ((E.u b).toNNReal : ℝ)| = _
    rw [Real.coe_toNNReal _ (E.u_pos a).le, Real.coe_toNNReal _ (E.u_pos b).le,
      Real.coe_toNNReal _ (sub_nonneg.2 hle), abs_of_nonneg (sub_nonneg.2 hle)]
  rw [e] at h1
  refine h1.congr ?_
  filter_upwards [E.ae_Y] with ω hω
  simp [hω]

lemma iIndep_fin (n : ℕ) : iIndepFun (fun (i : Fin n) ω => E.W ω i) E.P0 := by
  let t : Fin (n+1) → ℝ≥0 := fun k => (E.u (n - k.val)).toNNReal
  have ht : Monotone t := fun k k' h =>
    Real.toNNReal_le_toNNReal (E.u_anti.antitone (Nat.sub_le_sub_left (Fin.le_def.1 h) n))
  have h1 := E.brown.toIsPreBrownianReal.hasIndepIncrements n t ht
  have h2 := h1.precomp (g := Fin.rev) Fin.rev_injective
  refine h2.congr fun i => ?_
  filter_upwards [E.ae_Y] with ω hω
  have e1 : n - (Fin.rev i).succ.val = i.val := by
    rw [Fin.val_succ, Fin.val_rev]; omega
  have e2 : n - (Fin.rev i).castSucc.val = i.val + 1 := by
    rw [Fin.val_castSucc, Fin.val_rev]; omega
  simp only [t, e1, e2, W, hω]

lemma iIndep_W : iIndepFun (fun (j : ℕ) ω => E.W ω j) E.P0 := by
  rw [iIndepFun_iff_finset]
  intro s
  have hlt : ∀ i : s, (i : ℕ) < s.sup id + 1 := fun i => Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)
  exact (E.iIndep_fin (s.sup id + 1)).precomp (g := fun i : s => (⟨i, hlt i⟩ : Fin (s.sup id + 1)))
    (fun a b h => Subtype.ext (congrArg Fin.val h))

lemma map_W_fin (n : ℕ) : E.P0.map (fun ω (i : Fin n) => E.W ω i) =
    Measure.pi fun i : Fin n => gaussianReal 0 (E.u i - E.u (i+1)).toNNReal := by
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i : Fin n => (E.measurable_W_apply i).aemeasurable)).1 (E.iIndep_fin n)
  rw [h]
  congr 1
  funext i
  exact (E.law_sub (Nat.le_succ i.val)).map_eq

/-- Level `M`: for a function of `C M` and of the first `M` increments, the increments may be replaced by Brownian
ones, independent of everything. -/
lemma level (M : ℕ) (f : ℝ × (ℕ → ℝ) → ℝ≥0∞) (hf : Measurable f)
    (hdep : ∀ y d d', (∀ j < M, d j = d' j) → f (y, d) = f (y, d')) :
    ∫⁻ x, f (E.C M x, E.D x) ∂E.R = ∫⁻ x, ∫⁻ ω, f (E.C M x, E.W ω) ∂E.P0 ∂E.R := by
  let ext : (Fin M → ℝ) → ℕ → ℝ := fun t j => if h : j < M then t ⟨j, h⟩ else 0
  have hext : Measurable ext := by
    refine Measurable.of_eval fun j => ?_
    by_cases h : j < M
    · simp only [ext, dif_pos h]; exact measurable_pi_apply _
    · simp only [ext, dif_neg h]; exact measurable_const
  have hg : Measurable (fun p : ℝ × (Fin M → ℝ) => f (p.1, ext p.2)) :=
    hf.comp (measurable_fst.prodMk (hext.comp measurable_snd))
  have h := E.law M _ hg
  have e1 : ∀ x, f (E.C M x, ext fun i => E.C i x - E.C (i+1) x) = f (E.C M x, E.D x) := fun x =>
    hdep _ _ _ fun j hj => by simp [ext, hj, D]
  simp only [e1] at h
  rw [h]
  refine lintegral_congr fun x => ?_
  have hgx : Measurable fun t : Fin M → ℝ => f (E.C M x, ext t) := hg.comp (measurable_prodMk_left (x := E.C M x))
  have hWm : Measurable fun ω (i : Fin M) => E.W ω i := Measurable.of_eval fun i => E.measurable_W_apply i
  rw [← E.map_W_fin M, lintegral_map hgx hWm]
  refine lintegral_congr fun ω => ?_
  exact hdep _ _ _ fun j hj => by simp [ext, hj]

/-- The same for sets. -/
lemma level_set (M : ℕ) (s : Set (ℝ × (ℕ → ℝ))) (hs : MeasurableSet s)
    (hdep : ∀ y d d', (∀ j < M, d j = d' j) → ((y, d) ∈ s ↔ (y, d') ∈ s)) :
    E.R {x | (E.C M x, E.D x) ∈ s} = ∫⁻ x, E.P0 {ω | (E.C M x, E.W ω) ∈ s} ∂E.R := by
  have h := E.level M (s.indicator 1) (measurable_one.indicator hs) (fun y d d' hd => by
    by_cases hm : (y, d) ∈ s
    · rw [indicator_of_mem hm, indicator_of_mem ((hdep y d d' hd).1 hm)]; rfl
    · rw [indicator_of_notMem hm, indicator_of_notMem (mt (hdep y d d' hd).2 hm)])
  have hA : MeasurableSet {x | (E.C M x, E.D x) ∈ s} := (E.meas M).prodMk E.measurable_D hs
  have e1 : ∫⁻ x, s.indicator 1 (E.C M x, E.D x) ∂E.R = E.R {x | (E.C M x, E.D x) ∈ s} := by
    rw [← lintegral_indicator_one hA]
    rfl
  have e2 : ∀ x, ∫⁻ ω, s.indicator 1 (E.C M x, E.W ω) ∂E.P0 = E.P0 {ω | (E.C M x, E.W ω) ∈ s} := by
    intro x
    have hB : MeasurableSet {ω | (E.C M x, E.W ω) ∈ s} := measurable_const.prodMk E.measurable_W hs
    rw [← lintegral_indicator_one hB]
    rfl
  rw [e1] at h
  simp only [e2] at h
  exact h

lemma sigmaFinite : SigmaFinite E.R := by
  refine ⟨⟨⟨fun k : ℕ => {x | |E.C 0 x| ≤ k}, fun _ => mem_univ _, fun k => E.fin k, ?_⟩⟩⟩
  refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
  obtain ⟨k, hk⟩ := exists_nat_ge |E.C 0 x|
  exact ⟨k, hk⟩

/-- A lower bound, uniform in `N`, for the probability that the first `N` Brownian increments add up to at most `1`. -/
noncomputable def p0 : ℝ≥0∞ := ENNReal.ofReal
  (2 / Real.sqrt (2 * π * E.u 0) * Real.exp (-(|(0 : ℝ)| + 1) ^ 2 / (2 * (E.u 0 - E.u 1))))

lemma p0_ne_zero : E.p0 ≠ 0 := by
  have := E.u_pos 0
  rw [p0, Ne, ENNReal.ofReal_eq_zero, not_le]
  exact mul_pos (div_pos two_pos (Real.sqrt_pos.2 (by positivity))) (Real.exp_pos _)

lemma p0_le {N : ℕ} (hN : 1 ≤ N) : E.p0 ≤ E.P0 {ω | |∑ j ∈ Finset.range N, E.W ω j| ≤ 1} := by
  have h01 : E.u 1 < E.u 0 := E.u_anti zero_lt_one
  have hN1 : E.u N ≤ E.u 1 := E.u_anti.antitone hN
  have hN0 := E.u_pos N
  have h := entrance_gauss_lower (E.law_sub (Nat.zero_le N)) (lo := E.u 0 - E.u 1) (hi := E.u 0) (by linarith)
    (by rw [Real.coe_toNNReal _ (by linarith)]; linarith)
    (by rw [Real.coe_toNNReal _ (by linarith)]; linarith) 0
  refine h.trans (le_of_eq (congrArg E.P0 ?_))
  ext ω
  rw [mem_setOf_eq, mem_setOf_eq, zero_add, Finset.range_eq_Ico, E.sum_W ω (Nat.zero_le N)]

lemma fin_level (N : ℕ) (r : ℝ) : E.R {x | |E.C N x| ≤ r} < ⊤ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact E.fin r
  let s : Set (ℝ × (ℕ → ℝ)) := {q | |q.1| ≤ r ∧ |∑ j ∈ Finset.range N, q.2 j| ≤ 1}
  have hs : MeasurableSet s :=
    (measurableSet_le measurable_fst.abs measurable_const).inter (measurableSet_le
      (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp measurable_snd).abs measurable_const)
  have h := E.level_set N s hs (fun y d d' hd => by
    have : ∑ j ∈ Finset.range N, d j = ∑ j ∈ Finset.range N, d' j :=
      Finset.sum_congr rfl fun j hj => hd j (Finset.mem_range.1 hj)
    simp [s, this])
  have h1 : E.R {x | (E.C N x, E.D x) ∈ s} ≤ E.R {x | |E.C 0 x| ≤ r + 1} := by
    refine measure_mono fun x hx => ?_
    obtain ⟨h1, h2⟩ := hx
    rw [Finset.range_eq_Ico, E.sum_D x (Nat.zero_le N)] at h2
    change |E.C N x| ≤ r at h1
    change |E.C 0 x - E.C N x| ≤ 1 at h2
    change |E.C 0 x| ≤ r + 1
    calc |E.C 0 x| = |E.C N x + (E.C 0 x - E.C N x)| := by rw [add_sub_cancel]
      _ ≤ |E.C N x| + |E.C 0 x - E.C N x| := abs_add_le _ _
      _ ≤ r + 1 := add_le_add h1 h2
  have h2 : E.p0 * E.R {x | |E.C N x| ≤ r} ≤ ∫⁻ x, E.P0 {ω | (E.C N x, E.W ω) ∈ s} ∂E.R := by
    have hm : MeasurableSet {x | |E.C N x| ≤ r} := measurableSet_le (E.meas N).abs measurable_const
    rw [← lintegral_indicator_const hm]
    refine lintegral_mono fun x => ?_
    by_cases hx : |E.C N x| ≤ r
    · rw [indicator_of_mem (show x ∈ {x | |E.C N x| ≤ r} from hx)]
      refine (E.p0_le hN).trans (measure_mono fun ω hω => ?_)
      exact ⟨hx, hω⟩
    · rw [indicator_of_notMem (show x ∉ {x | |E.C N x| ≤ r} from hx)]
      exact zero_le
  have h3 := h2.trans (h ▸ h1)
  refine lt_top_iff_ne_top.2 fun htop => ?_
  rw [htop, ENNReal.mul_top E.p0_ne_zero, top_le_iff] at h3
  exact (E.fin (r+1)).ne h3

/-! #### The states converge -/

lemma small (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N => E.P0 {ω | ∃ k, N ≤ k ∧ ε < |E.Y N ω - E.Y k ω|}) atTop (𝓝 0) := by
  set A : ℕ → Set E.S := fun N => {ω | ∃ k, N ≤ k ∧ ε / 2 < |E.Y k ω|} with hA
  have hAm : ∀ N, MeasurableSet (A N) := fun N => by
    have : A N = ⋃ k, ⋃ _ : N ≤ k, {ω | ε / 2 < |E.Y k ω|} := by
      ext ω; simp [hA]
    rw [this]
    exact .iUnion fun k => .iUnion fun _ => measurableSet_lt measurable_const (E.measurable_Y k).abs
  have hanti : Antitone A := fun a b hab ω ⟨k, hk, h⟩ => ⟨k, hab.trans hk, h⟩
  have h0 : E.P0 (⋂ N, A N) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 E.Y_tendsto)
    intro ht
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 ht) (ε/2) (by positivity)
    obtain ⟨k, hk, h⟩ := mem_iInter.1 hω N
    have := hN k hk
    rw [Real.dist_eq, sub_zero] at this
    linarith
  have h1 := tendsto_measure_iInter_atTop (μ := E.P0) (fun N => (hAm N).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [h0] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun N => ?_
  refine measure_mono fun ω ⟨k, hk, h⟩ => ?_
  by_contra hc
  have h2 : |E.Y N ω| ≤ ε / 2 := not_lt.1 fun h' => hc ⟨N, le_rfl, h'⟩
  have h3 : |E.Y k ω| ≤ ε / 2 := not_lt.1 fun h' => hc ⟨k, hk, h'⟩
  have := abs_sub (E.Y N ω) (E.Y k ω)
  linarith

lemma osc_null (K r : ℕ) (hK : E.u K ≤ E.u 0 / 4) (ε : ℝ) (hε : 0 < ε) :
    E.R ({x | |E.C K x| ≤ r} ∩ ⋂ N, {x | ∃ k, N ≤ k ∧ ε < |E.C N x - E.C k x|}) = 0 := by
  have hu0 := E.u_pos 0
  set A : ℝ≥0∞ := ENNReal.ofReal
    (Real.sqrt 2 * Real.exp ((3 * ((r : ℝ) + 2) ^ 2 + 1) / E.u 0) * (Real.sqrt (2 * π * E.u 0) / 2)) with hA
  set Fr : ℕ → ℝ≥0∞ := fun N => E.P0 {ω | ∃ k, N ≤ k ∧ ε < |E.Y N ω - E.Y k ω|} with hFr
  have key : ∀ N, K < N → E.R ({x | |E.C K x| ≤ r} ∩ {x | ∃ k, N ≤ k ∧ ε < |E.C N x - E.C k x|}) ≤
      (Fr N) ^ (1/2 : ℝ) * (A * E.R {x | |E.C 0 x| ≤ 1}) := by
    intro N hN
    let G : ℕ → Set E.Ω := fun M => {x | |E.C K x| ≤ r} ∩ {x | ∃ k, N ≤ k ∧ k ≤ M ∧ ε < |E.C N x - E.C k x|}
    have hG : Monotone G := fun a b hab x ⟨h1, k, h2, h3, h4⟩ => ⟨h1, k, h2, h3.trans hab, h4⟩
    have hU : {x | |E.C K x| ≤ r} ∩ {x | ∃ k, N ≤ k ∧ ε < |E.C N x - E.C k x|} = ⋃ M, G M := by
      ext x
      simp only [G, mem_inter_iff, mem_setOf_eq, mem_iUnion]
      constructor
      · rintro ⟨h1, k, h2, h3⟩; exact ⟨k, h1, k, h2, le_rfl, h3⟩
      · rintro ⟨M, h1, k, h2, -, h3⟩; exact ⟨h1, k, h2, h3⟩
    rw [hU, hG.measure_iUnion]
    refine iSup_le fun M => ?_
    rcases lt_or_ge M N with hMN | hNM
    · have : G M = ∅ := by
        refine eq_empty_of_forall_notMem fun x ⟨_, k, h2, h3, _⟩ => ?_
        omega
      rw [this, measure_empty]; exact zero_le
    have hKM : K < M := lt_of_lt_of_le hN hNM
    let s : Set (ℝ × (ℕ → ℝ)) := {q | (∃ k, N ≤ k ∧ k ≤ M ∧ ε < |∑ j ∈ Finset.Ico N k, q.2 j|) ∧
      |q.1 + ∑ j ∈ Finset.Ico K M, q.2 j| ≤ r}
    have hsum : ∀ a b : ℕ, Measurable fun q : ℝ × (ℕ → ℝ) => ∑ j ∈ Finset.Ico a b, q.2 j := fun a b =>
      Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp measurable_snd
    have hs : MeasurableSet s := by
      have : s = (⋃ k, ⋃ _ : N ≤ k, ⋃ _ : k ≤ M, {q : ℝ × (ℕ → ℝ) | ε < |∑ j ∈ Finset.Ico N k, q.2 j|}) ∩
          {q | |q.1 + ∑ j ∈ Finset.Ico K M, q.2 j| ≤ r} := by
        ext q; simp only [s, mem_setOf_eq, mem_inter_iff, mem_iUnion, exists_prop]
      rw [this]
      refine .inter (.iUnion fun k => .iUnion fun _ => .iUnion fun _ =>
        measurableSet_lt measurable_const (hsum N k).abs)
        (measurableSet_le (measurable_fst.add (hsum K M)).abs measurable_const)
    have hdep : ∀ y d d', (∀ j < M, d j = d' j) → ((y, d) ∈ s ↔ (y, d') ∈ s) := by
      intro y d d' hd
      have e : ∀ a b : ℕ, b ≤ M → ∑ j ∈ Finset.Ico a b, d j = ∑ j ∈ Finset.Ico a b, d' j := fun a b hb =>
        Finset.sum_congr rfl fun j hj => hd j (lt_of_lt_of_le (Finset.mem_Ico.1 hj).2 hb)
      simp only [s, mem_setOf_eq, e K M le_rfl]
      refine and_congr_left' (exists_congr fun k => and_congr_right fun _ => and_congr_right fun hk => ?_)
      rw [e N k hk]
    have hGs : G M = {x | (E.C M x, E.D x) ∈ s} := by
      ext x
      have e1 : E.C M x + ∑ j ∈ Finset.Ico K M, E.D x j = E.C K x := by
        rw [E.sum_D x hKM.le]; ring
      simp only [G, s, mem_inter_iff, mem_setOf_eq, e1]
      rw [and_comm]
      refine and_congr_left' (exists_congr fun k => and_congr_right fun hk => ?_)
      rw [E.sum_D x hk]
    rw [hGs, E.level_set M s hs hdep]
    have hpt : ∀ x, E.P0 {ω | (E.C M x, E.W ω) ∈ s} ≤
        (Fr N) ^ (1/2 : ℝ) * (A * E.P0 {ω | |E.C M x + (E.Y 0 ω - E.Y M ω)| ≤ 1}) := by
      intro x
      have hK0 : E.u M < E.u K := E.u_anti hKM
      have hM0 := E.u_pos M
      have hMK : E.u M ≤ E.u 0 / 4 := hK0.le.trans hK
      have hτ : ((E.u K - E.u M).toNNReal : ℝ) = E.u K - E.u M := Real.coe_toNNReal _ (by linarith)
      have hσ : ((E.u 0 - E.u M).toNNReal : ℝ) = E.u 0 - E.u M := Real.coe_toNNReal _ (by linarith)
      have h := entrance_compare (P0 := E.P0) (u0 := E.u 0) (r := r) hu0 (Nat.cast_nonneg r)
        (τ := (E.u K - E.u M).toNNReal) (s := (E.u 0 - E.u M).toNNReal)
        (by rw [Ne, Real.toNNReal_eq_zero, not_le]; linarith) (by rw [hτ]; linarith)
        (by rw [hσ]; linarith) (by rw [hσ]; linarith)
        (E.law_sub hKM.le) (E.law_sub (Nat.zero_le M))
        {ω | ∃ k, N ≤ k ∧ k ≤ M ∧ ε < |E.Y N ω - E.Y k ω|} (E.C M x)
      refine le_trans (le_of_eq (congrArg E.P0 ?_)) (h.trans (mul_le_mul'
        (ENNReal.rpow_le_rpow (measure_mono fun ω ⟨k, h1, _, h3⟩ => ⟨k, h1, h3⟩) (by norm_num)) le_rfl))
      ext ω
      simp only [s, mem_setOf_eq, mem_inter_iff, E.sum_W ω hKM.le]
      refine and_congr_left' (exists_congr fun k => and_congr_right fun hk => ?_)
      rw [E.sum_W ω hk]
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    have hm0 : MeasurableSet {q : ℝ × (ℕ → ℝ) | |q.1 + ∑ j ∈ Finset.Ico 0 M, q.2 j| ≤ 1} :=
      measurableSet_le (measurable_fst.add (hsum 0 M)).abs measurable_const
    have h0 := E.level_set M _ hm0 (fun y d d' hd => by
      have : ∑ j ∈ Finset.Ico 0 M, d j = ∑ j ∈ Finset.Ico 0 M, d' j :=
        Finset.sum_congr rfl fun j hj => hd j (Finset.mem_Ico.1 hj).2
      simp only [mem_setOf_eq, this])
    have e0 : E.R {x | |E.C 0 x| ≤ 1} = ∫⁻ x, E.P0 {ω | |E.C M x + (E.Y 0 ω - E.Y M ω)| ≤ 1} ∂E.R := by
      refine Eq.trans (congrArg E.R ?_) (h0.trans (lintegral_congr fun x => congrArg E.P0 ?_))
      · ext x
        simp only [mem_setOf_eq, E.sum_D x (Nat.zero_le M), add_sub_cancel]
      · ext ω
        simp only [mem_setOf_eq, E.sum_W ω (Nat.zero_le M)]
    have hmeas : Measurable fun x => E.P0 {ω | |E.C M x + (E.Y 0 ω - E.Y M ω)| ≤ 1} := by
      have : MeasurableSet {q : E.Ω × E.S | |E.C M q.1 + (E.Y 0 q.2 - E.Y M q.2)| ≤ 1} :=
        measurableSet_le (((E.meas M).comp measurable_fst).add (((E.measurable_Y 0).comp measurable_snd).sub
          ((E.measurable_Y M).comp measurable_snd))).abs measurable_const
      exact measurable_measure_prodMk_left this
    have hFtop : (Fr N) ^ (1/2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
    rw [lintegral_const_mul' _ _ hFtop, lintegral_const_mul _ hmeas, ← e0]
  have hlim : Tendsto (fun N => (Fr N) ^ (1/2 : ℝ) * (A * E.R {x | |E.C 0 x| ≤ 1})) atTop (𝓝 0) := by
    have h1 := (E.small ε hε).ennrpow_const (1/2 : ℝ)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
    have h2 := ENNReal.Tendsto.mul_const h1 (b := A * E.R {x | |E.C 0 x| ≤ 1})
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (E.fin 1).ne))
    rwa [zero_mul] at h2
  refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
  filter_upwards [eventually_gt_atTop K] with N hN
  exact (measure_mono (inter_subset_inter_right _ (iInter_subset _ N))).trans (key N hN)

lemma ae_tendsto : ∀ᵐ x ∂E.R, ∃ l, Tendsto (fun n => E.C n x) atTop (𝓝 l) := by
  have hu0 := E.u_pos 0
  obtain ⟨K, hK⟩ := (E.u_lim.eventually_le_const (show (0:ℝ) < E.u 0 / 4 by positivity)).exists
  have h : ∀ᵐ x ∂E.R, ∀ r m : ℕ, x ∉ {x | |E.C K x| ≤ r} ∩
      ⋂ N, {x | ∃ k, N ≤ k ∧ 1 / ((m:ℝ)+1) < |E.C N x - E.C k x|} :=
    ae_all_iff.2 fun r => ae_all_iff.2 fun m =>
      measure_eq_zero_iff_ae_notMem.1 (E.osc_null K r hK _ (by positivity))
  filter_upwards [h] with x hx
  obtain ⟨r, hr⟩ := exists_nat_ge |E.C K x|
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  have h1 := hx r m
  rw [mem_inter_iff, not_and, mem_iInter, not_forall] at h1
  obtain ⟨N, hN⟩ := h1 hr
  refine ⟨N, fun n hn => ?_⟩
  rw [mem_setOf_eq, not_exists] at hN
  have h2 := hN n
  rw [not_and, not_lt] at h2
  rw [Real.dist_eq, abs_sub_comm]
  exact (h2 hn).trans_lt hm

/-! #### The limit -/

noncomputable def c (x : E.Ω) : ℝ := limUnder atTop fun n => E.C n x

lemma measurable_c : Measurable E.c :=
  (StronglyMeasurable.limUnder (l := atTop) fun n => (E.meas n).stronglyMeasurable).measurable

lemma ae_c : ∀ᵐ x ∂E.R, Tendsto (fun n => E.C n x) atTop (𝓝 (E.c x)) := by
  filter_upwards [E.ae_tendsto] with x hx
  exact tendsto_nhds_limUnder hx

/-- The first `N` increments are independent of the states from `N` on. -/
lemma indep_states (N : ℕ) (G : Set (Fin N → ℝ)) (hG : MeasurableSet G) (H : Set (ℕ → ℝ)) (hH : MeasurableSet H) :
    E.R {x | (fun i => E.C (N+i) x) ∈ H ∧ (fun i : Fin N => E.D x i) ∈ G} =
      E.R {x | (fun i => E.C (N+i) x) ∈ H} * E.P0 {ω | (fun i : Fin N => E.W ω i) ∈ G} := by
  set Φ : E.Ω → ℕ → ℝ := fun x i => E.C (N+i) x with hΦ
  have hΦm : Measurable Φ := Measurable.of_eval fun i => E.meas (N+i)
  have hDm : Measurable fun x (i : Fin N) => E.D x i :=
    Measurable.of_eval fun i => (measurable_pi_apply _).comp E.measurable_D
  set q := E.P0 {ω | (fun i : Fin N => E.W ω i) ∈ G} with hq
  have cyl : ∀ (s : Finset ℕ) (T : Set (s → ℝ)), MeasurableSet T →
      E.R {x | Φ x ∈ cylinder s T ∧ (fun i : Fin N => E.D x i) ∈ G} = E.R {x | Φ x ∈ cylinder s T} * q := by
    intro s T hT
    set M := N + s.sup id + 1 with hM
    have hNM : N ≤ M := by omega
    have hsM : ∀ i ∈ s, N + i < M := fun i hi => by
      have : i ≤ s.sup id := Finset.le_sup (f := id) hi
      omega
    set ψ : ℝ × (ℕ → ℝ) → s → ℝ := fun p i => p.1 + ∑ j ∈ Finset.Ico (N + i.1) M, p.2 j with hψ
    have hψm : Measurable ψ := Measurable.of_eval fun i =>
      measurable_fst.add (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp measurable_snd)
    have hres : Measurable fun p : ℝ × (ℕ → ℝ) => fun i : Fin N => p.2 i :=
      Measurable.of_eval fun i => (measurable_pi_apply _).comp measurable_snd
    have hψdep : ∀ y d d', (∀ j < M, d j = d' j) → ψ (y, d) = ψ (y, d') := fun y d d' hd =>
      funext fun i => congrArg (y + ·) (Finset.sum_congr rfl fun j hj => hd j (Finset.mem_Ico.1 hj).2)
    have hGdep : ∀ d d' : ℕ → ℝ, (∀ j < M, d j = d' j) →
        (fun i : Fin N => d i) = (fun i : Fin N => d' i) := fun d d' hd =>
      funext fun i => hd i (lt_of_lt_of_le i.2 hNM)
    have hΦψ : ∀ x, (Φ x ∈ cylinder s T ↔ ψ (E.C M x, E.D x) ∈ T) := fun x => by
      rw [mem_cylinder]
      have : s.restrict (Φ x) = ψ (E.C M x, E.D x) := funext fun i => by
        simp only [hψ, Finset.restrict, hΦ]
        rw [E.sum_D x (hsM i.1 i.2).le]
        ring
      rw [this]
    have e1 : E.R {x | Φ x ∈ cylinder s T ∧ (fun i : Fin N => E.D x i) ∈ G} =
        ∫⁻ x, E.P0 {ω | ψ (E.C M x, E.W ω) ∈ T ∧ (fun i : Fin N => E.W ω i) ∈ G} ∂E.R := by
      have h := E.level_set M {p | ψ p ∈ T ∧ (fun i : Fin N => p.2 i) ∈ G} ((hψm hT).inter (hres hG))
        (fun y d d' hd => by
          simp only [mem_setOf_eq]
          rw [hψdep y d d' hd, hGdep d d' hd])
      refine Eq.trans (congrArg E.R ?_) h
      ext x
      simp only [mem_setOf_eq, hΦψ x]
    have e2 : E.R {x | Φ x ∈ cylinder s T} = ∫⁻ x, E.P0 {ω | ψ (E.C M x, E.W ω) ∈ T} ∂E.R := by
      have h := E.level_set M {p | ψ p ∈ T} (hψm hT) (fun y d d' hd => by
          simp only [mem_setOf_eq]
          rw [hψdep y d d' hd])
      refine Eq.trans (congrArg E.R ?_) h
      ext x
      exact hΦψ x
    have hfac : ∀ y : ℝ, E.P0 {ω | ψ (y, E.W ω) ∈ T ∧ (fun i : Fin N => E.W ω i) ∈ G} =
        E.P0 {ω | ψ (y, E.W ω) ∈ T} * q := by
      intro y
      have hind := E.iIndep_W.indepFun_finset (Finset.Ico N M) (Finset.range N)
        (Finset.disjoint_left.2 fun j h1 h2 => by
          rw [Finset.mem_Ico] at h1; rw [Finset.mem_range] at h2; omega)
        (fun j => E.measurable_W_apply j)
      let e1 : (Finset.Ico N M → ℝ) → ℕ → ℝ := fun v j => if h : j ∈ Finset.Ico N M then v ⟨j, h⟩ else 0
      let e2 : (Finset.range N → ℝ) → Fin N → ℝ := fun v i => v ⟨i, Finset.mem_range.2 i.2⟩
      have he1 : Measurable e1 := by
        refine Measurable.of_eval fun j => ?_
        by_cases h : j ∈ Finset.Ico N M
        · simp only [e1, dif_pos h]; exact measurable_pi_apply _
        · simp only [e1, dif_neg h]; exact measurable_const
      have he2 : Measurable e2 := Measurable.of_eval fun i => measurable_pi_apply _
      have hA : MeasurableSet {v | ψ (y, e1 v) ∈ T} := hψm.comp (measurable_prodMk_left.comp he1) hT
      have h := hind.measure_inter_preimage_eq_mul _ _ hA (he2 hG)
      have hAe : (fun ω (i : Finset.Ico N M) => E.W ω i) ⁻¹' {v | ψ (y, e1 v) ∈ T} =
          {ω | ψ (y, E.W ω) ∈ T} := by
        ext ω
        have : ψ (y, e1 fun i => E.W ω i) = ψ (y, E.W ω) := funext fun i =>
          congrArg (y + ·) (Finset.sum_congr rfl fun j hj => by
            have : j ∈ Finset.Ico N M := Finset.mem_Ico.2
              ⟨le_trans (Nat.le_add_right _ _) (Finset.mem_Ico.1 hj).1, (Finset.mem_Ico.1 hj).2⟩
            simp only [e1, dif_pos this])
        simp only [mem_preimage, mem_setOf_eq, this]
      rw [hAe] at h
      exact h
    rw [e1, e2, lintegral_congr fun x => hfac (E.C M x), lintegral_mul_const' _ _ (measure_ne_top _ _)]
  set μ1 := (E.R.restrict {x | (fun i : Fin N => E.D x i) ∈ G}).map Φ with hμ1
  set μ2 := q • E.R.map Φ with hμ2
  have a1 : ∀ H : Set (ℕ → ℝ), MeasurableSet H →
      μ1 H = E.R {x | Φ x ∈ H ∧ (fun i : Fin N => E.D x i) ∈ G} := fun H hH => by
    rw [hμ1, Measure.map_apply hΦm hH, Measure.restrict_apply (hΦm hH)]
    rfl
  have a2 : ∀ H : Set (ℕ → ℝ), MeasurableSet H → μ2 H = E.R {x | Φ x ∈ H} * q := fun H hH => by
    rw [hμ2, Measure.smul_apply, Measure.map_apply hΦm hH, smul_eq_mul, mul_comm]
    rfl
  have h12 : μ1 = μ2 := by
    let B : ℕ → Set (ℕ → ℝ) := fun r => cylinder {0} {v | |v ⟨0, Finset.mem_singleton_self 0⟩| ≤ r}
    have hBm : ∀ r : ℕ, MeasurableSet {v : ({0} : Finset ℕ) → ℝ | |v ⟨0, Finset.mem_singleton_self 0⟩| ≤ r} :=
      fun r => measurableSet_le (measurable_pi_apply _).abs measurable_const
    refine Measure.ext_of_generateFrom_of_iUnion (measurableCylinders fun _ : ℕ => ℝ) B
      (generateFrom_measurableCylinders).symm isPiSystem_measurableCylinders ?_ ?_ ?_ ?_
    · refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
      obtain ⟨r, hr⟩ := exists_nat_ge |z 0|
      exact ⟨r, hr⟩
    · exact fun r => (mem_measurableCylinders _).2 ⟨_, _, hBm r, rfl⟩
    · intro r
      have hm : MeasurableSet (B r) := (hBm r).cylinder
      rw [a1 _ hm]
      refine ((measure_mono fun x hx => ?_).trans_lt (E.fin_level N r)).ne
      exact hx.1
    · intro t ht
      obtain ⟨s, T, hT, rfl⟩ := (mem_measurableCylinders _).1 ht
      rw [a1 _ hT.cylinder, a2 _ hT.cylinder]
      exact cyl s T hT
  have := congrArg (fun μ => μ H) h12
  simp only [a1 H hH, a2 H hH] at this
  exact this

lemma ae_c_shift (N : ℕ) : ∀ᵐ x ∂E.R, limUnder atTop (fun i => E.C (N+i) x) = E.c x := by
  filter_upwards [E.ae_c] with x hx
  refine Tendsto.limUnder_eq ?_
  exact hx.comp (tendsto_atTop_mono (fun i => Nat.le_add_left i N) tendsto_id)

lemma measurable_lim : Measurable fun z : ℕ → ℝ => limUnder atTop z :=
  (StronglyMeasurable.limUnder (l := atTop) (f := fun i (z : ℕ → ℝ) => z i)
    fun i => (measurable_pi_apply i).stronglyMeasurable).measurable

lemma indep_c (N : ℕ) (G : Set (Fin N → ℝ)) (hG : MeasurableSet G) (A : Set ℝ) (hA : MeasurableSet A) :
    E.R {x | E.c x ∈ A ∧ (fun i : Fin N => E.D x i) ∈ G} =
      E.R {x | E.c x ∈ A} * E.P0 {ω | (fun i : Fin N => E.W ω i) ∈ G} := by
  have h := E.indep_states N G hG {z | limUnder atTop z ∈ A} (measurable_lim hA)
  have e1 : E.R {x | E.c x ∈ A ∧ (fun i : Fin N => E.D x i) ∈ G} =
      E.R {x | (fun i => E.C (N+i) x) ∈ {z : ℕ → ℝ | limUnder atTop z ∈ A} ∧ (fun i : Fin N => E.D x i) ∈ G} := by
    refine measure_congr ?_
    filter_upwards [E.ae_c_shift N] with x hx
    change (E.c x ∈ A ∧ _) = (limUnder atTop (fun i => E.C (N+i) x) ∈ A ∧ _)
    rw [hx]
  have e2 : E.R {x | E.c x ∈ A} = E.R {x | (fun i => E.C (N+i) x) ∈ {z : ℕ → ℝ | limUnder atTop z ∈ A}} := by
    refine measure_congr ?_
    filter_upwards [E.ae_c_shift N] with x hx
    change (E.c x ∈ A) = (limUnder atTop (fun i => E.C (N+i) x) ∈ A)
    rw [hx]
  rw [e1, e2, h]

lemma fin_c (a : ℝ) : E.R {x | |E.c x| ≤ a} < ⊤ := by
  set Z : ℕ → Set E.Ω := fun N => {x | |E.c x| ≤ a ∧ ∀ k, N ≤ k → |E.C k x| ≤ a + 1} with hZ
  have hmono : Monotone Z := fun m n hmn x ⟨h1, h2⟩ => ⟨h1, fun k hk => h2 k (hmn.trans hk)⟩
  have hb : ∀ N, E.R (Z (N+1)) ≤ E.R {x | |E.C 0 x| ≤ a + 1 + 1} / E.p0 := by
    intro N
    rw [ENNReal.le_div_iff_mul_le (Or.inl E.p0_ne_zero) (Or.inr (E.fin _).ne)]
    set H : Set (ℕ → ℝ) := {z | limUnder atTop z ∈ Icc (-a) a ∧ |z 0| ≤ a + 1} with hH
    have hHm : MeasurableSet H :=
      (measurable_lim measurableSet_Icc).inter (measurableSet_le (measurable_pi_apply 0).abs measurable_const)
    set G : Set (Fin (N+1) → ℝ) := {v | |∑ i, v i| ≤ 1} with hG
    have hGm : MeasurableSet G :=
      measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).abs measurable_const
    have h := E.indep_states (N+1) G hGm H hHm
    have h1 : E.R (Z (N+1)) ≤ E.R {x | (fun i => E.C (N+1+i) x) ∈ H} := by
      refine measure_mono_ae ?_
      filter_upwards [E.ae_c_shift (N+1)] with x hx
      intro hz
      refine ⟨?_, ?_⟩
      · rw [hx]; exact abs_le.1 hz.1
      · exact hz.2 _ (by omega)
    have h2 : E.p0 ≤ E.P0 {ω | (fun i : Fin (N+1) => E.W ω i) ∈ G} := by
      refine (E.p0_le (Nat.le_add_left 1 N)).trans (le_of_eq (congrArg E.P0 ?_))
      ext ω
      simp only [hG, mem_setOf_eq, Fin.sum_univ_eq_sum_range (fun i => E.W ω i)]
    refine (mul_le_mul' h1 h2).trans (h ▸ measure_mono fun x hx => ?_)
    obtain ⟨⟨_, h3⟩, h4⟩ := hx
    change |E.C (N+1+0) x| ≤ a + 1 at h3
    change |∑ i : Fin (N+1), E.D x i| ≤ 1 at h4
    rw [Fin.sum_univ_eq_sum_range (fun i => E.D x i), Finset.range_eq_Ico, E.sum_D x (Nat.zero_le _)] at h4
    rw [add_zero] at h3
    change |E.C 0 x| ≤ a + 1 + 1
    calc |E.C 0 x| = |E.C (N+1) x + (E.C 0 x - E.C (N+1) x)| := by rw [add_sub_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ a + 1 + 1 := add_le_add h3 h4
  have hsub : E.R {x | |E.c x| ≤ a} ≤ E.R (⋃ N, Z (N+1)) := by
    refine measure_mono_ae ?_
    filter_upwards [E.ae_c] with x hx
    intro hc
    change |E.c x| ≤ a at hc
    have : ∀ᶠ k in atTop, |E.C k x| < a + 1 := hx.abs.eventually_lt_const (by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.1 this
    refine mem_iUnion.2 ⟨N, hc, fun k hk => (hN k (by omega)).le⟩
  have hmono' : Monotone fun N => Z (N+1) := fun m n h => hmono (Nat.succ_le_succ h)
  rw [hmono'.measure_iUnion] at hsub
  refine (hsub.trans (iSup_le hb)).trans_lt ?_
  exact ENNReal.div_lt_top (E.fin _).ne E.p0_ne_zero

/-- Limit and increments have the product law. -/
lemma law_c_D : E.R.map (fun x => (E.c x, E.D x)) = (E.R.map E.c).prod (E.P0.map E.W) := by
  have : SigmaFinite E.R := E.sigmaFinite
  have : IsProbabilityMeasure (E.P0.map E.W) := (Measure.isProbabilityMeasure_map_iff E.measurable_W.aemeasurable).2 inferInstance
  have hfin : ∀ a : ℝ, E.R.map E.c (Icc (-a) a) < ⊤ := fun a => by
    rw [Measure.map_apply E.measurable_c measurableSet_Icc]
    refine (measure_mono fun x hx => ?_).trans_lt (E.fin_c a)
    exact abs_le.2 hx
  have hcover : ⋃ n : ℕ, Icc (-(n:ℝ)) n = univ := by
    refine eq_univ_of_forall fun y => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |y|
    exact ⟨n, abs_le.1 hn⟩
  have : SigmaFinite (E.R.map E.c) :=
    ⟨⟨⟨fun n : ℕ => Icc (-(n:ℝ)) n, fun _ => mem_univ _, fun n => hfin n, hcover⟩⟩⟩
  have hpair : Measurable fun x => (E.c x, E.D x) := E.measurable_c.prodMk E.measurable_D
  have base : ∀ (A : Set ℝ) (G : Set (ℕ → ℝ)), MeasurableSet A → MeasurableSet G → E.R {x | E.c x ∈ A} ≠ ⊤ →
      E.R {x | E.c x ∈ A ∧ E.D x ∈ G} = E.R {x | E.c x ∈ A} * E.P0.map E.W G := by
    intro A G hA hG htop
    set ν1 := (E.R.restrict {x | E.c x ∈ A}).map E.D with hν1
    set ν2 := E.R {x | E.c x ∈ A} • E.P0.map E.W with hν2
    have a1 : ∀ G : Set (ℕ → ℝ), MeasurableSet G → ν1 G = E.R {x | E.c x ∈ A ∧ E.D x ∈ G} := fun G hG => by
      rw [hν1, Measure.map_apply E.measurable_D hG, Measure.restrict_apply (E.measurable_D hG), inter_comm]
      rfl
    have a2 : ∀ G : Set (ℕ → ℝ), ν2 G = E.R {x | E.c x ∈ A} * E.P0.map E.W G := fun G => by
      rw [hν2, Measure.smul_apply, smul_eq_mul]
    have : IsFiniteMeasure ν1 := ⟨by
      rw [a1 _ .univ]
      exact (measure_mono fun x hx => by exact hx.1).trans_lt htop.lt_top⟩
    have h12 : ν1 = ν2 := by
      refine ext_of_generate_finite (measurableCylinders fun _ : ℕ => ℝ)
        (generateFrom_measurableCylinders).symm isPiSystem_measurableCylinders ?_ ?_
      · intro t ht
        obtain ⟨s, T, hT, rfl⟩ := (mem_measurableCylinders _).1 ht
        set N := s.sup id + 1 with hN
        have hsN : ∀ i : s, (i:ℕ) < N := fun i => Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)
        set G' : Set (Fin N → ℝ) := (fun v (i : s) => v ⟨i, hsN i⟩) ⁻¹' T with hG'
        have hG'm : MeasurableSet G' := (Measurable.of_eval fun i => measurable_pi_apply _) hT
        rw [a1 _ hT.cylinder, a2, Measure.map_apply E.measurable_W hT.cylinder]
        exact E.indep_c N G' hG'm A hA
      · rw [a1 _ .univ, a2, measure_univ, mul_one]
        simp
    rw [← a1 G hG, h12, a2]
  symm
  refine Measure.prod_eq fun A G hA hG => ?_
  rw [Measure.map_apply hpair (hA.prod hG), Measure.map_apply E.measurable_c hA]
  change E.R {x | E.c x ∈ A ∧ E.D x ∈ G} = E.R {x | E.c x ∈ A} * E.P0.map E.W G
  set An : ℕ → Set ℝ := fun n => A ∩ Icc (-(n:ℝ)) n with hAn
  have hAm : Monotone An := fun m n h => inter_subset_inter_right _
    (Icc_subset_Icc (neg_le_neg (Nat.cast_le.2 h)) (Nat.cast_le.2 h))
  have hAU : A = ⋃ n, An n := by rw [hAn, ← inter_iUnion, hcover, inter_univ]
  have h1 : {x | E.c x ∈ A ∧ E.D x ∈ G} = ⋃ n, {x | E.c x ∈ An n ∧ E.D x ∈ G} := by
    ext x
    rw [mem_iUnion]
    change (E.c x ∈ A ∧ E.D x ∈ G) ↔ ∃ n, E.c x ∈ An n ∧ E.D x ∈ G
    conv_lhs => rw [hAU]
    rw [mem_iUnion, exists_and_right]
  have h2 : {x | E.c x ∈ A} = ⋃ n, {x | E.c x ∈ An n} := by
    ext x
    rw [mem_iUnion]
    change E.c x ∈ A ↔ ∃ n, E.c x ∈ An n
    conv_lhs => rw [hAU]
    rw [mem_iUnion]
  have m1 : Monotone fun n => {x | E.c x ∈ An n ∧ E.D x ∈ G} := fun m n h x hx => ⟨hAm h hx.1, hx.2⟩
  have m2 : Monotone fun n => {x | E.c x ∈ An n} := fun m n h x hx => hAm h hx
  rw [h1, h2, m1.measure_iUnion, m2.measure_iUnion, ENNReal.iSup_mul]
  refine iSup_congr fun n => base (An n) G (hA.inter measurableSet_Icc) hG ?_
  refine ((measure_mono fun x hx => ?_).trans_lt (E.fin_c n)).ne
  exact abs_le.2 hx.2

/-- The sum of all increments from `i` on. -/
noncomputable def tail (d : ℕ → ℝ) (i : ℕ) : ℝ := limUnder atTop fun M => ∑ j ∈ Finset.Ico i M, d j

lemma measurable_tail (i : ℕ) : Measurable fun d : ℕ → ℝ => tail d i :=
  (StronglyMeasurable.limUnder (l := atTop) (f := fun M (d : ℕ → ℝ) => ∑ j ∈ Finset.Ico i M, d j)
    fun M => (Finset.measurable_sum _ fun j _ => measurable_pi_apply j).stronglyMeasurable).measurable

lemma tail_D : ∀ᵐ x ∂E.R, ∀ i, E.C i x = E.c x + tail (E.D x) i := by
  filter_upwards [E.ae_c] with x hx i
  have h : Tendsto (fun M => ∑ j ∈ Finset.Ico i M, E.D x j) atTop (𝓝 (E.C i x - E.c x)) := by
    refine (tendsto_const_nhds.sub hx).congr' ?_
    filter_upwards [eventually_ge_atTop i] with M hM
    rw [E.sum_D x hM]
  rw [tail, h.limUnder_eq]
  ring

lemma tail_W : ∀ᵐ ω ∂E.P0, ∀ i, tail (E.W ω) i = E.Y i ω := by
  filter_upwards [E.Y_tendsto] with ω hω i
  refine Tendsto.limUnder_eq ?_
  have h : Tendsto (fun M => E.Y i ω - E.Y M ω) atTop (𝓝 (E.Y i ω - 0)) := tendsto_const_nhds.sub hω
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop i] with M hM
  rw [E.sum_W ω hM]

/-- The states are Brownian motion started from the limit. -/
lemma final (n : ℕ) (f : ℝ × (Fin (n+1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f (E.c x, fun i => E.C i x) ∂E.R =
      ∫⁻ x, ∫⁻ ω, f (E.c x, fun i => E.c x + E.Y i ω) ∂E.P0 ∂E.R := by
  have : SigmaFinite E.R := E.sigmaFinite
  have : IsProbabilityMeasure (E.P0.map E.W) := (Measure.isProbabilityMeasure_map_iff E.measurable_W.aemeasurable).2 inferInstance
  set F : ℝ × (ℕ → ℝ) → ℝ≥0∞ := fun p => f (p.1, fun i => p.1 + tail p.2 i) with hF
  have hFm : Measurable F := hf.comp (measurable_fst.prodMk (Measurable.of_eval fun i =>
    measurable_fst.add ((measurable_tail i).comp measurable_snd)))
  have hpair : Measurable fun x => (E.c x, E.D x) := E.measurable_c.prodMk E.measurable_D
  have h1 : ∫⁻ x, f (E.c x, fun i => E.C i x) ∂E.R = ∫⁻ x, F (E.c x, E.D x) ∂E.R := by
    refine lintegral_congr_ae ?_
    filter_upwards [E.tail_D] with x hx
    simp only [hF]
    congr 2
    exact funext fun i => hx i
  have h2 : ∫⁻ x, F (E.c x, E.D x) ∂E.R = ∫⁻ x, ∫⁻ d, F (E.c x, d) ∂(E.P0.map E.W) ∂E.R := by
    rw [← lintegral_map hFm hpair, E.law_c_D, lintegral_prod _ hFm.aemeasurable,
      lintegral_map hFm.lintegral_prod_right' E.measurable_c]
  rw [h1, h2]
  refine lintegral_congr fun x => ?_
  have hFx : Measurable fun d => F (E.c x, d) := hFm.comp (measurable_prodMk_left (x := E.c x))
  rw [lintegral_map hFx E.measurable_W]
  refine lintegral_congr_ae ?_
  filter_upwards [E.tail_W] with ω hω
  simp only [Function.comp, hF, hω]

end EntranceData

/-- The statement of the piece. -/
theorem entrance_law (Ω : Type) [MeasurableSpace Ω] (R : Measure Ω) (C : ℕ → Ω → ℝ) (u : ℕ → ℝ)
    (hu0 : ∀ n, 0 < u n) (hua : StrictAnti u) (hul : Tendsto u atTop (𝓝 0)) (hC : ∀ n, AEMeasurable (C n) R)
    (hfin : ∀ c : ℝ, R {x | |C 0 x| ≤ c} < ⊤)
    (hlaw : ∀ n (f : ℝ × (Fin n → ℝ) → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (C n x, fun i => C i x - C (i+1) x) ∂R =
        ∫⁻ x, ∫⁻ y, f (C n x, y) ∂(Measure.pi fun i : Fin n => gaussianReal 0 (u i - u (i+1)).toNNReal) ∂R) :
    ∃ c : Ω → ℝ, AEMeasurable c R ∧ (∀ᵐ x ∂R, Tendsto (fun n => C n x) atTop (𝓝 (c x))) ∧
      (∀ a : ℝ, R {x | |c x| ≤ a} < ⊤) ∧
      ∀ P : Measure (ℝ≥0 → ℝ),
        (∃ (N : Experiment) (B : ℝ≥0 → N.space → ℝ),
          IsBrownianReal B N.law ∧ HasLawOn N.law (fun ω t => B t ω) P) →
        ∀ n (f : ℝ × (Fin (n+1) → ℝ) → ℝ≥0∞), Measurable f →
          ∫⁻ x, f (c x, fun i => C i x) ∂R = ∫⁻ x, ∫⁻ X, f (c x, fun i => c x + X (u i).toNNReal) ∂P ∂R := by
  obtain ⟨B0, hB0⟩ := QuantumZipper.BMExist.exists_isBrownianReal_stdP
  have hae : ∀ᵐ x ∂R, ∀ n, C n x = (hC n).mk _ x := ae_all_iff.2 fun n => (hC n).ae_eq_mk
  let E : EntranceData :=
    { Ω := Ω, mΩ := inferInstance, R := R, C := fun n => (hC n).mk _, u := u,
      S := ℕ → ℝ, mS := inferInstance, P0 := LQGDimension.ExistAsm.stdP, prob := inferInstance,
      B := B0, brown := hB0, u_pos := hu0, u_anti := hua, u_lim := hul,
      meas := fun n => (hC n).measurable_mk,
      fin := fun c => by
        refine lt_of_le_of_lt (le_of_eq (measure_congr ?_)) (hfin c)
        filter_upwards [hae] with x hx
        change (|(hC 0).mk _ x| ≤ c) = (|C 0 x| ≤ c)
        rw [hx 0]
      law := fun n f hf => by
        have h1 : ∫⁻ x, f ((hC n).mk _ x, fun i => (hC i).mk _ x - (hC (i+1)).mk _ x) ∂R =
            ∫⁻ x, f (C n x, fun i => C i x - C (i+1) x) ∂R := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with x hx
          simp only [← hx]
        rw [h1, hlaw n f hf]
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with x hx
        rw [← hx n] }
  refine ⟨E.c, E.measurable_c.aemeasurable, ?_, E.fin_c, ?_⟩
  · filter_upwards [E.ae_c, hae] with x h1 h2
    exact h1.congr fun n => (h2 n).symm
  · intro P hP n f hf
    obtain ⟨N, B, hB, hPB⟩ := hP
    have h1 : ∫⁻ x, f (E.c x, fun i => C i x) ∂R = ∫⁻ x, f (E.c x, fun i => E.C i x) ∂E.R := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with x hx
      exact congrArg (fun z => f (E.c x, z)) (funext fun i => hx i.val)
    rw [h1, E.final n f hf]
    refine lintegral_congr fun x => ?_
    set I : Finset ℝ≥0 := (Finset.range (n+1)).image fun i => (u i).toNNReal with hI
    have hmem : ∀ i : Fin (n+1), (u i).toNNReal ∈ I := fun i =>
      Finset.mem_image_of_mem _ (Finset.mem_range.2 i.2)
    set g : (I → ℝ) → ℝ≥0∞ := fun v => f (E.c x, fun i => E.c x + v ⟨_, hmem i⟩) with hg
    have hgm : Measurable g := hf.comp (measurable_const.prodMk (Measurable.of_eval fun i =>
      measurable_const.add (measurable_pi_apply _)))
    have a1 : ∫⁻ ω, f (E.c x, fun i => E.c x + E.Y i ω) ∂E.P0 = ∫⁻ v, g v ∂(BrownianReal.projectiveFamily I) := by
      have h := hB0.toIsPreBrownianReal.hasLaw I
      rw [← h.map_eq, lintegral_map' hgm.aemeasurable h.aemeasurable]
      refine lintegral_congr_ae ?_
      filter_upwards [E.ae_Y] with ω hω
      simp only [hg]
      exact congrArg (fun z => f (E.c x, z)) (funext fun i => congrArg (E.c x + ·) (hω i.val))
    have a2 : ∫⁻ X, f (E.c x, fun i => E.c x + X (u i).toNNReal) ∂P = ∫⁻ v, g v ∂(BrownianReal.projectiveFamily I) := by
      have h := hB.toIsPreBrownianReal.hasLaw I
      have hm : Measurable fun X : ℝ≥0 → ℝ => f (E.c x, fun i => E.c x + X (u i).toNNReal) :=
        hf.comp (measurable_const.prodMk (Measurable.of_eval fun i =>
          measurable_const.add (measurable_pi_apply _)))
      rw [← hPB.2, lintegral_map' hm.aemeasurable hPB.1, ← h.map_eq,
        lintegral_map' hgm.aemeasurable h.aemeasurable]
      rfl
    rw [a1, a2]

end IGBlueprint.Piece

namespace IGBlueprint.Root80_4

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

/-! ## The records are standard Borel (copy of `neon4/lean/IGBlueprint/Lib/N79_1Standard.lean`) -/

theorem standard_of_equiv {α β : Type*} [mα : MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    (e : α ≃ᵐ β) : StandardBorelSpace α := by
  obtain ⟨tβ, hbβ, hpβ⟩ := StandardBorelSpace.polish (α := β)
  letI t : TopologicalSpace α := TopologicalSpace.induced e inferInstance
  have h : α ≃ₜ β :=
    { e.toEquiv with
      continuous_toFun := continuous_induced_dom
      continuous_invFun := by
        refine continuous_induced_rng.2 ?_
        have : (e ∘ e.toEquiv.invFun) = id := funext e.toEquiv.right_inv
        rw [this]
        exact continuous_id }
  have : PolishSpace α := h.isClosedEmbedding.polishSpace
  have : BorelSpace α := by
    refine ⟨?_⟩
    exact e.measurableEmbedding.comap_eq.symm.trans
      ((congrArg (MeasurableSpace.comap e) hbβ.measurable_eq).trans borel_comap.symm)
  infer_instance

theorem standard_of_observed {Ω X : Type} [MeasurableSpace X] [StandardBorelSpace X] (F : Ω → X) (G : X → Ω)
    (hG : ∀ ω, G (F ω) = ω) (hF : ∀ x, F (G x) = x) : @StandardBorelSpace Ω (observed F) := by
  letI : MeasurableSpace Ω := observed F
  refine standard_of_equiv
    { toFun := F, invFun := G, left_inv := hG, right_inv := hF,
      measurable_toFun := comap_measurable F, measurable_invFun := ?_ }
  refine measurable_comap_iff.2 ?_
  have : F ∘ G = id := funext hF
  show Measurable (F ∘ G)
  rw [this]
  exact measurable_id

theorem option_standard {α : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] :
    StandardBorelSpace (Option α) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let s : Set (Bool × α) := {x | x.1 = true ∨ x.2 = a₀}
  have hs : MeasurableSet s :=
    (measurable_fst (measurableSet_singleton true)).union (measurable_snd (measurableSet_singleton a₀))
  have := hs.standardBorel
  let f : Option α → s := fun o => o.elim ⟨(false, a₀), Or.inr rfl⟩ fun a => ⟨(true, a), Or.inl rfl⟩
  let g : s → Option α := fun x => if x.1.1 then some x.1.2 else none
  have hsome : Measurable (some : α → Option α) := by
    refine measurable_generateFrom fun B hB => ?_
    rcases hB with rfl | ⟨A, hA, rfl⟩
    · have : (some : α → Option α) ⁻¹' {none} = ∅ := by ext; simp
      rw [this]; exact MeasurableSet.empty
    · rwa [(Option.some_injective α).preimage_image]
  have hk : Measurable (fun o : Option α => (f o).1) := by
    intro B hB
    have e : (fun o => (f o).1) ⁻¹' B =
        some '' ((fun a => ((true, a) : Bool × α)) ⁻¹' B) ∪ ({none} ∩ {_o | (false, a₀) ∈ B}) := by
      ext (_ | a) <;> simp [f]
    rw [e]
    refine (MeasurableSpace.measurableSet_generateFrom
      (Or.inr ⟨_, measurable_prodMk_left hB, rfl⟩)).union ?_
    by_cases h : (false, a₀) ∈ B
    · simp only [h, setOf_true, inter_univ]
      exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    · simp only [h, setOf_false, inter_empty]; exact MeasurableSet.empty
  have hf : Measurable f := hk.subtype_mk
  refine standard_of_equiv
    { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_, measurable_toFun := hf, measurable_invFun := ?_ }
  · rintro (_ | a) <;> simp [f, g]
  · rintro ⟨⟨b, a⟩, h⟩
    cases b
    · have : a = a₀ := h.resolve_left (by simp)
      subst this
      simp [f, g]
    · simp [f, g]
  · exact Measurable.ite ((measurable_fst.comp measurable_subtype_coe) (measurableSet_singleton true))
      (hsome.comp (measurable_snd.comp measurable_subtype_coe)) measurable_const

theorem list_standard {α : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] :
    StandardBorelSpace (List α) := by
  classical
  have : StandardBorelSpace (Option α) := option_standard
  let E : List α → (ℕ → Option α) := fun l i => l[i]?
  let s : Set (ℕ → Option α) := {f | ∃ n, ∀ i, f i = none ↔ n ≤ i}
  have hs : MeasurableSet s := by
    have : s = ⋃ n, ⋂ i, {f : ℕ → Option α | f i = none ↔ n ≤ i} := by
      ext f; simp [s]
    rw [this]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i => ?_
    have hnone : MeasurableSet ({none} : Set (Option α)) :=
      MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    have h0 : MeasurableSet {f : ℕ → Option α | f i = none} := by
      show MeasurableSet ((fun f : ℕ → Option α => f i) ⁻¹' {none})
      exact measurable_pi_apply i hnone
    by_cases h : n ≤ i
    · simpa only [h, iff_true] using h0
    · simp only [h, iff_false]; exact h0.compl
  have := hs.standardBorel
  have hmem : ∀ l, E l ∈ s := fun l => ⟨l.length, fun i => List.getElem?_eq_none_iff⟩
  choose len hlen using fun f : s => f.2
  have hsome : ∀ (f : s) (i : Fin (len f)), (f.1 i).isSome := fun f i => by
    rw [Option.isSome_iff_ne_none, Ne, hlen f]
    exact not_le.2 i.2
  let D : s → List α := fun f => List.ofFn fun i : Fin (len f) => (f.1 i).get (hsome f i)
  have hED : ∀ f : s, E (D f) = f.1 := by
    intro f
    funext i
    simp only [E, D, List.getElem?_ofFn]
    split_ifs with h
    · simp
    · exact ((hlen f i).2 (not_lt.1 h)).symm
  have hinj : Function.Injective E := fun a b h => List.ext_getElem? fun i => congrFun h i
  refine standard_of_equiv
    { toFun := fun l => ⟨E l, hmem l⟩, invFun := D, left_inv := fun l => hinj (hED _),
      right_inv := fun f => Subtype.ext (hED f),
      measurable_toFun := (comap_measurable E).subtype_mk, measurable_invFun := ?_ }
  refine measurable_comap_iff.2 ?_
  have : E ∘ D = Subtype.val := funext hED
  show Measurable (E ∘ D)
  rw [this]
  exact measurable_subtype_coe

set_option synthInstance.maxSize 1000 in
theorem outer_standard : StandardBorelSpace OuterObservation := by
  have : StandardBorelSpace Marks := list_standard (α := ℝ × ℝ)
  exact standard_of_observed
    (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

set_option synthInstance.maxSize 1000 in
theorem cut_standard : StandardBorelSpace AnnularCut := by
  have : StandardBorelSpace OuterObservation := outer_standard
  exact standard_of_observed
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

theorem cut_tuple : Measurable
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force)) :=
  comap_measurable _

theorem cut_outer : Measurable (fun I : AnnularCut => I.outer) := measurable_fst.comp cut_tuple
theorem cut_stub : Measurable (fun I : AnnularCut => I.stub) :=
  measurable_fst.comp (measurable_snd.comp cut_tuple)
theorem cut_modulus : Measurable (fun I : AnnularCut => I.modulus) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp cut_tuple)))
theorem cut_driver : Measurable (fun I : AnnularCut => I.driver) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp cut_tuple))))
theorem cut_force : Measurable (fun I : AnnularCut => I.force) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp cut_tuple))))

/-! ## The strict prefix relation is Borel (proof of `Lib.N42_2.measurable_prefix`, whose module cannot be
imported here) -/

attribute [-instance] IGBlueprint.curveTopology in
theorem measurable_strictPrefix : MeasurableSet {q : Curve × Curve | q.1.StrictPrefix q.2} := by
  have key : ∀ D q : Curve, D.Prefix q ↔ ∀ n : ℕ, ∃ m : ℕ,
      dist D (q.part 0 ((TopologicalSpace.denseSeq unitInterval m : unitInterval) : ℝ)) < 1 / ((n : ℝ) + 1) := by
    intro D q
    have hg : Continuous fun t : unitInterval => q.part 0 (t : ℝ) :=
      (N5_4.continuous_prefix q).comp continuous_subtype_val
    have h1 : D.Prefix q ↔ D ∈ range fun t : unitInterval => q.part 0 (t : ℝ) :=
      ⟨fun ⟨t, ht, e⟩ => ⟨⟨t, ht⟩, e⟩, fun ⟨t, e⟩ => ⟨t, t.2, e⟩⟩
    have h2 : (range fun t : unitInterval => q.part 0 (t : ℝ)) =
        closure (range ((fun t : unitInterval => q.part 0 (t : ℝ)) ∘
          TopologicalSpace.denseSeq unitInterval)) := by
      refine Subset.antisymm ?_
        (closure_minimal (by rintro _ ⟨m, rfl⟩; exact ⟨_, rfl⟩) (isCompact_range hg).isClosed)
      exact hg.range_subset_closure_image_dense (TopologicalSpace.denseRange_denseSeq unitInterval) |>.trans
        (closure_mono (by rw [range_comp]))
    rw [h1, h2, Metric.mem_closure_iff]
    constructor
    · intro h n
      obtain ⟨_, ⟨m, rfl⟩, h3⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨m, h3⟩
    · intro h ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨m, hm⟩ := h n
      exact ⟨_, ⟨m, rfl⟩, hm.trans hn⟩
  have e : {q : Curve × Curve | q.1.Prefix q.2} = ⋂ n : ℕ, ⋃ m : ℕ,
      {q : Curve × Curve | dist q.1
        (q.2.part 0 ((TopologicalSpace.denseSeq unitInterval m : unitInterval) : ℝ)) < 1 / ((n : ℝ) + 1)} := by
    ext q
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
    exact key q.1 q.2
  have hpre : MeasurableSet {q : Curve × Curve | q.1.Prefix q.2} := by
    rw [e]
    have hp : ∀ t : ℝ, Measurable fun c : Curve => c.part 0 t := fun t =>
      CurveMeas.measurable_part.comp (measurable_id.prodMk (measurable_const (a := ((0, t) : ℝ × ℝ))))
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => ?_
    exact measurableSet_lt (measurable_fst.dist ((hp _).comp measurable_snd)) measurable_const
  exact hpre.inter (isClosed_eq continuous_fst continuous_snd).measurableSet.compl

/-! ## The nodes taken as hypotheses, word for word -/

def N79_1 : Prop :=
  ∀ (p : PairParameters) (I : AnnularCut) (hp : p.good)
    (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p),
    I.twoGraphs p (I.experiment p) ∧
      (∀ A, I.twoGraphs p A → A =ᵐ[I.gaussian p] I.experiment p) ∧
      0 < I.successProbability p ∧
      I.twoRules p (I.selected p) ∧
      (∀ R, I.twoRules p R → R = I.selected p) ∧
      (∀ R : Measure OuterTrial, OuterTrial.observationKernel p R →
        Given (normalize (R.restrict {x | x.test = true})) OuterTrial.data OuterTrial.crossing
          (fun J => J.selected p)) ∧
      AnnularCut.growthMeasurable p ∧
      ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s) ∧ I.restarts p s ∧ I.growsAlong p s

def N80_1 : Prop :=
  ∀ (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p),
    (∃ c s₀, 0 < c ∧ ∀ I : AnnularCut, I.marked → I.outer = M → s₀ ≤ I.modulus →
      let K := pt ⁻¹' I.fill
      let U := win (pt ⁻¹' M.region)
      |I.modulus+I.time-Real.log I.radius| ≤ c*Real.exp I.time ∧
      Metric.diam ((localCoord (InverseOn M.diskChart disc)) '' K) ≤ 8*Real.exp (-I.modulus) ∧
      ENNReal.ofReal I.modulus =
        sInf {v | ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧ v = greenEnergy U ν}) ∧
    (∀ (C : ℝ → AnnularCut) (a b : ℝ),
      (∀ t ∈ Icc a b, (C t).marked ∧ (C t).time = t ∧ (C t).outer = M) →
      (∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u → (C t).stub.StrictPrefix (C u).stub) →
      annClockLaw M C a b ∧
        ∀ E ⊆ Icc a b, volume E = 0 → volume ((fun t => (C t).modulus) '' E) = 0) ∧
    ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      ∀ᵐ s ∂(volume.restrict (Ioo 0 I.modulus)),
        ∀ᵐ h ∂I.gaussian p,
          let J := I.unselectedGrowth p s h
          J.separated ∧ J.stub.finish ∉ I.fill ∧
            ∀ A, I.lineBefore p h false A → ((A.map (I.logPoint ∘ value)).times J.stub.finish).encard ≤ 1

def N80_2 : Prop :=
  ∀ (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p)
    (a : ℝ) (ha : a ∈ Ioo 0 1),
    let L := Real.log a⁻¹
    ∃ s₀ > L, ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      s₀ ≤ I.modulus → testCircle I a →
      NormalAt ((I.gaussian p).map (fixedCircle p I a))
        (L*I.slope p) (L-L^2/I.modulus) ∧
      (∀ s ∈ Ioo s₀ I.modulus,
        (∀ᵐ J ∂I.growthLaw p s, testCircle J a ∧ J.separated) →
        NormalAt ((I.growthLaw p s).map (fun J => J.slope p-I.slope p)) 0
          (s⁻¹-I.modulus⁻¹)) ∧
      ∀ F : Fld I.window → AnnularCut, AEMeasurable F (I.gaussian p) →
        (∀ᵐ h ∂I.gaussian p, I.grownIn p h (F h).modulus (F h) ∧
          (F h).modulus ∈ Icc (I.modulus-2) I.modulus ∧ testCircle (F h) a) →
        Conditional (I.gaussian p) F id
          (fun J R => HasLawOn R (restrictField J.window) (J.gaussian p)) →
        2 < I.modulus →
        (∫ h, ((F h).slope p-I.slope p)^2 ∂I.gaussian p) ≤
          (I.modulus-2)⁻¹-I.modulus⁻¹

def N80_3 : Prop :=
  ∀ (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p),
    ∃ s₀, ∀ a b C : ℝ, s₀ ≤ a → a ≤ b → 0 ≤ C →
      ∃ ε > (0 : ℝ≥0∞), ∀ I : AnnularCut,
        I.marked → I.separated → I.outer = M → I.modulus ∈ Icc a b →
        |I.slope p| ≤ C → ε ≤ I.successProbability p


/-! ## The named pieces -/

/-- PIECE `Entrance` (pure probability, no geometry): an entrance law of Brownian motion seen at the times
`u n ↓ 0`, with a σ-finite base, has a limit and is Brownian motion started from the limit. -/
def Entrance : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (R : Measure Ω) (C : ℕ → Ω → ℝ) (u : ℕ → ℝ),
    (∀ n, 0 < u n) → StrictAnti u → Tendsto u atTop (𝓝 0) → (∀ n, AEMeasurable (C n) R) →
    (∀ c : ℝ, R {x | |C 0 x| ≤ c} < ⊤) →
    (∀ n (f : ℝ × (Fin n → ℝ) → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (C n x, fun i => C i x - C (i+1) x) ∂R =
        ∫⁻ x, ∫⁻ y, f (C n x, y) ∂(Measure.pi fun i : Fin n => gaussianReal 0 (u i - u (i+1)).toNNReal) ∂R) →
    ∃ c : Ω → ℝ, AEMeasurable c R ∧ (∀ᵐ x ∂R, Tendsto (fun n => C n x) atTop (𝓝 (c x))) ∧
      (∀ a : ℝ, R {x | |c x| ≤ a} < ⊤) ∧
      ∀ P : Measure (ℝ≥0 → ℝ),
        (∃ (N : Experiment) (B : ℝ≥0 → N.space → ℝ),
          IsBrownianReal B N.law ∧ HasLawOn N.law (fun ω t => B t ω) P) →
        ∀ n (f : ℝ × (Fin (n+1) → ℝ) → ℝ≥0∞), Measurable f →
          ∫⁻ x, f (c x, fun i => C i x) ∂R = ∫⁻ x, ∫⁻ X, f (c x, fun i => c x + X (u i).toNNReal) ∂P ∂R

/-! The piece (ig-general, 23 December 2026). Replace the sorry; not a word of the statement changes. -/

theorem entrance : Entrance := by
  intro Ω _ R C u hu0 hua hul hC hfin hlaw
  exact IGBlueprint.Piece.entrance_law Ω R C u hu0 hua hul hC hfin hlaw

end IGBlueprint.Root80_4

#print axioms IGBlueprint.Root80_4.entrance
