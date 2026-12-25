import MoT.S06P8D
import MoT.Sk06d

/-!
# 6.P8, part E: the law `Q_ρ`, and independent sequences with this law

Almost every field with the law `Q_ρ` is seen from its first hit of `ρ`; its radial part at the section `x = 1` is normal with variance two, so it is above and below each
number with positive probability; hence in an independent sequence both happen infinitely often. The thinning is Borel up to a null set of such sequences.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P8

open Anc6 Sk06

/-- `Q_ρ` as the image under the map of its definition. -/
def hitMap (γ c ρ : ℝ) (p : TwoSided × HField) : Fl := toStrip γ (radField γ (Anc.firstDown 2 c ρ p.1) p.2)

theorem firstDown_good (c ρ : ℝ) {b : TwoSided} (hb : S06O2.GoodTwo b) : S06O2.GoodPath (Anc.firstDown 2 c ρ b) := by
  obtain ⟨hc0, C', hC', hc⟩ := S06O2.condPos_good (v := 2) (d := c) (by norm_num) hb.2.1
  obtain ⟨h0, C, hC, h⟩ := hb.1
  have hs := Real.sqrt_nonneg 2
  have e : Anc.firstDown 2 c ρ b = fun x => ρ + if 0 ≤ x then (fun t : ℝ≥0 => √2 * b.1 t - c * t) x.toNNReal else
      (fun t => -condPos 2 c b.2.1 t) (-x).toNNReal := by
    funext x; unfold Anc.firstDown
    split_ifs with hx
    · simp only [Real.coe_toNNReal _ hx]; ring
    · ring
  have hg := S06O2.glue_good (r := fun t : ℝ≥0 => √2 * b.1 t - c * t) (l := fun t => -condPos 2 c b.2.1 t)
    (by fun_prop) (continuous_condPos _ _ _).neg (by simp [h0]) (by simp [hc0])
    ⟨√2 * C + |c|, by positivity, fun t => by
      have ht : (0 : ℝ) ≤ t := t.2
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht, add_mul, mul_assoc]
      have : (t : ℝ) ≤ (1 + t) ^ 3 := by nlinarith [pow_nonneg ht 3, pow_nonneg ht 2]
      gcongr
      exact h t⟩ ⟨C', hC', fun t => by rw [abs_neg]; exact hc t⟩
  obtain ⟨h1, C₁, hC₁, h2⟩ := hg
  rw [e]
  refine ⟨continuous_const.add h1, |ρ| + C₁, by positivity, fun x => (abs_add_le _ _).trans ?_⟩
  have h3 : 1 ≤ (1 + |x|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg x])
  have h4 := h2 x
  have h5 := abs_nonneg ρ
  nlinarith

/-- What holds for almost every sample of `Q_ρ`. -/
theorem ae_hitMap (γ c ρ : ℝ) : ∀ᵐ p ∂fieldSample hWin latH, S06O2.ModeGood (hitMap γ c ρ p) ∧
    S06O2.mode 0 (hitMap γ c ρ p) = Anc.firstDown 2 c ρ p.1 ∧ (p.1.1 : HalfPath) 0 = 0 := by
  have h1 : ∀ᵐ p ∂fieldSample hWin latH, S06O2.GoodTwo p.1 := Measure.quasiMeasurePreserving_fst.ae S06O2.ae_goodTwo
  have h2 : ∀ᵐ p ∂fieldSample hWin latH, S06P8A.GoodLat p.2 := Measure.quasiMeasurePreserving_snd.ae (S06O2.ae_lateral.and MoT.S06P1B.lateral_mode_zero)
  filter_upwards [h1, h2] with p a b
  exact ⟨(S06P8A.mode_rad γ (firstDown_good c ρ a) b).1, (S06P8A.mode_rad γ (firstDown_good c ρ a) b).2, a.1.1⟩

/-- A Borel set of fields which are seen from their first hit of `ρ`. -/
def startB (ρ : ℝ) : Set Fl := {K | S06O2.ModeGood K} ∩ ({K | S06O2.mode 0 K 0 = ρ} ∩ ⋂ q : ℚ, {K | (q : ℝ) ≤ 0 → S06O2.mode 0 K q ≤ ρ})

theorem measurableSet_startB (ρ : ℝ) : MeasurableSet (startB ρ) := by
  refine S06O2.measurableSet_modeGood.inter ((measurable_mode_at 0 (measurableSet_singleton ρ)).inter (MeasurableSet.iInter fun q => ?_))
  by_cases h : (q : ℝ) ≤ 0
  · simp only [h, true_imp_iff]; exact measurableSet_le (measurable_mode_at q) measurable_const
  · simp only [h, false_imp_iff]; exact MeasurableSet.univ

theorem start_of_mem {ρ : ℝ} {K : Fl} (h : K ∈ startB ρ) : Start ρ K ∧ S06O2.ModeGood K := by
  obtain ⟨h1, h2, h3⟩ := h
  have hc := h1.continuous 0
  rw [← S06O3.mode_eq h1 0] at hc
  refine ⟨⟨hc, by rw [S06O3.mode_eq h1 0]; exact h2, fun x hx => ?_⟩, h1⟩
  by_contra hlt
  have hlt : ρ < mode 0 K x := not_le.1 hlt
  have hx0 : x < 0 := lt_of_le_of_ne hx fun h => by
    rw [h, S06O3.mode_eq h1 0] at hlt
    exact hlt.ne' h2
  have ho : IsOpen (mode 0 K ⁻¹' Ioi ρ ∩ Iio 0) := (isOpen_Ioi.preimage hc).inter isOpen_Iio
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨x, hlt, hx0⟩
  have h4 := mem_iInter.1 h3 q (le_of_lt hq.2)
  rw [← S06O3.mode_eq h1 0] at h4
  exact absurd hq.1 (not_lt.2 h4)

variable {γ c ρ : ℝ}

theorem ae_start (hm : AEMeasurable (hitMap γ c ρ) (fieldSample hWin latH)) : ∀ᵐ K ∂hitLaw γ c ρ, K ∈ startB ρ := by
  refine (ae_map_iff hm (measurableSet_startB ρ)).2 ?_
  filter_upwards [ae_hitMap γ c ρ] with p ⟨h1, h2, h3⟩
  refine ⟨h1, ?_, mem_iInter.2 fun q hq => ?_⟩
  · show S06O2.mode 0 _ 0 = ρ
    rw [h2, Anc.firstDown, ite_eq_left le_rfl]; simp [h3]
  · show S06O2.mode 0 _ (q : ℝ) ≤ ρ
    rw [h2]
    rcases hq.eq_or_lt with h | h
    · rw [h, Anc.firstDown, ite_eq_left le_rfl]; simp [h3]
    · rw [Anc.firstDown, ite_eq_right (not_le.2 h)]
      linarith [condPos_nonneg 2 c p.1.2.1 (-(q : ℝ)).toNNReal]

/-- The radial part at `x = 1` lies in each nonempty open set with positive probability. -/
theorem pos_open (hm : AEMeasurable (hitMap γ c ρ) (fieldSample hWin latH)) {O : Set ℝ} (hO : IsOpen O) (hne : O.Nonempty) :
    hitLaw γ c ρ {K | S06O2.mode 0 K 1 ∈ O} ≠ 0 := by
  have hO1 : IsOpen {x : ℝ | ρ + √2 * x - c ∈ O} := hO.preimage (by fun_prop)
  have hne1 : {x : ℝ | ρ + √2 * x - c ∈ O}.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    have h2 : √2 ≠ 0 := by positivity
    refine ⟨(y + c - ρ) / √2, ?_⟩
    show ρ + √2 * ((y + c - ρ) / √2) - c ∈ O
    rw [mul_div_cancel₀ _ h2]
    convert hy using 1; ring
  have h1 : (wiener.map fun b : HalfPath => b 1) {x : ℝ | ρ + √2 * x - c ∈ O} ≠ 0 := by
    rw [(isWiener_wiener.toIsPreBrownianReal.hasLaw_eval 1).map_eq]
    intro h
    exact hO1.measure_ne_zero volume hne1 (gaussianReal_absolutelyContinuous' 0 one_ne_zero h)
  have hev : Measurable fun b : HalfPath => b 1 := ContinuousMap.measurable_eval 1
  rw [Measure.map_apply hev hO1.measurableSet] at h1
  have h2 : (fieldSample hWin latH) ((fun p : TwoSided × HField => p.1.1) ⁻¹' ((fun b : HalfPath => b 1) ⁻¹' {x : ℝ | ρ + √2 * x - c ∈ O})) ≠ 0 := by
    have hp : MeasurePreserving (fun p : TwoSided × HField => p.1.1) (fieldSample hWin latH) wiener :=
      measurePreserving_fst.comp measurePreserving_fst
    rwa [hp.measure_preimage (hev hO1.measurableSet).nullMeasurableSet]
  intro h
  refine h2 ?_
  have hS : MeasurableSet {K : Fl | S06O2.mode 0 K 1 ∈ O} := measurable_mode_at 1 hO.measurableSet
  have h3 : (fieldSample hWin latH) (hitMap γ c ρ ⁻¹' {K | S06O2.mode 0 K 1 ∈ O}) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hm hS]; exact h
  refine measure_mono_null_ae ?_ h3
  filter_upwards [ae_hitMap γ c ρ] with p hp h5
  have h4 := hp.2.1
  show S06O2.mode 0 (hitMap γ c ρ p) 1 ∈ O
  rw [h4, Anc.firstDown, ite_eq_left zero_le_one, Real.toNNReal_one, mul_one]
  exact h5

/-! ## Independent sequences -/

theorem frequently_mem {q : Measure Fl} [IsProbabilityMeasure q] {S : Set Fl} (hS : MeasurableSet S) (h : q S ≠ 0) :
    ∀ᵐ L ∂Measure.infinitePi fun _ : ℕ => q, ∃ᶠ j in atTop, L j ∈ S := by
  have hind : iIndepSet (fun j : ℕ => {L : ℕ → Fl | L j ∈ S}) (Measure.infinitePi fun _ : ℕ => q) := by
    have h1 : iIndepFun (fun (j : ℕ) (L : ℕ → Fl) => L j) (Measure.infinitePi fun _ : ℕ => q) :=
      iIndepFun_infinitePi (P := fun _ : ℕ => q) (X := fun _ K => K) fun _ => measurable_id
    exact iIndepSet_iff_meas_biInter (fun j => measurable_pi_apply j hS) |>.2 fun s =>
      h1.meas_biInter (S := s) (s := fun j => {L : ℕ → Fl | L j ∈ S}) fun j _ => ⟨S, hS, rfl⟩
  have hq : ∀ j, (Measure.infinitePi fun _ : ℕ => q) {L : ℕ → Fl | L j ∈ S} = q S := fun j =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => q) j).measure_preimage hS.nullMeasurableSet
  have h2 := measure_limsup_eq_one (μ := Measure.infinitePi fun _ : ℕ => q) (s := fun j : ℕ => {L : ℕ → Fl | L j ∈ S}) (fun j => measurable_pi_apply j hS) hind (by
    simp only [hq]; exact ENNReal.tsum_const_eq_top_of_ne_zero h)
  have h3 : MeasurableSet (limsup (fun j : ℕ => {L : ℕ → Fl | L j ∈ S}) atTop) := MeasurableSet.measurableSet_limsup fun j => measurable_pi_apply j hS
  have h4 := (prob_compl_eq_zero_iff h3).2 h2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h4] with L hL
  exact mem_limsup_iff_frequently_mem.1 (not_not.1 hL)

/-- What holds for almost every sequence of independent marks of the level `ρ`. -/
structure GoodList (ρ : ℝ) (L : ℕ → Fl) : Prop where
  start : ∀ j, Start ρ (L j) ∧ S06O2.ModeGood (L j)
  above : ∀ a : ℕ, ∃ᶠ j in atTop, (a : ℝ) < mode 0 (L j) 1
  below : ∃ᶠ j in atTop, mode 0 (L j) 1 < 0

theorem ae_goodList (hm : AEMeasurable (hitMap γ c ρ) (fieldSample hWin latH)) : ∀ᵐ L ∂Measure.infinitePi fun _ : ℕ => hitLaw γ c ρ, GoodList ρ L := by
  have h1 : ∀ᵐ L ∂Measure.infinitePi fun _ : ℕ => hitLaw γ c ρ, ∀ j, L j ∈ startB ρ := ae_all_iff.2 fun j =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => hitLaw γ c ρ) j).quasiMeasurePreserving.ae (ae_start hm)
  have h2 : ∀ᵐ L ∂Measure.infinitePi fun _ : ℕ => hitLaw γ c ρ, ∀ a : ℕ, ∃ᶠ j in atTop, L j ∈ {K : Fl | S06O2.mode 0 K 1 ∈ Ioi (a : ℝ)} :=
    ae_all_iff.2 fun a => frequently_mem (measurable_mode_at 1 measurableSet_Ioi) (pos_open hm isOpen_Ioi nonempty_Ioi)
  have h3 : ∀ᵐ L ∂Measure.infinitePi fun _ : ℕ => hitLaw γ c ρ, ∃ᶠ j in atTop, L j ∈ {K : Fl | S06O2.mode 0 K 1 ∈ Iio (0 : ℝ)} :=
    frequently_mem (measurable_mode_at 1 measurableSet_Iio) (pos_open hm isOpen_Iio nonempty_Iio)
  filter_upwards [h1, h2, h3] with L a b d
  have e : ∀ j, mode 0 (L j) = S06O2.mode 0 (L j) := fun j => S06O3.mode_eq (a j).1 0
  refine ⟨fun j => start_of_mem (a j), fun n => (b n).mono fun j hj => ?_, d.mono fun j hj => ?_⟩
  · rw [e]; exact hj
  · rw [e]; exact hj

theorem GoodList.infinite {L : ℕ → Fl} (h : GoodList ρ L) (ρ' : ℝ) : {j | Up ρ' (L j)}.Infinite := by
  obtain ⟨a, ha⟩ := exists_nat_ge ρ'
  exact Nat.frequently_atTop_iff_infinite.1 ((h.above a).mono fun j hj => ⟨1, ha.trans hj.le⟩)

/-- The sequence is not constant from any place on. -/
theorem GoodList.not_const {L : ℕ → Fl} (h : GoodList ρ L) (k : ℕ) : ¬ ∀ j, k ≤ j → L j = L k := fun hc => by
  obtain ⟨i, hi, h1⟩ := (frequently_atTop.1 (h.above 0)) k
  obtain ⟨j, hj, h2⟩ := (frequently_atTop.1 h.below) k
  rw [hc i hi] at h1
  rw [hc j hj] at h2
  rw [Nat.cast_zero] at h1
  exact lt_asymm h1 h2

/-- **The thinning is measurable** up to a null set of independent sequences. -/
theorem aemeasurable_thinList (hm : AEMeasurable (hitMap γ c ρ) (fieldSample hWin latH)) {ρ' : ℝ} (hρ : ρ < ρ') :
    AEMeasurable (thinList ρ') (Measure.infinitePi fun _ : ℕ => hitLaw γ c ρ) :=
  ⟨thinB ρ', measurable_thinB ρ', (ae_goodList hm).mono fun _ hL => (thinB_eq hρ hL.start (hL.infinite ρ')).symm⟩

end MoT.S06P8
