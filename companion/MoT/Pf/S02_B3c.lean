import MoT.POIA
import MoT.Pf.S02_B3Def

/-!
# Section 2, piece B3, helper c: the label measure, the Laplace formula, and the good realisations

`lab m` is the measure on labels which gives to a set the sum of the sizes of the atoms of `m` with
  label in it.
`laplace_lab`: `E exp(-q · lab(B)) = exp(-|B| q^β)`. `ae_good`: almost every realisation has finite
  sums, charges every
interval, has infinite total mass, no mass at label zero, and no diffuse part.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter MoT.Lev
open scoped NNReal ENNReal Topology

namespace MoT.Pf.S02_B3

/-! ## Labels: Lebesgue measure on `ℝ≥0` -/

lemma leb_apply {A : Set ℝ≥0} (hA : MeasurableSet A) : leb A =
  volume (Real.toNNReal ⁻¹' A ∩ Ici 0) := by
  rw [leb, Measure.map_apply measurable_real_toNNReal hA,
    Measure.restrict_apply (measurable_real_toNNReal hA)]

lemma leb_singleton (a : ℝ≥0) : leb {a} = 0 := by
  rw [leb_apply (measurableSet_singleton a)]
  refine measure_mono_null (t := {(a : ℝ)}) (fun x hx => ?_) Real.volume_singleton
  obtain ⟨h1, h2⟩ := hx
  rw [mem_preimage, mem_singleton_iff] at h1
  rw [mem_singleton_iff, ← h1, Real.coe_toNNReal x h2]

lemma leb_Ioc (a b : ℝ≥0) : leb (Ioc a b) = ((b - a : ℝ≥0) : ℝ≥0∞) := by
  have h : Real.toNNReal ⁻¹' Ioc a b ∩ Ici 0 = Ioc (a : ℝ) b := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ici]
    constructor
    · rintro ⟨⟨h1, h2⟩, h0⟩
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal x h0] at h1
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal x h0] at h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have h0 : 0 ≤ x := a.2.trans h1.le
      rw [← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal x h0]
      exact ⟨⟨h1, h2⟩, h0⟩
  rw [leb_apply measurableSet_Ioc, h, Real.volume_Ioc, ENNReal.coe_nnreal_eq]
  rcases le_total a b with hab | hab
  · rw [NNReal.coe_sub hab]
  · rw [tsub_eq_zero_of_le hab, NNReal.coe_zero, ENNReal.ofReal_zero]
    exact ENNReal.ofReal_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hab))

lemma leb_Iic (b : ℝ≥0) : leb (Iic b) = (b : ℝ≥0∞) := by
  have h : Iic b = {0} ∪ Ioc 0 b := by
    ext x
    simp only [mem_Iic, mem_union, mem_singleton_iff, mem_Ioc]
    constructor
    · intro hx
      rcases eq_zero_or_pos x with h | h
      exacts [Or.inl h, Or.inr ⟨h, hx⟩]
    · rintro (h | h)
      exacts [h ▸ zero_le, h.2]
  refine le_antisymm ?_ ?_
  · rw [h]
    refine (measure_union_le _ _).trans ?_
    rw [leb_singleton, leb_Ioc, zero_add, tsub_zero]
  · refine le_trans ?_ (measure_mono (Ioc_subset_Iic_self (a := (0 : ℝ≥0))))
    rw [leb_Ioc, tsub_zero]

instance sigmaFinite_leb : SigmaFinite leb := by
  refine ⟨⟨⟨fun n => Iic (n : ℝ≥0), fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
  · rw [leb_Iic]
    exact ENNReal.coe_lt_top
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact ⟨n, hn⟩

instance sigmaFinite_stableJumps (β : ℝ) : SigmaFinite (stableJumps β) := by
  unfold stableJumps
  infer_instance

instance sigmaFinite_stableInt (β : ℝ) : SigmaFinite (stableInt β) := by
  unfold stableInt
  infer_instance

/-! ## The integral `∫ (1 - e^{-qx}) β/Γ(1-β) x^{-1-β} dx = q^β` -/

lemma lintegral_leb {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, f x ∂leb = ∫⁻ x in Ioi (0 : ℝ),
  f x.toNNReal := by
  rw [leb, lintegral_map hf measurable_real_toNNReal]
  exact setLIntegral_congr Ioi_ae_eq_Ici.symm

lemma lintegral_stableJumps (β : ℝ) {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂stableJumps β =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (β / Real.Gamma (1 - β) * x ^ (-1 - β)) * f x.toNNReal :=
        by
  have hg : Measurable fun x : ℝ≥0 => ENNReal.ofReal (β / Real.Gamma (1 - β) * (x : ℝ) ^ (-1 - β))
    :=
    ((measurable_coe_nnreal_real.pow_const _).const_mul _).ennreal_ofReal
  have h1 := lintegral_withDensity_eq_lintegral_mul leb hg hf
  unfold stableJumps
  rw [h1]
  refine (lintegral_leb (hg.mul hf)).trans (setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_)
  rw [Pi.mul_apply, Real.coe_toNNReal x (le_of_lt hx)]

/-- The tail: `∫_{x > s} β/Γ(1-β) x^{-1-β} dx = s^{-β}/Γ(1-β)`. -/
lemma lintegral_tail {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x in Ioi s, ENNReal.ofReal (β / Real.Gamma (1 - β) * x ^ (-1 - β)) =
      ENNReal.ofReal (s ^ (-β) / Real.Gamma (1 - β)) := by
  have hG : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (by linarith [hβ.2])
  have ha : -1 - β < -1 := by linarith [hβ.1]
  have hi : IntegrableOn (fun x : ℝ => β / Real.Gamma (1 - β) * x ^ (-1 - β)) (Ioi s) :=
    (integrableOn_Ioi_rpow_of_lt ha hs).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · congr 1
    rw [integral_const_mul, integral_Ioi_rpow_of_lt ha hs, show -1 - β + 1 = -β by ring]
    have := hβ.1.ne'
    field_simp
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx => ?_)
    exact mul_nonneg (div_nonneg hβ.1.le hG.le) (Real.rpow_nonneg (hs.trans hx).le _)

lemma lintegral_one_sub_exp {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) {q : ℝ} (hq : 0 < q) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (β / Real.Gamma (1 - β) * x ^ (-1 - β)) * ENNReal.ofReal (1
      - Real.exp (-(q * x))) =
      ENNReal.ofReal (q ^ β) := by
  have hG : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (by linarith [hβ.2])
  set g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (β / Real.Gamma (1 - β) * x ^ (-1 - β)) with hg
  set e : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (q * Real.exp (-(q * s))) with he
  have hgm : Measurable g := by fun_prop
  have hem : Measurable e := by fun_prop
  have hexp : ∀ x : ℝ, 0 < x → ENNReal.ofReal (1 - Real.exp (-(q * x))) = ∫⁻ s in Ioi (0 : ℝ),
    (Iio x).indicator e s := by
    intro x hx
    rw [setLIntegral_indicator measurableSet_Iio, Iio_inter_Ioi]
    have hi : IntegrableOn (fun s : ℝ => q * Real.exp (-(q * s))) (Ioo 0 x) :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun s => (mul_pos hq (Real.exp_pos
      _)).le)]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le]
    have hd : ∀ s ∈ uIcc (0 : ℝ) x, HasDerivAt (fun s => -Real.exp (-(q * s))) (q * Real.exp (-(q *
      s))) s := by
      intro s _
      have h1 : HasDerivAt (fun s => -(q * s)) (-q) s :=
        (((hasDerivAt_id' s).const_mul q).neg).congr_deriv (by ring)
      exact h1.exp.neg.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by
      fun_prop) _ _)]
    rw [mul_zero, neg_zero, Real.exp_zero]
    ring
  have hswap : ∫⁻ x in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), g x * (Iio x).indicator e s =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ), g x * (Iio x).indicator e s := by
    refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
    have h1 : Measurable fun p : ℝ × ℝ => {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p => e p.2) p :=
      (hem.comp measurable_snd).indicator (measurableSet_lt measurable_snd measurable_fst)
    exact (hgm.comp measurable_fst).mul h1
  calc ∫⁻ x in Ioi (0 : ℝ), g x * ENNReal.ofReal (1 - Real.exp (-(q * x)))
      = ∫⁻ x in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), g x * (Iio x).indicator e s := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        rw [hexp x hx, lintegral_const_mul _ (hem.indicator measurableSet_Iio)]
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ), g x * (Iio x).indicator e s := hswap
    _ = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (q / Real.Gamma (1 - β) * (s ^ ((1 - β) - 1) * Real.exp
      (-(q * s)))) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have h1 : ∀ x, g x * (Iio x).indicator e s = (Ioi s).indicator g x * e s := fun x => by
          by_cases h : s < x <;> simp [h]
        simp_rw [h1]
        rw [lintegral_mul_const _ (hgm.indicator measurableSet_Ioi),
          setLIntegral_indicator measurableSet_Ioi,
          Ioi_inter_Ioi, sup_of_le_left (le_of_lt hs), lintegral_tail hβ hs, he,
          ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (le_of_lt hs) _) hG.le)]
        congr 1
        rw [show (1 - β) - 1 = -β by ring]
        ring
    _ = ENNReal.ofReal (q ^ β) := by
        have h1b : (0 : ℝ) < 1 - β := by linarith [hβ.2]
        have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi h1b hq
        have hpos : 0 < (1 / q) ^ (1 - β) * Real.Gamma (1 - β) :=
          mul_pos (Real.rpow_pos_of_pos (by positivity) _) hG
        have hi : IntegrableOn (fun s : ℝ => s ^ ((1 - β) - 1) * Real.exp (-(q * s))) (Ioi 0) := by
          by_contra h
          rw [integral_undef h] at hval
          exact hpos.ne hval
        rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)]
        · congr 1
          rw [integral_const_mul, hval, one_div, Real.inv_rpow hq.le, ← Real.rpow_neg hq.le]
          have h2 : q * q ^ (-(1 - β)) = q ^ β := by
            conv_lhs => arg 1; rw [← Real.rpow_one q]
            rw [← Real.rpow_add hq]
            congr 1
            ring
          rw [← h2]
          field_simp
        · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs => ?_)
          exact mul_nonneg (div_nonneg hq.le hG.le) (mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _)
            (Real.exp_pos _).le)

lemma measurable_nexp' : Measurable MoT.POIA.nexp := by
  unfold MoT.POIA.nexp
  refine Measurable.ite (measurableSet_singleton ⊤) measurable_const ?_
  exact (ENNReal.measurable_toReal.neg.exp).ennreal_ofReal

lemma measurable_one_sub_nexp (q : ℝ≥0∞) : Measurable fun x : ℝ≥0 => 1 - MoT.POIA.nexp (q * x) :=
  (measurable_nexp'.comp (measurable_coe_nnreal_ennreal.const_mul q)).const_sub 1

/-- `∫ (1 - e^{-qx}) J(dx) = q^β`. -/
lemma lintegral_one_sub_nexp {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ x, (1 - MoT.POIA.nexp (ENNReal.ofReal q * x)) ∂stableJumps β = ENNReal.ofReal (q ^ β) := by
  rcases hq.eq_or_lt with h | hq
  · subst h
    rw [Real.zero_rpow hβ.1.ne']
    simp [MoT.POIA.nexp]
  have hm := measurable_one_sub_nexp (ENNReal.ofReal q)
  rw [lintegral_stableJumps β hm, ← lintegral_one_sub_exp hβ hq]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have h1 : ENNReal.ofReal q * (x.toNNReal : ℝ≥0∞) = ENNReal.ofReal (q * x) :=
    (ENNReal.ofReal_mul hq.le).symm
  have h2 : MoT.POIA.nexp (ENNReal.ofReal (q * x)) = ENNReal.ofReal (Real.exp (-(q * x))) := by
    rw [MoT.POIA.nexp, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (mul_pos hq hx).le]
  simp only [h1, h2]
  rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]

/-! ## The label measure and its Laplace formula -/

/-- The sum of the sizes of the atoms of `m`, as a measure on the labels. -/
def lab (m : Measure (ℝ≥0 × ℝ≥0)) : Measure ℝ≥0 := (m.withDensity fun p => (p.2 : ℝ≥0∞)).map
  Prod.fst

lemma lab_apply (m : Measure (ℝ≥0 × ℝ≥0)) {B : Set ℝ≥0} (hB : MeasurableSet B) :
    lab m B = ∫⁻ p in B ×ˢ univ, (p.2 : ℝ≥0∞) ∂m := by
  rw [lab, Measure.map_apply measurable_fst hB, withDensity_apply _ (measurable_fst hB), prod_univ]

lemma measurable_size : Measurable fun p : ℝ≥0 × ℝ≥0 => (p.2 : ℝ≥0∞) :=
  measurable_coe_nnreal_ennreal.comp measurable_snd

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × ℝ≥0)} {β : ℝ}

lemma aemeasurable_lab (hN : IsPoisson N (stableInt β) P) {B : Set ℝ≥0} (hB : MeasurableSet B) :
    AEMeasurable (fun ω => lab (N ω) B) P := by
  have h := MoT.POIA.aemeasurable_lintegral hN (f := (B ×ˢ univ).indicator fun p => (p.2 : ℝ≥0∞))
    (measurable_size.indicator (hB.prod .univ))
  refine h.congr (.of_forall fun ω => ?_)
  simp only [lab_apply _ hB, lintegral_indicator (hB.prod MeasurableSet.univ)]

/-- `E exp(-q lab(B)) = exp(-|B| q^β)`. -/
theorem laplace_lab (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P) {B : Set ℝ≥0} (hB :
  MeasurableSet B)
    {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ ω, MoT.POIA.nexp (ENNReal.ofReal q * lab (N ω) B) ∂P =
      MoT.POIA.nexp (leb B * ENNReal.ofReal (q ^ β)) := by
  set f : ℝ≥0 × ℝ≥0 → ℝ≥0∞ := (B ×ˢ univ).indicator fun p => ENNReal.ofReal q * (p.2 : ℝ≥0∞) with hf
  have hfm : Measurable f := (measurable_size.const_mul _).indicator (hB.prod .univ)
  have h1 : ∀ ω, ∫⁻ p, f p ∂N ω = ENNReal.ofReal q * lab (N ω) B := fun ω => by
    rw [hf, lintegral_indicator (hB.prod .univ), lintegral_const_mul _ measurable_size,
      lab_apply _ hB]
  have h2 : ∫⁻ p, (1 - MoT.POIA.nexp (f p)) ∂stableInt β = leb B * ENNReal.ofReal (q ^ β) := by
    have h3 : ∀ p : ℝ≥0 × ℝ≥0, 1 - MoT.POIA.nexp (f p) =
        B.indicator 1 p.1 * (1 - MoT.POIA.nexp (ENNReal.ofReal q * p.2)) := by
      intro p
      by_cases h : p.1 ∈ B
      · simp [hf, h]
      · simp [hf, h, MoT.POIA.nexp]
    have hm := measurable_one_sub_nexp (ENNReal.ofReal q)
    simp_rw [h3]
    unfold stableInt
    rw [lintegral_prod_mul (measurable_one.indicator hB).aemeasurable hm.aemeasurable,
      lintegral_indicator_one hB,
      lintegral_one_sub_nexp hβ hq]
  have h := MoT.POIA.laplace hN hfm
  simp_rw [h1] at h
  rw [h, h2]

/-! ## The good realisations -/

/-- The dyadic cell of level `k` and index `j`. -/
def cell (k j : ℕ) : Set ℝ≥0 := (fun v : ℝ≥0 => ⌊v * 2 ^ k⌋₊) ⁻¹' {j}

lemma measurableSet_cell (k j : ℕ) : MeasurableSet (cell k j) :=
  (Nat.measurable_floor.comp (measurable_id.mul_const _)) (measurableSet_singleton j)

lemma mem_cell (k : ℕ) (u : ℝ≥0) : u ∈ cell k ⌊u * 2 ^ k⌋₊ := rfl

lemma leb_cell (k j : ℕ) : leb (cell k j) ≠ ⊤ := by
  have h : cell k j ⊆ Iic ((j + 1 : ℝ≥0) / 2 ^ k) := fun v hv => by
    have h1 : ⌊v * 2 ^ k⌋₊ = j := hv
    rw [mem_Iic, le_div_iff₀ (by positivity), ← h1]
    exact (Nat.lt_floor_add_one _).le
  refine ne_top_of_le_ne_top ?_ (measure_mono h)
  rw [leb_Iic]
  exact ENNReal.coe_ne_top

lemma stableJumps_Ici {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) {ε : ℝ≥0} (hε : 0 < ε) : stableJumps β (Ici
  ε) ≠ ⊤ := by
  set c : ℝ≥0∞ := 1 - MoT.POIA.nexp (ENNReal.ofReal 1 * ε) with hc
  have hval : ∀ x : ℝ≥0, 1 - MoT.POIA.nexp (ENNReal.ofReal 1 * x) =
    ENNReal.ofReal (1 - Real.exp (-(x : ℝ))) := fun x => by
    rw [ENNReal.ofReal_one, one_mul, MoT.POIA.nexp, ite_eq_right ENNReal.coe_ne_top,
      ENNReal.coe_toReal,
      ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
  have hc0 : c ≠ 0 := by
    rw [hc, hval, Ne, ENNReal.ofReal_eq_zero, not_le, sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
    exact_mod_cast hε
  have h1 : c * stableJumps β (Ici ε) ≤ ENNReal.ofReal (1 ^ β) := by
    rw [← lintegral_one_sub_nexp hβ zero_le_one, ← setLIntegral_const]
    refine le_trans (setLIntegral_mono' measurableSet_Ici fun x hx => ?_)
      (setLIntegral_le_lintegral _ _)
    rw [hc, hval, hval]
    refine ENNReal.ofReal_le_ofReal (sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg ?_)) _)
    exact_mod_cast (hx : ε ≤ x)
  intro h
  rw [h, ENNReal.mul_top hc0] at h1
  exact ENNReal.ofReal_ne_top (top_le_iff.1 h1)

/-- What a realisation of the Poisson process satisfies almost surely. -/
structure Good (m : Measure (ℝ≥0 × ℝ≥0)) : Prop where
  fin : ∀ v, lab m (Iic v) ≠ ⊤
  pos : ∀ u v, u < v → lab m (Ioc u v) ≠ 0
  unb : lab m univ = ⊤
  zero : lab m {0} = 0
  atom : lab m {u | lab m {u} = 0} = 0

lemma nexp_eq_one_iff {x : ℝ≥0∞} : MoT.POIA.nexp x = 1 ↔ x = 0 := by
  unfold MoT.POIA.nexp
  split_ifs with h
  · simp [h]
  · rw [ENNReal.ofReal_eq_one, Real.exp_eq_one_iff, neg_eq_zero, ENNReal.toReal_eq_zero_iff,
    or_iff_left h]

lemma ae_fin [IsProbabilityMeasure P] (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P) :
    ∀ᵐ ω ∂P, ∀ v, lab (N ω) (Iic v) ≠ ⊤ := by
  have h : ∀ n : ℕ, ∀ᵐ ω ∂P, lab (N ω) (Iic (n : ℝ≥0)) ≠ ⊤ := by
    intro n
    have hB : MeasurableSet (Iic (n : ℝ≥0) ×ˢ (univ : Set ℝ≥0)) := measurableSet_Iic.prod .univ
    set f : ℝ≥0 × ℝ≥0 → ℝ≥0∞ := (Iic (n : ℝ≥0) ×ˢ univ).indicator fun p => (p.2 : ℝ≥0∞) with hf
    have hfm : Measurable f := measurable_size.indicator hB
    have hft : ∀ p, f p ≠ ⊤ := fun p => by
      rw [hf]
      by_cases h : p ∈ Iic (n : ℝ≥0) ×ˢ (univ : Set ℝ≥0)
      · rw [indicator_of_mem h]
        exact ENNReal.coe_ne_top
      · rw [indicator_of_notMem h]
        exact ENNReal.zero_ne_top
    have hM : ∫⁻ p, (1 - MoT.POIA.nexp (f p)) ∂stableInt β ≠ ⊤ := by
      have h3 : ∀ p : ℝ≥0 × ℝ≥0, 1 - MoT.POIA.nexp (f p) =
          (Iic (n : ℝ≥0)).indicator 1 p.1 * (1 - MoT.POIA.nexp (ENNReal.ofReal 1 * p.2)) := by
        intro p
        by_cases h : p.1 ∈ Iic (n : ℝ≥0)
        · have h' : p ∈ Iic (n : ℝ≥0) ×ˢ (univ : Set ℝ≥0) := ⟨h, trivial⟩
          rw [hf, indicator_of_mem h', indicator_of_mem h, Pi.one_apply, one_mul,
            ENNReal.ofReal_one, one_mul]
        · have h' : p ∉ Iic (n : ℝ≥0) ×ˢ (univ : Set ℝ≥0) := fun c => h c.1
          rw [hf, indicator_of_notMem h', indicator_of_notMem h, zero_mul]
          simp [MoT.POIA.nexp]
      have hm := measurable_one_sub_nexp (ENNReal.ofReal 1)
      simp_rw [h3]
      unfold stableInt
      rw [lintegral_prod_mul (measurable_one.indicator measurableSet_Iic).aemeasurable
        hm.aemeasurable,
        lintegral_indicator_one measurableSet_Iic, lintegral_one_sub_nexp hβ zero_le_one, leb_Iic]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    filter_upwards [MoT.POIA.ae_lintegral_lt_top hN hfm hft hM] with ω hω
    rw [hf, lintegral_indicator hB, ← lab_apply _ measurableSet_Iic] at hω
    exact hω.ne
  filter_upwards [ae_all_iff.2 h] with ω hω v
  obtain ⟨n, hn⟩ := exists_nat_ge v
  exact ne_top_of_le_ne_top (hω n) (measure_mono (Iic_subset_Iic.2 hn))

/-- A value of `nexp` whose integral is at most `e^{-t}` for every natural `t` is zero almost
  everywhere. -/
lemma ae_eq_zero_of_le_nexp {g : Ω → ℝ≥0∞} (hg : AEMeasurable g P) (h : ∀ n : ℕ, ∫⁻ ω,
  g ω ∂P ≤ MoT.POIA.nexp n) :
    ∀ᵐ ω ∂P, g ω = 0 := by
  have h0 : ∫⁻ ω, g ω ∂P = 0 := by
    have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-(n : ℝ)))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        tendsto_natCast_atTop_atTop)
    refine le_antisymm (ge_of_tendsto' ht fun n => ?_) zero_le
    have h1 := h n
    rwa [MoT.POIA.nexp, ite_eq_right (ENNReal.natCast_ne_top n), ENNReal.toReal_natCast] at h1
  exact (lintegral_eq_zero_iff' hg).1 h0

lemma ae_unb (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P) : ∀ᵐ ω ∂P,
  lab (N ω) univ = ⊤ := by
  have hm : AEMeasurable (fun ω => MoT.POIA.nexp (lab (N ω) univ)) P :=
    measurable_nexp'.comp_aemeasurable (aemeasurable_lab hN .univ)
  have h := ae_eq_zero_of_le_nexp hm fun n => by
    have h1 := laplace_lab hβ hN (measurableSet_Iic (a := (n : ℝ≥0))) zero_le_one
    rw [ENNReal.ofReal_one, leb_Iic, Real.one_rpow, ENNReal.ofReal_one, mul_one,
      ENNReal.coe_natCast] at h1
    rw [← h1]
    refine lintegral_mono fun ω => ?_
    rw [one_mul]
    exact MoT.POIA.nexp_antitone (measure_mono (subset_univ _))
  filter_upwards [h] with ω hω
  exact MoT.POIA.nexp_eq_zero.1 hω

lemma ae_pos_cell [IsProbabilityMeasure P] (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β)
  P) {a b : ℝ≥0}
    (hab : a < b) : ∀ᵐ ω ∂P, lab (N ω) (Ioc a b) ≠ 0 := by
  set X : Ω → ℝ≥0∞ := fun ω => lab (N ω) (Ioc a b) with hX
  have hXm : AEMeasurable X P := aemeasurable_lab hN measurableSet_Ioc
  set S : Set Ω := hXm.mk X ⁻¹' {0} with hS
  have hSm : MeasurableSet S := hXm.measurable_mk (measurableSet_singleton 0)
  have hbound : ∀ q : ℕ, P S ≤ ENNReal.ofReal (Real.exp (-(((b - a : ℝ≥0) : ℝ) * (q : ℝ) ^ β))) :=
    by
    intro q
    have h1 := laplace_lab hβ hN (measurableSet_Ioc (a := a) (b := b)) (Nat.cast_nonneg (α := ℝ) q)
    have h2 : MoT.POIA.nexp (leb (Ioc a b) * ENNReal.ofReal ((q : ℝ) ^ β)) =
        ENNReal.ofReal (Real.exp (-(((b - a : ℝ≥0) : ℝ) * (q : ℝ) ^ β))) := by
      rw [leb_Ioc, MoT.POIA.nexp, ite_eq_right (ENNReal.mul_ne_top ENNReal.coe_ne_top
        ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
        ENNReal.coe_toReal, ENNReal.toReal_ofReal (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    rw [← h2, ← h1, ← lintegral_indicator_one hSm]
    refine lintegral_mono_ae ?_
    filter_upwards [hXm.ae_eq_mk] with ω hω
    by_cases h : ω ∈ S
    · have h0 : lab (N ω) (Ioc a b) = 0 := by
        have h' : hXm.mk X ω = 0 := h
        rw [← hω] at h'
        exact h'
      rw [indicator_of_mem h, h0, mul_zero, nexp_eq_one_iff.2 rfl, Pi.one_apply]
    · rw [indicator_of_notMem h]
      exact zero_le
  have hS0 : P S = 0 := by
    have hpos : (0 : ℝ) < ((b - a : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_pos]
      exact tsub_pos_of_lt hab
    have ht : Tendsto (fun q : ℕ => ENNReal.ofReal (Real.exp (-(((b - a : ℝ≥0) : ℝ) * (q : ℝ) ^
      β)))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
      exact ((tendsto_rpow_atTop hβ.1).comp tendsto_natCast_atTop_atTop).const_mul_atTop hpos
    exact le_antisymm (ge_of_tendsto' ht hbound) zero_le
  have h1 : ∀ᵐ ω ∂P, ω ∉ S := measure_eq_zero_iff_ae_notMem.1 hS0
  filter_upwards [h1, hXm.ae_eq_mk] with ω h2 h3 h4
  refine h2 ?_
  show hXm.mk X ω = 0
  rw [← h3]
  exact h4

lemma ae_pos [IsProbabilityMeasure P] (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P) :
    ∀ᵐ ω ∂P, ∀ u v : ℝ≥0, u < v → lab (N ω) (Ioc u v) ≠ 0 := by
  have h : ∀ᵐ ω ∂P, ∀ p : ℕ × ℕ, lab (N ω) (Ioc ((p.2 : ℝ≥0) / 2 ^ p.1) (((p.2 : ℝ≥0) + 1) / 2 ^
    p.1)) ≠ 0 :=
    ae_all_iff.2 fun p => ae_pos_cell hβ hN (div_lt_div_of_pos_right (lt_add_one _) (by positivity))
  filter_upwards [h] with ω hω u v huv
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (2 : ℝ≥0) < (v - u) * 2 ^ k := by
    have h0 : 0 < v - u := tsub_pos_of_lt huv
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 / (v - u)) (one_lt_two (α := ℝ≥0))
    rw [div_lt_iff₀ h0, mul_comm] at hk
    exact ⟨k, hk⟩
  have h2k : (0 : ℝ≥0) < 2 ^ k := by positivity
  set j : ℕ := ⌊u * 2 ^ k⌋₊ + 1 with hj
  have h1 : u ≤ (j : ℝ≥0) / 2 ^ k := by
    rw [le_div_iff₀ h2k, hj, Nat.cast_add_one]
    exact (Nat.lt_floor_add_one _).le
  have h2 : ((j : ℝ≥0) + 1) / 2 ^ k ≤ v := by
    rw [div_le_iff₀ h2k, hj, Nat.cast_add_one, add_assoc, one_add_one_eq_two]
    have h3 : (⌊u * 2 ^ k⌋₊ : ℝ≥0) ≤ u * 2 ^ k := Nat.floor_le zero_le
    calc (⌊u * 2 ^ k⌋₊ : ℝ≥0) + 2 ≤ u * 2 ^ k + (v - u) * 2 ^ k := add_le_add h3 hk.le
      _ = v * 2 ^ k := by rw [← add_mul, add_tsub_cancel_of_le huv.le]
  exact fun c => hω (k, j) (measure_mono_null (Ioc_subset_Ioc h1 h2) c)

lemma ae_zero (hN : IsPoisson N (stableInt β) P) : ∀ᵐ ω ∂P, lab (N ω) {0} = 0 := by
  have hB : MeasurableSet (({0} : Set ℝ≥0) ×ˢ (univ : Set ℝ≥0)) :=
    (measurableSet_singleton 0).prod .univ
  have hfm : Measurable ((({0} : Set ℝ≥0) ×ˢ univ).indicator fun p : ℝ≥0 × ℝ≥0 => (p.2 : ℝ≥0∞)) :=
    measurable_size.indicator hB
  have h0 : stableInt β (({0} : Set ℝ≥0) ×ˢ (univ : Set ℝ≥0)) = 0 := by
    unfold stableInt
    rw [Measure.prod_prod, leb_singleton, zero_mul]
  have h1 := MoT.POIA.lintegral_lintegral hN hfm
  rw [lintegral_indicator hB, setLIntegral_measure_zero _ _ h0] at h1
  have h2 := (lintegral_eq_zero_iff' (MoT.POIA.aemeasurable_lintegral hN hfm)).1 h1
  filter_upwards [h2] with ω hω
  rw [lab_apply _ (measurableSet_singleton 0), ← lintegral_indicator hB]
  exact hω

/-- Almost surely every dyadic box away from size zero has an integer mass. -/
lemma ae_boxes (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P) :
    ∀ᵐ ω ∂P, ∀ k j i : ℕ, 1 ≤ i → ∃ n : ℕ, N ω (cell k j ×ˢ cell k i) = n := by
  refine ae_all_iff.2 fun k => ae_all_iff.2 fun j => ae_all_iff.2 fun i => ?_
  by_cases hi : 1 ≤ i
  swap
  · exact .of_forall fun ω h => absurd h hi
  have hfin : stableInt β (cell k j ×ˢ cell k i) ≠ ⊤ := by
    have hsub : cell k i ⊆ Ici (1 / 2 ^ k) := fun v hv => by
      have h1 : ⌊v * 2 ^ k⌋₊ = i := hv
      rw [mem_Ici, div_le_iff₀ (by positivity)]
      exact (Nat.one_le_floor_iff _).1 (h1 ▸ hi)
    unfold stableInt
    rw [Measure.prod_prod]
    refine ENNReal.mul_ne_top (leb_cell k j) (ne_top_of_le_ne_top ?_ (measure_mono hsub))
    exact stableJumps_Ici hβ (by positivity)
  filter_upwards [MoT.POIA.ae_natCast hN ((measurableSet_cell k j).prod (measurableSet_cell k i))
    hfin] with ω hω _
  exact hω

lemma cell_anti (u : ℝ≥0) : Antitone fun k => cell k ⌊u * 2 ^ k⌋₊ := by
  refine antitone_nat_of_succ_le fun k v hv => ?_
  have h1 : ⌊v * 2 ^ (k + 1)⌋₊ = ⌊u * 2 ^ (k + 1)⌋₊ := hv
  have h2 : ∀ w : ℝ≥0, ⌊w * 2 ^ k⌋₊ = ⌊w * 2 ^ (k + 1)⌋₊ / 2 := fun w => by
    rw [← Nat.floor_div_natCast, pow_succ, ← mul_assoc, Nat.cast_ofNat,
      mul_div_cancel_right₀ _ two_ne_zero]
  show ⌊v * 2 ^ k⌋₊ = ⌊u * 2 ^ k⌋₊
  rw [h2, h2, h1]

lemma iInter_cell (u : ℝ≥0) : ⋂ k, cell k ⌊u * 2 ^ k⌋₊ = {u} := by
  refine Subset.antisymm (fun v hv => ?_) (singleton_subset_iff.2 (mem_iInter.2 fun k => mem_cell k
    u))
  have h : ∀ k : ℕ, |(v : ℝ) - u| ≤ (1 / 2) ^ k := by
    intro k
    have h1 : ⌊v * 2 ^ k⌋₊ = ⌊u * 2 ^ k⌋₊ := mem_iInter.1 hv k
    have hb : ∀ w : ℝ≥0, (⌊w * 2 ^ k⌋₊ : ℝ) ≤ w * 2 ^ k ∧ (w : ℝ) * 2 ^ k < ⌊w * 2 ^ k⌋₊ + 1 :=
      fun w => by
      refine ⟨?_, ?_⟩
      · exact_mod_cast Nat.floor_le (zero_le (a := w * 2 ^ k))
      · exact_mod_cast Nat.lt_floor_add_one (w * 2 ^ k)
    have hv' := hb v
    have hu' := hb u
    rw [h1] at hv'
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    rw [div_pow, one_pow, le_div_iff₀ h2k, show |(v : ℝ) - u| * 2 ^ k = |((v : ℝ) - u) * 2 ^ k| by
      rw [abs_mul, abs_of_pos h2k],
      sub_mul, abs_le]
    constructor <;> linarith [hv'.1, hv'.2, hu'.1, hu'.2]
  have h2 : |(v : ℝ) - u| ≤ 0 :=
    ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ)
      < 1)) h
  have h3 : (v : ℝ) = u := by
    have := abs_nonpos_iff.1 h2
    linarith
  exact NNReal.coe_injective h3

/-- A point of a measure with integer boxes: if no null box contains it and its size is positive,
  it is an atom. -/
lemma one_le_singleton {m : Measure (ℝ≥0 × ℝ≥0)} (hm : ∀ k j i : ℕ, 1 ≤ i → ∃ n : ℕ,
  m (cell k j ×ˢ cell k i) = n)
    {x : ℝ≥0 × ℝ≥0} (hx : ∀ k j i : ℕ, m (cell k j ×ˢ cell k i) = 0 →
      x ∉ cell k j ×ˢ cell k i) (h2 : 0 < x.2) :
    1 ≤ m {x} := by
  obtain ⟨k0, hk0⟩ : ∃ k : ℕ, 1 ≤ x.2 * 2 ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / x.2) (one_lt_two (α := ℝ≥0))
    rw [div_lt_iff₀ h2, mul_comm] at hk
    exact ⟨k, hk.le⟩
  set s : ℕ → Set (ℝ≥0 × ℝ≥0) := fun n =>
    cell (k0 + n) ⌊x.1 * 2 ^ (k0 + n)⌋₊ ×ˢ cell (k0 + n) ⌊x.2 * 2 ^ (k0 + n)⌋₊ with hs
  have hi : ∀ n, 1 ≤ ⌊x.2 * 2 ^ (k0 + n)⌋₊ := fun n => by
    refine (Nat.one_le_floor_iff _).2 (hk0.trans (mul_le_mul_right (pow_le_pow_right₀ one_le_two
      (Nat.le_add_right _ _)) _))
  have h1 : ∀ n, 1 ≤ m (s n) := by
    intro n
    obtain ⟨c, hc⟩ := hm (k0 + n) ⌊x.1 * 2 ^ (k0 + n)⌋₊ _ (hi n)
    have hc0 : c ≠ 0 := by
      intro c0
      rw [c0, Nat.cast_zero] at hc
      exact hx _ _ _ hc ⟨mem_cell _ _, mem_cell _ _⟩
    rw [hs]
    simp only
    rw [hc]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hc0
  have hanti : Antitone s := fun a b hab => prod_mono (cell_anti x.1 (Nat.add_le_add_left hab _))
    (cell_anti x.2 (Nat.add_le_add_left hab _))
  have hI : ⋂ n, s n = {x} := by
    have h3 : ∀ u : ℝ≥0, ⋂ n, cell (k0 + n) ⌊u * 2 ^ (k0 + n)⌋₊ = {u} := fun u => by
      rw [← iInter_cell u]
      refine Subset.antisymm (subset_iInter fun k => ?_) (subset_iInter fun n => iInter_subset _ _)
      exact (iInter_subset _ k).trans (cell_anti u (Nat.le_add_left _ _))
    ext y
    have hy1 := Set.ext_iff.1 (h3 x.1) y.1
    have hy2 := Set.ext_iff.1 (h3 x.2) y.2
    rw [mem_iInter, mem_singleton_iff] at hy1 hy2
    rw [mem_iInter, mem_singleton_iff, Prod.ext_iff, ← hy1, ← hy2]
    exact forall_and
  have hfin : m (s 0) ≠ ⊤ := by
    obtain ⟨c, hc⟩ := hm (k0 + 0) ⌊x.1 * 2 ^ (k0 + 0)⌋₊ _ (hi 0)
    rw [hs]
    simp only
    rw [hc]
    exact ENNReal.natCast_ne_top c
  have ht := tendsto_measure_iInter_atTop (μ := m) (s := s)
    (fun n => ((measurableSet_cell _ _).prod (measurableSet_cell _ _)).nullMeasurableSet) hanti ⟨0,
      hfin⟩
  rw [hI] at ht
  exact ge_of_tendsto' ht h1

lemma ae_atom [IsProbabilityMeasure P] (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P) :
    ∀ᵐ ω ∂P, lab (N ω) {u | lab (N ω) {u} = 0} = 0 := by
  filter_upwards [ae_boxes hβ hN, ae_fin hβ hN] with ω hω hf
  have hnull : ∀ᵐ x ∂N ω, ∀ k j i : ℕ, N ω (cell k j ×ˢ cell k i) = 0 → x ∉ cell k j ×ˢ cell k i :=
    by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun j => ae_all_iff.2 fun i => ?_
    by_cases h : N ω (cell k j ×ˢ cell k i) = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx _ using hx
    · exact .of_forall fun x c => absurd c h
  have hatom : ∀ᵐ x ∂N ω, lab (N ω) {x.1} = 0 → (x.2 : ℝ≥0∞) = 0 := by
    filter_upwards [hnull] with x hx h0
    rcases eq_zero_or_pos x.2 with h | h
    · rw [h, ENNReal.coe_zero]
    have h1 := one_le_singleton hω hx h
    have h2 : (x.2 : ℝ≥0∞) * N ω {x} ≤ lab (N ω) {x.1} := by
      rw [lab_apply _ (measurableSet_singleton _), ← lintegral_singleton (fun p : ℝ≥0 × ℝ≥0 => (p.2
        : ℝ≥0∞)) x]
      exact lintegral_mono_set (singleton_subset_iff.2 ⟨rfl, trivial⟩)
    rw [h0] at h2
    exact le_antisymm ((le_mul_of_one_le_right' h1).trans h2) zero_le
  set A : Set ℝ≥0 := {u | lab (N ω) {u} = 0} with hA
  -- the atoms of the label measure are countably many, since that measure is σ-finite
  have : SigmaFinite (lab (N ω)) := by
    refine ⟨⟨⟨fun n => Iic (n : ℝ≥0), fun _ => trivial, fun n => (hf _).lt_top, ?_⟩⟩⟩
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact ⟨n, hn⟩
  have hAm : MeasurableSet A := by
    have h1 : {u | 0 < lab (N ω) {u}}.Countable := by
      exact Measure.countable_meas_pos_of_disjoint_iUnion (μ :=
        lab (N ω)) (fun u => measurableSet_singleton u)
        (fun a b hab => disjoint_singleton.2 hab)
    have h2 : A = {u | 0 < lab (N ω) {u}}ᶜ := by
      ext u
      simp [hA, pos_iff_ne_zero]
    rw [h2]
    exact h1.measurableSet.compl
  rw [lab_apply _ hAm, lintegral_eq_zero_iff measurable_size]
  refine (ae_restrict_iff' (hAm.prod .univ)).2 ?_
  filter_upwards [hatom] with x hx h
  exact hx h.1

lemma ae_good [IsProbabilityMeasure P] (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P)
  : ∀ᵐ ω ∂P, Good (N ω) := by
  filter_upwards [ae_fin hβ hN, ae_pos hβ hN, ae_unb hβ hN, ae_zero hN,
    ae_atom hβ hN] with ω h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

end MoT.Pf.S02_B3
