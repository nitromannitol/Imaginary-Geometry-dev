import MoT.S04L5C
import MoT.S04L5A

/-!
# 4.L5, part E: finite mass near the root, by fractional moments of the unit bands
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04L5

open Anc S04L4

variable {U : Window} {G : ℂ → ℂ → ℝ} {v d γ lam : ℝ} {Φ : Fld U → Measure ℝ}

/-! ## Finite mass near the root -/

/-- The mass of a unit band with a radial path. -/
theorem band_le {μ : Measure ℝ} {f : C(ℝ, ℝ)} {q x : ℝ} (hq : 0 < q) {s : ℝ≥0∞}
    (hs : ∀ t ∈ Icc x (x + 1), ENNReal.ofReal (Real.exp (q * lam * f t)) ≤ s) :
    (μ.withDensity fun r => ENNReal.ofReal (Real.exp (lam * f (Real.log r)))) (Icc (Real.exp x) (Real.exp (x + 1))) ^ q ≤
      s * μ (Icc (Real.exp x) (Real.exp (x + 1))) ^ q := by
  have h1 : (μ.withDensity fun r => ENNReal.ofReal (Real.exp (lam * f (Real.log r)))) (Icc (Real.exp x) (Real.exp (x + 1))) ≤
      s ^ q⁻¹ * μ (Icc (Real.exp x) (Real.exp (x + 1))) := by
    rw [withDensity_apply _ measurableSet_Icc, ← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun r hr => ?_
    have hr0 : 0 < r := (Real.exp_pos x).trans_le hr.1
    have h := hs (Real.log r) ⟨(Real.le_log_iff_exp_le hr0).2 hr.1, (Real.log_le_iff_le_exp hr0).2 hr.2⟩
    refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow h (inv_pos.2 hq).le)
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2; field_simp
  refine (ENNReal.rpow_le_rpow h1 hq.le).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]

/-- The interval of the radii up to `e^N` is covered by unit bands. -/
theorem cover (N : ℕ) : Ioc 0 (Real.exp N) ⊆ (⋃ n : ℕ, Icc (Real.exp (-((n : ℝ) + 1))) (Real.exp (-((n : ℝ) + 1) + 1))) ∪
    ⋃ n ∈ Finset.range (N + 1), Icc (Real.exp n) (Real.exp ((n : ℝ) + 1)) := by
  intro r hr
  have hl : Real.log r ≤ N := (Real.log_le_iff_le_exp hr.1).2 hr.2
  have hm : ∀ {x y : ℝ}, x ≤ Real.log r → Real.log r ≤ y → r ∈ Icc (Real.exp x) (Real.exp y) := fun h1 h2 =>
    ⟨(Real.le_log_iff_exp_le hr.1).1 h1, (Real.log_le_iff_le_exp hr.1).1 h2⟩
  rcases le_total (Real.log r) 0 with h | h
  · refine Or.inl (mem_iUnion.2 ⟨⌊-Real.log r⌋₊, hm ?_ ?_⟩)
    · linarith [Nat.lt_floor_add_one (-Real.log r)]
    · linarith [Nat.floor_le (neg_nonneg.2 h)]
  · refine Or.inr (mem_iUnion₂.2 ⟨⌊Real.log r⌋₊, ?_, hm (Nat.floor_le h) (Nat.lt_floor_add_one _).le⟩)
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_of_le hl))

theorem two_left {b : TwoSided} (h : b.1 0 = 0) (n : ℕ) {t : ℝ} (ht : t ∈ Icc (-((n : ℝ) + 1)) (-((n : ℝ) + 1) + 1)) :
    ∃ s ∈ Icc (n : ℝ≥0) (n + 1), two (hp v d b) t = -condPos v d b.2.1 s := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ht0 : t ≤ 0 := by linarith [ht.2]
  have e : ((-t).toNNReal : ℝ) = -t := Real.coe_toNNReal _ (by linarith)
  refine ⟨(-t).toNNReal, ⟨?_, ?_⟩, ?_⟩
  · rw [← NNReal.coe_le_coe, e, NNReal.coe_natCast]; linarith [ht.2]
  · rw [← NNReal.coe_le_coe, e]; push_cast; linarith [ht.1]
  · have h1 : (hp v d b).1 0 = 0 := by
      show 0 + √v * b.1 0 + d * ((0 : ℝ≥0) : ℝ) = 0
      rw [h]; simp
    exact two_nonpos h1 ht0

theorem Size.fin (S : Size γ lam U G Φ) (hv : Lat U G v) (hd : 0 ≤ d) :
    ∀ᵐ h ∂(fieldSample U G).map fun p => radField γ (firstHit v d p.1) p.2, ∀ N : ℕ, Φ h (Ioc 0 (Real.exp N)) < ⊤ := by
  have hv0 := pos_of_lat hv
  have hE : ∀ B : Set ℝ, MeasurableSet B → Measurable fun h => Φ h B := fun B hB => (Measure.measurable_coe hB).comp S.meas
  refine (ae_map_iff (firstHit_law γ hv d).1 ?_).2 ?_
  · rw [ofPred_forall]
    exact MeasurableSet.iInter fun N => measurableSet_lt (hE _ measurableSet_Ioc) measurable_const
  obtain ⟨q, hq, hq1, C, hC, hmom⟩ := S.mom
  set lat : ℝ → Fld U → ℝ≥0∞ := fun x Y => Φ (latField γ Y) (Icc (Real.exp x) (Real.exp (x + 1)))
  have mlat : ∀ x, Measurable (lat x) := fun x => (hE _ measurableSet_Icc).comp (measurable_latField γ)
  -- every band of the lateral field has finite mass
  have hlat : ∀ᵐ p ∂fieldSample U G, ∀ n : ℕ, lat n p.2 < ⊤ := Measure.quasiMeasurePreserving_snd.ae (p := fun Y => ∀ n : ℕ, lat n Y < ⊤) (ae_all_iff.2 fun n => by
    have h := ae_lt_top ((mlat n).pow_const q) ((hmom n).trans_lt hC).ne
    exact h.mono fun Y hY => (ENNReal.rpow_lt_top_iff_of_pos hq).1 hY)
  -- the sum over the bands on the left
  set sup : ℕ → (Fin 3 → HalfPath) → ℝ≥0∞ := fun n b => ⨆ t ∈ Icc (n : ℝ≥0) (n + 1), ENNReal.ofReal (Real.exp (-(q * lam) * condPos v d b t))
  have msup : ∀ n, Measurable (sup n) := fun n => S04L5A.measurable_sup_exp v d (q * lam) _
  obtain ⟨K, hK⟩ := (S04L5A.decay hv0 (mul_pos hq S.pos)).1 d hd
  have hprod : ∀ n : ℕ, ∫⁻ p : TwoSided × Fld U, sup n p.1.2.1 * lat (-((n : ℝ) + 1)) p.2 ^ q ∂fieldSample U G ≤
      ENNReal.ofReal (K * (1 + (n : ℝ)) ^ (-(3 / 2) : ℝ)) * C := fun n => by
    have q2 : MeasurePreserving (fun b : TwoSided => b.2.1) twoSided (Measure.pi fun _ : Fin 3 => wiener) :=
      measurePreserving_fst.comp measurePreserving_snd
    unfold fieldSample
    rw [lintegral_prod_mul (f := fun b : TwoSided => sup n b.2.1) ((msup n).comp q2.measurable).aemeasurable
      ((mlat _).pow_const q).aemeasurable, q2.lintegral_comp (msup n)]
    exact mul_le_mul' (hK d ⟨hd, le_rfl⟩ n) (hmom _)
  have hsum : ∀ᵐ p ∂fieldSample U G, ∑' n : ℕ, sup n p.1.2.1 * lat (-((n : ℝ) + 1)) p.2 ^ q < ⊤ := by
    have hm : ∀ n : ℕ, Measurable fun p : TwoSided × Fld U => sup n p.1.2.1 * lat (-((n : ℝ) + 1)) p.2 ^ q := fun n =>
      ((msup n).comp measurable_fst.snd.fst).mul (((mlat _).comp measurable_snd).pow_const q)
    refine ae_lt_top (Measurable.tsum hm) ?_
    rw [lintegral_tsum fun n => (hm n).aemeasurable]
    refine ((ENNReal.tsum_le_tsum hprod).trans_lt ?_).ne
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_lt_top ?_ hC
    refine Summable.tsum_ofReal_lt_top (Summable.mul_left K ?_)
    have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num : (-(3 / 2) : ℝ) < -1))
    exact h.congr fun n => by push_cast; rw [add_comm]
  filter_upwards [hlat, hsum, ae_sample (S04B1.ae_zero v d), ae_sample (ae_tme_hp hv0.le d),
    Measure.quasiMeasurePreserving_snd.ae S.weyl] with p h1 h2 h3 h4 h5 N
  rw [firstHit_eq h3, h5 _ h4]
  set f := two (hp v d p.1)
  set μ := (Φ (latField γ p.2)).withDensity fun r => ENNReal.ofReal (Real.exp (lam * f (Real.log r)))
  refine (measure_mono (cover N)).trans_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩))
  · refine (measure_iUnion_le _).trans_lt ((ENNReal.rpow_lt_top_iff_of_pos hq).1 ?_)
    refine (QuantumZipper.FracMom.rpow_tsum_le_tsum_rpow _ hq hq1).trans_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_) h2)
    refine band_le hq fun t ht => ?_
    obtain ⟨s, hs, e⟩ := two_left (v := v) (d := d) h3.1 n ht
    rw [e]
    refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (t : ℝ≥0) (_ : t ∈ Icc (n : ℝ≥0) (n + 1)) =>
      ENNReal.ofReal (Real.exp (-(q * lam) * condPos v d p.1.2.1 t))) s hs)
    congr 2; ring
  · refine (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun n _ => ?_)
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (n : ℝ)) (b := n + 1)).bddAbove_image (f.continuous.const_mul (q * lam) |>.continuousOn)
    refine (ENNReal.rpow_lt_top_iff_of_pos hq).1 ((band_le hq (s := ENNReal.ofReal (Real.exp B)) fun t ht => ?_).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((ENNReal.rpow_lt_top_iff_of_pos hq).2 (h1 n))))
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hB (mem_image_of_mem _ ht)))

end MoT.S04L5
