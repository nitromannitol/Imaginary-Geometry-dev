import IGBlueprint.Lib.N2_2Green
import InteractingSLE.Spec.Ito.Loewner

/-!
# Node 2.2, item 3: the Green identity at a pair of points, up to a fixed time

For `a ≠ b` in `ℍ` and the Poisson factor `P_s(z) = Im(2 / f_s(z))` while `z` is not swallowed (zero
afterwards), `∫₀ᵀ P_s(a) P_s(b) ds = G_ℍ(a,b) − V_T(a,b)` (`integral_pk_mul_eq`), where
`V_T(a,b) = lim G_ℍ(f_t a, f_t b)` as `t` increases to the first swallowing time or `T` (QuantumZipper's
`VT`). Before both swallowing times this is Leo's integrated (3.16); at the end the limit is monotone.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N2_2Green

open QuantumZipper QuantumZipper.K3

variable {W : ℝ → ℝ} {T : ℝ} {a b : ℂ}

/-- The Poisson factor of the forward flow at `z`, zero once `z` is swallowed. -/
def pk (W : ℝ → ℝ) (s : ℝ) (z : ℂ) : ℝ :=
  if ENNReal.ofReal s < swallowTime W z then (2 / fwdMap W s z).im else 0

theorem im_two_div_neg' {w : ℂ} (hw : 0 < w.im) : (2 / w).im < 0 := by
  have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hw; exact lt_irrefl 0 hw
  have hn : 0 < Complex.normSq w := Complex.normSq_pos.2 hw0
  have e : (2 / w).im = -(2 * w.im) / Complex.normSq w := by
    rw [Complex.div_im]; simp; ring
  rw [e]
  exact div_neg_of_neg_of_pos (by linarith) hn

theorem mem_compl_hull {z : ℂ} (hz : z ∈ H) {t : ℝ} (ht : ENNReal.ofReal t < swallowTime W z) :
    z ∈ H \ fwdHull W t := ⟨hz, fun h => not_le.2 ht h.2⟩

theorem pk_eq_of_lt {z : ℂ} {s : ℝ} (h : ENNReal.ofReal s < swallowTime W z) :
    pk W s z = (2 / fwdMap W s z).im := if_pos h

theorem pk_eq_zero_of_le {z : ℂ} {s : ℝ} (h : swallowTime W z ≤ ENNReal.ofReal s) : pk W s z = 0 :=
  if_neg (not_lt.2 h)

theorem pk_nonpos (hW : Continuous W) {z : ℂ} (hz : z ∈ H) {s : ℝ} (hs : 0 ≤ s) : pk W s z ≤ 0 := by
  unfold pk
  split_ifs with h
  · exact (im_two_div_neg' (InteractingSLE.Ito.im_fwdMap_pos hW hs (mem_compl_hull hz h) ⟨hs, le_rfl⟩)).le
  · exact le_rfl

theorem pk_mul_nonneg (hW : Continuous W) (ha : a ∈ H) (hb : b ∈ H) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ pk W s a * pk W s b :=
  mul_nonneg_of_nonpos_of_nonpos (pk_nonpos hW ha hs) (pk_nonpos hW hb hs)

theorem mem_vtIdx_of_le {t s : ℝ} (ht : t ∈ vtIdx W T a b) (hs : 0 ≤ s) (hst : s ≤ t) :
    s ∈ vtIdx W T a b :=
  ⟨hs, hst.trans ht.2.1, (ENNReal.ofReal_le_ofReal hst).trans_lt ht.2.2.1,
    (ENNReal.ofReal_le_ofReal hst).trans_lt ht.2.2.2⟩

/-- Leo's integrated (3.16) with the truncated factors, at an admissible time. -/
theorem integral_pk_mul_of_mem (hW : Continuous W) (ha : a ∈ H) (hb : b ∈ H) (hab : a ≠ b) {t : ℝ}
    (ht : t ∈ vtIdx W T a b) :
    ∫ s in (0 : ℝ)..t, pk W s a * pk W s b = greenH a b - greenH (fwdMap W t a) (fwdMap W t b) := by
  have h := InteractingSLE.Ito.greenH_fwdMap_eq_sub_integral hW ht.1 (mem_compl_hull ha ht.2.2.1)
    (mem_compl_hull hb ht.2.2.2) hab
  rw [h, sub_sub_cancel]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs
  have hsI := mem_vtIdx_of_le ht hs.1 hs.2
  simp only [pk_eq_of_lt hsI.2.2.1, pk_eq_of_lt hsI.2.2.2]

theorem continuousOn_pk_mul (hW : Continuous W) (ha : a ∈ H) (hb : b ∈ H) {t : ℝ}
    (ht : t ∈ vtIdx W T a b) : ContinuousOn (fun s => pk W s a * pk W s b) (Icc 0 t) := by
  refine (InteractingSLE.Ito.continuousOn_im_two_div_mul hW ht.1 (mem_compl_hull ha ht.2.2.1)
    (mem_compl_hull hb ht.2.2.2)).congr fun s hs => ?_
  have hsI := mem_vtIdx_of_le ht hs.1 hs.2
  simp only [pk_eq_of_lt hsI.2.2.1, pk_eq_of_lt hsI.2.2.2]

theorem greenH_fwdMap_nonneg (hW : Continuous W) (ha : a ∈ H) (hb : b ∈ H) (hab : a ≠ b) {t : ℝ}
    (ht : t ∈ vtIdx W T a b) : 0 ≤ greenH (fwdMap W t a) (fwdMap W t b) := by
  have ha' := mem_compl_hull ha ht.2.2.1
  have hb' := mem_compl_hull hb ht.2.2.2
  refine greenH_nonneg (InteractingSLE.Ito.im_fwdMap_pos hW ht.1 ha' ⟨ht.1, le_rfl⟩).le
    (InteractingSLE.Ito.im_fwdMap_pos hW ht.1 hb' ⟨ht.1, le_rfl⟩).le fun h => hab ?_
  exact FwdHolo.injOn_fwdMap hW ht.1 ha' hb' h

theorem pk_mul_eq_zero_of_not_mem {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (hI : s ∉ vtIdx W T a b) :
    pk W s a * pk W s b = 0 := by
  by_cases h1 : ENNReal.ofReal s < swallowTime W a
  · by_cases h2 : ENNReal.ofReal s < swallowTime W b
    · exact absurd ⟨hs, hsT, h1, h2⟩ hI
    · rw [pk_eq_zero_of_le (not_lt.1 h2), mul_zero]
  · rw [pk_eq_zero_of_le (not_lt.1 h1), zero_mul]

/-- **The Green identity at a pair of points up to time `T`.** -/
theorem integral_pk_mul_eq (hW : Continuous W) (ha : a ∈ H) (hb : b ∈ H) (hab : a ≠ b) (hT : 0 ≤ T) :
    IntervalIntegrable (fun s => pk W s a * pk W s b) volume 0 T ∧
      ∫ s in (0 : ℝ)..T, pk W s a * pk W s b = greenH a b - VT W T a b := by
  set f : ℝ → ℝ := fun s => pk W s a * pk W s b with hf
  set I := vtIdx W T a b with hIdef
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, hT, by rw [ENNReal.ofReal_zero]; exact swallowTime_pos hW ha,
    by rw [ENNReal.ofReal_zero]; exact swallowTime_pos hW hb⟩
  have hIbdd : BddAbove I := ⟨T, fun s hs => hs.2.1⟩
  set S := sSup I with hSdef
  have hS0 : 0 ≤ S := le_csSup hIbdd h0I
  have hST : S ≤ T := csSup_le ⟨0, h0I⟩ fun s hs => hs.2.1
  -- beyond `S` one factor vanishes
  have htail : ∀ s ∈ Ioc S T, f s = 0 := fun s hs =>
    pk_mul_eq_zero_of_not_mem (hS0.trans hs.1.le) hs.2 fun hsI =>
      not_le.2 hs.1 (le_csSup hIbdd hsI)
  have htailInt : IntervalIntegrable f volume S T := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hST).2 ?_
    exact (integrableOn_zero).congr_fun (fun s hs => (htail s hs).symm) measurableSet_Ioc
  have htail0 : ∫ s in S..T, f s = 0 := by
    rw [intervalIntegral.integral_of_le hST]
    rw [setIntegral_congr_fun measurableSet_Ioc htail]
    simp
  -- the identification of the limit kernel
  suffices key : IntervalIntegrable f volume 0 S ∧ ∫ s in (0 : ℝ)..S, f s = greenH a b - VT W T a b by
    refine ⟨key.1.trans htailInt, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals key.1 htailInt, htail0, add_zero, key.2]
  by_cases hSI : S ∈ I
  · -- the supremum is admissible
    refine ⟨(continuousOn_pk_mul hW ha hb hSI).intervalIntegrable_of_Icc hS0, ?_⟩
    rw [integral_pk_mul_of_mem hW ha hb hab hSI]
    have hlim := (tendsto_vtKer_VTe hW ha hb (t := fun _ => S) (fun _ _ _ => le_rfl)
      (fun _ => hSI) fun s hs => ⟨0, le_csSup hIbdd hs⟩).2
    have hV : VTe W T a b = vtKer W S a b := tendsto_nhds_unique hlim tendsto_const_nhds
    rw [VT, hV, vtKer, ENNReal.toReal_ofReal (greenH_fwdMap_nonneg hW ha hb hab hSI)]
  · -- approach the supremum from below
    have hSpos : 0 < S := lt_of_le_of_ne hS0 fun h => hSI (h ▸ h0I)
    set t : ℕ → ℝ := fun n => S * (1 - 1 / ((n : ℝ) + 2)) with htdef
    have ht_lt : ∀ n, t n < S := fun n => by
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      simp only [htdef]; nlinarith
    have ht_nonneg : ∀ n, 0 ≤ t n := fun n => by
      have : 1 / ((n : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      simp only [htdef]; exact mul_nonneg hS0 (by linarith)
    have htI : ∀ n, t n ∈ I := fun n => by
      obtain ⟨x, hxI, hx⟩ := exists_lt_of_lt_csSup ⟨0, h0I⟩ (ht_lt n)
      exact mem_vtIdx_of_le hxI (ht_nonneg n) hx.le
    have ht_mono : Monotone t := by
      intro m n hmn
      simp only [htdef]
      refine mul_le_mul_of_nonneg_left ?_ hS0
      have : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : m + 2 ≤ n + 2))
      linarith
    have ht_tend : Tendsto t atTop (𝓝 S) := by
      have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have e : (fun n : ℕ => 1 / ((n : ℝ) + 2)) = fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
          funext n; push_cast; ring_nf
        rw [e]
        exact this.comp (tendsto_add_atTop_nat 1)
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
      rw [sub_zero] at this
      simpa [htdef] using (tendsto_const_nhds (x := S)).mul this
    have hcof : ∀ s ∈ I, ∃ n, s ≤ t n := by
      intro s hs
      have hsS : s < S := lt_of_le_of_ne (le_csSup hIbdd hs) fun h => hSI (h ▸ hs)
      obtain ⟨n, hn⟩ := (ht_tend.eventually (lt_mem_nhds hsS)).exists
      exact ⟨n, hn.le⟩
    -- integrability on `(0, S]`
    have hint : IntegrableOn f (Ioc 0 S) := by
      refine integrableOn_Ioc_of_intervalIntegral_norm_bounded (a := fun _ => (0 : ℝ)) (b := t)
        (I := greenH a b) (l := atTop) (fun n => ?_) tendsto_const_nhds ht_tend
        (Eventually.of_forall fun n => ?_)
      · exact ((continuousOn_pk_mul hW ha hb (htI n)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
      · have hnn : ∀ s ∈ Ioc 0 (t n), ‖f s‖ = f s := fun s hs =>
          Real.norm_of_nonneg (pk_mul_nonneg hW ha hb hs.1.le)
        rw [setIntegral_congr_fun measurableSet_Ioc hnn, ← intervalIntegral.integral_of_le (ht_nonneg n),
          integral_pk_mul_of_mem hW ha hb hab (htI n)]
        linarith [greenH_fwdMap_nonneg hW ha hb hab (htI n)]
    have hIcc : IntegrableOn f (uIcc 0 S) := by
      rw [uIcc_of_le hS0, integrableOn_Icc_iff_integrableOn_Ioc]; exact hint
    have hprim := intervalIntegral.continuousOn_primitive_interval hIcc
    have hmem : ∀ n, t n ∈ uIcc 0 S := fun n => by
      rw [uIcc_of_le hS0]; exact ⟨ht_nonneg n, (ht_lt n).le⟩
    have hSmem : S ∈ uIcc 0 S := by rw [uIcc_of_le hS0]; exact ⟨hS0, le_rfl⟩
    have hconv : Tendsto (fun n => ∫ s in (0 : ℝ)..t n, f s) atTop (𝓝 (∫ s in (0 : ℝ)..S, f s)) :=
      (hprim S hSmem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ht_tend, Eventually.of_forall hmem⟩)
    have hG : Tendsto (fun n => greenH (fwdMap W (t n) a) (fwdMap W (t n) b)) atTop
        (𝓝 (greenH a b - ∫ s in (0 : ℝ)..S, f s)) := by
      have := (tendsto_const_nhds (x := greenH a b)).sub hconv
      refine this.congr fun n => ?_
      rw [integral_pk_mul_of_mem hW ha hb hab (htI n), sub_sub_cancel]
    have hL0 : 0 ≤ greenH a b - ∫ s in (0 : ℝ)..S, f s :=
      ge_of_tendsto' hG fun n => greenH_fwdMap_nonneg hW ha hb hab (htI n)
    have hlim := (tendsto_vtKer_VTe hW ha hb ht_mono htI hcof).2
    have hlim' : Tendsto (fun n => vtKer W (t n) a b) atTop
        (𝓝 (ENNReal.ofReal (greenH a b - ∫ s in (0 : ℝ)..S, f s))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hG
    have hV := tendsto_nhds_unique hlim hlim'
    refine ⟨hIcc.intervalIntegrable, ?_⟩
    rw [VT, hV, ENNReal.toReal_ofReal hL0]
    ring

end IGBlueprint.Lib.N2_2Green
