import IGBlueprint.Lib.N29_8FinClk
import IGBlueprint.Lib.N29_4FinLast

/-!
# Node 29.8: the driver of a simple half path is adapted

`driver_lim`: the driver is a limit of difference quotients of the hydrodynamic maps in the capacity.
`driver_meas`: hence in a right continuous filtration the driver of an adapted simple half path is adapted.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex InteractingSLE InteractingSLE.Ito
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin
open QuantumZipper (fwdHull fwdMap IsForwardSol)
local notation "QH" => QuantumZipper.H

variable {a : HalfPath} {u : ℝ → ℝ} {W : ℝ≥0 → ℝ} {t T : ℝ≥0} {z : ℂ}

/-- **The driver from the maps.** -/
theorem driver_lim (h : Drv a u W T) (hm : StrictMono a.cap) (ht : t < T) (hz : z ∈ QH \ Kf a T) :
    Tendsto (fun s => Gf a t z - 2 * ((a.cap s : ℂ) - a.cap t) / (Gf a s z - Gf a t z)) (𝓝[>] t)
      (𝓝 (W t : ℂ)) := by
  have ha := h.val
  have hz' : z ∈ QH \ fwdHull u (a.cap T) := by rw [← h.hullE T le_rfl]; exact hz
  have hsol := isForwardSol_fwdMap_of_mem h.c (a.cap T).coe_nonneg hz'
  set U : ℝ → ℂ := fun r => fwdMap u r z with hU
  have hc2 : ContinuousOn (fun r => 2 / U r) (Icc 0 (a.cap T : ℝ)) :=
    continuousOn_const.div hsol.1 fun r hr => (hsol.2 r hr).1
  have hcI : ∀ s ≤ T, (a.cap s : ℝ) ∈ Icc 0 (a.cap T : ℝ) := fun s hs =>
    ⟨(a.cap s).coe_nonneg, by exact_mod_cast hm.monotone hs⟩
  have hG : ∀ s ≤ T, Gf a s z = z + ∫ r in (0 : ℝ)..(a.cap s), 2 / U r := fun s hs => by
    rw [h.mapE s hs (ext_anti hs hz)]
    have := (hsol.2 _ (hcI s hs)).2
    show U (a.cap s) + _ = _
    rw [this]; ring
  have hint : ∀ s ≤ T, IntervalIntegrable (fun r => 2 / U r) volume 0 (a.cap s) := fun s hs =>
    (hc2.mono (by rw [uIcc_of_le (hcI s hs).1]; exact Icc_subset_Icc_right (hcI s hs).2)).intervalIntegrable
  have hlt : (a.cap t : ℝ) < a.cap T := by exact_mod_cast hm ht
  have hU0 : U (a.cap t) ≠ 0 := (hsol.2 _ (hcI t ht.le)).1
  -- the right derivative of the primitive
  have hder : HasDerivWithinAt (fun x => ∫ r in (0 : ℝ)..x, 2 / U r) (2 / U (a.cap t)) (Ioi (a.cap t : ℝ)) (a.cap t) := by
    have hm1 : Ioo (a.cap t : ℝ) (a.cap T) ∈ 𝓝[>] (a.cap t : ℝ) := Ioo_mem_nhdsGT hlt
    refine (intervalIntegral.integral_hasDerivWithinAt_right (hint t ht.le) (s := Ici (a.cap t : ℝ)) ?_ ?_).mono
      Ioi_subset_Ici_self
    · refine ⟨Ioo (a.cap t : ℝ) (a.cap T), hm1, ?_⟩
      exact (hc2.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (a.cap t).coe_nonneg))).aestronglyMeasurable
        measurableSet_Ioo
    · exact ((hc2 _ (hcI t ht.le)).mono_of_mem_nhdsWithin (by
        refine mem_nhdsWithin.2 ⟨Iio (a.cap T : ℝ), isOpen_Iio, hlt, fun x hx => ⟨(a.cap t).coe_nonneg.trans (le_of_lt hx.2), le_of_lt hx.1⟩⟩))
  have hcap : Tendsto (fun s => (a.cap s : ℝ)) (𝓝[>] t) (𝓝[>] (a.cap t : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((NNReal.continuous_coe.comp (cap_cont ha)).tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact NNReal.coe_lt_coe.2 (hm hs)
  have hsl := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hder
  have h1 := (hsl.comp hcap)
  have h2 := (tendsto_const_nhds (x := Gf a t z)).sub
    ((tendsto_const_nhds (x := (2 : ℂ))).div h1 (div_ne_zero two_ne_zero hU0))
  have e1 : Gf a t z - 2 / (2 / U (a.cap t)) = (W t : ℂ) := by
    rw [div_div_cancel₀ two_ne_zero, h.mapE t ht.le (ext_anti ht.le hz), h.eq t ht.le]
    show U _ + _ - U _ = _
    ring
  rw [e1] at h2
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  have h3 : ((a.cap s : ℂ) - a.cap t) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (hm hs.1).ne'
  rw [hG s hs.2.le, hG t ht.le]
  rw [add_sub_add_left_eq_sub]
  congr 1
  show (2 : ℂ) / slope (fun x => ∫ r in (0 : ℝ)..x, 2 / U r) (a.cap t : ℝ) (a.cap s : ℝ) = _
  rw [slope_def_module, Complex.real_smul]
  push_cast
  rw [div_mul_eq_div_div_swap, div_inv_eq_mul, div_mul_eq_mul_div]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}

/-- Measurable at every later time means measurable now. -/
theorem meas_rc {E : Type*} [MeasurableSpace E] (hF : F.IsRightContinuous) {f : Ω → E} {t : ℝ≥0}
    (h : ∀ s > t, Measurable[F s] f) : Measurable[F t] f := fun B hB => by
  refine hF.measurableSet ?_
  rw [Filtration.rightCont_eq]
  simp only [MeasurableSpace.measurableSet_iInf]
  exact fun s hs => h s hs hB

/-- **The driver is adapted.** -/
theorem driver_meas (hF : F.IsRightContinuous) {X : Ω → HalfPath} (hX : ∀ ω, (X ω).valid)
    (hi : ∀ ω, Function.Injective (X ω).η) (hA : ∀ t, Measurable[F t] fun ω => (X ω).η t)
    {W : Ω → ℝ≥0 → ℝ} (hW : ∀ ω, (X ω).driven (W ω)) (t : ℝ≥0) : Measurable[F t] fun ω => W ω t := by
  classical
  refine meas_rc hF fun s₀ hs₀ => ?_
  have hη : ∀ s ≤ s₀, ∀ r ≤ s, Measurable[F s₀] fun ω => (X ω).η r := fun s hs r hr =>
    (hA r).mono (F.mono (hr.trans hs)) le_rfl
  have hGm : ∀ s ≤ s₀, ∀ z : ℂ, Measurable[F s₀] fun ω =>
      if z ∈ QH \ Kf (X ω) s then Gf (X ω) s z else 0 := fun s hs z =>
    by
    have h1 := @measurable_Gf Ω (F s₀) X univ s (@MeasurableSet.univ Ω (F s₀)) (fun ω _ => hX ω) (hη s hs) z
    have e : (fun ω => if z ∈ QH \ Kf (X ω) s then Gf (X ω) s z else 0) =
        fun ω => if ω ∈ (univ : Set Ω) ∧ z ∈ QH \ Kf (X ω) s then Gf (X ω) s z else 0 := by
      funext ω; simp only [mem_univ, true_and]
    rw [e]; convert h1
  have hcm : ∀ s ≤ s₀, Measurable[F s₀] fun ω => ((X ω).cap s : ℝ) := fun s hs => by
    have := @measurable_cap Ω (F s₀) X univ s (@MeasurableSet.univ Ω (F s₀)) (fun ω _ => hX ω) (hη s hs)
    simpa using this
  set sn : ℕ → ℝ≥0 := fun n => t + (s₀ - t) / (n + 1) with hsn
  have hsn1 : ∀ n, sn n ≤ s₀ := fun n => by
    have h1 : (s₀ - t) / ((n : ℝ≥0) + 1) ≤ s₀ - t := div_le_self zero_le (by simp)
    calc sn n ≤ t + (s₀ - t) := by simp only [hsn]; gcongr
      _ = s₀ := add_tsub_cancel_of_le hs₀.le
  have hsn2 : ∀ n, t < sn n := fun n => lt_add_of_pos_right t (div_pos (tsub_pos_of_lt hs₀) (by positivity))
  have hsn3 : Tendsto sn atTop (𝓝[>] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hsn2⟩
    have h1 : Tendsto (fun n : ℕ => (s₀ - t) / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
      simpa [div_eq_mul_inv] using this.const_mul (s₀ - t)
    simpa [hsn] using h1.const_add t
  set f : ℕ → ℕ → Ω → ℝ := fun k n ω =>
    ((if ((k : ℝ) : ℂ) * I ∈ QH \ Kf (X ω) t then Gf (X ω) t (((k : ℝ) : ℂ) * I) else 0) -
      2 * (((X ω).cap (sn n) : ℝ) - ((X ω).cap t : ℝ) : ℂ) /
      ((if ((k : ℝ) : ℂ) * I ∈ QH \ Kf (X ω) (sn n) then Gf (X ω) (sn n) (((k : ℝ) : ℂ) * I) else 0) -
        (if ((k : ℝ) : ℂ) * I ∈ QH \ Kf (X ω) t then Gf (X ω) t (((k : ℝ) : ℂ) * I) else 0))).re with hf
  have hfm : ∀ k n, Measurable[F s₀] (f k n) := fun k n => by
    have c1 := Complex.measurable_ofReal.comp (hcm _ (hsn1 n))
    have c2 := Complex.measurable_ofReal.comp (hcm t hs₀.le)
    exact Complex.measurable_re.comp ((hGm t hs₀.le _).sub (((c1.sub c2).const_mul 2).div
      ((hGm _ (hsn1 n) _).sub (hGm t hs₀.le _))))
  have hlim : ∀ ω, ∀ᶠ k : ℕ in atTop, Tendsto (fun n => f k n ω) atTop (𝓝 (W ω t)) := fun ω => by
    have hD := driven_drv (hX ω) (hi ω) (hW ω) s₀
    obtain ⟨M, hM⟩ := (isCompact_Icc.image ((hX ω).1.norm)).isBounded.bddAbove (s := (fun s => ‖(X ω).η s‖) '' Icc 0 s₀)
    obtain ⟨K, hK⟩ := exists_nat_gt (max M 0)
    filter_upwards [eventually_ge_atTop (K + 1)] with k hk
    have hk1 : max M 0 < (k : ℝ) := hK.trans_le (by exact_mod_cast (Nat.le_succ K).trans hk)
    have hk0 : 0 < (k : ℝ) := (le_max_right _ _).trans_lt hk1
    have him : (((k : ℝ) : ℂ) * I).im = k := by simp
    have hz : ∀ s ≤ s₀, ((k : ℝ) : ℂ) * I ∈ QH \ Kf (X ω) s := fun s hs =>
      mem_ext (le_max_right M 0) (fun r hr => (hM ⟨r, ⟨zero_le, hr.trans hs⟩, rfl⟩).trans (le_max_left _ _))
        (by rw [him]; exact hk0) (by simpa using hk1)
    have h1 := ((Complex.continuous_re.tendsto _).comp
      (driver_lim hD (cap_strict (hX ω) (hi ω)) hs₀ (hz s₀ le_rfl))).comp hsn3
    rw [Complex.ofReal_re] at h1
    refine h1.congr fun n => ?_
    simp only [hf, Function.comp_apply]
    rw [ite_eq_left (hz _ (hsn1 n)), ite_eq_left (hz t hs₀.le)]
  have h1 : ∀ k, Measurable[F s₀] fun ω => limUnder atTop fun n => f k n ω := fun k =>
    @meas_lim Ω (F s₀) _ (hfm k)
  have h2 : (fun ω => W ω t) = fun ω => limUnder atTop fun k => limUnder atTop fun n => f k n ω := by
    funext ω
    refine (Tendsto.limUnder_eq ?_).symm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim ω] with k hk using hk.limUnder_eq.symm
  rw [h2]
  exact @meas_lim Ω (F s₀) _ h1

end IGBlueprint.Lib.N29_8Fin
