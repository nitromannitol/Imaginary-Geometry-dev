import IGBlueprint.Lib.N4_1ImageTheta
import InteractingSLE.Spec.Sec7.ContinuityProb5Girsanov

/-!
# Node 4.1, the law of the image: the adapted readings of a family

* `Smp.drive_eq`, `Smp.int_wdB`: the driver of `A` and the drift of the word of `B` in closed form;
* `Fam.prog_right`, `Fam.prog_left`: the geometric images on both sides are progressive;
* `Fam.prog_th`: so is the change of drift;
* `Fam.adapted_G`: the martingale part of the driver of `B` is adapted.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Image
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N6_1
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Girsanov InteractingSLE.MartChar
  InteractingSLE.MartChar.RealFlow

/-! ### Along one sample -/

section Path

variable {q : ℝ} {N : Nest} {A B : Launch} {l r K : ℝ} {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0}
  {f : ℝ≥0 → ℂ → ℂ} {β : ℝ≥0 → ℝ}

theorem clock_pS (s : ℝ≥0 → ℝ≥0) (S t : ℝ≥0) : clockAt s S (pS S t) = s (min t S) := by
  rw [clockAt, pS, Real.toNNReal_coe, min_assoc, min_self]

variable (H : Smp q N A B l r K a b S s f β)
include H

theorem Smp.drive_eq (hS : 0 < S) (hβ : Continuous β) {t : ℝ≥0} (ht : t ≤ S) :
    a.toDrive.realDriver t =
      √q * β t + ∫ u in (0 : ℝ)..t, wdrift A.word a.toDrive.realDriver u := by
  have hwi := intervalIntegrable_wdrift H.two.wa A.word S
  have hlt : ∀ u < S, a.toDrive.realDriver u =
      √q * β u + ∫ v in (0 : ℝ)..u, wdrift A.word a.toDrive.realDriver v := fun u hu => by
    have h := (H.geoA hS).w_eq (t := u) (by exact_mod_cast hu)
    rw [add_assoc] at h
    rw [N6_1.realDriver_coe, h]
    congr 1
    exact sum_integral_eq_wdrift H.two.wa A.word (fun t => (N6_1.realDriver_coe a.toDrive t).symm) u
  rcases ht.lt_or_eq with h | rfl
  · exact hlt t h
  · refine Assembly.eq_of_eqOn_Iio (f := fun u : ℝ≥0 => a.toDrive.realDriver u)
      (g := fun u : ℝ≥0 => √q * β u + ∫ v in (0 : ℝ)..u, wdrift A.word a.toDrive.realDriver v) hS
      (H.two.wa.comp NNReal.continuous_coe).continuousOn ?_ hlt
    refine (continuous_const.mul hβ).continuousOn.add ?_
    exact (prim_cont hwi).comp NNReal.continuous_coe.continuousOn fun u hu => coe_mem hu

theorem Smp.md_eq (hS : 0 < S) (hβ : Continuous β) {t : ℝ≥0} (ht : t ≤ S) :
    Md q B a b S s f t = β t + ∫ u in (0 : ℝ)..t, thD q A B a b S s f u := by
  have hsq : √q ≠ 0 := (Real.sqrt_pos.2 H.hq).ne'
  have hsub : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) S := by
    rw [uIcc_of_le t.coe_nonneg, uIcc_of_le S.coe_nonneg]
    exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht)
  have hwi := ((intervalIntegrable_wdrift H.two.wa A.word S).mono_set hsub).div_const √q
  unfold thD Md
  rw [pS_of_le ht, intervalIntegral.integral_sub hwi (H.bD_int.mono_set hsub),
    intervalIntegral.integral_div, H.drive_eq hS hβ ht]
  field_simp
  ring

omit H in
theorem integral_msum {m : Marks} {φ : ℝ → ℝ → ℝ} {T : ℝ}
    (h : ∀ p ∈ m, IntervalIntegrable (φ p.1) volume 0 T) :
    IntervalIntegrable (fun u => msum m fun p => φ p u) volume 0 T ∧
    ∫ u in (0 : ℝ)..T, msum m (fun p => φ p u) = msum m fun p => ∫ u in (0 : ℝ)..T, φ p u := by
  have h' : ∀ i : Fin m.length, IntervalIntegrable
      (fun u => (m.get i).2 * φ (m.get i).1 u) volume 0 T := fun i =>
    (h _ (List.get_mem _ _)).const_mul _
  constructor
  · have h1 := IntervalIntegrable.sum Finset.univ fun i _ => h' i
    simpa only [msum, Finset.sum_fn] using h1
  · show ∫ u in (0 : ℝ)..T, ∑ i : Fin m.length, (m.get i).2 * φ (m.get i).1 u = _
    rw [intervalIntegral.integral_finset_sum fun i _ => h' i]
    exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _

/-- The drift of the word of `B`, integrated. -/
theorem Smp.int_wdB {T : ℝ≥0} (hT : T ≤ s S) :
    ∫ u in (0 : ℝ)..T, wdrift B.word b.toDrive.realDriver u =
      msum B.word.left (fun p => -(limg b.toDrive.realDriver p T - p) / 2) +
        msum B.word.right (fun p => -(rightImg b.toDrive.realDriver p T - p) / 2) := by
  have hord := H.two.hB.1.1
  have hTm : (T : ℝ) ∈ Icc (0 : ℝ) (s S) := ⟨T.coe_nonneg, hT⟩
  have key : ∀ {p : ℝ} {V : ℝ → ℝ}, FSol b.toDrive.realDriver (s S) p V →
      IntervalIntegrable (fun u => (b.toDrive.realDriver u - V u)⁻¹) volume 0 T ∧
      ∫ u in (0 : ℝ)..T, (b.toDrive.realDriver u - V u)⁻¹ = -(V T - p) / 2 := by
    intro p V h
    have e : (fun u => (b.toDrive.realDriver u - V u)⁻¹) =
        fun u => (-1 / 2) * (2 / (V u - b.toDrive.realDriver u)) := by
      funext u
      rw [← neg_sub, inv_neg]; ring
    have hi := (h.mono T.coe_nonneg hTm.2).int
    rw [e]
    refine ⟨hi.const_mul _, ?_⟩
    rw [intervalIntegral.integral_const_mul, h.eq T hTm]
    ring
  have hL := fun p (hp : p ∈ B.word.left) => key (H.solBL (p := p.1) (by
    obtain ⟨i, hi⟩ := mem_left hp; exact hi ▸ hord.2.1 i))
  have hR := fun p (hp : p ∈ B.word.right) => key (H.solBR (p := p.1) (by
    obtain ⟨i, hi⟩ := mem_right hp; exact hi ▸ hord.2.2.2 i))
  have h1 := integral_msum (m := B.word.left) (T := T)
    (φ := fun p u => (b.toDrive.realDriver u - limg b.toDrive.realDriver p u)⁻¹) fun p hp => (hL p hp).1
  have h2 := integral_msum (m := B.word.right) (T := T)
    (φ := fun p u => (b.toDrive.realDriver u - rightImg b.toDrive.realDriver p u)⁻¹)
    fun p hp => (hR p hp).1
  unfold wdrift
  simp only [gapInv]
  rw [intervalIntegral.integral_add h1.1 h2.1, h1.2, h2.2]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by
      show _ * (∫ u in (0 : ℝ)..T, _) = _ * _
      rw [(hL _ (List.get_mem _ _)).2]
  · exact Finset.sum_congr rfl fun i _ => by
      show _ * (∫ u in (0 : ℝ)..T, _) = _ * _
      rw [(hR _ (List.get_mem _ _)).2]

end Path

/-! ### The family -/

section Family

variable {q : ℝ} {N : Nest} {A B : Launch} {l r K : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {𝓗 : Filtration ℝ≥0 mΩ} {X Y : Ω → Stage} {σ : Ω → ℝ≥0} {s : Ω → ℝ≥0 → ℝ≥0}
  {f : Ω → ℝ≥0 → ℂ → ℂ} {β : ℝ≥0 → Ω → ℝ} {E : Set Ω}

variable (H : Fam q N A B l r K P 𝓗 X Y σ s f β E)
include H

theorem Fam.cA (ω : Ω) : Continuous (X ω).W := by
  by_cases hω : ω ∈ E
  · exact (H.smp ω hω).two.setup.cw
  · rw [(H.triv ω hω).aW]; exact continuous_const

theorem Fam.cB (ω : Ω) : Continuous (Y ω).W := by
  by_cases hω : ω ∈ E
  · exact (H.smp ω hω).two.setup.cW
  · rw [(H.triv ω hω).bW]; exact continuous_const

theorem Fam.zB (ω : Ω) : (Y ω).W 0 = 0 := by
  by_cases hω : ω ∈ E
  · exact (H.smp ω hω).two.setup.W0
  · rw [(H.triv ω hω).bW]

theorem Fam.cc (ω : Ω) : Continuous fun t : ℝ≥0 => s ω (min t (σ ω)) := by
  by_cases hω : ω ∈ E
  · exact (H.smp ω hω).two.chart.cont.comp_continuous (continuous_id.min continuous_const)
      fun u => mem_Iic.2 (min_le_right _ _)
  · simp only [(H.triv ω hω).s0]; exact continuous_const

theorem Fam.cm (ω : Ω) : Monotone fun t : ℝ≥0 => s ω (min t (σ ω)) := fun u v huv => by
  by_cases hω : ω ∈ E
  · exact (H.smp ω hω).two.chart.mono.monotoneOn (mem_Iic.2 (min_le_right _ _))
      (mem_Iic.2 (min_le_right _ _)) (min_le_min_right _ huv)
  · simp only [(H.triv ω hω).s0, le_refl]

theorem Fam.c0 (ω : Ω) : s ω (min 0 (σ ω)) = 0 := by
  by_cases hω : ω ∈ E
  · rw [min_eq_left (zero_le (a := σ ω))]; exact (H.smp ω hω).two.chart.zero
  · simp only [(H.triv ω hω).s0]

theorem Fam.mσ (t : ℝ≥0) : Measurable[𝓗 t] fun ω => min t (σ ω) := by
  have h := N4_1Diff.measurable_min_stop (𝓗 := 𝓗) (T := σ) H.stop t
  simpa only [min_comm t] using h

theorem Fam.prog_drA : IsStronglyProgressive 𝓗 fun t ω => (X ω).toDrive.realDriver (pS (σ ω) t) := by
  refine prog_of (fun t => ?_) fun ω =>
    ((H.cA ω).comp continuous_real_toNNReal).comp (pS_continuous (σ ω))
  simpa only [pS, N6_1.realDriver_coe] using H.mA t

theorem Fam.prog_drB : IsStronglyProgressive 𝓗 fun t ω =>
    (Y ω).toDrive.realDriver (clockAt (s ω) (σ ω) (pS (σ ω) t)) := by
  simp only [clock_pS, N6_1.realDriver_coe]
  exact prog_of H.mB fun ω => (H.cB ω).comp (H.cc ω)

theorem Fam.prog_rightA (p : ℝ) : IsStronglyProgressive 𝓗 fun t ω =>
    rightImg (X ω).toDrive.realDriver p (pS (σ ω) t) :=
  prog_of (fun t => measurable_right_clock (c := fun t ω => min t (σ ω)) (w := fun u ω => (X ω).W u)
      (fun ω => continuous_id.min continuous_const) (fun ω u v h => min_le_min_right _ h)
      (fun ω => min_eq_left bot_le) H.mσ (fun ω => (H.cA ω).comp (continuous_id.min continuous_const))
      H.mA H.cA (fun t ω => rfl) p t)
    fun ω => (continuous_rightImg_nn (N4_1Gap.realDriver_continuous (H.cA ω)) p).comp
      (continuous_id.min continuous_const)

theorem Fam.prog_leftA (p : ℝ) : IsStronglyProgressive 𝓗 fun t ω =>
    limg (X ω).toDrive.realDriver p (pS (σ ω) t) :=
  prog_of (fun t => measurable_left_clock (c := fun t ω => min t (σ ω)) (w := fun u ω => (X ω).W u)
      (fun ω => continuous_id.min continuous_const) (fun ω u v h => min_le_min_right _ h)
      (fun ω => min_eq_left bot_le) H.mσ (fun ω => (H.cA ω).comp (continuous_id.min continuous_const))
      H.mA H.cA (fun t ω => rfl) p t)
    fun ω => (continuous_limg_nn (N4_1Gap.realDriver_continuous (H.cA ω)) p).comp
      (continuous_id.min continuous_const)

theorem Fam.meas_rightB (p : ℝ) (t : ℝ≥0) : Measurable[𝓗 t] fun ω =>
    rightImg (Y ω).toDrive.realDriver p (s ω (min t (σ ω))) :=
  measurable_right_clock (c := fun t ω => s ω (min t (σ ω))) (w := fun u ω => (Y ω).W u)
    H.cc H.cm H.c0 H.ms (fun ω => (H.cB ω).comp (H.cc ω)) H.mB H.cB (fun t ω => rfl) p t

theorem Fam.meas_leftB (p : ℝ) (t : ℝ≥0) : Measurable[𝓗 t] fun ω =>
    limg (Y ω).toDrive.realDriver p (s ω (min t (σ ω))) :=
  measurable_left_clock (c := fun t ω => s ω (min t (σ ω))) (w := fun u ω => (Y ω).W u)
    H.cc H.cm H.c0 H.ms (fun ω => (H.cB ω).comp (H.cc ω)) H.mB H.cB (fun t ω => rfl) p t

theorem Fam.prog_rightB (p : ℝ) : IsStronglyProgressive 𝓗 fun t ω =>
    rightImg (Y ω).toDrive.realDriver p (clockAt (s ω) (σ ω) (pS (σ ω) t)) := by
  simp only [clock_pS]
  exact prog_of (H.meas_rightB p) fun ω =>
    (continuous_rightImg_nn (N4_1Gap.realDriver_continuous (H.cB ω)) p).comp (H.cc ω)

theorem Fam.prog_leftB (p : ℝ) : IsStronglyProgressive 𝓗 fun t ω =>
    limg (Y ω).toDrive.realDriver p (clockAt (s ω) (σ ω) (pS (σ ω) t)) := by
  simp only [clock_pS]
  exact prog_of (H.meas_leftB p) fun ω =>
    (continuous_limg_nn (N4_1Gap.realDriver_continuous (H.cB ω)) p).comp (H.cc ω)

theorem Fam.meas_D (t : ℝ≥0) : Measurable[𝓗 t] fun ω => Dd (X ω) (f ω) (σ ω) t := by
  have h := H.mD t
  simpa only [Dd, Dt, dR, pS, Real.toNNReal_coe, N6_1.realDriver_coe] using h

theorem Fam.meas_Ht (t : ℝ≥0) : Measurable[𝓗 t] fun ω => Ht (X ω) (f ω) (pS (σ ω) t) := by
  have h := H.mH t
  simpa only [Ht, hR, pS, Real.toNNReal_coe, N6_1.realDriver_coe] using h

omit H in
theorem Triv.Dt_eq {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0} {f : ℝ≥0 → ℂ → ℂ} (h : Triv a b S s f)
    (u : ℝ) : Dt a f u = 1 := by
  unfold Dt dR
  rw [h.f0, show (fun z : ℂ => z) = id from rfl, deriv_id, Complex.one_re]

omit H in
theorem Triv.Ht_eq {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0} {f : ℝ≥0 → ℂ → ℂ} (h : Triv a b S s f)
    (u : ℝ) : Ht a f u = 0 := by
  have e : deriv (fun z : ℂ => z) = fun _ => 1 := by
    funext z; exact deriv_id z
  unfold Ht hR
  rw [h.f0, e, deriv_const, Complex.zero_re]

theorem Fam.cD (ω : Ω) : Continuous fun t => Dd (X ω) (f ω) (σ ω) t := by
  by_cases hω : ω ∈ E
  · exact comp_pS (H.smp ω hω).Dt_cont
  · simp only [Dd, (H.triv ω hω).Dt_eq]; exact continuous_const

theorem Fam.cH (ω : Ω) : Continuous fun t => Ht (X ω) (f ω) (pS (σ ω) t) := by
  by_cases hω : ω ∈ E
  · exact comp_pS (H.smp ω hω).Ht_cont
  · simp only [(H.triv ω hω).Ht_eq]; exact continuous_const

/-- **The change of drift, read up to the end, is progressive.** -/
theorem Fam.prog_th : IsStronglyProgressive 𝓗 fun t ω =>
    thD q A B (X ω) (Y ω) (σ ω) (s ω) (f ω) (pS (σ ω) t) := by
  have hA := prog_wdrift A.word (g := fun ω => (X ω).toDrive.realDriver) (τ := fun t ω => pS (σ ω) t)
    H.prog_drA H.prog_rightA H.prog_leftA
  have hB := prog_wdrift B.word (g := fun ω => (Y ω).toDrive.realDriver)
    (τ := fun t ω => clockAt (s ω) (σ ω) (pS (σ ω) t)) H.prog_drB H.prog_rightB H.prog_leftB
  have hD : IsStronglyProgressive 𝓗 fun t ω => Dt (X ω) (f ω) (pS (σ ω) t) := prog_of H.meas_D H.cD
  have hH := prog_of H.meas_Ht H.cH
  have h := prog_sub (prog_mul hA (prog_const (√q)⁻¹)) (prog_mul (prog_add (prog_mul hD hB)
    (prog_mul (prog_const (3 - q / 2)) (prog_mul hH (prog_inv hD)))) (prog_const (√q)⁻¹))
  exact h

/-- **The martingale part of the driver of `B` is adapted.** -/
theorem Fam.adapted_G (t : ℝ≥0) : Measurable[𝓗 t] fun ω => Gd q B (Y ω) (σ ω) (s ω) t := by
  have hm : ∀ (m : Marks) {φ : ℝ → Ω → ℝ}, (∀ p, Measurable[𝓗 t] (φ p)) →
      Measurable[𝓗 t] fun ω => msum m fun p => φ p ω := fun m φ hφ => by
    unfold msum
    exact Finset.measurable_fun_sum _ fun i _ => (hφ _).const_mul _
  have h1 : Measurable[𝓗 t] fun ω => ((Y ω).W (s ω (min t (σ ω))) -
      (msum B.word.left (fun p => -(limg (Y ω).toDrive.realDriver p (s ω (min t (σ ω))) - p) / 2) +
        msum B.word.right (fun p =>
          -(rightImg (Y ω).toDrive.realDriver p (s ω (min t (σ ω))) - p) / 2))) / √q :=
    ((H.mB t).sub ((hm _ fun p => ((((H.meas_leftB p t).sub_const p).neg).div_const 2)).add
      (hm _ fun p => ((((H.meas_rightB p t).sub_const p).neg).div_const 2)))).div_const _
  have h2 := measurable_onE (𝓗.mono (zero_le (a := t)) _ H.E0) h1 (0 : ℝ)
  convert h2 using 1
  funext ω
  by_cases hω : ω ∈ E
  · simp only [hω, ↓reduceIte, Gd, clock_pS, N6_1.realDriver_coe]
    rw [(H.smp ω hω).int_wdB ((H.smp ω hω).clock_mono (min_le_right _ _))]
  · simp only [hω, ↓reduceIte, Gd, clock_pS, N6_1.realDriver_coe]
    simp [(H.triv ω hω).s0, (H.triv ω hω).bW]

end Family

end IGBlueprint.Lib.N4_1Image
