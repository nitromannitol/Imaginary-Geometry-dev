import IGBlueprint.Lib.N4_1ImageDrift
import IGBlueprint.Lib.N4_1ItoPathLive

/-!
# Node 4.1, the law of the image: the input of Itô's formula along one sample

`Smp.ito`: the driver of `A` over `√q`, minus its remaining drift, and the driver of `B` over `√q`
in the clock of `A`, minus the drift of the word of `B`, form a `ChartPathData`, all bounds being
one constant that does not depend on the sample.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Image
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N6_1
open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow

/-- The time stopped at `S`. -/
def pS (S t : ℝ≥0) : ℝ := ((min t S : ℝ≥0) : ℝ)

/-- The martingale part of the driver of `A`. -/
def Md (q : ℝ) (B : Launch) (a b : Stage) (S : ℝ≥0) (s : ℝ≥0 → ℝ≥0) (f : ℝ≥0 → ℂ → ℂ)
    (t : ℝ≥0) : ℝ :=
  a.toDrive.realDriver (pS S t) / √q - ∫ u in (0 : ℝ)..pS S t, bD q B a b S s f u

/-- The martingale part of the driver of `B`, in the clock of `A`. -/
def Gd (q : ℝ) (B : Launch) (b : Stage) (S : ℝ≥0) (s : ℝ≥0 → ℝ≥0) (t : ℝ≥0) : ℝ :=
  (b.toDrive.realDriver (clockAt s S (pS S t)) -
    ∫ u in (0 : ℝ)..clockAt s S (pS S t), wdrift B.word b.toDrive.realDriver u) / √q

def Dd (a : Stage) (f : ℝ≥0 → ℂ → ℂ) (S t : ℝ≥0) : ℝ := Dt a f (pS S t)
def Hd (q : ℝ) (a : Stage) (f : ℝ≥0 → ℂ → ℂ) (S t : ℝ≥0) : ℝ := √q * Ht a f (pS S t) / 2

theorem pS_mem (S t : ℝ≥0) : pS S t ∈ Icc (0 : ℝ) S :=
  ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (min_le_right _ _)⟩

theorem pS_of_le {S t : ℝ≥0} (h : t ≤ S) : pS S t = t := by rw [pS, min_eq_left h]

theorem pS_zero (S : ℝ≥0) : pS S 0 = 0 := by simp [pS]

theorem pS_min (S t : ℝ≥0) : pS S (min t S) = pS S t := by simp [pS]

theorem pS_continuous (S : ℝ≥0) : Continuous (pS S) := by unfold pS; fun_prop

theorem comp_pS {F : ℝ → ℝ} {S : ℝ≥0} (h : ContinuousOn F (Icc (0 : ℝ) S)) :
    Continuous fun t : ℝ≥0 => F (pS S t) :=
  h.comp_continuous (pS_continuous S) (pS_mem S)

variable {q : ℝ} {N : Nest} {A B : Launch} {l r K : ℝ} {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0}
  {f : ℝ≥0 → ℂ → ℂ} {β : ℝ≥0 → ℝ}

theorem prim_cont {φ : ℝ → ℝ} {S : ℝ≥0} (h : IntervalIntegrable φ volume 0 S) :
    ContinuousOn (fun t => ∫ u in (0 : ℝ)..t, φ u) (Icc (0 : ℝ) S) := by
  have := intervalIntegral.continuousOn_primitive_interval' h left_mem_uIcc
  rwa [uIcc_of_le S.coe_nonneg] at this

theorem prim_le {φ : ℝ → ℝ} {T t : ℝ} (h : IntervalIntegrable φ volume 0 T) (ht : t ∈ Icc 0 T) :
    |∫ u in (0 : ℝ)..t, φ u| ≤ ∫ u in (0 : ℝ)..T, |φ u| := by
  have h0 : 0 ≤ T := ht.1.trans ht.2
  refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
  refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall fun u => abs_nonneg _) h.abs

section
variable (H : Smp q N A B l r K a b S s f β)
include H

theorem Smp.clock_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) :
    clockAt s S t ∈ Icc (0 : ℝ) (s S) := by
  refine ⟨NNReal.coe_nonneg _, ?_⟩
  rw [clockAt_eq ht]
  exact H.clock_mono (toNN ht).1

theorem Smp.Md_cont : Continuous (Md q B a b S s f) :=
  ((comp_pS H.two.wa.continuousOn).div_const _).sub (comp_pS (prim_cont H.bD_int))

theorem Smp.Gd_cont : Continuous (Gd q B b S s) := by
  have h1 : ContinuousOn (fun t => b.toDrive.realDriver (clockAt s S t)) (Icc (0 : ℝ) S) :=
    (H.two.wb.comp H.real.cs).continuousOn
  have h2 : ContinuousOn (fun t => ∫ u in (0 : ℝ)..clockAt s S t,
      wdrift B.word b.toDrive.realDriver u) (Icc (0 : ℝ) S) :=
    (prim_cont H.wdB_int).comp H.real.cs.continuousOn fun t ht => H.clock_mem ht
  exact ((comp_pS h1).sub (comp_pS h2)).div_const _

theorem Smp.bd {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) :
    |a.toDrive.realDriver t| ≤ K ∧ |b.toDrive.realDriver (clockAt s S t)| ≤ bigM K (B.wall l) := by
  have R := H.real
  have hKi : 0 < K⁻¹ := inv_pos.2 H.K_pos
  refine ⟨(R.bd t ht _ (R.driver_mem ht)).2.2.2, ?_⟩
  rw [← R.drv t ht]
  exact (R.jet.bd t ht _ ⟨by have := R.gL t ht; show endAt a S (A.wall l) t < _; linarith,
    by have := R.gU t ht; show _ < endAt a S (A.wall r) t; linarith⟩).1

end

/-- **The input of Itô's formula along one sample.** -/
theorem Smp.ito (hq : 0 < q) (hK : 1 ≤ K) (B : Launch) (l : ℝ) :
    ∃ C₀ : ℝ, (1 ≤ C₀ ∧ K ^ 2 ≤ C₀ ∧ K ^ 3 ≤ C₀) ∧
    ∀ {N : Nest} {A : Launch} {r : ℝ} {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0} {f : ℝ≥0 → ℂ → ℂ}
      {β : ℝ≥0 → ℝ}, Smp q N A B l r K a b S s f β →
      (S : ℝ) ≤ C₀ ∧ (∀ t, |Md q B a b S s f t| ≤ C₀) ∧ (∀ t, |Dd a f S t| ≤ C₀) ∧
      (∀ t, |Hd q a f S t| ≤ C₀) ∧ (∀ t, |Gd q B b S s t| ≤ C₀) ∧
      Nonempty (ChartPathData (Md q B a b S s f) (fun t => Md q B a b S s f t ^ 2 - ↑(min t S))
        (Gd q B b S s) (Dd a f S) (Hd q a f S) C₀ C₀) := by
  have hK0 : 0 < K := by linarith
  have hKi : 0 < K⁻¹ := inv_pos.2 hK0
  have hsq : 0 < √q := Real.sqrt_pos.2 hq
  have hM0 : 0 ≤ bigM K (B.wall l) := by unfold bigM; positivity
  obtain ⟨C, hC, hglob⟩ := RChart.global (K := K) (M := bigM K (B.wall l)) hKi hK hM0
  have hcb : 0 ≤ cb q K B l := by
    unfold cb
    have := tw_nonneg B.word
    positivity
  have htw := tw_nonneg B.word
  set C₀ := 1 + 2 * K + K / √q + cb q K B l + C / √q + q * C / 2 + √q * K / 2 +
    (bigM K (B.wall l) + tw B.word * bigM K (B.wall l)) / √q + (K ^ 2 + K ^ 3) with hC₀
  have p1 : 0 ≤ K / √q := by positivity
  have p2 : 0 ≤ C / √q := by positivity
  have p3 : 0 ≤ q * C / 2 := by positivity
  have p4 : 0 ≤ √q * K / 2 := by positivity
  have p5 : 0 ≤ (bigM K (B.wall l) + tw B.word * bigM K (B.wall l)) / √q := by positivity
  have p6 : 0 ≤ K ^ 2 := by positivity
  have p7 : 0 ≤ K ^ 3 := by positivity
  refine ⟨C₀, ⟨by linarith, by linarith, by linarith⟩, fun {N A r a b S s f β} H => ?_⟩
  have R := H.real
  have hX : ∀ t, |a.toDrive.realDriver (pS S t) / √q| ≤ K / √q := fun t => by
    rw [abs_div, abs_of_pos hsq]
    exact div_le_div_of_nonneg_right (H.bd (pS_mem S t)).1 hsq.le
  have hBd : ∀ t, |∫ u in (0 : ℝ)..pS S t, bD q B a b S s f u| ≤ cb q K B l := fun t =>
    (prim_le H.bD_int (pS_mem S t)).trans H.bD_le
  refine ⟨by linarith [R.TK], fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, ?_⟩
  · exact (abs_sub _ _).trans (by linarith [hX t, hBd t])
  · obtain ⟨h1, h2, -⟩ := H.Dt_bd (pS_mem S t)
    rw [Dd, abs_of_pos (hKi.trans_le h1)]
    linarith
  · have h3 := (H.Dt_bd (pS_mem S t)).2.2
    rw [Hd, abs_div, abs_mul, abs_two, abs_of_pos hsq]
    have := mul_le_mul_of_nonneg_left h3 hsq.le
    linarith
  · rw [Gd, abs_div, abs_of_pos hsq]
    have h1 := (H.bd (pS_mem S t)).2
    have h2 := (prim_le H.wdB_int (H.clock_mem (pS_mem S t))).trans H.wdB_le
    refine (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h1 h2)) hsq.le).trans ?_
    linarith
  obtain ⟨g', d', h', j', v', J, hag⟩ := hglob R
  have hagw : ∀ t ∈ Icc (0 : ℝ) S, _ := fun t ht =>
    hag t (a.toDrive.realDriver t) (by linarith [R.gL t ht]) (by linarith [R.gU t ht])
  have hsX : ∀ x : ℝ, √q * (x / √q) = x := fun x => by field_simp
  have hmul : ∀ z : ℝ, HasDerivAt (fun x : ℝ => √q * x) √q z := fun z => by
    simpa using (hasDerivAt_id z).const_mul √q
  refine path_data_live (r := S) (l := -C₀) (y := C₀)
    (X := fun t => a.toDrive.realDriver (pS S t) / √q)
    (B := fun t => ∫ u in (0 : ℝ)..pS S t, bD q B a b S s f u)
    (J := fun t => (∫ u in (0 : ℝ)..clockAt s S (pS S t), wdrift B.word b.toDrive.realDriver u) / √q)
    (R := fun p => v' (pS S p.1) (a.toDrive.realDriver (pS S p.2)) / √q)
    (f := fun t x => g' (pS S t) (√q * x) / √q) (d := fun t x => d' (pS S t) (√q * x))
    (h := fun t x => √q * h' (pS S t) (√q * x) / 2)
    (j := fun t x => q * j' (pS S t) (√q * x) / 2) (b := bD q B a b S s f)
    (fun t => by unfold Md; ring) (fun t => ?_) (fun t => ?_) (fun t => ?_) H.bD_int H.Md_cont
    ((comp_pS H.two.wa.continuousOn).div_const _) (comp_pS H.Dt_cont)
    ((continuous_const.mul (comp_pS H.Ht_cont)).div_const _) (Continuous.div_const ?_ _)
    (fun t => by unfold Md; rw [pS_min]) (fun t => by rw [pS_min]) (fun t => by rw [pS_min])
    (fun t => by rw [pS_min]) (fun t => by rw [pS_min]) (fun t => by rw [pS_min])
    (fun t v => by simp only [pS_min]) (fun t ht => ?_) (fun v t ht => ?_) (fun t ht => ?_)
    (fun u z _ => ⟨?_, ?_, ?_, ?_⟩) (fun t => ?_) (fun t => ?_) (fun t => ?_) (fun p => ?_) ?_
  · -- value
    simp only [hsX]
    rw [(hagw _ (pS_mem S t)).1, R.drv _ (pS_mem S t), Gd, sub_div]
  · simp only [hsX]; exact (hagw _ (pS_mem S t)).2.1.symm
  · simp only [hsX]; rw [(hagw _ (pS_mem S t)).2.2.1]; rfl
  · -- continuity of the velocity
    have hc : Continuous fun p : ℝ≥0 × ℝ≥0 => (pS S p.1, a.toDrive.realDriver (pS S p.2)) :=
      ((pS_continuous S).comp continuous_fst).prodMk
        (H.two.wa.comp ((pS_continuous S).comp continuous_snd))
    exact J.cv.comp_continuous hc fun p => ⟨⟨pS_mem S p.1, mem_univ _⟩, mem_univ _⟩
  · rw [pS_of_le ht, pS_zero, intervalIntegral.integral_same, sub_zero]
  · -- the evolution of the frozen chart
    simp only [hsX]
    set y := a.toDrive.realDriver (pS S v)
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) S := Icc_subset_Icc_right ht
    have hc1 : ContinuousOn (fun u => g' u y) (Icc (0 : ℝ) t) :=
      J.cg.comp (continuous_id.prodMk continuous_const).continuousOn
        fun u hu => ⟨⟨hsub hu, mem_univ _⟩, mem_univ _⟩
    have hc2 : ContinuousOn (fun u => v' u y) (Icc (0 : ℝ) t) :=
      J.cv.comp (continuous_id.prodMk continuous_const).continuousOn
        fun u hu => ⟨⟨hsub hu, mem_univ _⟩, mem_univ _⟩
    have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.coe_nonneg hc1
      (fun u hu => J.dt u ⟨hu.1, hu.2.trans_le ht⟩ y (mem_univ _))
      (hc2.intervalIntegrable_of_Icc t.coe_nonneg)
    rw [intervalIntegral.integral_div, pS_of_le ht, pS_zero, ← sub_div,
      ← hF]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le t.coe_nonneg] at hu
    obtain ⟨h1, h2⟩ := toNN (hsub hu)
    simp only [pS_of_le h1, h2]
  · -- the drift of the image
    have ht' : (t : ℝ) ∈ Icc (0 : ℝ) S := coe_mem ht
    rw [pS_of_le ht, pS_zero, R.s0, intervalIntegral.integral_same,
      zero_div, sub_zero, ← H.pull_eq _ ht', ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le t.coe_nonneg] at hu
    have hu' : u ∈ Icc (0 : ℝ) S := ⟨hu.1, hu.2.trans ht⟩
    obtain ⟨h1, h2⟩ := toNN hu'
    have hD : Dt a f u ≠ 0 := (hKi.trans_le (H.Dt_bd hu').1).ne'
    simp only [Dd, Hd, pS_of_le h1, h2]
    rw [(hagw u hu').2.2.2, R.vdiag u hu', bD]
    show _ = -3 * Ht a f u / √q + _ + _
    have hqq : √q * √q = q := Real.mul_self_sqrt hq.le
    have e : √q * Ht a f u / 2 = q / 2 * Ht a f u / √q := by
      rw [eq_div_iff hsq.ne']
      calc _ = (√q * √q) * Ht a f u / 2 := by ring
        _ = _ := by rw [hqq]; ring
    rw [e]
    field_simp
    ring
  · have h1 := (J.dx _ (pS_mem S u) (√q * z) (mem_univ _)).comp z (hmul z)
    refine (h1.div_const √q).congr_deriv ?_
    field_simp
  · have h1 := (J.dxx _ (pS_mem S u) (√q * z) (mem_univ _)).comp z (hmul z)
    refine h1.congr_deriv ?_
    ring
  · have h1 := (J.dxxx _ (pS_mem S u) (√q * z) (mem_univ _)).comp z (hmul z)
    refine ((h1.const_mul √q).div_const 2).congr_deriv ?_
    have hqq : √q * √q = q := Real.mul_self_sqrt hq.le
    calc _ = (√q * √q) * j' (pS S u) (√q * z) / 2 := by ring
      _ = _ := by rw [hqq]
  · have h1 := (J.bd _ (pS_mem S u) (√q * z) (mem_univ _)).2.2.2.1
    rw [abs_div, abs_mul, abs_two, abs_of_pos hq]
    have := mul_le_mul_of_nonneg_left h1 hq.le
    linarith
  · exact abs_le.1 ((hX t).trans (by linarith))
  · exact (hX t).trans (by linarith)
  · exact (hBd t).trans (by linarith)
  · have h1 := (J.bd _ (pS_mem S p.1) (a.toDrive.realDriver (pS S p.2)) (mem_univ _)).2.2.2.2
    rw [abs_div, abs_of_pos hsq]
    exact (div_le_div_of_nonneg_right h1 hsq.le).trans (by linarith)
  · rw [intervalIntegral.integral_add intervalIntegrable_const H.bD_int.abs,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    linarith [H.bD_le, R.TK]

end IGBlueprint.Lib.N4_1Image
