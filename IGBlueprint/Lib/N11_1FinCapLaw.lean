import IGBlueprint.Lib.N11_1FinCapCon
import IGBlueprint.Lib.N4_1CorrH

/-! # Node 11.1, `CapDensity`: the laws of the gates from fields in the gates only

`Th` reads a field in the observed parts in the coordinates of the gates. The law of the reading of a zero
boundary field in the gates with a mean depends only on the mean in the coordinates (`ref_char`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Function Metric
open IGBlueprint.Lib.N11_1FinCov
open IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs
open LQGMetric
open InteractingSLE.GFF (restrictDist restrictDist_apply testIncl coe_testIncl)
open IGBlueprint.Lib.N25_2 (measurable_fld_iff measurable_eval regular_apply restrictField_eq gff_gffLaw
  isProbabilityMeasure_gffLaw measurable_restrictField)

namespace IGBlueprint.Lib.N11_1FinCap

open IGBlueprint

/-- Laws are determined by the characteristic functions. -/
theorem one_ext {Y I₂ : Type} [mY : MeasurableSpace Y] {b : I₂ → Y → ℝ} (hb : Reads b) {μ ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ j, ∫ y, Complex.exp (Complex.I * ((b j y : ℝ) : ℂ)) ∂μ =
      ∫ y, Complex.exp (Complex.I * ((b j y : ℝ) : ℂ)) ∂ν) : μ = ν := by
  have hm : Measurable fun y : Y => ((0 : ℝ), y) := measurable_const.prodMk measurable_id
  have p1 : IsProbabilityMeasure (μ.map fun y => ((0 : ℝ), y)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure (ν.map fun y => ((0 : ℝ), y)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have key : μ.map (fun y => ((0 : ℝ), y)) = ν.map fun y => ((0 : ℝ), y) := by
    refine pair_ext reads_id hb fun a j => ?_
    have hc : Measurable fun p : ℝ × Y => Complex.exp (Complex.I * ((a * p.1 + b j p.2 : ℝ) : ℂ)) :=
      (by fun_prop : Continuous fun x : ℝ => Complex.exp (Complex.I * (x : ℂ))).measurable.comp
        ((measurable_fst.const_mul a).add ((hb.meas j).comp measurable_snd))
    rw [integral_map hm.aemeasurable hc.aestronglyMeasurable, integral_map hm.aemeasurable hc.aestronglyMeasurable]
    simpa using h j
  have h1 := congrArg (Measure.map Prod.snd) key
  rw [Measure.map_map measurable_snd hm, Measure.map_map measurable_snd hm] at h1
  have e : (Prod.snd ∘ fun y : Y => ((0 : ℝ), y)) = id := rfl
  rwa [e, Measure.map_id, Measure.map_id] at h1

variable {n : ℕ} {C : Comparison n} {N : ℕ} {B δ k : ℝ}

/-- All gates in the plane. -/
def Ga (C : Comparison n) : Set ℂ := ⋃ i, gf (C.A false) i '' box J 0 1

theorem Mv.restr {f : ℂ → ℂ} {S S' : Set ℂ} {φ ψ : HTest} (h : Mv f S φ ψ) (hS : S' ⊆ S)
    (hd : DifferentiableOn ℂ f S) (h0 : ∀ z ∈ S, deriv f z ≠ 0) (hφ : tsupport φ ⊆ S') : Mv f S' φ ψ :=
  ⟨hφ, (h.tight hd h0).trans (image_mono hφ), fun z hz => h.eq z (hS hz)⟩

section Row

variable (hC : C.valid N B δ)
include hC

theorem gJ_inj (i : Fin n) : InjOn (gf (C.A false) i) (box J 0 1) := fun v hv v' hv' e => by
  have hv0 := hC.2.2.2.1 false
  have h2 := congrArg (nc (C.A false).d) e
  rw [nc_gf hv0 _ hv, nc_gf hv0 _ hv'] at h2
  exact (gp_rail hv0 i).inj (box_tall hv) (box_tall hv') h2

theorem ga_open : IsOpen (Ga C) := isOpen_iUnion fun i =>
  QuantumZipper.CA.isOpen_image_of_injOn (isOpen_box isOpen_J 0 1) (gf_diff (hC.2.2.2.1 false) i) (gJ_inj hC i)
    (isOpen_box isOpen_J 0 1) Subset.rfl

theorem ga_dm (t : Bool) : Ga C ⊆ dm (C.A t).d := by
  rintro z hz
  obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hz
  rw [← gf_same hC t i hw]
  exact gf_mem (hC.2.2.2.1 t) i hw

omit hC in
theorem vs_ga : Vs n (rw' (C.A false)) ⊆ Ga C := fun z hz => by
  obtain ⟨i, w, hw, rfl⟩ := Vs_iff.1 hz
  exact mem_iUnion.2 ⟨i, w, slab_box hw, rfl⟩

theorem vs_open : IsOpen (Vs n (rw' (C.A false))) := by
  have e : Vs n (rw' (C.A false)) = ⋃ i, gf (C.A false) i '' points slab := by
    ext z; rw [Vs_iff, mem_iUnion]
  rw [e]
  exact isOpen_iUnion fun i => QuantumZipper.CA.isOpen_image_of_injOn slab.isOpen (gs_diff hC i) (gs_inj hC i)
    slab.isOpen Subset.rfl

/-- The gates of one of the experiments, in its half-plane. -/
def Ow (t : Bool) : Window := ⟨nc (C.A t).d '' Ga C, QuantumZipper.CA.isOpen_image_of_injOn (cht hC t).op
  (cht hC t).diff (cht hC t).inj (ga_open hC) (ga_dm hC t)⟩

/-- The observed parts of one of the experiments, in its half-plane. -/
def Obw (t : Bool) : Window := ⟨nc (C.A t).d '' Vs n (rw' (C.A false)), QuantumZipper.CA.isOpen_image_of_injOn
  (cht hC t).op (cht hC t).diff (cht hC t).inj (vs_open hC) (vs_ga.trans (ga_dm hC t))⟩

theorem ob_o (t : Bool) : Obw hC t ≤ Ow hC t := image_mono vs_ga

theorem o_h (t : Bool) : points (Ow hC t) ⊆ IGBlueprint.H := by
  rintro _ ⟨z, hz, rfl⟩
  exact nc_mem (ga_dm hC t hz)

theorem o_h' (t : Bool) : Ow hC t ≤ hWin := o_h hC t

theorem gp_ob (t : Bool) (i : Fin n) : MapsTo (gp (C.A t) i) (points slab) (points (Obw hC t)) := fun w hw =>
  ⟨gf (C.A false) i w, Vs_iff.2 ⟨i, w, hw, rfl⟩, by
    rw [← gf_same hC t i (slab_box hw), nc_gf (hC.2.2.2.1 t) i (slab_box hw)]⟩

/-- The reading of a field in the observed parts in the coordinates of the gates. -/
def Th (k : ℝ) (t : Bool) (v : Fld (Obw hC t)) : Row n := fun i =>
  coordField slab (gp (C.A t) i) (lf (C.A t) i) (chi k) v

theorem th_eval (t : Bool) (i : Fin n) (φ : Test slab) : ∃ p : Test (Obw hC t),
    (∀ z, p z = pushT (C.A t) i φ z) ∧
    ∀ v, Th hC k t v i φ = v p - chi k * ∫ z, lf (C.A t) i z * φ z := by
  have hv := hC.2.2.2.1 t
  obtain ⟨P, p1, p2, -, p3⟩ := N4_6FieldCompose.pullAdd_rule (U := Obw hC t) (gp_diff hv i) (gp_inj hv i)
    (gp_ob hC t i) (continuousOn_const.mul (lf_cont hv i) : ContinuousOn (fun z => -chi k * lf (C.A t) i z) _)
  refine ⟨P φ, fun w => ?_, fun v => ?_⟩
  · obtain ⟨q1, q2⟩ := pushT_spec hv i φ
    by_cases hw : w ∈ gp (C.A t) i '' points slab
    · obtain ⟨z, hz, rfl⟩ := hw
      have h0 : ‖deriv (gp (C.A t) i) z‖ ^ 2 ≠ 0 := by have := gp_deriv hv i z hz; positivity
      exact mul_right_cancel₀ h0 ((p3 φ z hz).trans (q2 z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport fun hh => hw (p1 φ hh),
        image_eq_zero_of_notMem_tsupport fun hh => hw (q1 hh)]
  · have h1 : Th hC k t v i φ = v (P φ) + ∫ z, -chi k * lf (C.A t) i z * φ z := p2 v φ
    rw [h1, ← integral_const_mul, sub_eq_add_neg, ← integral_neg]
    congr 2
    funext z
    ring

theorem measurable_Th (t : Bool) : Measurable (Th hC k t) := measurable_pi_iff.2 fun i =>
  measurable_fld_iff.2 fun φ => by
    obtain ⟨p, -, hp⟩ := th_eval hC (k := k) t i φ
    simp only [hp]
    exact (measurable_eval p).sub_const _

/-- The observation reads the field in the observed parts only. -/
theorem obs_Th (t : Bool) (u : HField) : obs k (C.A t) u = Th hC k t (restrictField (Obw hC t) u) := by
  have hv := hC.2.2.2.1 t
  have hle : Obw hC t ≤ hWin := (ob_o hC t).trans (o_h' hC t)
  funext i
  refine N25_2.fld_ext fun φ => ?_
  obtain ⟨p, hp0, hp⟩ := th_eval hC (k := k) t i φ
  rw [obs_apply hv, hp, restrictField_eq hle, restrictDist_apply]
  congr 2
  ext z
  rw [coe_testIncl hle, hp0]

theorem ob_cont_loc {t : Bool} {s : ℂ → ℝ} (hs : ContinuousOn s (points (Obw hC t))) :
    LocallyIntegrableOn s (points (Obw hC t)) := hs.locallyIntegrableOn (Obw hC t).isOpen.measurableSet

theorem adm_o (t : Bool) : ZBAdmissible (Ow hC t) := zbAdmissible_of_subset_H (o_h hC t)

omit hC in
theorem sum_testU {U : Window} {ι : Type*} (J : Finset ι) (ψ : ι → Test U) (z : ℂ) :
    (∑ i ∈ J, ψ i) z = ∑ i ∈ J, ψ i z := by
  classical
  induction J using Finset.induction_on with
  | empty => rfl
  | insert a J ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

/-- **The law of the reading of a field in the gates.** -/
theorem ref_char (t : Bool) {s : ℂ → ℝ} (hs : ContinuousOn s (points (Obw hC t))) {e : Fin n → Test slab}
    {ψ : HTest} (hψ : Dic C e ψ) :
    ∫ y, Complex.exp (Complex.I * ((∑ i, y i (e i) : ℝ) : ℂ)) ∂(N4_1.ref (Ow hC t) (Obw hC t) s).map (Th hC k t) =
      Complex.exp (Complex.I * ((∑ i, ∫ w, mn (chi k) (gp (C.A t) i) s (lf (C.A t) i) w * e i w : ℝ) : ℂ)) *
        Complex.exp (-(QuantumZipper.zeroGFFTestCov (Ga C) ψ ψ / 2 : ℝ)) := by
  have hv := hC.2.2.2.1 t
  have hN := cht hC t
  have hψG : tsupport ψ ⊆ Ga C := (hψ.supp hC).trans vs_ga
  obtain ⟨ψ', hψ'⟩ := hN.exists (hψG.trans (ga_dm hC t))
  have hψr := hψ'.restr (ga_dm hC t) hN.diff (nc_ne hC t) hψG
  -- the test in the gates
  set χ : Test (Ow hC t) := ⟨ψ', ψ'.contDiff, ψ'.hasCompactSupport, hψr.to_⟩ with hχ
  choose p hp0 hp using fun i => th_eval hC (k := k) t i (e i)
  set c : ℝ := ∑ i, ∫ w, mn (chi k) (gp (C.A t) i) s (lf (C.A t) i) w * e i w with hc
  have hsum : ∀ T : Fld (Ow hC t), ∑ i, Th hC k t (restrictField (Obw hC t) T + regular (Obw hC t) s) i (e i) =
      T χ + c := fun T => by
    have hsc : ∀ i, ContinuousOn (fun w => s (gp (C.A t) i w)) (points slab) := fun i =>
      hs.comp (gp_diff hv i).continuousOn (gp_ob hC t i)
    have e1 : ∀ i, Th hC k t (restrictField (Obw hC t) T + regular (Obw hC t) s) i (e i) =
        T (testIncl (Obw hC t) (Ow hC t) (p i)) + ∫ w, mn (chi k) (gp (C.A t) i) s (lf (C.A t) i) w * e i w := fun i => by
      rw [hp i, show ∀ a b : Fld (Obw hC t), (a + b) (p i) = a (p i) + b (p i) from fun _ _ => rfl,
        restrictField_eq (ob_o hC t), restrictDist_apply,
        regular_apply (ob_cont_loc hC hs), add_sub_assoc]
      congr 1
      have e2 : ∫ z, s z * p i z = ∫ z, s z * pushT (C.A t) i (e i) z := by simp only [hp0]
      rw [e2, int_pushT hv, ← integral_const_mul, ← integral_sub
        (int_test slab.isOpen (hsc i) (e i).contDiff.continuous
          (e i).hasCompactSupport (e i).tsupport_subset)
        ((int_test slab.isOpen (lf_cont hv i) (e i).contDiff.continuous (e i).hasCompactSupport
          (e i).tsupport_subset).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [mn]
      ring
    simp_rw [e1]
    rw [Finset.sum_add_distrib, ← hc, ← map_sum]
    congr 2
    ext z
    rw [sum_testU]
    simp_rw [coe_testIncl (ob_o hC t), hp0]
    show _ = ψ' z
    rw [hψ.moved hC t hψ', sum_test]
  have hm1 : Measurable fun T : Fld (Ow hC t) => restrictField (Obw hC t) T + regular (Obw hC t) s := by
    have := N25_2.measurableAdd₂_fld (U := Obw hC t)
    exact (measurable_restrictField (ob_o hC t)).add_const _
  have hcm : Measurable fun y : Row n => Complex.exp (Complex.I * ((∑ i, y i (e i) : ℝ) : ℂ)) :=
    (by fun_prop : Continuous fun x : ℝ => Complex.exp (Complex.I * (x : ℂ))).measurable.comp ((reads_row n).meas e)
  have hcm' : Measurable fun x : Fld (Obw hC t) =>
      Complex.exp (Complex.I * ((∑ i, Th hC k t x i (e i) : ℝ) : ℂ)) := hcm.comp (measurable_Th hC t)
  rw [integral_map (measurable_Th hC t).aemeasurable hcm.aestronglyMeasurable, N4_1.ref,
    integral_map hm1.aemeasurable hcm'.aestronglyMeasurable]
  simp only [hsum]
  have h1 := N26_1Fin.gff_char (adm_o hC t) (gff_gffLaw (adm_o hC t) (m := fun _ => 0) locallyIntegrableOn_zero) χ
  have h2 : greenCov (points (Ow hC t)) χ χ = QuantumZipper.zeroGFFTestCov (Ga C) ψ ψ :=
    hψr.cov (ga_open hC) (hN.diff.mono (ga_dm hC t)) (hN.inj.mono (ga_dm hC t)) hψr
  rw [h2] at h1
  simp only [N26_1Fin.cis_eq_exp, id, zero_mul, integral_zero] at h1
  have h3 : ∀ T : Fld (Ow hC t), Complex.exp (Complex.I * ((T χ + c : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (c : ℂ)) * Complex.exp ((T χ : ℂ) * Complex.I) := fun T => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [h3]
  rw [integral_const_mul, h1]
  congr 1
  unfold charGaussian
  congr 1
  push_cast
  ring

end Row

end IGBlueprint.Lib.N11_1FinCap
