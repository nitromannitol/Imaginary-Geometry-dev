import IGBlueprint.Lib.N11_1RepNearLaw
import IGBlueprint.Lib.N11_1FinHar
import IGBlueprint.Lib.N11_1FinVan
import Mathlib.Analysis.Complex.Harmonic.Analytic

/-! # Node 11.1, `Near`: the affinity of the laws in the gates from the means and the traces -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
open IGBlueprint.Lib.N11_1FinAff (Gs af)
open IGBlueprint.Lib.N11_1FinCov (box box_mono cells ccells mem_cells isOpen_box isOpen_cells cells_mono Gated HCut push
  push_apply cell_unique exists_hcut exists_stepF pair_small)
open IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs
open IGBlueprint.Lib.N11_1FinDec (Van mb)
open IGBlueprint.Lib.N11_1FinCap (Mv)

namespace IGBlueprint.Lib.N11_1RepNear

open IGBlueprint IGBlueprint.Lib.N11_1Rep

variable {n : ℕ} {P P' : Partition n} {N : ℕ} {B δ k : ℝ} {e e' : Curve} {K K' : Measure HField} {m m' : ℂ → ℝ}

open Classical in
/-- Functions on the gates placed side by side. -/
def uu (d : Fin n → ℂ → ℝ) (z : ℂ) : ℝ :=
  if h : ∃ i : Fin n, |z.re - 10 * i| < 4 then d h.choose (z - ((10 * (h.choose : ℝ) : ℝ) : ℂ)) else 0

theorem uu_eq (d : Fin n → ℂ → ℝ) {i : Fin n} {z : ℂ} (hz : |z.re - 10 * i| < 4) :
    uu d z = d i (z - ((10 * (i : ℝ) : ℝ) : ℂ)) := by
  have h : ∃ i : Fin n, |z.re - 10 * i| < 4 := ⟨i, hz⟩
  have e : h.choose = i := cell_unique (h.choose_spec.trans (by norm_num)) (hz.trans (by norm_num))
  unfold uu
  rw [dite_eq_left h, e]

theorem uu_near (d : Fin n → ℂ → ℝ) {i : Fin n} {z : ℂ} (hz : |z.re - 10 * i| < 4) :
    uu d =ᶠ[𝓝 z] fun z => d i (z - ((10 * (i : ℝ) : ℝ) : ℂ)) := by
  have h3 : {w : ℂ | |w.re - 10 * i| < 4} ∈ 𝓝 z :=
    (isOpen_lt ((Complex.continuous_re.sub continuous_const).abs) continuous_const).mem_nhds hz
  filter_upwards [h3] with w hw using uu_eq d hw

theorem push_meas {S : Set ℂ} {F : ℂ → ℂ} {g : ℂ → ℝ} (hS : IsOpen S) (hd : DifferentiableOn ℂ F S)
    (hF : InjOn F S) (hg : ContinuousOn g S) : Measurable (push S F g) := by
  classical
  have hO : IsOpen (F '' S) := (QuantumZipper.CA.univalentOPH hS hd hF).open_target
  have h1 : ContinuousOn (fun w => g (Function.invFunOn F S w)) (F '' S) :=
    hg.comp (inv_diff hS hd hF).continuousOn fun w hw => Function.invFunOn_mem hw
  have h2 := h1.measurable_piecewise (continuousOn_const (c := (0 : ℝ)) (s := (F '' S)ᶜ)) hO.measurableSet
  convert h2 using 1
  funext w
  unfold push Set.piecewise
  congr 1

theorem push_cont {S : Set ℂ} {F : ℂ → ℂ} {g : ℂ → ℝ} (hS : IsOpen S) (hd : DifferentiableOn ℂ F S)
    (hF : InjOn F S) (hg : ContinuousOn g S) : ContinuousOn (push S F g) (F '' S) := by
  have h1 : ContinuousOn (fun w => g (Function.invFunOn F S w)) (F '' S) :=
    hg.comp (inv_diff hS hd hF).continuousOn fun w hw => Function.invFunOn_mem hw
  refine h1.congr fun w hw => ?_
  unfold push
  rw [ite_eq_left hw]

/-- Integrability against a test. -/
theorem int_test {u φ : ℂ → ℝ} {O : Set ℂ} (hu : ContinuousOn u O) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ O) : Integrable fun z => u z * φ z := by
  have h1 : IntegrableOn (fun z => u z * φ z) (tsupport φ) :=
    ((hu.mono hs).mul hφ.continuousOn).integrableOn_compact hc
  rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport φ)]
  · exact h1
  · intro z hz
    refine subset_tsupport _ fun h => hz ?_
    show u z * φ z = 0
    rw [h, mul_zero]

theorem Ei_cont (h : P.valid N B δ) (hL : Law k P e K m) (i : Fin n) : ContinuousOn (Ei k P m i) (points slab) := by
  obtain ⟨st, T, -, -, hc, hm, -⟩ := hL.run
  have h1 : ContinuousOn m (off (e.map P.core)) := by rw [hc]; exact hm.harm.continuousOn
  exact (h1.comp (gp_diff h _).continuousOn fun z hz => gate_off h hL.off _ (slab_box hz)).sub
    (continuousOn_const.mul (lf_cont h i))

theorem slab_cells (i : Fin n) {z : ℂ} (hz : z ∈ points slab) :
    z + ((10 * (i : ℝ) : ℝ) : ℂ) ∈ box (cells n (31 / 10)) 0 1 := by
  have h1 : 1 < z.re ∧ z.re < 3 := hz.1
  refine ⟨mem_cells.2 ⟨i, ?_⟩, ?_⟩
  · rw [Complex.add_re, Complex.ofReal_re, add_sub_cancel_right, abs_lt]
    constructor <;> linarith [h1.1, h1.2]
  · rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz.2

theorem rw'_slab (P : Partition n) (i : Fin n) {z : ℂ} (hz : z ∈ points slab) :
    rw' P (z + ((10 * (i : ℝ) : ℝ) : ℂ)) = gf P i z := by
  have h1 := (slab_box hz).1
  rw [mem_J] at h1
  rw [rw'_eq P (i := i) (by simpa using h1), add_sub_cancel_right]

/-- The bound of the traces. -/
def TrB (P : Partition n) (D V : Set ℂ) (τ : ℝ) : Prop :=
  ∀ (r : ℕ) (Φ : Fin r → HTest), (∀ i z, Φ i z ≠ 0 → z ∈ rw' P '' box (cells n (31 / 10)) 0 1) →
    (∀ i j, greenCov V (Φ i) (Φ j) = if i = j then 1 else 0) →
    ∑ i, (greenCov D (Φ i) (Φ i) - greenCov V (Φ i) (Φ i)) ≤ τ

/-- **The affinity of the laws in the gates.** -/
theorem exists_af (n : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (P P' : Partition n) (N : ℕ) (B δ k : ℝ) (e e' : Curve)
    (K K' : Measure HField) (m m' : ℂ → ℝ) (η τ : ℝ), P.valid N B δ → P'.valid N B δ →
    (∀ i, EqOn (P.place i) (P'.place i) withRails) → Law k P e K m → Law k P' e' K' m' → 0 < η →
    (∀ i, Van η fun z => Ei k P m i z - Ei k P' m' i z) →
    TrB P (Qd P e) (Qd P e ∩ Qd P' e') τ → TrB P (Qd P' e') (Qd P e ∩ Qd P' e') τ →
    Real.exp (-(τ + τ + c * η ^ 2) / 8) ≤ af (K.map (obs k P)) (K'.map (obs k P')) := by
  obtain ⟨L, hL, hcut⟩ := exists_hcut
  obtain ⟨θ, hθ, hθ1⟩ := hcut n
  obtain ⟨L', hL', hs⟩ := exists_stepF
  refine ⟨(2 * Real.pi)⁻¹ * (((L + 2 * L' + 1) * 13440) ^ 2 * volume.real (box (ccells n (33 / 10)) 0 1)),
    by positivity, fun P P' N B δ k e e' K K' m m' η τ h h' hpl hK hK' hη hv ht ht' => ?_⟩
  have := hK.prob
  have := hK'.prob
  have i1 : IsProbabilityMeasure (K.map (obs k P)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_obs h).aemeasurable).2 inferInstance
  have i2 : IsProbabilityMeasure (K'.map (obs k P')) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_obs h').aemeasurable).2 inferInstance
  refine af_row fun M x => ?_
  choose g hg1 hg2 hg3 using fun a => exists_phys h hK.off (x a).1 (x a).2
  choose g' hg1' hg2' hg3' using fun a => exists_phys h' hK'.off (x a).1 (x a).2
  have hgg : g' = g := funext fun a => by
    have hEq : EqOn (gf P (x a).1) (gf P' (x a).1) (points slab) := fun z hz => gf_congr hpl _ (slab_box hz)
    refine test_ext (f := gf P (x a).1) (D := points slab) (φ := (x a).2) (fun z hz => ?_) ?_ (hg2 a) (fun z hz => ?_)
      (hg3 a)
    · exact QuantumZipper.CA.deriv_ne_zero_of_injOn (isOpen_box isOpen_J 0 1) (gf_diff h _) (fun z hz w hw e => by
        have := congrArg (nc P.d) e
        rw [nc_gf h _ hz, nc_gf h _ hw] at this
        exact (gp_rail h _).inj (box_tall hz) (box_tall hw) this) (slab_box hz)
    · rw [hEq.image_eq]; exact hg2' a
    · have e1 : gf P (x a).1 =ᶠ[𝓝 z] gf P' (x a).1 := by
        filter_upwards [slab.isOpen.mem_nhds hz] with w hw using hEq hw
      rw [e1.deriv_eq, hEq hz]; exact hg3' a z hz
  subst hgg
  set V := Qd P e ∩ Qd P' e' with hV
  have hDo := Qd_open h e
  have hDo' := Qd_open h' e'
  have hVo : IsOpen V := hDo.inter hDo'
  have hgV : ∀ a, tsupport (g' a) ⊆ V := fun a => (hg2 a).trans (by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨gate_Qd h hK.off _ (slab_box hz), ?_⟩
    rw [gf_congr hpl _ (slab_box hz)]
    exact gate_Qd h' hK'.off _ (slab_box hz))
  have hgc : ∀ a, tsupport (g' a) ⊆ rw' P '' box (cells n (31 / 10)) 0 1 := fun a => (hg2 a).trans (by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, slab_cells _ hz, rw'_slab P _ hz⟩)
  have hsp : ∀ v z, Lam g' v z ≠ 0 → z ∈ rw' P '' box (cells n (31 / 10)) 0 1 := fun v z hz =>
    Lam_supp hgc v (subset_tsupport _ hz)
  refine af_span hVo hDo hDo' (Qd_H h e) (Qd_H h' e') inter_subset_left inter_subset_right hgV
    (law_vals h hK x hg1) (law_vals h' hK' x hg1') (by positivity)
    (fun r Φ hΦ ho => ht r Φ (fun i z hz => ?_) ho) (fun r Φ hΦ ho => ht' r Φ (fun i z hz => ?_) ho) fun v => ?_
  · obtain ⟨v, hv⟩ := hΦ i; rw [hv] at hz; exact hsp v z hz
  · obtain ⟨v, hv⟩ := hΦ i; rw [hv] at hz; exact hsp v z hz
  set d : Fin n → ℂ → ℝ := fun i z => Ei k P m i z - Ei k P' m' i z with hd
  set F := rw' P with hF
  set A := cells n (17 / 5) with hA
  have hFG : Gated (cells n 4) 1 F (dm P.d) := row_gated h Subset.rfl fun i z hz => gf_mem h i hz
  have hA4 : box A 0 1 ⊆ box (cells n 4) 0 1 := box_mono (cells_mono n (by norm_num)) 0 1
  have hFd := hFG.diff.mono hA4
  have hFi := hFG.inj.mono hA4
  have hSo : IsOpen (box A 0 1) := isOpen_box (isOpen_cells _ _) 0 1
  have hsh : ∀ {a : ℝ} {z : ℂ}, z ∈ box (cells n a) 0 1 → ∃ i : Fin n, |z.re - 10 * i| < a ∧ z.im ∈ Ioo 0 1 := fun hz => by
    obtain ⟨i, hi⟩ := mem_cells.1 hz.1; exact ⟨i, hi, hz.2⟩
  have hmb : ∀ {i : Fin n} {z : ℂ}, |z.re - 10 * i| < 17 / 5 → z.im ∈ Ioo 0 1 → z - ((10 * (i : ℝ) : ℝ) : ℂ) ∈ mb :=
    fun h1 h2 => ⟨by simpa [abs_lt] using abs_lt.1 h1, by simpa using h2⟩
  have hdc : ∀ i, ∀ z ∈ mb, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (d i) z := fun i z hz =>
    (HarmonicAt.analyticAt ((hv i).harm z hz)).contDiffAt
  have huc : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uu d) (box A 0 1) := fun z hz => by
    obtain ⟨i, h1, h2⟩ := hsh hz
    refine ContDiffAt.contDiffWithinAt ?_
    refine ContDiffAt.congr_of_eventuallyEq ?_ (uu_near d (h1.trans (by norm_num)))
    exact (hdc i _ (hmb h1 h2)).comp z (contDiffAt_id.sub contDiffAt_const)
  set U := push (box A 0 1) F (uu d) with hU
  have hθ' : HCut A (ccells n (33 / 10)) θ L :=
    ⟨hθ.compact, N11_1FinCov.ccells_sub n (by norm_num), hθ.smooth, hθ.le, hθ.zero, hθ.slope⟩
  have hcc : ∀ {z : ℂ}, z ∈ box (ccells n (33 / 10)) 0 1 → ∃ i : Fin n, |z.re - 10 * i| ≤ 33 / 10 ∧ z.im ∈ Ioo 0 1 :=
    fun hz => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz.1
      exact ⟨i, abs_le.2 ⟨by linarith [hi.1], by linarith [hi.2]⟩, hz.2⟩
  have hFb : F '' box A 0 1 ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, h1, h2⟩ := hsh hz
    have h3 : z - ((10 * (i : ℝ) : ℝ) : ℂ) ∈ box J 0 1 := sh_box.2 ⟨h1.trans (by norm_num), h2⟩
    rw [hF, rw'_eq P (h1.trans (by norm_num))]
    refine ⟨gate_Qd h hK.off _ h3, ?_⟩
    rw [gf_congr hpl _ h3]
    exact gate_Qd h' hK'.off _ h3
  have key := pair_small (C := 13440 * η) hs (isOpen_cells n (17 / 5)) hθ' hFd hFi hVo
    (inter_subset_left.trans (Qd_H h e)) ((image_mono (box_mono hθ'.sub 0 1)).trans hFb) (by positivity) huc
    (fun z hz => ?_) (fun z hz => ?_) (Lam g' v) (U := U) (fun z hz => push_apply hFi hz)
    (push_meas hSo hFd hFi huc.continuousOn) (fun w hw => ?_)
  · have e1 : ∑ j, v j * ((∫ z, Ei k P m (x j).1 z * (x j).2 z) - ∫ z, Ei k P' m' (x j).1 z * (x j).2 z) =
        ∫ w, U w * Lam g' v w := by
      have a1 : ∀ w, U w * Lam g' v w = ∑ j, v j * (U w * g' j w) := fun w => by
        rw [Lam_val, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      simp only [a1]
      rw [integral_finsetSum _ fun j _ => ((int_test (push_cont hSo hFd hFi huc.continuousOn)
        (g' j).contDiff.continuous (g' j).hasCompactSupport ((hgc j).trans (image_mono
          (box_mono (cells_mono n (by norm_num)) 0 1)))).const_mul _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, (hg1 j).int (isOpen_ofc _) ((fc_diff h.1).mono (off_H _)) ((fc_inj h.1).mono (off_H _))
        (fun z hz => (fc_pt h.1 hz.1).2), int_pushT h, ← integral_sub]
      · congr 1
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        show Ei k P m (x j).1 z * (x j).2 z - Ei k P' m' (x j).1 z * (x j).2 z = U (fc P.d (gp P (x j).1 z)) * (x j).2 z
        by_cases hz : z ∈ points slab
        · have hz' := slab_cells (x j).1 hz
          rw [← gf_eq h _ (box_tall (slab_box hz)), ← rw'_slab P _ hz, hU,
            push_apply hFi (box_mono (cells_mono n (by norm_num)) 0 1 hz'), uu_eq d (i := (x j).1),
            add_sub_cancel_right, hd, sub_mul]
          have := (slab_box hz).1
          rw [mem_J] at this
          simpa using this
        · have : (x j).2 z = 0 := by
            by_contra h0
            exact hz ((x j).2.tsupport_subset (subset_tsupport _ h0))
          rw [this]; simp
      · exact int_test (Ei_cont h hK _) (x j).2.contDiff.continuous (x j).2.hasCompactSupport (x j).2.tsupport_subset
      · exact int_test (Ei_cont h' hK' _) (x j).2.contDiff.continuous (x j).2.hasCompactSupport (x j).2.tsupport_subset
    rw [e1]
    refine key.trans (le_of_eq ?_)
    ring
  · obtain ⟨i, h1, h2⟩ := hcc hz
    rw [uu_eq d (h1.trans_lt (by norm_num))]
    refine ((hv i).small (by simpa using h1.trans (by norm_num)) (by simpa using h2)).trans ?_
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    have : 0 ≤ min z.im (1 - z.im) := le_min h2.1.le (by linarith [h2.2])
    gcongr
    norm_num
  · obtain ⟨i, h1, h2⟩ := hcc hz
    rw [(uu_near d (h1.trans_lt (by norm_num))).fderiv_eq, fderiv_comp_sub]
    exact (hv i).grad hη (by simpa using h1) (by simpa using h2)
  · obtain ⟨z, hz, rfl⟩ := hsp v w hw
    exact ⟨z, box_mono (cells_mono n (by norm_num)) 0 1 hz, rfl, hθ1 _ hz.1⟩

end IGBlueprint.Lib.N11_1RepNear
