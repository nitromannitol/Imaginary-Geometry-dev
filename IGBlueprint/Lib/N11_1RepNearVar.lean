import IGBlueprint.Lib.N11_1RepOne
import IGBlueprint.Lib.N11_1FinCapGau
import IGBlueprint.Lib.N11_1FinGeo
import IGBlueprint.Lib.N11_1FinLoc
import IGBlueprint.Lib.N9_2Path
import IGBlueprint.Lib.N9_8
import IGBlueprint.Lib.N11_1RepNearGau

/-! # Node 11.1, `Near`: the variance off the record

`offCov_lim`: for a sum of tests in gates which miss the record, the limit of the variances off the finite parts of
the record is the variance off the whole record. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
open IGBlueprint.Lib.N11_1FinCov
open IGBlueprint.Lib.N11_1FinRec (offCov_anti offCov_nonneg isOpen_off off_subset cov_mono)
open IGBlueprint.Lib.N11_1FinCur (cutE cutE_life)
open IGBlueprint.Lib.N11_1FinKer (offCov)
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open QuantumZipper.Thm11Asm (covVec)

namespace IGBlueprint.Lib.N11_1RepNear

open IGBlueprint IGBlueprint.Lib.N11_1Rep

variable {w : Word} {a : Stage} {T : ℝ≥0∞}

theorem isOpen_ofc (c : Curve) : IsOpen (off c) :=
  N1_1.isOpen_H.sdiff ((N9_8.isClosed_trace c).preimage N4_1.continuous_pt)

/-- The points off the record. -/
theorem off_cut (h : Fine w a) (hT : T ≤ a.life) :
    off (cutE a T) = {z | z ∈ IGBlueprint.H ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ T → a.η t ≠ z} := by
  obtain ⟨p1, p2, p3, p4⟩ := upS_spec h hT
  have h1 := N9_2Path.trace_path p1.gen
  rw [p2] at h1
  ext z
  constructor
  · rintro ⟨hz, h2⟩
    refine ⟨hz, fun t ht e => h2 ?_⟩
    have h3 := N4_5Q.mem_finiteTrace p1.gen t
    rw [(p4 t ht).1, e] at h3
    have h4 : pt z ∈ (upS a T).path.trace := h3
    rwa [p2] at h4
  · rintro ⟨hz, h2⟩
    refine ⟨hz, fun h3 => ?_⟩
    have h3' : pt z ∈ (cutE a T).trace := h3
    rw [h1] at h3'
    obtain ⟨u, -, hu⟩ := h3'
    have hend : ∀ t : ℝ≥0, T ≤ (t : ℝ≥0∞) → T ≠ ⊤ → (upS a T).η t = a.η T.toNNReal := fun t ht hT' => by
      have h5 := p1.gen.2.2.1 t (by rw [p3]; exact ht)
      rw [h5, p3, (p4 _ (by rw [ENNReal.coe_toNNReal hT'])).1]
    unfold Stage.fromTime at hu
    split_ifs at hu with hu1
    · set t := (u / (1 - u)).toNNReal
      have h5 : (upS a T).η t = z := OnePoint.coe_injective hu
      rcases le_total (t : ℝ≥0∞) T with h6 | h6
      · exact h2 t h6 ((p4 t h6).1.symm.trans h5)
      · by_cases hT' : T = ⊤
        · exact h2 t (hT' ▸ le_top) ((p4 t (hT' ▸ le_top)).1.symm.trans h5)
        · exact h2 T.toNNReal (by rw [ENNReal.coe_toNNReal hT']) ((hend t h6 hT').symm.trans h5)
    · unfold Stage.endPoint at hu
      rw [p3] at hu
      split_ifs at hu with hT'
      · exact absurd hu.symm (OnePoint.coe_ne_infty z)
      · have h5 : (upS a T).η T.toNNReal = z := OnePoint.coe_injective hu
        exact h2 T.toNNReal (by rw [ENNReal.coe_toNNReal hT'])
          ((hend _ (by rw [ENNReal.coe_toNNReal hT']) hT').symm.trans ((hend _ (by
            rw [ENNReal.coe_toNNReal hT']) hT').trans ((hend _ (by
              rw [ENNReal.coe_toNNReal hT']) hT').symm.trans h5)))

theorem resid_add {D V : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ QuantumZipper.H) (φ ψ : HTest) :
    resid D V (φ + ψ : HTest) = resid D V φ + resid D V ψ := by
  unfold resid
  rw [InteractingSLE.LocalSets.covVec_add hD hDH, map_add]
  abel

theorem resid_sum {D V : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ QuantumZipper.H) (hV : IsOpen V) (hVD : V ⊆ D)
    {ι : Type} (s : Finset ι) (φ : ι → HTest) :
    ‖resid D V (∑ i ∈ s, φ i : HTest)‖ ≤ ∑ i ∈ s, ‖resid D V (φ i)‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h := resid_add (V := V) hD hDH (0 : HTest) 0
    rw [add_zero] at h
    have h2 : resid D V ((0 : HTest) : ℂ → ℝ) = 0 := by simpa using h
    rw [h2, norm_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, resid_add hD hDH]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

theorem gated_mono {A : Set ℝ} {F : ℂ → ℂ} {D V : Set ℂ} (h : Gated A 1 F D) (hV : MapsTo F (box A 0 1) V)
    (hVD : V ⊆ D) : Gated A 1 F V :=
  { openA := h.openA, pos := h.pos, diff := h.diff, inj := h.inj, maps := hV
    rail := fun p hp hr K hK hKc => h.rail p hp hr K (hK.trans hVD) hKc }

/-- A trace bound for orthonormal systems bounds the difference of the variances of one test. -/
theorem gap_le {D V : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ QuantumZipper.H) (hV : IsOpen V) (hVD : V ⊆ D)
    {φ : HTest} (hφ : tsupport φ ⊆ V) {ε : ℝ}
    (h : ∀ (r : ℕ) (Φ : Fin r → HTest), (∀ i z, Φ i z ≠ 0 → φ z ≠ 0) →
      (∀ i j, greenCov V (Φ i) (Φ j) = if i = j then 1 else 0) →
      ∑ i, (greenCov D (Φ i) (Φ i) - greenCov V (Φ i) (Φ i)) ≤ ε) :
    greenCov D φ φ - greenCov V φ φ ≤ ε * greenCov V φ φ := by
  have hVH := hVD.trans hDH
  have hsm : ∀ {U : Set ℂ} (hU : IsOpen U) (hUH : U ⊆ QuantumZipper.H) (c : ℝ),
      greenCov U (c • φ : HTest) (c • φ : HTest) = c ^ 2 * greenCov U φ φ := fun hU hUH c =>
    InteractingSLE.LocalSets.zeroGFFTestCov_smul_self hU hUH c φ
  set c := greenCov V φ φ with hc
  have hc0 : 0 ≤ c := InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg hV hVH φ
  rcases hc0.eq_or_lt with h0 | h0
  · have h1 : φ = 0 := zero_of_cov hV hVH hφ (hc ▸ h0.symm)
    have h2 := hsm hD hDH 0
    rw [zero_smul, zero_pow two_ne_zero, zero_mul] at h2
    rw [← h0, h1, h2]; simp
  · have h1 := h 1 (fun _ => (√c)⁻¹ • φ) (fun _ z hz => (mul_ne_zero_iff.1 (show (√c)⁻¹ * φ z ≠ 0 from hz)).2)
      fun i j => by
        rw [hsm hV hVH, ite_eq_left (Subsingleton.elim i j), ← hc, inv_pow, Real.sq_sqrt hc0,
          inv_mul_cancel₀ h0.ne']
    rw [Fin.sum_univ_one, hsm hV hVH, hsm hD hDH, ← hc, inv_pow, Real.sq_sqrt hc0, ← mul_sub,
      inv_mul_le_iff₀ h0] at h1
    linarith

/-- **The variances converge for tests in one gate.** -/
theorem resid_lim (h : Fine w a) (hl : a.life = ⊤) {F : ℂ → ℂ} (hF : Gated (cells 1 4) 1 F QuantumZipper.H)
    (hm : MapsTo F (box (cells 1 4) 0 1) (off (cutE a ⊤))) (hs : ‖F (N11_1FinCov.cpt ((0 : Fin 1) : ℝ))‖ ≠ 0)
    (hs' : ‖deriv F (N11_1FinCov.cpt ((0 : Fin 1) : ℝ))‖ ≠ 0) {φ : HTest} (hφ : tsupport φ ⊆ off (cutE a ⊤))
    (hφF : ∀ z, φ z ≠ 0 → z ∈ F '' box (cells 1 (31 / 10)) 0 1) :
    Tendsto (fun j : ℕ => ‖resid (IGBlueprint.H \ (IGBlueprint.H ∩ a.track j)) (off (cutE a ⊤)) φ‖) atTop (𝓝 0) := by
  set V := off (cutE a ⊤) with hV
  have hη := N4_3Start.eta_continuous h.traced.generated
  have hVo : IsOpen V := isOpen_ofc _
  have hoff := off_cut (T := ⊤) h (hl ▸ le_rfl)
  have hVD : ∀ j : ℕ, V ⊆ IGBlueprint.H \ (IGBlueprint.H ∩ a.track j) := fun j z hz => by
    rw [hV, hoff] at hz
    exact ⟨hz.1, fun h1 => by obtain ⟨t, -, e⟩ := h1.2; exact hz.2 t le_top e⟩
  have hDo : ∀ j : ℕ, IsOpen (IGBlueprint.H \ (IGBlueprint.H ∩ a.track j)) := fun j => isOpen_off hη j
  have hinf : Tendsto (fun t : ℝ≥0 => ‖a.η t‖) atTop atTop := by
    have h1 := h.traced.generated.2.2.2 hl
    have h2 : Tendsto a.η atTop (comap pt (𝓝 pole)) := tendsto_comap_iff.2 h1
    have h3 : comap pt (𝓝 pole) = coclosedCompact ℂ := OnePoint.comap_coe_nhds_infty
    rw [h3, coclosedCompact_eq_cocompact] at h2
    exact tendsto_norm_cocompact_atTop.comp h2
  set c := greenCov V φ φ with hc
  have hc0 : 0 ≤ c := InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg hVo (fun z hz => hz.1) φ
  have key : ∀ ε > 0, ∀ᶠ j : ℕ in atTop,
      ‖resid (IGBlueprint.H \ (IGBlueprint.H ∩ a.track j)) V φ‖ ^ 2 ≤ ε * c := fun ε hε => by
    obtain ⟨R, hR, hloc⟩ := exists_local 1 (δ := ‖deriv F (N11_1FinCov.cpt ((0 : Fin 1) : ℝ))‖ /
      ‖F (N11_1FinCov.cpt ((0 : Fin 1) : ℝ))‖) (by positivity) hε
    have h1 := hinf.eventually_gt_atTop (Real.exp (Real.log ‖F (N11_1FinCov.cpt ((0 : Fin 1) : ℝ))‖ + R))
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 h1
    obtain ⟨J, hJ⟩ := exists_nat_ge t₀
    filter_upwards [eventually_ge_atTop J] with j hj
    rw [resid_sq (hDo j) (fun z hz => hz.1) hVo (hVD j)]
    refine gap_le (hDo j) (fun z hz => hz.1) hVo (hVD j) hφ fun r Φ hΦ ho => ?_
    refine hloc F _ V (gated_mono hF (hm.mono_right (hVD j)) fun z hz => hz.1) (hDo j) (fun z hz => hz.1) hVo (hVD j)
      ((image_mono (box_mono (cells_mono 1 (by norm_num)) 0 1)).trans (mapsTo_iff_image_subset.1 hm))
      (fun i => by rw [Subsingleton.elim i 0]) (fun i z hz hzl => ?_) r Φ (fun i z hz => hφF z (hΦ i z hz)) ho
    rw [Subsingleton.elim i 0] at hzl
    rw [hV, hoff]
    refine ⟨hz.1, fun t _ e => ?_⟩
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h0 => by
      have : (0 : ℝ) < z.im := hz.1
      rw [h0] at this; exact lt_irrefl _ this
    rcases le_total t (j : ℝ≥0) with h2 | h2
    · exact hz.2 ⟨hz.1, t, ⟨zero_le, h2⟩, e⟩
    · have h3 := ht₀ t ((hJ.trans (by exact_mod_cast hj)).trans h2)
      rw [e, ← Real.lt_log_iff_exp_lt hz0] at h3
      linarith [(abs_le.1 hzl).2]
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (key (ε ^ 2 / (2 * (c + 1))) (by positivity))
  refine ⟨J, fun j hj => ?_⟩
  have h1 := hJ j hj.le
  have h2 : ε ^ 2 / (2 * (c + 1)) * c < ε ^ 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [pow_pos hε 2]
  rw [dist_zero_right, norm_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (h1.trans_lt h2)

/-- **The variance off the record.** -/
theorem offCov_lim (h : Fine w a) (hT : T ≤ a.life) {ι : Type} (s : Finset ι) {F : ι → ℂ → ℂ}
    (hF : ∀ i, Gated (cells 1 4) 1 (F i) QuantumZipper.H)
    (hm : ∀ i, MapsTo (F i) (box (cells 1 4) 0 1) (off (cutE a T)))
    (hs : ∀ i, ‖F i (N11_1FinCov.cpt ((0 : Fin 1) : ℝ))‖ ≠ 0)
    (hs' : ∀ i, ‖deriv (F i) (N11_1FinCov.cpt ((0 : Fin 1) : ℝ))‖ ≠ 0) {φ : ι → HTest}
    (hφ : ∀ i, tsupport (φ i) ⊆ off (cutE a T))
    (hφF : ∀ i z, φ i z ≠ 0 → z ∈ F i '' box (cells 1 (31 / 10)) 0 1) :
    (⨅ j : ℕ, offCov a (min T (j : ℝ≥0∞)).toNNReal (∑ i ∈ s, φ i)) =
      greenCov (off (cutE a T)) (∑ i ∈ s, φ i : HTest) (∑ i ∈ s, φ i : HTest) := by
  have hη := N4_3Start.eta_continuous h.traced.generated
  have hlim := tendsto_atTop_ciInf (f := fun j : ℕ => offCov a (min T (j : ℝ≥0∞)).toNNReal (∑ i ∈ s, φ i))
    (fun i j hij => offCov_anti hη (ENNReal.toNNReal_mono
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top j) (min_le_right _ _))
      (min_le_min_left _ (by exact_mod_cast hij))) _)
    ⟨0, by rintro _ ⟨n, rfl⟩; exact offCov_nonneg hη _ _⟩
  refine tendsto_nhds_unique hlim ?_
  by_cases hT' : T = ⊤
  · subst hT'
    have hl : a.life = ⊤ := top_le_iff.1 hT
    have e : ∀ j : ℕ, (min (⊤ : ℝ≥0∞) (j : ℝ≥0∞)).toNNReal = (j : ℝ≥0) := fun j => by
      rw [min_eq_right le_top, ENNReal.toNNReal_natCast]
    simp only [e]
    set V := off (cutE a ⊤) with hV
    have hVo : IsOpen V := isOpen_ofc _
    have hoff := off_cut h hT
    have hVD : ∀ j : ℕ, V ⊆ IGBlueprint.H \ (IGBlueprint.H ∩ a.track j) := fun j z hz => by
      rw [hV, hoff] at hz
      exact ⟨hz.1, fun h1 => by obtain ⟨t, -, e⟩ := h1.2; exact hz.2 t le_top e⟩
    have h1 : Tendsto (fun j : ℕ => ∑ i ∈ s,
        ‖resid (IGBlueprint.H \ (IGBlueprint.H ∩ a.track j)) V (φ i)‖) atTop (𝓝 0) := by
      have := tendsto_finsetSum s fun i _ => resid_lim h hl (hF i) (hm i) (hs i) (hs' i) (hφ i) (hφF i)
      simpa using this
    have h2 : Tendsto (fun j : ℕ => ‖resid (IGBlueprint.H \ (IGBlueprint.H ∩ a.track j)) V
        (∑ i ∈ s, φ i : HTest)‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ => norm_nonneg _) (fun j => resid_sum (isOpen_off hη j) (fun z hz => hz.1) hVo (hVD j) s φ) h1
    have h3 := (h2.pow 2).add_const (greenCov V (∑ i ∈ s, φ i : HTest) (∑ i ∈ s, φ i : HTest))
    rw [zero_pow two_ne_zero, zero_add] at h3
    refine h3.congr fun j => ?_
    rw [resid_sq (isOpen_off hη j) (fun z hz => hz.1) hVo (hVD j)]
    exact sub_add_cancel _ _
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨J, hJ⟩ := exists_nat_ge T.toNNReal
    filter_upwards [eventually_ge_atTop J] with j hj
    have h1 : T ≤ (j : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hT', ← ENNReal.coe_natCast, ENNReal.coe_le_coe]
      exact hJ.trans (by exact_mod_cast hj)
    rw [min_eq_left h1]
    unfold offCov
    congr 1
    rw [off_cut h hT]
    ext z
    constructor
    · rintro ⟨hz, h2⟩
      refine ⟨hz, fun h3 => ?_⟩
      obtain ⟨t, ht, e⟩ := h3.2
      exact h2 t ((ENNReal.coe_le_coe.2 ht.2).trans_eq (ENNReal.coe_toNNReal hT')) e
    · rintro ⟨hz, h2⟩
      refine ⟨hz, fun t ht e => h2 ⟨hz, t, ⟨zero_le, ?_⟩, e⟩⟩
      rwa [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hT']

end IGBlueprint.Lib.N11_1RepNear
