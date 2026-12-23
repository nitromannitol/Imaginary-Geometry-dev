import IGBlueprint.Lib.N11_1RepNearVar
import IGBlueprint.Lib.N11_1WidRDefs
import IGBlueprint.Lib.N11_1WidCapGau
import IGBlueprint.Lib.N11_1WidRow
import IGBlueprint.Lib.N11_1WidLoc

/-! # Node 11.1 for wider gates, `Near`: the variance off the record

`offCov_lim`: for a sum of tests in gates which miss the record, the limit of the variances off the finite parts of
the record is the variance off the whole record. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open Filter
open Topology
open Set
open scoped NNReal ENNReal
open IGBlueprint.Lib.N11_1FinCov hiding ball_cell cell_log cpt cpt_mem exists_inner exists_local
  exists_log_bound exists_unif exists_uniform slope_int volume_box_ccells wt wt_int wt_le wt_meas
  wt_nonneg
open IGBlueprint.Lib.Wid.N11_1FinCov
open IGBlueprint.Lib.N11_1FinRec (offCov_anti offCov_nonneg isOpen_off off_subset cov_mono)
open IGBlueprint.Lib.N11_1FinCur (cutE cutE_life)
open IGBlueprint.Lib.N11_1FinKer (offCov)
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open QuantumZipper.Thm11Asm (covVec)

namespace IGBlueprint.Lib.Wid.N11_1RepNear

open IGBlueprint.Lib.N11_1RepNear

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1Rep hiding Bank Law Law.casesOn Law.half Law.mk Law.off Law.prob Law.rec
  Law.recOn Law.run Near Read Unif bankMatch bankMeans tr whole wn
open IGBlueprint.Lib.Wid.N11_1Rep

variable {w : Word} {a : Stage} {T : ℝ≥0∞}

theorem gated_mono {A : Set ℝ} {F : ℂ → ℂ} {D V : Set ℂ} (h : Gated A Hh F D) (hV : MapsTo F (box A 0 Hh) V)
    (hVD : V ⊆ D) : Gated A Hh F V :=
  { openA := h.openA, pos := h.pos, diff := h.diff, inj := h.inj, maps := hV
    rail := fun p hp hr K hK hKc => h.rail p hp hr K (hK.trans hVD) hKc }

/-- **The variances converge for tests in one gate.** -/
theorem resid_lim (h : Fine w a) (hl : a.life = ⊤) {F : ℂ → ℂ} (hF : Gated (cells 1 4) Hh F QuantumZipper.H)
    (hm : MapsTo F (box (cells 1 4) 0 Hh) (off (cutE a ⊤))) (hs : ‖F (N11_1FinCov.cpt ((0 : Fin 1) : ℝ))‖ ≠ 0)
    (hs' : ‖deriv F (N11_1FinCov.cpt ((0 : Fin 1) : ℝ))‖ ≠ 0) {φ : HTest} (hφ : tsupport φ ⊆ off (cutE a ⊤))
    (hφF : ∀ z, φ z ≠ 0 → z ∈ F '' box (cells 1 (31 / 10)) 0 Hh) :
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
      ((image_mono (box_mono (cells_mono 1 (by norm_num)) 0 Hh)).trans (mapsTo_iff_image_subset.1 hm))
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
    (hF : ∀ i, Gated (cells 1 4) Hh (F i) QuantumZipper.H)
    (hm : ∀ i, MapsTo (F i) (box (cells 1 4) 0 Hh) (off (cutE a T)))
    (hs : ∀ i, ‖F i (N11_1FinCov.cpt ((0 : Fin 1) : ℝ))‖ ≠ 0)
    (hs' : ∀ i, ‖deriv (F i) (N11_1FinCov.cpt ((0 : Fin 1) : ℝ))‖ ≠ 0) {φ : ι → HTest}
    (hφ : ∀ i, tsupport (φ i) ⊆ off (cutE a T))
    (hφF : ∀ i z, φ i z ≠ 0 → z ∈ F i '' box (cells 1 (31 / 10)) 0 Hh) :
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

end IGBlueprint.Lib.Wid.N11_1RepNear
