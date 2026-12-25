import MoT.S06P6K
import MoT.S06P1

/-!
# P6: one attempt (text Theorem 6.3, proof, "The law at a selected level", 09-marks 219 to 249)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P6

open Anc6 Sk06

theorem pair_meas {Ω β β' : Type} [MeasurableSpace β] [MeasurableSpace β'] {m : MeasurableSpace Ω} {f : Ω → β} {g : Ω → β'} (hf : Measurable[m] f)
    (hg : Measurable[m] g) : Measurable[m] fun ω => (f ω, g ω) := hf.prodMk hg

/-- Integrals over the legal cuts with success: integrate first over the mixed field, with the observations `y` fixed. -/
theorem pass {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℝ≥0 mΩ}
    {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ}
    (E : Exploration γ w P 𝒢 D S H pos) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime (plus P 𝒢) σ) {Z : Ω → ℝ≥0∞} {y : Ω → Obs}
    (mZ : Measurable[hσ.measurableSpace] Z) (my : Measurable[hσ.measurableSpace] y) {A : Set (Obs × Fld rightStrip)} (hA : MeasurableSet A)
    {u : Obs × Fld rightStrip → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ ω in Legal D S σ, Z ω * A.indicator u (y ω, fresh (wedgeDrift γ w) (cutField H σ ω)) ∂P =
      ∫⁻ ω in Legal D S σ, Z ω * ∫⁻ G in {G | (y ω, G) ∈ A}, u (y ω, G) ∂mixField ∂P := by
  have mf : Measurable fun q : (ℝ≥0∞ × Obs) × Fld rightStrip => q.1.1 * A.indicator u (q.1.2, q.2) :=
    measurable_fst.fst.mul ((hu.indicator hA).comp (measurable_fst.snd.prodMk measurable_snd))
  refine (S06P1.lintegral_stop E hσ (Y := fun ω => (Z ω, y ω)) (pair_meas mZ my) mf).trans (lintegral_congr fun ω => ?_)
  have mp : Measurable fun G : Fld rightStrip => (y ω, G) := measurable_prodMk_left
  have mA : MeasurableSet {G | (y ω, G) ∈ A} := mp hA
  show ∫⁻ G, Z ω * A.indicator u (y ω, G) ∂mixField = _
  have m1 : Measurable fun G : Fld rightStrip => A.indicator u (y ω, G) := (hu.indicator hA).comp mp
  rw [lintegral_const_mul _ m1, ← lintegral_indicator mA]
  rfl

/-- **P6 at a legal cut of an exploration**, in the form in which 6.P7 uses it. `σ` is a stopping time of the legal observations, `Z ≥ 0` is
observed at `σ` and lives on the legal cuts with `a_0(0) < r`; `ψ` is a test of the field on `x > -l`, seen from the hit, with `0 ≤ ψ ≤ 1`.
1. Given the observations, `r` is reached in the gap with probability `e^{-c(r-m)}`.
2., 3. On success the recentered field has the law `Q_r` on `x > -l`, up to the error `E[Z 1_{success} e(A, D - l)]`. -/
theorem attempt : ∃ C : ℝ, 0 < C ∧ ∀ {γ w : ℝ}, γ ∈ Ioo 0 2 → 0 < w → w < γ ^ 2 / 2 →
    ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℝ≥0 mΩ}
      {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ}
      (_ : Exploration γ w P 𝒢 D S H pos) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime (plus P 𝒢) σ) (r : ℝ) (Z : Ω → ℝ≥0∞),
      Measurable[hσ.measurableSpace] Z → (∀ ω, Z ω ≠ 0 → ω ∈ Legal D S σ ∧ mode 0 (cutField H σ ω) 0 < r) →
      let ok : Set Ω := {ω | HitsR r (cutField H σ ω)}
      let seen : Ω → Fld quantumStrip := fun ω => slide (distR r (cutField H σ ω)) (cutField H σ ω)
      (∫⁻ ω, Z ω * ok.indicator 1 ω ∂P =
        ∫⁻ ω, Z ω * ENNReal.ofReal (Real.exp (wedgeDrift γ w * (r - mode 0 (cutField H σ ω) 0))) ∂P) ∧
      ∀ l : ℝ, 0 ≤ l → ∀ ψ : Fld (farStrip l) → ℝ≥0∞, Measurable ψ → (∀ K, ψ K ≤ 1) →
        let law := ∫⁻ K, ψ (restrictField (farStrip l) K) ∂hitLaw γ (-wedgeDrift γ w) r
        let err := ∫⁻ ω, Z ω * ok.indicator 1 ω *
          outErr C (coefSize (coefs (cutField H σ ω))) (distR r (cutField H σ ω) - l) ∂P
        ∫⁻ ω, Z ω * ok.indicator 1 ω * ψ (restrictField (farStrip l) (seen ω)) ∂P ≤
            (∫⁻ ω, Z ω * ok.indicator 1 ω ∂P) * law + err ∧
          (∫⁻ ω, Z ω * ok.indicator 1 ω ∂P) * law ≤
            ∫⁻ ω, Z ω * ok.indicator 1 ω * ψ (restrictField (farStrip l) (seen ω)) ∂P + err := by
  refine ⟨51, by norm_num, ?_⟩
  intro γ w hγ hw hw' Ω mΩ P _ 𝒢 D S H pos E σ hσ r Z mZ hZ ok seen
  obtain ⟨Ψ, W, R⟩ := exists_reads
  obtain ⟨c, hd⟩ : ∃ c, wedgeDrift γ w = -c := ⟨-wedgeDrift γ w, (neg_neg _).symm⟩
  have hc : 0 < c := by
    have h1 : wedgeDrift γ w < 0 := div_neg_of_neg_of_pos (by linarith) hγ.1
    linarith
  obtain ⟨hL, -, ⟨a, ma, ha⟩, -, hlaw⟩ := S06P1.future_stop E hσ
  have hL' : MeasurableSet (Legal D S σ) := hσ.measurableSpace_le _ hL
  have mZ' : Measurable Z := mZ.mono hσ.measurableSpace_le le_rfl
  set y : Ω → Obs := fun ω => (a ω 0, fun n => a ω (n + 1)) with hy
  have my : Measurable[hσ.measurableSpace] y := by
    have h1 : ∀ n, Measurable[hσ.measurableSpace] fun ω => a ω n := fun n => (measurable_pi_apply n).comp ma
    have h2 : Measurable[hσ.measurableSpace] fun ω n => a ω (n + 1) := @Measurable.of_eval _ _ _ hσ.measurableSpace _ _ fun n => h1 (n + 1)
    exact pair_meas (h1 0) h2
  set G : Ω → Fld rightStrip := fun ω => fresh (wedgeDrift γ w) (cutField H σ ω) with hGd
  have mS := measurableSet_Suc R c r
  -- the facts at the cut
  have hW : ∀ᵐ ω ∂P, ω ∈ Legal D S σ → G ω ∈ W := by
    have h1 := hlaw univ MeasurableSet.univ Wᶜ R.set.compl
    rw [show mixField Wᶜ = 0 from ae_iff.1 R.full, mul_zero] at h1
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with ω h2 h3
    exact not_not.1 fun h4 => h2 ⟨⟨mem_univ _, h3⟩, h4⟩
  have cut : ∀ᵐ ω ∂P, Z ω ≠ 0 → y ω = obsOf (cutField H σ ω) ∧ coefSize (y ω).2 ≠ ⊤ ∧ (y ω).1 < r ∧
      (ω ∈ ok ↔ (y ω, G ω) ∈ Suc Ψ c r) ∧ (ω ∈ ok → distR r (cutField H σ ω) = dst Ψ c r (y ω, G ω)) ∧
      ∀ l : ℝ≥0, ω ∈ ok → (l : ℝ) ≤ distR r (cutField H σ ω) → restrictField (farStrip l) (seen ω) = farC Ψ W c r l (y ω, G ω) := by
    filter_upwards [ha, hW, E.modes] with ω h1 h2 h3 h4
    obtain ⟨h5, h6⟩ := hZ ω h4
    have h7 : GoodModes (cutField H σ ω) := h3 _ h5.2.1 h5.2.2
    have h8 : y ω = obsOf (cutField H σ ω) := Prod.ext (h1 h5 0).symm (funext fun n => (h1 h5 (n + 1)).symm)
    have h9 : G ω = fresh (-c) (cutField H σ ω) := by rw [← hd]
    have h10 := at_cut R (c := c) h7 h6 (h9 ▸ h2 h5)
    rw [← h8, ← h9] at h10
    exact ⟨h8, by rw [h8]; exact coefSize_ne_top h7, by rw [h8]; exact h6, h10⟩
  -- integrals against `Z` live on the legal cuts
  have on : ∀ f : Ω → ℝ≥0∞, ∫⁻ ω, Z ω * f ω ∂P = ∫⁻ ω in Legal D S σ, Z ω * f ω ∂P := fun f => by
    rw [← lintegral_indicator hL']
    refine lintegral_congr fun ω => ?_
    by_cases h : ω ∈ Legal D S σ
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, not_not.1 fun h1 => h (hZ ω h1).1, zero_mul]
  have cut' := ae_restrict_of_ae (s := Legal D S σ) cut
  have ok1 : ∫⁻ ω, Z ω * ok.indicator 1 ω ∂P = ∫⁻ ω in Legal D S σ, Z ω * mixField {G | (y ω, G) ∈ Suc Ψ c r} ∂P := by
    rw [on]
    have h1 := pass E hσ mZ my mS (u := fun _ => 1) measurable_const
    simp only [setLIntegral_const, one_mul] at h1
    rw [← h1]
    refine lintegral_congr_ae ?_
    filter_upwards [cut'] with ω h
    by_cases h0 : Z ω = 0
    · simp only [h0, zero_mul]
    congr 1
    by_cases h1 : ω ∈ ok
    · rw [indicator_of_mem h1, indicator_of_mem ((h h0).2.2.2.1.1 h1)]; rfl
    · rw [indicator_of_notMem h1, indicator_of_notMem fun h2 => h1 ((h h0).2.2.2.1.2 h2)]
  refine ⟨?_, fun l hl ψ mψ hψ => ?_⟩
  · rw [ok1, on]
    refine lintegral_congr_ae ?_
    filter_upwards [cut'] with ω h
    by_cases h0 : Z ω = 0
    · simp only [h0, zero_mul]
    obtain ⟨h1, -, h2, -⟩ := h h0
    rw [mix_suc R hc h2, hd, h1, neg_mul]; rfl
  lift l to ℝ≥0 using hl
  have hcd : -wedgeDrift γ w = c := by rw [hd, neg_neg]
  intro law err
  have hlawv : law = ∫⁻ K, ψ (restrictField (farStrip l) K) ∂hitLaw γ c r := by rw [← hcd]
  have md := measurable_dst R c r
  have mf : Measurable fun q => ψ (farC Ψ W c r l q) := mψ.comp (measurable_farC R c r l)
  have ms : MeasurableSet {q | dst Ψ c r q - l < 1} := measurableSet_lt (md.sub_const _) measurable_const
  set o : Obs × Fld rightStrip → ℝ≥0∞ := fun q => outErr 51 (coefSize q.1.2) (dst Ψ c r q - l) with ho
  have mo : Measurable o := by
    have h1 : Measurable fun q : ℝ≥0∞ × ℝ => outErr 51 q.1 q.2 := by
      unfold outErr
      exact Measurable.ite (measurable_snd measurableSet_Iio) measurable_const (by fun_prop)
    exact h1.comp ((measurable_coefSize.comp measurable_fst.snd).prodMk (md.sub_const _))
  have hF := (S06P1.future_stop E hσ).2.2.2.1
  have mY : AEMeasurable (fun ω => (y ω, G ω)) (P.restrict (Legal D S σ)) := (my.mono hσ.measurableSpace_le le_rfl).aemeasurable.prodMk hF
  have herr : err = ∫⁻ ω in Legal D S σ, Z ω * (Suc Ψ c r).indicator o (y ω, G ω) ∂P := by
    have h1 : err = ∫⁻ ω, Z ω * (ok.indicator 1 ω * outErr 51 (coefSize (coefs (cutField H σ ω))) (distR r (cutField H σ ω) - l)) ∂P := by
      simp only [err, mul_assoc]
    rw [h1, on]
    refine lintegral_congr_ae ?_
    filter_upwards [cut'] with ω h
    by_cases h0 : Z ω = 0
    · simp only [h0, zero_mul]
    obtain ⟨h1, -, -, h2, h3, -⟩ := h h0
    congr 1
    by_cases h4 : ω ∈ ok
    · rw [indicator_of_mem h4, indicator_of_mem (h2.1 h4), Pi.one_apply, one_mul, h3 h4, ho]
      simp only [h1]; rfl
    · rw [indicator_of_notMem h4, indicator_of_notMem fun h5 => h4 (h2.2 h5), zero_mul]
  have hAE : ∀ {u : Obs × Fld rightStrip → ℝ≥0∞}, Measurable u → AEMeasurable (fun ω => Z ω * (Suc Ψ c r).indicator u (y ω, G ω)) (P.restrict (Legal D S σ)) :=
    fun hu => mZ'.aemeasurable.mul ((hu.indicator mS).comp_aemeasurable mY)
  have hsum : ∀ {u v : Obs × Fld rightStrip → ℝ≥0∞}, Measurable u → Measurable v →
      ∫⁻ ω in Legal D S σ, Z ω * ∫⁻ g in {g | (y ω, g) ∈ Suc Ψ c r}, (u (y ω, g) + v (y ω, g)) ∂mixField ∂P =
        ∫⁻ ω in Legal D S σ, Z ω * (Suc Ψ c r).indicator u (y ω, G ω) ∂P + ∫⁻ ω in Legal D S σ, Z ω * (Suc Ψ c r).indicator v (y ω, G ω) ∂P := fun {u v} hu hv => by
    rw [← lintegral_add_left' (hAE hu), ← pass E hσ mZ my mS (u := fun q => u q + v q) (hu.add hv)]
    refine lintegral_congr fun ω => ?_
    rw [← mul_add]
    congr 1
    exact congrFun (indicator_add (Suc Ψ c r) u v) _
  have hK : ∫⁻ ω in Legal D S σ, Z ω * (Suc Ψ c r).indicator (fun _ => law) (y ω, G ω) ∂P = (∫⁻ ω, Z ω * ok.indicator 1 ω ∂P) * law := by
    rw [pass E hσ mZ my mS measurable_const, ok1, ← lintegral_mul_const' _ _ ?_]
    · refine lintegral_congr fun ω => ?_
      rw [setLIntegral_const]; ring
    · have h1 : law ≤ ∫⁻ _, 1 ∂hitLaw γ (-wedgeDrift γ w) r := lintegral_mono fun K => hψ _
      rw [lintegral_one] at h1
      refine ne_top_of_le_ne_top ?_ h1
      rw [hcd, hitLaw_eq γ hc]
      have := measurable_beadFld c r
      exact measure_ne_top _ _
  have inner : ∀ (y : Obs) (v : Obs × Fld rightStrip → ℝ≥0∞), ∫⁻ g in {g | (y, g) ∈ Suc Ψ c r}, (law + v (y, g)) ∂mixField =
      mixField {g | (y, g) ∈ Suc Ψ c r} * law + ∫⁻ g in {g | (y, g) ∈ Suc Ψ c r}, v (y, g) ∂mixField := fun y v => by
    rw [lintegral_add_left measurable_const, setLIntegral_const, mul_comm]
  have eX : ∫⁻ ω, Z ω * ok.indicator 1 ω * ψ (restrictField (farStrip l) (seen ω)) ∂P =
      ∫⁻ ω in Legal D S σ, Z ω * (ok.indicator 1 ω * ψ (restrictField (farStrip l) (seen ω))) ∂P := by
    rw [← on]; simp only [mul_assoc]
  have mu1 : Measurable fun q => if dst Ψ c r q - l < 1 then (1 : ℝ≥0∞) else ψ (farC Ψ W c r l q) := Measurable.ite ms measurable_const mf
  have mu0 : Measurable fun q => if dst Ψ c r q - l < 1 then (0 : ℝ≥0∞) else ψ (farC Ψ W c r l q) := Measurable.ite ms measurable_const mf
  rw [eX, herr]
  constructor
  · rw [← hK, ← hsum measurable_const mo]
    refine le_trans ?_ ((pass E hσ mZ my mS mu1).le.trans ?_)
    · refine lintegral_mono_ae ?_
      filter_upwards [cut'] with ω h
      by_cases h0 : Z ω = 0
      · simp only [h0, zero_mul]; exact le_rfl
      obtain ⟨-, -, -, h2, h3, h4⟩ := h h0
      gcongr Z ω * ?_
      by_cases h5 : ω ∈ ok
      · rw [indicator_of_mem h5, indicator_of_mem (h2.1 h5), Pi.one_apply, one_mul]
        split_ifs with h6
        · exact hψ _
        · rw [h4 l h5 (by rw [h3 h5]; linarith [not_lt.1 h6])]
      · rw [indicator_of_notMem h5, zero_mul]; exact zero_le
    · refine lintegral_mono_ae ?_
      filter_upwards [cut'] with ω h
      by_cases h0 : Z ω = 0
      · simp only [h0, zero_mul]; exact le_rfl
      obtain ⟨-, h2, h3, -⟩ := h h0
      gcongr Z ω * ?_
      rw [inner (y ω) o, hlawv]
      exact (fixed_tv R γ hc l h3 h2 mψ hψ).1
  · rw [← hK, pass E hσ mZ my mS measurable_const]
    refine le_trans (b := ∫⁻ ω in Legal D S σ, Z ω * ∫⁻ g in {g | (y ω, g) ∈ Suc Ψ c r},
        ((if dst Ψ c r (y ω, g) - l < 1 then 0 else ψ (farC Ψ W c r l (y ω, g))) + o (y ω, g)) ∂mixField ∂P) ?_ ?_
    · refine lintegral_mono_ae ?_
      filter_upwards [cut'] with ω h
      by_cases h0 : Z ω = 0
      · simp only [h0, zero_mul]; exact le_rfl
      obtain ⟨-, h2, h3, -⟩ := h h0
      gcongr Z ω * ?_
      have m1 : Measurable fun g => if dst Ψ c r (y ω, g) - l < 1 then (0 : ℝ≥0∞) else ψ (farC Ψ W c r l (y ω, g)) := mu0.comp measurable_prodMk_left
      rw [setLIntegral_const, mul_comm, lintegral_add_left m1, hlawv]
      exact (fixed_tv R γ hc l h3 h2 mψ hψ).2
    · rw [hsum mu0 mo]
      gcongr ?_ + _
      refine lintegral_mono_ae ?_
      filter_upwards [cut'] with ω h
      by_cases h0 : Z ω = 0
      · simp only [h0, zero_mul]; exact le_rfl
      obtain ⟨-, -, -, h2, h3, h4⟩ := h h0
      gcongr Z ω * ?_
      by_cases h5 : ω ∈ ok
      · rw [indicator_of_mem h5, indicator_of_mem (h2.1 h5), Pi.one_apply, one_mul]
        split_ifs with h6
        · exact zero_le
        · rw [h4 l h5 (by rw [h3 h5]; linarith [not_lt.1 h6])]
      · rw [indicator_of_notMem fun h6 => h5 (h2.2 h6)]; exact zero_le

end MoT.S06P6
