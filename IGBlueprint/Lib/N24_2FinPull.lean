import IGBlueprint.Lib.N24_2FinCore
import IGBlueprint.Lib.N24_3FinSrc
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N21_2FinDisk
import IGBlueprint.Lib.N20_1

/-!
# Node 24.2: the survival property seen by the recharted field

`cc_rechart`: if two conditional field laws have the survival property over the domain at time
`s + t`, their images under the rechart at time `s` have it over the domain of the rest at time `t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_2Fin

open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_2Fin
open QuantumZipper (zeroSpace)
open QuantumZipper.K3 (IsConformalOnto)

variable {r : Radial} {s t : ℝ≥0}

/-- The additive term of the rechart. -/
def rc (r : Radial) (α σ b : ℝ) (s : ℝ≥0) (z : ℂ) : ℝ :=
  let l := logRatio D (r.inv s) (-(s : ℝ)) z
  let d := logDeriv D (r.inv s) (-(s : ℝ)) z
  α * l.im - σ * d.im + b * l.re

theorem contW' (h : r ∈ N21_3.Cset) (s : ℝ≥0) :
    ContinuousOn (fun u : ℝ => r.W u.toNNReal) (Icc 0 (s : ℝ)) :=
  (h.1.comp continuous_real_toNNReal).continuousOn

theorem harmonic_rc (h : r ∈ N21_3.Cset) (α σ b : ℝ) (s : ℝ≥0) : Harmonic D (rc r α σ b s) := by
  intro z hz
  have h1 := (logRatio_radialInv (contW' h s)).1.analyticAt (RadGen.isOpen_D.mem_nhds hz)
  have h2 := (radialInv_logDeriv_spec (contW' h s)).1.analyticAt (RadGen.isOpen_D.mem_nhds hz)
  have e : rc r α σ b s = (α • fun z => (logRatio D (r.inv s) (-(s : ℝ)) z).im) +
      ((-σ) • fun z => (logDeriv D (r.inv s) (-(s : ℝ)) z).im) +
      b • fun z => (logRatio D (r.inv s) (-(s : ℝ)) z).re := by
    funext z
    simp only [rc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact ((h1.harmonicAt_im.const_smul).add h2.harmonicAt_im.const_smul).add h1.harmonicAt_re.const_smul

theorem conf_dom (h : r ∈ N21_3.Cset) (s : ℝ≥0) : IsConformalOnto (r.g s) (r.dom s) D := by
  have h1 := radialMap_conformal (contW' h s)
  exact ⟨RadGen.isOpen_radialDomain (contW' h s), h1.1, h1.2.injOn, h1.2.image_eq, fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn (RadGen.isOpen_radialDomain (contW' h s)) h1.1 h1.2.injOn hz⟩

theorem conf_inv (h : r ∈ N21_3.Cset) (s : ℝ≥0) : IsConformalOnto (r.inv s) D (r.dom s) := by
  have h1 := RadGen.bijOn_radialInv (contW' h s)
  have h2 := radialInv_differentiableOn (contW' h s)
  exact ⟨RadGen.isOpen_D, h2, h1.injOn, h1.image_eq, fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn RadGen.isOpen_D h2 h1.injOn hz⟩

theorem test_zs (ψ : DiskTest) : (ψ : ℂ → ℝ) ∈ zeroSpace D :=
  ⟨ψ.contDiff, ψ.hasCompactSupport, points_diskWin ▸ ψ.tsupport_subset⟩

theorem up_mem (h : r ∈ N21_3.Cset) (s : ℝ≥0) (ψ : DiskTest) :
    (fun v => if v ∈ r.dom s then ψ (r.g s v) else 0) ∈ zeroSpace (r.dom s) :=
  QuantumZipper.K3.precomp_mem_zeroSpace (conf_dom h s) (conf_inv h s)
    (fun _ hv => radialInv_radialMap hv) (test_zs ψ)

/-- The test `ψ ∘ g_s` of the domain at time `s`. -/
def up (h : r ∈ N21_3.Cset) (s : ℝ≥0) (ψ : DiskTest) : DiskTest :=
  ⟨fun v => if v ∈ r.dom s then ψ (r.g s v) else 0, (up_mem h s ψ).1, (up_mem h s ψ).2.1,
    (up_mem h s ψ).2.2.trans fun y hy => by
      have h1 : y ∈ points dWin := by rw [points_diskWin]; exact RadSew.radialDomain_subset_D hy
      exact h1⟩

theorem up_inv (h : r ∈ N21_3.Cset) (s : ℝ≥0) (ψ : DiskTest) {z : ℂ} (hz : z ∈ D) :
    up h s ψ (r.inv s z) = ψ z := by
  have h1 : r.inv s z ∈ r.dom s := (RadGen.bijOn_radialInv (contW' h s)).mapsTo hz
  show (if r.inv s z ∈ r.dom s then ψ (r.g s (r.inv s z)) else 0) = _
  rw [ite_eq_left h1]
  exact congrArg ψ ((RadGen.invOn_radial (contW' h s)).1 hz)

theorem image_dom (h : r ∈ N21_3.Cset) (s t : ℝ≥0) : r.inv s '' (r.rest s).dom t = r.dom (s + t) :=
  (N20_1.radialDomain_add h.1 s t).symm

theorem sub_dom (h : r ∈ N21_3.Cset) {f : ℂ → ℝ} {φ : DiskTest} (hφ : tsupport φ ⊆ (r.rest s).dom t)
    (hf : ∀ y, f y ≠ 0 → ∃ z ∈ tsupport φ, r.inv s z = y) : tsupport f ⊆ r.dom (s + t) := by
  have hφD : tsupport φ ⊆ D := points_diskWin ▸ φ.tsupport_subset
  have hK : IsCompact (r.inv s '' tsupport φ) := (show IsCompact (tsupport φ) from φ.hasCompactSupport).image_of_continuousOn
    ((conf_inv h s).diffOn.continuousOn.mono hφD)
  refine (closure_minimal (fun y hy => ?_) hK.isClosed).trans
    ((image_mono hφ).trans (image_dom h s t).subset)
  obtain ⟨z, hz, hzy⟩ := hf y hy
  exact ⟨z, hz, hzy⟩

/-- The rechart pairs with a test through its push. -/
theorem exists_push (h : r ∈ N21_3.Cset) (α σ b : ℝ) (s : ℝ≥0) : ∃ P : DiskTest → DiskTest,
    (∀ (t : ℝ≥0) (φ : DiskTest), tsupport φ ⊆ (r.rest s).dom t → tsupport (P φ) ⊆ r.dom (s + t)) ∧
    (∀ (k : DiskField) (φ : DiskTest), r.rechart α σ b s k φ = k (P φ) + ∫ z, rc r α σ b s z * φ z) ∧
    (∀ φ ψ : DiskTest, ∫ z, up h s ψ z * P φ z = ∫ z, ψ z * φ z) ∧
    ∀ ψ, dirTest (up h s ψ) = P (dirTest ψ) := by
  have hD : points dWin = D := points_diskWin
  have hc := conf_inv h s
  have hmD : MapsTo (r.inv s) D D := fun z hz =>
    RadSew.radialDomain_subset_D ((RadGen.bijOn_radialInv (contW' h s)).mapsTo hz)
  obtain ⟨P, hPs, hPe, hPi, hPj⟩ := N4_6FieldCompose.pullAdd_rule (U := dWin) (V := dWin) (f := r.inv s)
    (b := rc r α σ b s) (hD ▸ hc.diffOn) (hD ▸ hc.injOn) (hD ▸ hmD)
    (hD ▸ fun z hz => ((harmonic_rc h α σ b s z hz).1.continuousAt).continuousWithinAt)
  have hPj' : ∀ (φ : DiskTest), ∀ z ∈ D, P φ (r.inv s z) * ‖deriv (r.inv s) z‖ ^ 2 = φ z :=
    fun φ z hz => hPj φ z (hD ▸ hz)
  have hn : ∀ z ∈ D, ‖deriv (r.inv s) z‖ ^ 2 ≠ 0 := fun z hz =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 (hc.deriv_ne z hz))
  have hP0 : ∀ (φ : DiskTest) (y : ℂ), P φ y ≠ 0 → ∃ z ∈ tsupport φ, r.inv s z = y := by
    intro φ y hy
    obtain ⟨z, hz, rfl⟩ := hPs φ (subset_tsupport _ hy)
    refine ⟨z, subset_tsupport _ ?_, rfl⟩
    show φ z ≠ 0
    rw [← hPj φ z hz]
    exact mul_ne_zero hy (hn z (hD ▸ hz))
  refine ⟨P, fun t φ hφ => sub_dom h hφ (hP0 φ), fun k φ => hPe k φ, fun φ ψ => ?_, fun ψ => ?_⟩
  · rw [hPi]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show up h s ψ (r.inv s z) * φ z = ψ z * φ z
    by_cases hz : z ∈ D
    · rw [up_inv h s ψ hz]
    · rw [image_eq_zero_of_notMem_tsupport fun h' => hz (hD ▸ φ.tsupport_subset h'), mul_zero, mul_zero]
  · ext y
    by_cases hy : y ∈ r.dom s
    · obtain ⟨z, hz, rfl⟩ := (RadGen.bijOn_radialInv (contW' h s)).surjOn hy
      have h4 := N24_3Fin.negLap_comp (A := dWin) (V := D) RadGen.isOpen_D
        (w := (up h s ψ : ℂ → ℝ)) (fun z _ => (up h s ψ).contDiff.contDiffAt) (g := r.inv s) hc.diffOn hz
        (show r.inv s z ∈ points dWin by rw [hD]; exact hmD hz)
      have h5 : negLap (fun x => up h s ψ (r.inv s x)) z = negLap ψ z :=
        N22_1Fin.negLap_congr (by
          filter_upwards [RadGen.isOpen_D.mem_nhds hz] with w hw
          exact up_inv h s ψ hw)
      have h6 := hPj' (dirTest ψ) z hz
      rw [dirTest_eq] at h6 ⊢
      refine mul_right_cancel₀ (hn z hz) ?_
      refine Eq.trans ?_ h6.symm
      rw [← h5, h4]
      exact mul_comm _ _
    · have h1 : ∀ φ : DiskTest, P φ y = 0 := fun φ => by
        by_contra hne
        obtain ⟨z, hz, rfl⟩ := hP0 φ y hne
        exact hy ((RadGen.bijOn_radialInv (contW' h s)).mapsTo (hD ▸ φ.tsupport_subset hz))
      rw [h1, dirTest_eq]
      by_contra hne
      refine hy ((up_mem h s ψ).2.2 ?_)
      have h7 : dirTest (up h s ψ) y ≠ 0 := by rw [dirTest_eq]; exact hne
      exact (disk_dirTest_spec (up h s ψ)).2 (subset_tsupport _ h7)

/-- **The survival property passes to the recharted field.** -/
theorem cc_rechart (h : r ∈ N21_3.Cset) (α σ b : ℝ) {μ μ' : Measure DiskField}
    (hT : Measurable (r.rechart α σ b s)) (hcc : Cc (r.dom (s + t)) μ μ') :
    Cc ((r.rest s).dom t) (μ.map (r.rechart α σ b s)) (μ'.map (r.rechart α σ b s)) := by
  obtain ⟨P, hPs, hPe, hPi, hPd⟩ := exists_push h α σ b s
  have hm : ∀ (ν : Measure DiskField) (φ : DiskTest),
      ∫ k, cis (k φ) ∂ν.map (r.rechart α σ b s) =
        (∫ k, cis (k (P φ)) ∂ν) * cis (∫ z, rc r α σ b s z * φ z) := by
    intro ν φ
    rw [integral_map hT.aemeasurable (measurable_cisf φ).aestronglyMeasurable, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    show cis (r.rechart α σ b s k φ) = _
    rw [hPe, N21_2.cis_add]
  refine ⟨fun φ hφ => ?_, fun φ ψ hψ => ?_⟩
  · rw [hm, hm, hcc.1 _ (hPs t φ hφ)]
  · have h0 : ∫ z, rc r α σ b s z * dirTest ψ z = 0 :=
      N21_1Sealed.against_dirTest_zero (harmonic_rc h α σ b s) ψ
    have hup : tsupport (up h s ψ) ⊆ r.dom (s + t) := sub_dom h hψ fun y hy => by
      have hy' : (if y ∈ r.dom s then ψ (r.g s y) else 0) ≠ 0 := hy
      by_cases hyd : y ∈ r.dom s
      · rw [ite_eq_left hyd] at hy'
        exact ⟨_, subset_tsupport _ hy', radialInv_radialMap hyd⟩
      · exact absurd (ite_eq_right hyd) hy'
    have h1 : lc (P φ) (up h s ψ) = lc φ ψ := by
      unfold lc
      rw [hPd, hPi, hPi]
    have h2 := hcc.2 (P φ) (up h s ψ) hup
    rw [h1, hPd] at h2
    rw [hm μ φ, ← mul_assoc, ← h2, integral_map hT.aemeasurable (measurable_cisf _).aestronglyMeasurable,
      ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    show cis (r.rechart α σ b s k (φ + dirTest ψ)) = cis (k (P φ + P (dirTest ψ))) * _
    rw [map_add, map_add, hPe, hPe, h0, add_zero, ← N21_2.cis_add]
    congr 1; ring

end IGBlueprint.Lib.N24_2Fin
