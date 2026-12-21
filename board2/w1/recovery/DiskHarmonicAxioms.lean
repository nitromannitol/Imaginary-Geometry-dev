import IGBlueprint.Lib.N21_1DiskSimultMean
import IGBlueprint.Lib.N21_1DiskPoissonHarm
import InteractingSLE.GFF.Markov

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- A predictable sum is zero if the path's test integrand has vanished
through the observation time. The moving averages look backward. -/
theorem predictableSum_zero_before {Ω : Type} {p : Ω → ℝ≥0 → ℝ} {B : ℝ≥0 → Ω → ℝ}
    (τ : Ω → ℝ≥0∞) (ω : Ω) (t : ℝ≥0) (hτ : τ ω=(t:ℝ≥0∞))
    (hp : ∀ s≤t,p ω s=0) (n : ℕ) : predictableSum p B τ n ω=0 := by
  unfold predictableSum
  apply Finset.sum_eq_zero
  intro i hi
  dsimp only
  by_cases hti : (t:ℝ)≤(i:ℝ)*((n:ℝ)+1)⁻¹
  · have hti' : (t:ℝ)≤((i+1:ℕ):ℝ)*((n:ℝ)+1)⁻¹ := by
      apply hti.trans
      gcongr
      exact Nat.le_succ i
    have hlo : t≤((i:ℝ)*((n:ℝ)+1)⁻¹).toNNReal := by
      exact_mod_cast hti.trans (Real.le_coe_toNNReal _)
    have hhi : t≤(((i+1:ℕ):ℝ)*((n:ℝ)+1)⁻¹).toNNReal := by
      exact_mod_cast hti'.trans (Real.le_coe_toNNReal _)
    rw [hτ,min_eq_left (ENNReal.coe_le_coe.2 hhi),min_eq_left (ENNReal.coe_le_coe.2 hlo),sub_self,mul_zero]
  · have hb : (i:ℝ)*((n:ℝ)+1)⁻¹≤(t:ℝ) := le_of_not_ge hti
    have hle : ((i-1:ℕ):ℝ)*((n:ℝ)+1)⁻¹≤(i:ℝ)*((n:ℝ)+1)⁻¹ := by
      gcongr
      exact Nat.sub_le i 1
    have he : (∫ u in ((i-1:ℕ):ℝ)*((n:ℝ)+1)⁻¹..(i:ℝ)*((n:ℝ)+1)⁻¹,p ω u.toNNReal)=0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hle] at hu
      exact hp _ (by exact_mod_cast (Real.toNNReal_le_iff_le_coe).2 (hu.2.trans hb))
    rw [he,zero_div,zero_mul]

/-- On every live path where a fixed test is supported in the residual,
all predictable sums of its negative Laplacian vanish. -/
theorem radial_predictableSum_dirTest_zero {r : Radial} (hc : Continuous r.W) (hv : r.valid)
    {t : ℝ≥0} (ht : (t:ℝ≥0∞)<r.life) (φ : DiskTest) (hφ : tsupport φ⊆r.residual t) (q b : ℝ) (a : CircleWord) (n : ℕ) :
    predictableSum (fun r t => against (r.poisson t) (dirTest φ)) (fun t r => r.innovation a q b t)
      (fun _ : Radial => (t:ℝ≥0∞)) n r=0 := by
  exact predictableSum_zero_before (p := fun r t => against (r.poisson t) (dirTest φ))
    (B := fun t r => r.innovation a q b t) (fun _ : Radial => (t:ℝ≥0∞)) r t rfl
    (fun s hs => radial_poisson_dirTest_zero_before hc hv hs ht φ hφ) n


open Laplacian TopologicalSpace LQGMetric QuantumZipper MarkovZB MarkovHarm MarkovAsm

abbrev DiskBasisIndex := Finset {s : Set ℂ // s∈countableBasis ℂ}

instance : Countable {s : Set ℂ // s∈countableBasis ℂ} := (countable_countableBasis ℂ).to_subtype

/-- Finite unions of basic open sets, intersected with the original disk. -/
def diskLocalWindow (i : DiskBasisIndex) : Window :=
  ⟨D ∩ ⋃ s ∈ i,(s.1 : Set ℂ),IGBlueprint.Lib.RadGen.isOpen_D.inter
    (isOpen_biUnion fun s _ => (isBasis_countableBasis ℂ).isOpen s.2)⟩

theorem diskLocalWindow_le (i : DiskBasisIndex) : diskLocalWindow i≤dWin := by
  change _⊆points dWin
  rw [points_diskWin]
  exact inter_subset_left

theorem exists_diskLocalWindow {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (hKO : K⊆O) (hOD : O⊆D) :
    ∃ i : DiskBasisIndex,K⊆(diskLocalWindow i : Set ℂ) ∧ (diskLocalWindow i : Set ℂ)⊆O := by
  let V := {s : {s : Set ℂ // s∈countableBasis ℂ} | s.1⊆O}
  have hcover : K⊆⋃ s : V,s.1.1 := by
    intro z hz
    obtain ⟨s,hs,hzs,hsO⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open (hKO hz) hO
    exact mem_iUnion.2 ⟨⟨⟨s,hs⟩,hsO⟩,hzs⟩
  obtain ⟨g,hg⟩ := hK.elim_finite_subcover (fun s : V => s.1.1) (fun s => (isBasis_countableBasis ℂ).isOpen s.1.2) hcover
  let i : DiskBasisIndex := g.image Subtype.val
  refine ⟨i,?_,?_⟩
  · intro z hz
    refine ⟨hOD (hKO hz),?_⟩
    obtain ⟨s,hs,hzs⟩ := mem_iUnion₂.1 (hg hz)
    exact mem_iUnion₂.2 ⟨s.1,Finset.mem_image.2 ⟨s,hs,rfl⟩,hzs⟩
  · intro z hz
    obtain ⟨s,hs,hzs⟩ := mem_iUnion₂.1 hz.2
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.1 hs
    exact v.2 hzs

/-- The countable generating tests for all local windows, embedded in the
ambient disk. -/
def diskLocalTest (i : DiskBasisIndex) (j : ℕ × ℕ) : DiskTest :=
  TestFunction.monoCLM ℝ (distGen (diskLocalWindow i) j)

theorem diskLocalTest_support (i : DiskBasisIndex) (j : ℕ × ℕ) :
    tsupport (diskLocalTest i j) ⊆ (diskLocalWindow i : Set ℂ) := by
  have h : (diskLocalTest i j : ℂ → ℝ)=distGen (diskLocalWindow i) j := by
    unfold diskLocalTest
    rw [TestFunction.monoCLM_apply,if_pos ⟨le_rfl,diskLocalWindow_le i⟩]
  rw [h]
  exact (distGen (diskLocalWindow i) j).tsupport_subset

/-- The initial deterministic harmonic profile annihilates every
negative-Laplacian disk test. -/
theorem disk_regular_dirTest_zero (a : CircleWord) (q C : ℝ) (φ : DiskTest) :
    regular dWin (a.harmonic q C) (dirTest φ)=0 := by
  rw [IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrable_diskHarmonic a q C)]
  have hφ : (φ : ℂ → ℝ)∈zeroSpace D := ⟨φ.contDiff,φ.hasCompactSupport,by
    have hh : tsupport φ ⊆ points dWin := φ.tsupport_subset
    rwa [points_diskWin] at hh⟩
  have h := HarmLoc.integral_mul_cmTest_of_harmonic IGBlueprint.Lib.RadGen.isOpen_D
    (IGBlueprint.Lib.N21_1.boundary a q C).1 (zsTest hφ) hφ.2.2
  simp_rw [(disk_dirTest_spec φ).1,IGBlueprint.Lib.N2_2Integrand.negLap_eq (φ.contDiff.of_le (by simp))]
  exact h

/-- Vanishing against the local generating Laplacians determines weak
harmonicity on an arbitrary open subdomain of the disk. -/
theorem disk_harmonicDist_of_localTests {T : DiskField} {O : Set ℂ} (hO : IsOpen O) (hOD : O⊆D)
    (hT : ∀ i : DiskBasisIndex, (diskLocalWindow i : Set ℂ)⊆O → ∀ j,T (dirTest (diskLocalTest i j))=0) :
    HarmonicDist T O := by
  apply disk_harmonicDist_of_weak hO hOD
  intro φ hφ
  obtain ⟨i,hi,hio⟩ := exists_diskLocalWindow φ.hasCompactSupport.isCompact hO hφ hOD
  let U := diskLocalWindow i
  let inc : Test U →L[ℝ] DiskTest := TestFunction.monoCLM ℝ
  have hinc (ψ : Test U) : (inc ψ : ℂ → ℝ)=ψ := by
    unfold inc
    rw [TestFunction.monoCLM_apply,if_pos ⟨le_rfl,diskLocalWindow_le i⟩]
  let H : Fld U := T.comp inc
  have hLap (ψ : Test U) : inc (cmTestOn (toZs ψ))=dirTest (inc ψ) := by
    apply TestFunction.ext
    intro z
    rw [show inc (cmTestOn (toZs ψ)) z=cmTestOn (toZs ψ) z from congrFun (hinc _) z,
      (disk_dirTest_spec (inc ψ)).1,IGBlueprint.Lib.N2_2Integrand.negLap_eq ((inc ψ).contDiff.of_le (by simp))]
    change -(2*Real.pi)⁻¹*Δ (⇑ψ) z=-(2*Real.pi)⁻¹*Δ (⇑(inc ψ)) z
    rw [hinc]
  have hGen (j : ℕ × ℕ) : H (cmTestOn (toZs (distGen U j)))=0 := by
    change T (inc (cmTestOn (toZs (distGen U j))))=0
    rw [hLap]
    exact hT i hio j
  have hZero : H.comp (lapV U)=0 := by
    apply injective_distOn_pairings U
    funext j
    change H (lapV U (distGen U j))=0
    rw [← cmTestOn_toZs]
    exact hGen j
  let ψ : Test U := ⟨φ,φ.contDiff,φ.hasCompactSupport,hi⟩
  have he : inc ψ=φ := TestFunction.ext fun z => congrFun (hinc ψ) z
  rw [← he,← hLap,cmTestOn_toZs]
  exact congrArg (fun H : Fld U => H ψ) hZero


open InteractingSLE.Sec2.Assembly (dyad flr dyad_flr_le tendsto_dyad_flr)

/-- A stopped tested limit respects pathwise vanishing of every grid
sum on the observation event, including nonmeasurable support conditions. -/
theorem disk_ae_dirTest_zero {q μ b : ℝ} {a : CircleWord} {M : Radial × ℝ≥0 → DiskField}
    {t : ℝ≥0} (φ : DiskTest)
    (hvalid : ∀ᵐ r ∂radial q μ a,r.valid)
    (hcont : ∀ᵐ r ∂radial q μ a,Continuous r.W)
    (hLim : TendstoInMeasure ((radial q μ a).restrict {r | (t:ℝ≥0∞)<r.life})
      (predictableSum (fun r t => against (r.poisson t) (dirTest φ)) (fun t r => r.innovation a q b t)
        (fun _ : Radial => (t:ℝ≥0∞))) atTop (fun r => -M (r,t) (dirTest φ))) :
    ∀ᵐ r ∂radial q μ a,(t:ℝ≥0∞)<r.life → tsupport φ⊆r.residual t → M (r,t) (dirTest φ)=0 := by
  let S : Set Radial := {r | (t:ℝ≥0∞)<r.life}
  have hS : MeasurableSet S := measurableSet_lt measurable_const IGBlueprint.Lib.OneUnique.measurable_life
  obtain ⟨v,hv,hAe⟩ := hLim.exists_seq_tendsto_ae
  apply (ae_restrict_iff' hS).1
  filter_upwards [hAe,ae_restrict_of_ae (s := S) hvalid,ae_restrict_of_ae (s := S) hcont,ae_restrict_mem hS] with r hr hv' hc ht hφ
  have hzero (n : ℕ) : predictableSum (fun r t => against (r.poisson t) (dirTest φ))
      (fun t r => r.innovation a q b t) (fun _ : Radial => (t:ℝ≥0∞)) (v n) r=0 :=
    radial_predictableSum_dirTest_zero hc hv' ht φ hφ q b a (v n)
  have hl := hr.congr (fun n => (hzero n))
  have h := tendsto_nhds_unique tendsto_const_nhds hl
  linarith

/-- From a simultaneous weakly continuous mean and its stopped limits,
the ambient absolute mean is harmonic on every live residual, on one
full-probability event. -/
theorem disk_ae_harmonic_of_common {q μ b C : ℝ} {a : CircleWord} {M : Radial × ℝ≥0 → DiskField}
    (hvalid : ∀ᵐ r ∂radial q μ a,r.valid)
    (hcont : ∀ᵐ r ∂radial q μ a,Continuous r.W)
    (hWeak : ∀ᵐ r ∂radial q μ a,∀ φ : DiskTest,ContinuousOn (fun t => M (r,t) φ) {t : ℝ≥0 | (t:ℝ≥0∞)<r.life})
    (hLim : ∀ (φ : DiskTest) (t : ℝ≥0),TendstoInMeasure ((radial q μ a).restrict {r | (t:ℝ≥0∞)<r.life})
      (predictableSum (fun r t => against (r.poisson t) φ) (fun t r => r.innovation a q b t)
        (fun _ : Radial => (t:ℝ≥0∞))) atTop (fun r => -M (r,t) φ)) :
    ∀ᵐ r ∂radial q μ a,∀ t : ℝ≥0,(t:ℝ≥0∞)<r.life →
      HarmonicDist (M (r,t)+regular dWin (a.harmonic q C)) (r.residual t) := by
  have hDy : ∀ᵐ r ∂radial q μ a,∀ (i : DiskBasisIndex) (j : ℕ×ℕ) (m k : ℕ),
      (dyad m k:ℝ≥0∞)<r.life → tsupport (diskLocalTest i j)⊆r.residual (dyad m k) →
      M (r,dyad m k) (dirTest (diskLocalTest i j))=0 :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun m => ae_all_iff.2 fun k =>
      disk_ae_dirTest_zero (diskLocalTest i j) hvalid hcont (hLim _ _)
  filter_upwards [hDy,hvalid,hWeak] with r hD hv hW t ht
  refine disk_harmonicDist_of_localTests (radial_residual_open hv ht).1 sdiff_subset fun i hi j => ?_
  rw [ContinuousLinearMap.add_apply,disk_regular_dirTest_zero,add_zero]
  have hzero (m : ℕ) : M (r,dyad m (flr m t)) (dirTest (diskLocalTest i j))=0 := by
    have hle := dyad_flr_le m t
    have hlive := (ENNReal.coe_le_coe.2 hle).trans_lt ht
    have hsub : r.residual t⊆r.residual (dyad m (flr m t)) := fun _ hz =>
      ⟨hz.1,fun h => hz.2 (image_mono (Icc_subset_Icc_right hle) h)⟩
    exact hD i j m (flr m t) hlive ((diskLocalTest_support i j).trans (hi.trans hsub))
  have hlim : Tendsto (fun m => dyad m (flr m t)) atTop (𝓝[{u : ℝ≥0 | (u:ℝ≥0∞)<r.life}] t) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_dyad_flr t,Eventually.of_forall fun m => (ENNReal.coe_le_coe.2 (dyad_flr_le m t)).trans_lt ht⟩
  have hh0 : Tendsto (fun u => M (r,u) (dirTest (diskLocalTest i j)))
      (𝓝[{u : ℝ≥0 | (u:ℝ≥0∞)<r.life}] t) (𝓝 (M (r,t) (dirTest (diskLocalTest i j)))) :=
    hW (dirTest (diskLocalTest i j)) t ht
  have hh := hh0.comp hlim
  have hzero' := hh.congr hzero
  exact (tendsto_nhds_unique tendsto_const_nhds hzero').symm

end IGBlueprint.Lib.N21_1Pair
#print axioms IGBlueprint.Lib.N21_1Pair.predictableSum_zero_before
#print axioms IGBlueprint.Lib.N21_1Pair.radial_predictableSum_dirTest_zero
#print axioms IGBlueprint.Lib.N21_1Pair.diskLocalWindow
#print axioms IGBlueprint.Lib.N21_1Pair.diskLocalWindow_le
#print axioms IGBlueprint.Lib.N21_1Pair.exists_diskLocalWindow
#print axioms IGBlueprint.Lib.N21_1Pair.diskLocalTest
#print axioms IGBlueprint.Lib.N21_1Pair.diskLocalTest_support
#print axioms IGBlueprint.Lib.N21_1Pair.disk_regular_dirTest_zero
#print axioms IGBlueprint.Lib.N21_1Pair.disk_harmonicDist_of_localTests
#print axioms IGBlueprint.Lib.N21_1Pair.disk_ae_dirTest_zero
#print axioms IGBlueprint.Lib.N21_1Pair.disk_ae_harmonic_of_common
