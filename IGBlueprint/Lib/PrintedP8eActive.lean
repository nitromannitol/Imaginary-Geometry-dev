import IGBlueprint.Lib.PrintedP8eLaw
import IGBlueprint.Lib.N4_1DiffStop
import IGBlueprint.Lib.N4_1KernelLaw
import IGBlueprint.Lib.N11_1FinMean

/-!
# The mean at a bounded stop, off the hull

At a stop which is bounded by a fixed time `T`, the mean of the field given the line is, on the
event that the stop is `T` and `T` is before the lifetime, the explicit mean of the coupling at
time `T` off the hull. The proof protects countably many test functions and extends by their
density.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.PrintedIV.Segment

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1ClosedRead IGBlueprint.Lib.N2_2Integrand
open IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N4_1Diff IGBlueprint.Lib.N4_1Kernel
open InteractingSLE InteractingSLE.Sobolev QuantumZipper

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {k : ℝ} {w : Word}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- One protected test function. -/
theorem stage_active_test (hk : 0 < k) (hw : w.ready) (hC : SignedCoupling k w P F X B h)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated)
    (σ : Ω → ℝ≥0∞) (hσ : IsStoppingTime (filt F P) σ) (T : ℝ≥0) (hσT : ∀ ω, σ ω ≤ T)
    (M : Ω → HField)
    (hM : ∀ φ : HTest, (fun ω => M ω φ) =ᵐ[P] fun ω => meanD w k φ - ilimF hC hσ φ ω)
    (φ : HTest) :
    ∀ᵐ ω ∂P, σ ω = T → (T : ℝ≥0∞) < (X ω).life →
      Disjoint (tsupport (φ : ℂ → ℝ)) ((X ω).toDrive.hull T) →
      M ω φ = ∫ z, activeMean k w (X ω) T z * φ z := by
  have hE := ev_of_coupling hC
  set K := tsupport (φ : ℂ → ℝ) with hK
  have hKc : IsCompact K := φ.hasCompactSupport.isCompact
  have hKH : K ⊆ QuantumZipper.H := φ.tsupport_subset
  obtain ⟨Tk, hT, hTl⟩ := exists_guard_levels hE hk hw
  have hfin : ∀ ω, σ ω ≠ ⊤ := fun ω => ne_top_of_le_ne_top ENNReal.coe_ne_top (hσT ω)
  let S : ℕ → Ω → ℝ≥0 := fun j ω => min (Tk j K ω) (σ ω).toNNReal
  have hSe : ∀ j, N2_2Integrand.stopE (S j) =
      fun ω => min (N2_2Integrand.stopE (Tk j K) ω) (σ ω) := by
    intro j
    funext ω
    show ((min (Tk j K ω) (σ ω).toNNReal : ℝ≥0) : ℝ≥0∞) = min (Tk j K ω : ℝ≥0∞) (σ ω)
    rw [ENNReal.coe_min, ENNReal.coe_toNNReal (hfin ω)]
  have hSs : ∀ j, IsStoppingTime (filt F P) (N2_2Integrand.stopE (S j)) := fun j => by
    rw [hSe j]
    exact (hT j K hKc hKH).1.min hσ
  have hS : ∀ j, Guard P F w X B K (S j) := fun j =>
    (hT j K hKc hKH).inf hKH hE (hSs j) (Eventually.of_forall fun ω => min_le_left _ _)
  have hcm : ∀ᵐ ω ∂P, ∀ j, cmT k w X (S j) φ ω = meanD w k φ - ilimF hC (hSs j) φ ω := by
    refine ae_all_iff.2 fun j => ?_
    obtain ⟨G, δ, R, N, hp⟩ := (hS j).isProt hE (ψ := φ) Subset.rfl
    exact hp.cmT_eq hC hk
  have hil : ∀ᵐ ω ∂P, ∀ j, N2_2Integrand.stopE (S j) ω = σ ω →
      ilimF hC (hSs j) φ ω = ilimF hC hσ φ ω :=
    ae_all_iff.2 fun j => ilimF_eq_of_eq hC (hSs j) hσ φ
  filter_upwards [hTl, hcm, hil, hM φ, hfg] with ω hex h1 h2 h3 hg hσω hlife hdis
  obtain ⟨n, hn⟩ := hex T hlife K hKc hKH hdis
  have hTS : S n ω = T := by
    show min (Tk n K ω) (σ ω).toNNReal = T
    rw [hσω, ENNReal.toNNReal_coe]
    exact min_eq_right (hn n le_rfl K Subset.rfl)
  have h4 : N2_2Integrand.stopE (S n) ω = σ ω := by
    show ((S n ω : ℝ≥0) : ℝ≥0∞) = σ ω
    rw [hTS, hσω]
  have h5 := Lib.N11_1FinRec.cmT_eq (k := k) (w := w) (X := X) (T := S n) (φ := φ) (ω := ω)
    hg.1.1 (by rw [hTS]; exact hdis)
  rw [hTS] at h5
  rw [h3, ← h2 n h4, ← h1 n, h5]

/-- **The mean at a bounded stop is the explicit mean off the hull.** -/
theorem stage_active (hk : 0 < k) (hw : w.ready) (hC : SignedCoupling k w P F X B h)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated)
    (σ : Ω → ℝ≥0∞) (hσ : IsStoppingTime (filt F P) σ) (T : ℝ≥0) (hσT : ∀ ω, σ ω ≤ T)
    (M : Ω → HField)
    (hM : ∀ φ : HTest, (fun ω => M ω φ) =ᵐ[P] fun ω => meanD w k φ - ilimF hC hσ φ ω) :
    ∀ᵐ ω ∂P, σ ω = T → (T : ℝ≥0∞) < (X ω).life → ∀ ψ : HTest,
      tsupport (ψ : ℂ → ℝ) ⊆ QuantumZipper.H \ (X ω).toDrive.hull T →
      M ω ψ = ∫ z, activeMean k w (X ω) T z * ψ z := by
  have hall : ∀ᵐ ω ∂P, ∀ i : TestIdx hWin, σ ω = T → (T : ℝ≥0∞) < (X ω).life →
      Disjoint (tsupport (testFam i : ℂ → ℝ)) ((X ω).toDrive.hull T) →
      M ω (testFam i) = ∫ z, activeMean k w (X ω) T z * testFam i z :=
    ae_all_iff.2 fun i => stage_active_test hk hw hC hfg σ hσ T hσT M hM (testFam i)
  filter_upwards [hall, hfg] with ω ha hg hσω hlife ψ hψ
  have hWc : Continuous (X ω).toDrive.realDriver := hg.1.1.comp continuous_real_toNNReal
  have hDo : IsOpen (QuantumZipper.H \ (X ω).toDrive.hull T) :=
    QuantumZipper.FwdHolo.isOpen_compl_fwdHull hWc T.coe_nonneg
  let D : Window := ⟨QuantumZipper.H \ (X ω).toDrive.hull T, hDo⟩
  have hDH : (D : Set ℂ) ⊆ QuantumZipper.H := sdiff_subset
  set u : ℂ → ℝ := activeMean k w (X ω) T with hu
  have hmean : ContinuousOn (((X ω).reword w T).mean k) QuantumZipper.H := fun z hz =>
    (((Lib.N2_2Integrand.mean_ext ((X ω).reword w T) k).1 z hz).1.continuousAt).continuousWithinAt
  have huc : ContinuousOn u (D : Set ℂ) :=
    LocalExt.continuousOn_couplingMean_alive hWc T.coe_nonneg hmean
  have hul : LocallyIntegrableOn u (D : Set ℂ) := huc.locallyIntegrableOn hDo.measurableSet
  obtain ⟨Q, hQs, hQ, -, hQv⟩ := Lib.N4_6FieldCompose.pullAdd_rule (U := hWin) (V := D)
    (f := fun z => z) (b := fun _ => (0 : ℝ)) differentiableOn_id
    (fun _ _ _ _ h => h) (fun z hz => hDH hz) continuousOn_const
  have hQe : ∀ (φ : Test D) (ψ : HTest), (∀ z, ψ z = φ z) → Q φ = ψ := by
    intro φ ψ he
    ext z
    by_cases hz : z ∈ (D : Set ℂ)
    · have h1 := hQv φ z hz
      have h2 : deriv (fun z : ℂ => z) z = 1 := deriv_id z
      rw [h2, norm_one, one_pow, mul_one] at h1
      rw [h1, he]
    · have h1 : Q φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (by
        obtain ⟨y, hy, rfl⟩ := hQs φ h
        exact hy)
      have h2 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
      rw [h1, he, h2]
  have hpull : ∀ (φ : Test D) (ψ : HTest), (∀ z, ψ z = φ z) →
      pullAdd D (fun z => z) (fun _ => (0 : ℝ)) (M ω) φ = M ω ψ := by
    intro φ ψ he
    rw [hQ, hQe φ ψ he]
    simp
  let R : Fld D := pullAdd D (fun z => z) (fun _ => (0 : ℝ)) (M ω) - regular D u
  have hreg : ∀ φ : Test D, regular D u φ = ∫ z, u z * φ z :=
    fun φ => Lib.N25_2.regular_apply hul φ
  have hR : ∀ i : TestIdx D, R (testFam i) = 0 := by
    intro i
    let j : TestIdx hWin := (⟨i.1.1, i.1.2.trans hDH⟩, i.2.1, i.2.2)
    have he : ∀ z, (testFam j) z = (testFam i) z := fun _ => rfl
    have hsub : tsupport (testFam j : ℂ → ℝ) ⊆ (D : Set ℂ) :=
      (tsupport_testFam_subset i).trans i.1.2
    have h1 := ha j hσω hlife (Set.disjoint_left.2 fun z hz => (hsub hz).2)
    show pullAdd D (fun z => z) (fun _ => (0 : ℝ)) (M ω) (testFam i) - regular D u (testFam i) = 0
    rw [hpull _ _ he, hreg, h1, sub_eq_zero]
    rfl
  have h0 := eq_zero_off_of_testFam (T := R) (A := ∅) (by simp) (fun i _ => hR i)
  let ψ' : Test D := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψ⟩
  have h1 : R ψ' = 0 := h0 ψ' (by simp)
  have h2 : pullAdd D (fun z => z) (fun _ => (0 : ℝ)) (M ω) ψ' - regular D u ψ' = 0 := h1
  rw [hpull ψ' ψ (fun _ => rfl), hreg, sub_eq_zero] at h2
  exact h2

end IGBlueprint.PrintedIV.Segment
