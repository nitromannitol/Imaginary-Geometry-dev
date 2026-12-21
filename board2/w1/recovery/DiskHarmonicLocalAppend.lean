
open TopologicalSpace LQGMetric QuantumZipper MarkovZB MarkovHarm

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
  have hφ : (φ : ℂ → ℝ)∈zeroSpace D := ⟨φ.contDiff,φ.hasCompactSupport,by simpa [points_diskWin] using φ.tsupport_subset⟩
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
