import IGBlueprint.Lib.N21_1PartsEnd
import IGBlueprint.Lib.N21_1PartsStop
import IGBlueprint.Lib.N21_1DiskKilledKernel
import IGBlueprint.Lib.N21_1PairMarkov

/-!
# Node 21.1 from seven facts

`n21_1_of_parts` has exactly the type of the frozen `IGBlueprint.n21_1` (with the body of
`DiskKernels` copied as `DiskKernelsBody`, since the frozen definition lives in the statement file
of the node). Its hypotheses are the seven facts of `N21_1PartsDefs`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Parts

open IGBlueprint.Lib.N21_1Pair

/-- The joint law with the terminal characters gives both marginal clauses. -/
theorem DiskTerminal.coupling {q b C : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered)
    (hk : ¬a.killed) {P : Measure DiskPair} (hP : DiskTerminal q b C a P) :
    Coupling P (radial q (b/Real.sqrt q) a) (gffLaw dWin (a.harmonic q C)) ∧
      GFF P (fun x => a.absolute q b x.2) (a.harmonic q C + insertion (a.strength q) b) := by
  obtain ⟨P₀, F, X, J, hs, hL, hc, hJ, hG, hEval, hcoup, habs⟩ :=
    exists_diskGaussJoint_live (b := b) (C := C) hq ha hk
  have hQ := diskGaussJoint_terminal hq ha hs hL hc continuous_codeNoise (C := C)
    (fun φ => (hJ φ).1) (fun φ => (hJ φ).2.2) hG hEval
  rw [hQ.unique hq ha hP] at hcoup habs
  exact ⟨hcoup, habs⟩

/-- **Node 21.1 from the seven facts still missing.** -/
theorem n21_1_of_parts (q b C : ℝ) (hq : 0 < q)
    (h₁ : RadialKernelBorel q (b/Real.sqrt q))
    (h₂ : MeanPathExists q b C)
    (h₃ : SurvivorMean q b C)
    (h₄ : SurvivorMean q b C → SealedMeans q b C)
    (h₅ : ShiftLemma)
    (h₆ : ShiftLemma → RestartMean q b C)
    (h₇ : RestartMean q b C → RestartCore q b C) :
    (∀ a : CircleWord, a.ordered →
      let μ := b/Real.sqrt q
      a.boundary q C ∧ (∃! ν, RadialLaw q μ a ν) ∧
      RadialStrong q μ a ∧ RadialMarkov q μ a ∧
      ∀ᵐ r ∂radial q μ a, r.valid ∧ (r.life = 0 ↔ a.killed)) ∧
    ∃ L, DiskKernelsBody q b C L := by
  refine ⟨radial_clauses_all q b C hq, ?_⟩
  have hex (a : CircleWord) : ∃ P, a.ordered → ¬a.killed → DiskTerminal q b C a P := by
    by_cases h : a.ordered ∧ ¬a.killed
    · obtain ⟨P, hP⟩ := exists_diskTerminal (b := b) (C := C) hq h.1 h.2
      exact ⟨P, fun _ _ => hP⟩
    · exact ⟨0, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose T hT using hex
  obtain ⟨T', hT', hTe⟩ := exists_disk_kernel hq h₁ hT
  let L (a : CircleWord) : Measure DiskPair := if a.killed then killedDiskFiber a q C else T a
  let L₀ (a : CircleWord) : Measure DiskPair := if a.killed then killedDiskFiber a q C else T' a
  have hL₀ : Measurable L₀ := Measurable.ite measurableSet_killed (measurable_killedDiskFiber q C) hT'
  have hLe (a : CircleWord) (ha : a.ordered) : L₀ a = L a := by
    by_cases hk : a.killed
    · simp only [L₀, L, ite_eq_left hk]
    · simp only [L₀, L, ite_eq_right hk, hTe a ha hk]
  have hLt (a : CircleWord) (ha : a.ordered) (hk : ¬a.killed) : DiskTerminal q b C a (L a) := by
    simp only [L, ite_eq_right hk]
    exact hT a ha hk
  refine ⟨L, ⟨⟨L₀, hL₀, fun a ha => hLe a ha⟩, fun a ha => ?_⟩, fun a ha => ?_⟩
  · by_cases hk : a.killed
    · simp only [L, ite_eq_left hk]
      exact (killedDiskFiber_probKernelOn q C).2 a ⟨ha, hk⟩
    · exact (hLt a ha hk).isProbabilityMeasure hq ha
  · by_cases hk : a.killed
    · have e : L a = killedDiskFiber a q C := by simp only [L, ite_eq_left hk]
      dsimp only
      rw [e]
      exact ⟨killedDiskFiber_coupling hq ha hk, killedDiskFiber_absolute a q b C,
        killedDiskFiber_stops hq ha hk L⟩
    · have hP := hLt a ha hk
      obtain ⟨M, hM⟩ := h₂ a ha hk
      obtain ⟨N, hN⟩ := exists_endMean (b := b) (C := C) hq ha hk
      have hS := h₄ h₃ a ha hk M hM
      refine ⟨(hP.coupling hq ha hk).1, (hP.coupling hq ha hk).2, M, hS, fun τ hτ => ?_⟩
      have hgm := green_mart_of_meanPath hq ha hk hP hM hτ
      obtain ⟨hh, hchar⟩ := h₇ (h₆ h₅) a ha hk (L a) hP M hM hS N hN τ hτ
      refine ⟨hgm.1, hgm.2, given_restart hq ha hk hP hLt hL₀ hLe hτ hh fun φ => ?_⟩
      obtain ⟨J, hJ⟩ := exists_cutRead hq h₁ ha hk hτ φ
      exact ⟨J, hJ.1, hJ.2, hchar φ J hJ⟩

end IGBlueprint.Lib.N21_1Parts
