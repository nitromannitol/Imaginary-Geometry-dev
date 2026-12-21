import IGBlueprint.Lib.N3_2HistoryCurve
import IGBlueprint.Lib.N3_2BankCut
import InteractingSLE.Spec.Restart.DomainMarkovS2

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Supp9B Sec6
open InteractingSLE.Restart.DomainMarkov

/-- The complete holder is Borel-readable in any retained history which
has explored that holder to infinity. -/
def holderChordRead {Ω : Type} {n : ℕ} (G : (ℚ≥0→ℂ)→Curve)
    (R : Fin n→Ω→ℝ≥0→ℂ) (τ : Fin n→Ω→ℝ≥0∞) (i : Fin n) (ω : Ω) : Curve :=
  G (histOf (pathCoord (R i ω)) (τ i ω)).2

theorem measurable_holderChordRead {Ω : Type} {n : ℕ} {G : (ℚ≥0→ℂ)→Curve} (hG : Measurable G)
    (R : Fin n→Ω→ℝ≥0→ℂ) (τ : Fin n→Ω→ℝ≥0∞) (i : Fin n) :
    Measurable[stoppedHistSigma R τ] (holderChordRead G R τ i) := by
  have hY := comap_measurable (m := (inferInstance : MeasurableSpace (Fin n→Hist)))
    (fun ω j=>histOf (pathCoord (R j ω)) (τ j ω))
  exact hG.comp (measurable_snd.comp ((measurable_pi_apply i).comp hY))

theorem holderChordRead_eq {Ω : Type} {n : ℕ} {G : (ℚ≥0→ℂ)→Curve}
    (hG : ∀ (R : ℝ≥0→ℂ) (hR : IsProperCurve R),G (pathCoord R)=completedTrace R ⊤)
    {R : Fin n→Ω→ℝ≥0→ℂ} {τ : Fin n→Ω→ℝ≥0∞} {i : Fin n} {ω : Ω}
    (hτ : τ i ω=⊤) (hR : IsProperCurve (R i ω)) :
    holderChordRead G R τ i ω=completedTrace (R i ω) ⊤ := by
  simp only [holderChordRead,hτ,histOf,stopCoord_top,hG _ hR]

/-- The actual sequential cut rule explores the holder completely, then
the neighboring line to the physical stop selected by the bank chart. -/
theorem later_bankCutStop_eq {Ω : Type} (G : (ℚ≥0→ℂ)→Curve) (s : Side) (x q : ℝ)
    (R : Fin 2→Ω→ℝ≥0→ℂ) (ω : Ω) :
    laterLine ⊤ (bankCutStop G s x q) R 0 ω=⊤ ∧
      laterLine ⊤ (bankCutStop G s x q) R 1 ω=
        bankCutStop G s x q (fun i=>if i=0 then (⊤,pathCoord (R 0 ω)) else (0,0)) (pathCoord (R 1 ω)) := by
  refine ⟨laterLine_zero _ _ _ _,?_⟩
  rw [laterLine_one]
  congr 1
  funext i
  fin_cases i <;> simp [histOf,stopCoord_top]

/-- The actual explored set is the complete holder together with the
neighbor prefix. This is the set used by history-marked locality. -/
theorem explored_laterLine_eq {Ω : Type} (S : (Fin 2→Hist)→(ℚ≥0→ℂ)→ℝ≥0∞)
    (R : Fin 2→Ω→ℝ≥0→ℂ) (ω : Ω) :
    explored R (laterLine ⊤ S R) ω=
      (range (R 0 ω)∪R 1 ω '' {t : ℝ≥0 | (t:ℝ≥0∞)≤laterLine ⊤ S R 1 ω})∩QuantumZipper.H := by
  unfold explored
  ext z
  simp only [mem_inter_iff,mem_iUnion,mem_union]
  constructor
  · rintro ⟨⟨i,hi⟩,hz⟩
    refine ⟨?_,hz⟩
    fin_cases i
    · obtain ⟨t,_,rfl⟩ := hi
      exact Or.inl ⟨t,rfl⟩
    · exact Or.inr hi
  · rintro ⟨h|h,hz⟩
    · obtain ⟨t,rfl⟩ := h
      exact ⟨⟨0,⟨t,by rw [laterLine_zero]; exact (le_top : (t:ℝ≥0∞)≤⊤),rfl⟩⟩,hz⟩
    · exact ⟨⟨1,h⟩,hz⟩

/-- The full holder alone is the physical finite trace of the observed
chord. The second curve is only sampled at its real initial point. -/
theorem explored_holder_only {Ω : Type} (R : Fin 2→Ω→ℝ≥0→ℂ) (ω : Ω)
    (hR : IsProperCurve (R 0 ω)) (hstart : (R 1 ω 0).im=0) :
    explored R (laterLine ⊤ (fun _ _=>0) R) ω=
      (completedTrace (R 0 ω) ⊤).finiteTrace∩QuantumZipper.H := by
  rw [explored_laterLine_eq, laterLine_const, completedTrace_eq_properChord hR,N15_1.chordOf_finiteTrace]
  have hset : {t : ℝ≥0 | (t:ℝ≥0∞)≤(![⊤,0] : Fin 2→ℝ≥0∞) 1}={0} := by
    ext t; simp
  rw [hset,image_singleton]
  ext z
  simp only [mem_inter_iff,mem_union,mem_singleton_iff]
  constructor
  · rintro ⟨h|rfl,hh⟩
    · exact ⟨h,hh⟩
    · exact False.elim (by change 0<(R 1 ω 0).im at hh; rw [hstart] at hh; exact lt_irrefl _ hh)
  · exact fun ⟨h,hh⟩=>⟨Or.inl h,hh⟩

end IGBlueprint.Lib.N3_2
