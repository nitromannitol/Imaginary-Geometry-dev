import IGBlueprint.Lib.N29_4RemoveEnds
import InteractingSLE.Spec.Sec2.Assembly3Cont
import InteractingSLE.Spec.Sec2.T26PvCore

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Sec2 InteractingSLE.Ito
open InteractingSLE.Sec7.PocketTraversal InteractingSLE.Sec7.PhaseSelFull
open InteractingSLE.Sec2.T26Pv InteractingSLE.Restart.StoppedK2
open InteractingSLE.Sec2.Assembly2 InteractingSLE.Sec2.Assembly3

/-- Patch a stopping time on its zero event to obtain an everywhere
positive stopping time. The patch agrees almost surely when the original
stop is almost surely positive. -/
theorem positive_stop_patch {Ω : Type*} {mΩ : MeasurableSpace Ω} {G : Filtration ℝ≥0 mΩ}
    {C : Ω → ℝ≥0} (hC : IsStoppingTime G (fun x => (C x : WithTop ℝ≥0))) :
    IsStoppingTime G (fun x => ((if C x = 0 then 1 else C x : ℝ≥0) : WithTop ℝ≥0)) := by
  have h0 : MeasurableSet[G 0] {x | C x = 0} := by
    convert hC 0 using 1
    ext x
    change C x = 0 ↔ (C x : WithTop ℝ≥0) ≤ (↑(0 : ℝ≥0) : WithTop ℝ≥0)
    rw [WithTop.coe_le_coe]
    simp
  intro t
  have h0t := G.mono (zero_le (a := t)) _ h0
  have hCt := hC t
  by_cases ht : (1 : ℝ≥0) ≤ t
  · convert h0t.union (hCt.diff h0t) using 1
    ext x
    by_cases hx : C x = 0 <;> simp [hx,ht]
    change (↑(1 : ℝ≥0) : WithTop ℝ≥0) ≤ ↑t
    exact WithTop.coe_le_coe.2 ht
  · convert hCt.diff h0t using 1
    ext x
    by_cases hx : C x = 0 <;> simp [hx,ht]
    change ¬ (↑(1 : ℝ≥0) : WithTop ℝ≥0) ≤ ↑t
    exact fun hh => ht (WithTop.coe_le_coe.1 hh)

/-- A positive ordinary sampled window extends on its Brownian product
space to an integrated evolution of the original word. -/
theorem ordinary_continue {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Filtration ℝ≥0 mΩ} {q : ℝ} (hq : 0 < q)
    {w : Word} (hw : w.legal) {W : ℝ≥0 → Ω → ℝ} {C : Ω → ℝ≥0}
    (hWc : ∀ x, Continuous (W · x)) (hWa : StronglyAdapted G W)
    (hC : IsStoppingTime G (fun x => (C x : WithTop ℝ≥0))) (hC0 : ∀ᵐ x ∂P, 0 < C x)
    {P₀ : Measure (ℕ → ℝ)} [IsProbabilityMeasure P₀]
    {𝓦 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → ℝ))} {B : ℝ≥0 → Ω × (ℕ → ℝ) → ℝ}
    (hEv : IsRandomWordEvolutionUpTo q (P.prod P₀) ((G 0).comap Prod.fst) (Prod.fst ⁻¹' univ)
      (fun _ => augX w .left) (fun _ => augX w .right) (augRho w .left 0) (augRho w .right 0)
      (WholeField.prodFiltration G 𝓦) (fun t p => W t p.1)
      (fun i t p => geomLW W (fun _ => augX w .left) i t p.1)
      (fun j t p => geomRW W (fun _ => augX w .right) j t p.1)
      B (fun p => (C p.1 : ℝ≥0∞)))
    (hBc : ∀ p, Continuous (B · p))
    (hthreshold : ∀ᵐ x ∂P, (C x : ℝ≥0∞) < MartChar.thresholdTime (augRho w .left 0) (augRho w .right 0) (W · x)
      (fun i t => geomLW W (fun _ => augX w .left) i t x)
      (fun j t => geomRW W (fun _ => augX w .right) j t x)) :
    ∃ (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω × (ℕ → ℝ))))
      (X : Ω × (ℕ → ℝ) → Drive), Evolves q w (P.prod P₀) F X B ∧
      ∀ᵐ p ∂(P.prod P₀), (C p.1 : ℝ≥0∞) ≤ (X p).life ∧
        ∀ t < C p.1, (X p).W t = W t p.1 := by
  let G' := WholeField.prodFiltration G 𝓦
  let F := usualAugmentation G' (P.prod P₀)
  let L := geomLW W (fun _ => augX w .left)
  let R := geomRW W (fun _ => augX w .right)
  let W' := fun t (p : Ω × (ℕ → ℝ)) => W t p.1
  let VL := fun (i : Fin w.left.length) t (p : Ω × (ℕ → ℝ)) => L i.succ t p.1
  let VR := fun (j : Fin w.right.length) t (p : Ω × (ℕ → ℝ)) => R j.succ t p.1
  let T := fun (p : Ω × (ℕ → ℝ)) => if C p.1 = 0 then 1 else C p.1
  have hT0 : ∀ p, 0 < T p := fun p => by unfold T; split_ifs with h <;> simp_all [pos_iff_ne_zero]
  have hTp : IsStoppingTime G' (fun p => (T p : WithTop ℝ≥0)) :=
    isStoppingTime_fst (𝓦 := 𝓦) (positive_stop_patch hC)
  have hT : IsStoppingTime F (fun p => (T p : WithTop ℝ≥0)) :=
    fun t => le_usualAugmentation G' (P.prod P₀) t _ (hTp t)
  have hWa' : StronglyAdapted G' W' := stronglyAdapted_fst hWa
  have hLa : ∀ i, StronglyAdapted G' (VL i) := fun i => stronglyAdapted_fst
    (stronglyAdapted_geomLW hWa hWc measurable_const i.succ)
  have hRa : ∀ j, StronglyAdapted G' (VR j) := fun j => stronglyAdapted_fst
    (stronglyAdapted_geomRW hWa hWc measurable_const j.succ)
  have hLc : ∀ i p, Continuous (VL i · p) := fun i p => (isForcePath_geomLW hWc _ p.1 i.succ).1
  have hRc : ∀ j p, Continuous (VR j · p) := fun j p => (isForcePath_geomRW hWc _ p.1 j.succ).1
  have hpos : ∀ᵐ p ∂(P.prod P₀), 0 < C p.1 := Measure.quasiMeasurePreserving_fst.ae hC0
  have hTeq : ∀ᵐ p ∂(P.prod P₀), T p = C p.1 := hpos.mono fun p hp => if_neg hp.ne'
  have hpath : ∀ᵐ p ∂(P.prod P₀), IsSLEPathUpTo q w.xL w.xR w.ρL w.ρR (W' · p)
      (fun i t => VL i t p) (fun j t => VR j t p) (B · p) (T p : ℝ≥0∞) := by
    filter_upwards [hEv.2.2.2.2.2.2.2.2,hTeq] with p hp he
    rw [he]
    exact remove_zero_ends (hp (mem_univ _))
  have hth : ∀ᵐ p ∂(P.prod P₀), (C p.1 : ℝ≥0∞) < MartChar.thresholdTime (augRho w .left 0)
      (augRho w .right 0) (W · p.1) (fun i t => L i t p.1) (fun j t => R j t p.1) :=
    Measure.quasiMeasurePreserving_fst.ae hthreshold
  have hgood : ∀ᵐ p ∂(P.prod P₀), GoodWord w.ρL w.ρR (contWord W' VL VR T p) := by
    filter_upwards [hpos,hTeq,hth] with p hp he ht
    have hg := goodWord_of_lt_thresholdTime (augX_ordered hw) hWc hp ht
    unfold contWord
    rw [he]
    exact goodWord_remove_zero_ends hg
  have hh := isIntegratedSLEEvolution_contClosed hq
    (isFilteredBrownianReal_usualAugmentation hEv.2.2.2.2.1) hBc
    (fun t => (hWa' t).measurable.mono (le_usualAugmentation G' (P.prod P₀) t) le_rfl)
    (fun i t => (hLa i t).measurable.mono (le_usualAugmentation G' (P.prod P₀) t) le_rfl)
    (fun j t => (hRa j t).measurable.mono (le_usualAugmentation G' (P.prod P₀) t) le_rfl)
    (fun p => hWc p.1) hLc hRc hpath hT hT0 hgood
  let S := contState q w.ρL w.ρR W' VL VR B T
  let ζ := fun p => (T p : ℝ≥0∞) + contLife q w.ρL w.ρR W' VL VR B T p
  let X : Ω × (ℕ → ℝ) → Drive := fun p => ⟨fun t => (S t p).1,
    fun s i t => match s with
      | .left => if hi : i < w.left.length then (S t p).2.1 ⟨i,hi⟩ else 0
      | .right => if hi : i < w.right.length then (S t p).2.2 ⟨i,hi⟩ else 0, ζ p⟩
  have hleft (t : ℝ≥0) (p : Ω × (ℕ → ℝ)) (i : Fin w.left.length) :
      (X p).left w i t = (S t p).2.1 i := by simp [X,Drive.left,i.isLt]
  have hright (t : ℝ≥0) (p : Ω × (ℕ → ℝ)) (j : Fin w.right.length) :
      (X p).right w j t = (S t p).2.2 j := by simp [X,Drive.right,j.isLt]
  refine ⟨F,X,⟨inferInstance,?_⟩,?_⟩
  · simp only [hleft,hright]
    exact hh
  · filter_upwards [hTeq] with p he
    refine ⟨?_,fun t ht => ?_⟩
    · change (C p.1 : ℝ≥0∞) ≤ ζ p
      rw [←he]
      exact le_add_right le_rfl
    · change (S t p).1 = W t p.1
      unfold S contState
      rw [concatAt_of_lt (by rwa [he] : t < T p)]

end IGBlueprint.Lib.N29_4
