import IGBlueprint.Lib.N4_1RecordImageLocalPath
import IGBlueprint.Lib.N4_1RecordImageControlReads
import IGBlueprint.Lib.N4_1RecordSampledImage
import IGBlueprint.Lib.N4_1PrefixWordPath
import IGBlueprint.Lib.N4_1ClosedHorizonStage
import IGBlueprint.Lib.N4_1ContinuedTrace
import InteractingSLE.Spec.Sec2.Assembly2Stage
import InteractingSLE.Spec.Sec2.T24BrFiltration
import IGBlueprint.Lib.N4_1AmbientPrefixStage

/-! The measurable frozen image prefix supplies a valid stage on the
exceptional null event of the continued reference evolution. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage Zhan.Retarget InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N4_1
open Sec2 Sec2.Assembly2

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}
  {w : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}

set_option maxHeartbeats 1500000 in
theorem ambient_record_prefix_version (hw : Adapted F w) (hc : ∀ ω, Continuous (w · ω))
    (h0 : ∀ ω, w 0 ω=0) (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0)))
    {a l r : ℝ} (ha : 0<a) (hl : l<0) (hr : 0<r) (hra : r<a)
    {K C : Set ℂ} (hK : IsHPHull K) (hC : IsCompact C) (hCH : C⊆Hbar)
    (hfillC : fillH C⊆C) (hCU : C⊆targetChartDomain a l r K)
    (hclear : ∀ y∈Icc (Sec7.targetChangeReal a l) (Sec7.targetChangeReal a r), (y:ℂ)∉closure K)
    (p : ∀ ω, ProtectedChartGeometry (fun t : ℝ => w t.toNNReal ω) (σ ω) a l r K (mapOut K))
    {η : Ω → ℝ≥0 → ℂ} (hη : ∀ ω, IsGeneratingTrace (w · ω) (σ ω) (η ω))
    (htrace : ∀ ω t, t∈Icc 0 (σ ω) → η ω t∈C)
    (q : ℝ) (word : Word) {nL nR : ℕ}
    (hL : nL≤word.left.length) (hR : nR≤word.right.length)
    (hXL : ∀ i : Fin nL, word.xL (Fin.castLE hL i)∈Icc l 0)
    (hXR : ∀ i : Fin nR, word.xR (Fin.castLE hR i)∈Icc 0 r)
    (hLo : ∀ i, i∉range (Fin.castLEEmb hL) → word.xL i≤l)
    (hRo : ∀ i, i∉range (Fin.castLEEmb hR) → r≤word.xR i)
    (I : ℝ≥0 → Ω → ℝ) (hI : ∀ t ω, I t ω=recordImageClock a K (w · ω) (min t (σ ω)))
    (hτ : ∀ u, IsStoppingTime F (invClock (extendedRecordClock I σ) u))
    (hm : ∀ u v, u≤v→∀ ω, invClock (extendedRecordClock I σ) u ω ≤ invClock (extendedRecordClock I σ) v ω)
    (hSstop : IsStoppingTime (Zhan.Retarget.timeChangeFilt F hτ hm)
      (fun ω => ((I (σ ω) ω).toNNReal:WithTop ℝ≥0)))
    (hSpos : ∀ ω, 0<I (σ ω) ω)
    (hInv : ∀ ω u, I (invClockT (extendedRecordClock I σ) u ω) ω=min (u:ℝ) (I (σ ω) ω))
    (hSample : ∀ Y : ℝ≥0 → Ω → ℝ, StoppedScalarRead F σ Y →
      Adapted (Zhan.Retarget.timeChangeFilt F hτ hm) (fun u ω => Y (invClockT (extendedRecordClock I σ) u ω) ω) ∧
      ∀ ω, Continuous (fun u => Y (invClockT (extendedRecordClock I σ) u ω) ω)) :
    let u := prefixWord word hL hR (initialRealChart a (mapOut K))
    let S := fun ω => (I (σ ω) ω).toNNReal
    ∃ Y : Ω → Stage, Measurable Y ∧ ∀ ω, (Y ω).generated ∧ (Y ω).toDrive.frozen u ∧
      (Y ω).W 0=0 ∧ (Y ω).life=S ω ∧
      (∀ t≤S ω, (Y ω).W t=(p ω).U t-(p ω).U 0 ∧
          (∀ i : Fin u.left.length, (Y ω).toDrive.left u i t=
            chartImageForces (σ ω) ((p ω).s ∘ (p ω).C)
              (fun z => canonicalChart a K (w · ω) z.toNNReal)
              (fun z => retainedRecordForces word.xL word.xR (Fin.castLEEmb hL) (Fin.castLEEmb hR) (w · ω) z.toNNReal)
              t (.inl (Fin.cast (prefixWord_left_length (w:=word) (hL:=hL) (hR:=hR) (g:=initialRealChart a (mapOut K))) i))-(p ω).U 0) ∧
          (∀ i : Fin u.right.length, (Y ω).toDrive.right u i t=
            chartImageForces (σ ω) ((p ω).s ∘ (p ω).C)
              (fun z => canonicalChart a K (w · ω) z.toNNReal)
              (fun z => retainedRecordForces word.xL word.xR (Fin.castLEEmb hL) (Fin.castLEEmb hR) (w · ω) z.toNNReal)
              t (.inr (Fin.cast (prefixWord_right_length (w:=word) (hL:=hL) (hR:=hR) (g:=initialRealChart a (mapOut K))) i))-(p ω).U 0)) := by
  intro u S
  let eL := Fin.castLEEmb hL
  let eR := Fin.castLEEmb hR
  let g := initialRealChart a (mapOut K)
  let U := fun t ω => recordImageValue a K (w · ω) (min t (σ ω))
  let V := fun i t ω => recordImageMark a K word.xL word.xR eL eR (w · ω) (min t (σ ω)) i
  let c := recordImageValue a K (fun _ => 0) 0
  let J := extendedRecordClock I σ
  let Lcast := Fin.cast (prefixWord_left_length (w:=word) (hL:=hL) (hR:=hR) (g:=g))
  let Rcast := Fin.cast (prefixWord_right_length (w:=word) (hL:=hL) (hR:=hR) (g:=g))
  let W' := fun t ω => U (invClockT J t ω) ω-c
  let VL := fun (i : Fin u.left.length) t ω => V (.inl (Lcast i)) (invClockT J t ω) ω-c
  let VR := fun (i : Fin u.right.length) t ω => V (.inr (Rcast i)) (invClockT J t ω) ω-c
  let F' := Zhan.Retarget.timeChangeFilt F hτ hm
  have hφ := ConformalImage.isMapOut_mapOut hK
  obtain ⟨hU,hV⟩ := record_image_control_reads hw hc h0 hσ ha hl hr hra hK hφ p q word.xL word.ρL word.xR word.ρR eL eR
    hXL hXR hLo hRo
  obtain ⟨hUa,hUc⟩ := hSample U hU
  have hVa (i : Fin nL ⊕ Fin nR) := hSample (V i) (hV i)
  have hWa : Adapted F' W' := fun t => (hUa t).sub_const c
  have hLa (i : Fin u.left.length) : Adapted F' (VL i) :=
    fun t => ((hVa (.inl (Lcast i))).1 t).sub_const c
  have hRa (i : Fin u.right.length) : Adapted F' (VR i) :=
    fun t => ((hVa (.inr (Rcast i))).1 t).sub_const c
  have hWc (ω : Ω) : Continuous (W' · ω) := (hUc ω).sub continuous_const
  have hLc (i : Fin u.left.length) (ω : Ω) : Continuous (VL i · ω) := ((hVa (.inl (Lcast i))).2 ω).sub continuous_const
  have hRc (i : Fin u.right.length) (ω : Ω) : Continuous (VR i · ω) := ((hVa (.inr (Rcast i))).2 ω).sub continuous_const
  have hS : IsStoppingTime F' (fun ω => (S ω:WithTop ℝ≥0)) := hSstop
  have hSp (ω : Ω) : 0<S ω := Real.toNNReal_pos.2 (hSpos ω)
  have hI' : I=(fun t ω => recordImageClock a K (w · ω) (min t (σ ω))) := funext fun t => funext (hI t)
  have hInv' := hInv
  rw [hI'] at hInv'
  have hRead := record_sampled_image_eq hc h0 hl hr hra hK hφ p word.xL word.xR eL eR hInv'
  have hRead' (ω : Ω) := hRead ω
  have hSc (ω : Ω) : S ω=((p ω).s ((p ω).C (σ ω))).toNNReal := by
    simpa only [S,hI'] using (hRead' ω).1
  have hcent (ω : Ω) : c=(p ω).U 0 := (hRead' ω).2.2.1
  let A (ω : Ω) := chartImageForces (σ ω) ((p ω).s ∘ (p ω).C)
    (fun t => canonicalChart a K (w · ω) t.toNNReal)
    (fun t => retainedRecordForces word.xL word.xR eL eR (w · ω) t.toNNReal)
  have hWe (ω : Ω) (t : ℝ≥0) (ht : t≤S ω) : W' t ω=(p ω).U t-(p ω).U 0 := by
    have h : U (invClockT J t ω) ω=(p ω).U t := by
      simpa only [U,J,hI'] using ((hRead' ω).2.2.2 t (by simpa only [S,hI'] using ht)).1
    change U (invClockT J t ω) ω-c=_
    rw [h,hcent ω]
  have hLe (ω : Ω) (t : ℝ≥0) (ht : t≤S ω) (i : Fin u.left.length) :
      VL i t ω=A ω t (.inl (Lcast i))-(p ω).U 0 := by
    have h : V (.inl (Lcast i)) (invClockT J t ω) ω=A ω t (.inl (Lcast i)) := by
      simpa only [V,J,hI',A] using ((hRead' ω).2.2.2 t (by simpa only [S,hI'] using ht)).2 (.inl (Lcast i))
    change V (.inl (Lcast i)) (invClockT J t ω) ω-c=_
    rw [h,hcent ω]
  have hRe (ω : Ω) (t : ℝ≥0) (ht : t≤S ω) (i : Fin u.right.length) :
      VR i t ω=A ω t (.inr (Rcast i))-(p ω).U 0 := by
    have h : V (.inr (Rcast i)) (invClockT J t ω) ω=A ω t (.inr (Rcast i)) := by
      simpa only [V,J,hI',A] using ((hRead' ω).2.2.2 t (by simpa only [S,hI'] using ht)).2 (.inr (Rcast i))
    change V (.inr (Rcast i)) (invClockT J t ω) ω-c=_
    rw [h,hcent ω]

  have hW0' (ω : Ω) : W' 0 ω=0 := by rw [hWe ω 0 bot_le,NNReal.coe_zero,sub_self]
  have hgen (ω : Ω) : ∃ ζ, IsGeneratingTrace (W' · ω) (S ω) ζ := by
    let s := fun t : ℝ≥0 => ((p ω).s ((p ω).C t)).toNNReal
    have h := (p ω).image_trace ((hc ω).comp continuous_real_toNNReal)
      (by simpa only [Function.comp_apply,Real.toNNReal_zero] using h0 ω)
      hl hr hra hK hC hCH hfillC hCU hclear
      (by simpa only [Function.comp_apply,Real.toNNReal_coe] using hη ω) (htrace ω)
    refine ⟨targetInitialChart a (mapOut K) ∘ η ω ∘ clockInverse s (σ ω),?_⟩
    change IsGeneratingTrace (fun t : ℝ≥0 => (p ω).U t-(p ω).U 0)
      (((p ω).s ((p ω).C (σ ω))).toNNReal:ℝ≥0∞)
      (targetInitialChart a (mapOut K) ∘ η ω ∘ clockInverse s (σ ω)) at h
    rw [← hSc ω] at h
    exact Sec7.IsGeneratingTrace.congr_lt h (fun t ht => hWe ω t (ENNReal.coe_lt_coe.1 ht).le)
  obtain ⟨Y,hYm,hY⟩ := ambient_prefix_stage (v:=u)
    (ENNReal.measurable_toNNReal.comp hS.measurable')
    hSp (fun t => (hWa t).mono (F'.le t) le_rfl) hWc hW0'
    (fun i t => (hLa i t).mono (F'.le t) le_rfl) hLc
    (fun i t => (hRa i t).mono (F'.le t) le_rfl) hRc hgen
  refine ⟨Y,hYm,fun ω => ?_⟩
  obtain ⟨hy,hf,hlife,hread⟩ := hY ω
  refine ⟨hy,hf,(hread 0 bot_le).1.trans (hW0' ω),hlife,fun t ht => ?_⟩
  obtain ⟨hW,hL,hR⟩ := hread t ht
  exact ⟨hW.trans (hWe ω t ht),fun i => (hL i).trans (hLe ω t ht i),
    fun j => (hR j).trans (hRe ω t ht j)⟩

end IGBlueprint.Lib.N4_1
