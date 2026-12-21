import IGBlueprint.Lib.N4_1RecordImageReads
import IGBlueprint.Lib.N4_1ImageClockRead
import IGBlueprint.Lib.N4_1ProtectedImageSLE
import IGBlueprint.Lib.N4_1ProtectedChartInitial
import IGBlueprint.Lib.N4_1ClosedSeparation

/-! The actual local image is an SLE for the retained normalized
word, with an admissible closed endpoint and exact threshold transfer. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

variable {nL nR mL mR : ℕ} {w B : ℝ≥0 → ℝ} {T : ℝ≥0}
  {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 1000000 in
theorem ProtectedChartGeometry.record_image_local_path (hw : Continuous w) (hw0 : w 0=0)
    (p : ProtectedChartGeometry (fun u : ℝ => w u.toNNReal) T a l r K φ)
    (hT : 0<T) (hl : l<0) (hr : 0<r) (hra : r<a) (hK : IsHPHull K) (hφ : IsMapOut K φ)
    {q : ℝ} (hq : 0<q) (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR) (heL : Monotone eL) (heR : Monotone eR)
    (hL0 : ∀ i, xL i≤0) (hR0 : ∀ i, 0≤xR i)
    (hxL : ∀ i, xL (eL i)≠a) (hxR : ∀ i, xR (eR i)≠a)
    (hX : ∀ i t, t∈Icc 0 (T:ℝ) → retainedRecordForces xL xR eL eR w t.toNNReal i∈
      Icc (gmap (fun u : ℝ => w u.toNNReal) t l).re (gmap (fun u : ℝ => w u.toNNReal) t r).re)
    (hLo : ∀ t≤T, ∀ i, i∉range eL → w t≠recordLeft (xL i) w t)
    (hRo : ∀ t≤T, ∀ i, i∉range eR → w t≠recordRight (xR i) w t)
    (hfL : ∀ i, ClosedForce (fun u : ℝ => w u.toNNReal)
      (fun u : ℝ => recordLeft (xL i) w u.toNNReal) T)
    (hfR : ∀ j, ClosedForce (fun u : ℝ => w u.toNNReal)
      (fun u : ℝ => recordRight (xR j) w u.toNNReal) T)
    (hord : ∀ t≤T, Antitone (fun i => recordLeft (xL i) w t) ∧
      (∀ i, recordLeft (xL i) w t≤w t) ∧ (∀ j, w t≤recordRight (xR j) w t) ∧
      Monotone (fun j => recordRight (xR j) w t))
    (hthr : ∀ t<T, ¬ForceWord.ThresholdCondition ρL ρR (w t)
      (fun i => recordLeft (xL i) w t) (fun j => recordRight (xR j) w t))
    (hB : ∀ t≤T, B (recordImageClock a K w t).toNNReal=
      recordImageInnovation q a K xL ρL xR ρR eL eR w t) :
    let s := p.s ∘ p.C
    let V := chartImageForces T s (fun u => canonicalChart a K w u.toNNReal)
      (fun u => retainedRecordForces xL xR eL eR w u.toNNReal)
    let S := (s T).toNNReal
    let g := initialRealChart a (mapOut K)
    let Lρ := ρL ∘ eL
    let Rρ := ρR ∘ eR
    let L := fun i => V (S:ℝ) (.inl i)-p.U S
    let R := fun j => V (S:ℝ) (.inr j)-p.U S
    0<S ∧ Sec2.IsSLEPathUpTo q (fun i => g (xL (eL i))) (fun j => g (xR (eR j))) Lρ Rρ
      (fun t : ℝ≥0 => p.U t-p.U 0) (fun i t => V t (.inl i)-p.U 0)
      (fun j t => V t (.inr j)-p.U 0) B (S:ℝ≥0∞) ∧
    (Sec2.Assembly2.GoodWord Lρ Rρ (L,R) ∨ ForceWord.ThresholdCondition Lρ Rρ 0 L R) ∧
    (ForceWord.ThresholdCondition ρL ρR (w T) (fun i => recordLeft (xL i) w T)
      (fun j => recordRight (xR j) w T) ↔ ForceWord.ThresholdCondition Lρ Rρ 0 L R) := by
  intro s V S g Lρ Rρ L R
  let W := fun u : ℝ => w u.toNNReal
  let X := fun u : ℝ => retainedRecordForces xL xR eL eR w u.toNNReal
  let lV := fun (u : ℝ) i => recordLeft (xL i) w u.toNNReal
  let rV := fun (u : ℝ) i => recordRight (xR i) w u.toNNReal
  let b := Sum.elim Lρ Rρ
  have hW : Continuous W := hw.comp continuous_real_toNNReal
  have hW0 : W 0=0 := by simpa [W] using hw0
  have hXc (i : Fin mL ⊕ Fin mR) : Continuous (X · i) := by
    cases i with
    | inl i => exact (recordLeft_continuous hw (xL (eL i))).comp continuous_real_toNNReal
    | inr i => exact (recordRight_continuous hw (xR (eR i))).comp continuous_real_toNNReal
  have hf (i : Fin mL ⊕ Fin mR) : ClosedForce W (X · i) T := by
    cases i with
    | inl i => exact hfL (eL i)
    | inr i => exact hfR (eR i)
  have hle (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) : t.toNNReal≤T := Real.toNNReal_le_iff_le_coe.2 ht.2
  have hleft (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) : Antitone (fun i : Fin mL => X t (.inl i)) :=
    fun i j hij => (hord t.toNNReal (hle t ht)).1 (heL hij)
  have hLW (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) (i : Fin mL) : X t (.inl i)≤W t :=
    (hord t.toNNReal (hle t ht)).2.1 (eL i)
  have hWR (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) (i : Fin mR) : W t≤X t (.inr i) :=
    (hord t.toNNReal (hle t ht)).2.2.1 (eR i)
  have hright (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) : Monotone (fun i : Fin mR => X t (.inr i)) :=
    fun i j hij => (hord t.toNNReal (hle t ht)).2.2.2 (heR hij)
  have hremoteL (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) (i : Fin nL) (hi : i∉range eL) : lV t i≠W t :=
    (hLo t.toNNReal (hle t ht) i hi).symm
  have hremoteR (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) (i : Fin nR) (hi : i∉range eR) : rV t i≠W t :=
    (hRo t.toNNReal (hle t ht) i hi).symm
  have hthr' (t : ℝ) (ht : t∈Ico 0 (T:ℝ)) : ¬ ForceWord.ThresholdCondition ρL ρR (W t) (lV t) (rV t) :=
    hthr t.toNNReal ((Real.toNNReal_lt_iff_lt_coe ht.1).2 ht.2)
  have hB' (t : ℝ≥0) (ht : t≤T) :
      B (p.s (p.C t)).toNNReal =
      ((canonicalChart a K (fun u => W u) t (W t)).re-(canonicalChart a K (fun u => W u) 0 (W 0)).re)/Real.sqrt q -
        chartCompensator q b (fun u => canonicalChart a K (fun v => W v) u.toNNReal) X t := by
    have h := (p.record_image_reads hw hw0 hl hr hra hK hφ xL xR eL eR t ht).1
    rw [show p.s (p.C t)=recordImageClock a K w t from h.symm,hB t ht]
    simp only [recordImageInnovation,recordImageValue,recordImageMark,chartCompensator,b,Lρ,Rρ,
      W,X,Real.toNNReal_coe,Real.toNNReal_zero]
    rw [sub_div]
  have hpath := p.image_sle hW hW0 hl hr hra hK hφ eL eR ρL ρR lV rV
    (X:=X) (fun _ _ => rfl) (fun _ _ => rfl) hXc hX hf hleft hLW hWR hright hremoteL hremoteR hthr' hq hB'
  have hsi := p.image_clock
  have hSpos : 0<S := hsi.2.2.1 ▸ hsi.2.1 ⟨bot_le,bot_le⟩ ⟨bot_le,le_rfl⟩ hT
  have hS : (S:ℝ)=s T := hsi.2.2.2 T ⟨bot_le,le_rfl⟩
  have hs0 : s 0=0 := by change p.s (p.C 0)=0; rw [show p.C 0=0 from clk_zero _,p.szero]
  have hread0 := p.record_image_reads hw hw0 hl hr hra hK hφ xL xR eL eR 0 bot_le
  have hU0 : recordImageValue a K w 0=p.U 0 := by
    have he := hread0.2.1
    change recordImageValue a K w 0=p.U (s (0:ℝ≥0)) at he
    rw [NNReal.coe_zero,hs0] at he
    exact he
  have hmark0 (i : Fin mL ⊕ Fin mR) : recordImageMark a K xL xR eL eR w 0 i=V 0 i := by
    have he := hread0.2.2 i
    change recordImageMark a K xL xR eL eR w 0 i=V (s (0:ℝ≥0)) i at he
    rw [NNReal.coe_zero,hs0] at he
    exact he
  have hinitL : (fun i => V 0 (.inl i)-p.U 0)=(fun i => g (xL (eL i))) := by
    funext i
    rw [←hmark0,←hU0]
    simp only [recordImageMark,retainedRecordForces,Sum.elim_inl,recordImageValue,
      recordLeft_zero hw hw0 (hL0 (eL i)),hw0]
    simpa only [g,W,Real.toNNReal_coe,ofReal_zero] using p.initial_normalized hW hK (hxL i)
  have hinitR : (fun i => V 0 (.inr i)-p.U 0)=(fun i => g (xR (eR i))) := by
    funext i
    rw [←hmark0,←hU0]
    simp only [recordImageMark,retainedRecordForces,Sum.elim_inr,recordImageValue,
      recordRight_zero hw hw0 (hR0 (eR i)),hw0]
    simpa only [g,W,Real.toNNReal_coe,ofReal_zero] using p.initial_normalized hW hK (hxR i)
  have hp' : Sec2.IsSLEPathUpTo q (fun i => g (xL (eL i))) (fun j => g (xR (eR j))) Lρ Rρ
      (fun t : ℝ≥0 => p.U t-p.U 0) (fun i t => V t (.inl i)-p.U 0)
      (fun j t => V t (.inr j)-p.U 0) B (S:ℝ≥0∞) := by
    rw [←hinitL,←hinitR]
    simpa only [W,Real.toNNReal_coe,X,s,V,S,Lρ,Rρ] using hpath
  have hE := (p.image_equation hW hW0 hl hr hra hK hφ hXc hX hf hq b hB').2
  have hO : (∀ u∈Icc 0 (s T), Antitone fun i : Fin mL => V u (.inl i)) ∧
      (∀ u∈Icc 0 (s T), ∀ i : Fin mL, V u (.inl i)≤p.U u) ∧
      (∀ u∈Icc 0 (s T), ∀ i : Fin mR, p.U u≤V u (.inr i)) ∧
      (∀ u∈Icc 0 (s T), Monotone fun i : Fin mR => V u (.inr i)) := by
    simpa only [W,Real.toNNReal_coe,X,s,V] using
      p.image_order hW hW0 hl hr hra hK hφ hX hleft hLW hWR hright
  have hEq (i : Fin mL ⊕ Fin mR) : IntervalIntegrable (fun u => 2/(V u i-p.U u)) volume 0 (s T) ∧
      (∀ u∈Icc 0 (s T), V u i=V 0 i+∫ v in (0:ℝ)..u,2/(V v i-p.U v)) ∧
      ∀ᵐ u : ℝ, u∈Icc 0 (s T) → p.U u≠V u i := by
    simpa only [W,Real.toNNReal_coe,X,s,V] using hE i
  have hf' (i : Fin mL ⊕ Fin mR) : ClosedForce p.U (fun u => V u i) (s T) := by
    obtain ⟨hint,heq,hn⟩ := hEq i
    have hpos : 0<s T := hS ▸ NNReal.coe_pos.2 hSpos
    have hVc : ContinuousOn (fun u => V u i) (Icc 0 (s T)) := by
      have h := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
      rw [uIcc_of_le hpos.le] at h
      exact (continuousOn_const.add h).congr fun u hu => heq u hu
    apply closed_force hpos hVc
      (fun u hu => hint.mono_set (by rw [uIcc_of_le hu.1,uIcc_of_le hpos.le]; exact Icc_subset_Icc_right hu.2.le))
      (fun u hu => heq u (Ico_subset_Icc_self hu)) ?_
      (hn.mono fun u hu hmem => hu (Ioo_subset_Icc_self hmem))
    cases i with
    | inl i => exact Or.inl (fun t ht => hO.2.1 t (Ico_subset_Icc_self ht) i)
    | inr i => exact Or.inr (fun t ht => hO.2.2.1 t (Ico_subset_Icc_self ht) i)
  have hendpoint := closed_state_good_or_threshold (ρL:=Lρ) (ρR:=Rρ)
    (show 0<s T from hS ▸ NNReal.coe_pos.2 hSpos) (fun i => hf' (.inl i)) (fun j => hf' (.inr j))
    (hO.2.1 0 ⟨le_rfl,by rw [←hS]; exact S.coe_nonneg⟩)
    (hO.2.2.1 0 ⟨le_rfl,by rw [←hS]; exact S.coe_nonneg⟩)
    hO.2.1 hO.2.2.1 (hO.1 (s T) ⟨by rw [←hS]; exact S.coe_nonneg,le_rfl⟩)
    (hO.2.2.2 (s T) ⟨by rw [←hS]; exact S.coe_nonneg,le_rfl⟩)
  have hlast := p.record_image_threshold hw hw0 hl hr hra hK hφ xL ρL xR ρR eL eR (t:=T) le_rfl
    (fun i => by simpa only [Real.toNNReal_coe] using hX i T ⟨T.coe_nonneg,le_rfl⟩)
    (hLo T le_rfl) (hRo T le_rfl)
  have hreadT := p.record_image_reads hw hw0 hl hr hra hK hφ xL xR eL eR T le_rfl
  refine ⟨hSpos,hp',?_,?_⟩
  · simpa only [L,R,hS] using hendpoint
  · simp_rw [hreadT.2.1,hreadT.2.2] at hlast
    simpa only [Lρ,Rρ,L,R,hS] using hlast

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.record_image_local_path
