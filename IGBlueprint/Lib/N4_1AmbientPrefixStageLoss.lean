import IGBlueprint.Lib.N4_1AmbientStageLossRead
import IGBlueprint.Lib.N4_1AmbientRecordMarkTransport
import IGBlueprint.Lib.N4_1AmbientRecordForceBounds
import IGBlueprint.Lib.N4_1PrefixWordPath

/-! The actual retained prefix marks give the swallowed-point limit
and closed marked transport required by the tested mean comparison. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex QuantumZipper InteractingSLE ConformalImage Zhan.Retarget
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 1000000 in
theorem ambient_prefix_stage_loss {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}
    {q : ℝ} (A B : Stage) (w : Word) {nL nR : ℕ}
    (eL : nL≤w.left.length) (eR : nR≤w.right.length) (g : ℝ → ℝ)
    {β B₀ : ℝ≥0 → ℝ}
    (hA : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR A.W (fun i => A.toDrive.left w i)
      (fun j => A.toDrive.right w j) β A.life)
    (hW : Continuous A.W) (hW0 : A.W 0=0)
    (p : ProtectedChartGeometry (Ito.rpath A.W) T a l r K φ)
    (hT : 0<T) (hl : l<0) (hr : 0<r) (hra : r<a) (hK : IsHPHull K) (hφ : IsMapOut K φ)
    (hXL : ∀ i : Fin nL, w.xL (Fin.castLE eL i)∈Icc l 0)
    (hXR : ∀ i : Fin nR, w.xR (Fin.castLE eR i)∈Icc 0 r)
    (hLo : ∀ i,i∉range (Fin.castLEEmb eL) → w.xL i≤l)
    (hRo : ∀ i,i∉range (Fin.castLEEmb eR) → r≤w.xR i)
    (hLc : ∀ i, Continuous (A.toDrive.left w i))
    (hRc : ∀ i, Continuous (A.toDrive.right w i))
    (d : ℝ) {a₀ : ℂ → ℝ}
    (ha₀c : ContinuousOn a₀ (H∩(Sec7.targetChange a) ⁻¹' Kᶜ))
    (ha₀ : ∀ z∈H∩(Sec7.targetChange a) ⁻¹' Kᶜ, ArgOf (a₀ z) (deriv (φ ∘ Sec7.targetChange a) z))
    (ha₀lim : Tendsto a₀ (𝓝[H] (l:ℂ)) (𝓝 0))
    {s : ℝ≥0 → ℝ≥0} (hs : StrictMono s) (hclock : ∀ t≤T, (s t:ℝ)=p.s (p.C t))
    (hTl : (T:ℝ≥0∞)≤A.life) (hSl : (s T:ℝ≥0∞)≤B.life)
    (hBW : ∀ u ≤ s T, B.W u=p.U u-d) :
    let v := prefixWord w eL eR g
    let Lcast := Fin.cast (prefixWord_left_length (w:=w) (hL:=eL) (hR:=eR) (g:=g))
    let Rcast := Fin.cast (prefixWord_right_length (w:=w) (hL:=eL) (hR:=eR) (g:=g))
    let X := fun t : ℝ => retainedRecordForces w.xL w.xR (Fin.castLEEmb eL) (Fin.castLEEmb eR) A.W t.toNNReal
    IsIntegratedSLEPath q v.xL v.xR v.ρL v.ρR B.W (fun i => B.toDrive.left v i)
      (fun j => B.toDrive.right v j) B₀ B.life →
    (∀ i u, u ≤ s T → B.toDrive.left v i u=chartImageForces T (p.s ∘ p.C)
      (fun t => canonicalChart a K A.W t.toNNReal) X u (.inl (Lcast i))-d) →
    (∀ i u, u ≤ s T → B.toDrive.right v i u=chartImageForces T (p.s ∘ p.C)
      (fun t => canonicalChart a K A.W t.toNNReal) X u (.inr (Rcast i))-d) →
    ∀ z∈H∩(Sec7.targetChange a) ⁻¹' Kᶜ, z∈fwdHull (Ito.rpath A.W) T →
      Tendsto (fun t => ((A.reword w t.toNNReal).mean q (fwdMap (Ito.rpath A.W) t z)-
        chi q*(logDerivFwd (Ito.rpath A.W) t z).im)-
        ((B.reword v (s t.toNNReal)).mean q (fwdMap (Ito.rpath B.W) (s t.toNNReal) (φ (Sec7.targetChange a z)-(d:ℂ)))-
          chi q*((logDerivFwd (Ito.rpath B.W) (s t.toNNReal) (φ (Sec7.targetChange a z)-(d:ℂ))).im+a₀ z)))
        (𝓝[<] (swallowTime (Ito.rpath A.W) z).toReal) (𝓝 0) := by
  intro v Lcast Rcast X hB hVL hVR z hz hSw
  let lEmb : Fin v.left.length ↪ Fin w.left.length :=
    Fin.castLEEmb ((prefixWord_left_length (w:=w) (hL:=eL) (hR:=eR) (g:=g)).symm ▸ eL)
  let rEmb : Fin v.right.length ↪ Fin w.right.length :=
    Fin.castLEEmb ((prefixWord_right_length (w:=w) (hL:=eL) (hR:=eR) (g:=g)).symm ▸ eR)
  have hle (i : Fin v.left.length) : lEmb i=Fin.castLE eL (Lcast i) := Fin.ext rfl
  have hre (i : Fin v.right.length) : rEmb i=Fin.castLE eR (Rcast i) := Fin.ext rfl
  have hlrange : range lEmb=range (Fin.castLEEmb eL) := by
    ext i
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨Lcast j,(hle j).symm⟩
    · rintro ⟨j,rfl⟩
      let k : Fin v.left.length := Fin.cast (prefixWord_left_length (w:=w) (hL:=eL) (hR:=eR) (g:=g)).symm j
      exact ⟨k,Fin.ext rfl⟩
  have hrrange : range rEmb=range (Fin.castLEEmb eR) := by
    ext i
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨Rcast j,(hre j).symm⟩
    · rintro ⟨j,rfl⟩
      let k : Fin v.right.length := Fin.cast (prefixWord_right_length (w:=w) (hL:=eL) (hR:=eR) (g:=g)).symm j
      exact ⟨k,Fin.ext rfl⟩
  obtain ⟨_,_,hρL,hρR⟩ := prefixWord_coordinates (w:=w) eL eR g
  have hweightL (i : Fin v.left.length) : v.ρL i=w.ρL (lEmb i) := by rw [hρL,hle]
  have hweightR (i : Fin v.right.length) : v.ρR i=w.ρR (rEmb i) := by rw [hρR,hre]
  obtain ⟨hLe,hRe⟩ := stopped_force_read hA hW hLc hRc hT hTl hW (fun _ _ => rfl)
  obtain ⟨hretL,hretR,δ,hδ,hgapL,hgapR⟩ := ambient_record_force_bounds A w v hW hW0 p hl hr lEmb rEmb
    (fun i => by rw [hle]; exact hXL (Lcast i)) (fun i => by rw [hre]; exact hXR (Rcast i))
    (fun i hi => hLo i (hlrange ▸ hi)) (fun i hi => hRo i (hrrange ▸ hi))
    (fun i t ht => hLe i ⟨bot_le,ht⟩) (fun i t ht => hRe i ⟨bot_le,ht⟩)
  have hXl (i : Fin v.left.length) (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) :
      X t (.inl (Lcast i))=A.toDrive.left w (lEmb i) t.toNNReal := by
    rw [hLe (lEmb i) ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht.2⟩,hle]
    rfl
  have hXr (i : Fin v.right.length) (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) :
      X t (.inr (Rcast i))=A.toDrive.right w (rEmb i) t.toNNReal := by
    rw [hRe (rEmb i) ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht.2⟩,hre]
    rfl
  have hBL (i : Fin v.left.length) (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) :
      canonicalChart a K A.W t.toNNReal (A.toDrive.left w (lEmb i) t.toNNReal:ℂ)=
        ((B.toDrive.left v i (s t.toNNReal)+d:ℝ):ℂ) := by
    rw [←hXl i t ht]
    exact ambient_record_mark_transport hW hW0 p hl hr hra hK hφ hs hclock X (.inl (Lcast i))
      ((recordLeft_continuous hW _).comp continuous_real_toNNReal)
      (fun u hu => by rw [hXl i u hu]; exact hretL i u hu) d (hVL i) t ht
  have hBR (i : Fin v.right.length) (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) :
      canonicalChart a K A.W t.toNNReal (A.toDrive.right w (rEmb i) t.toNNReal:ℂ)=
        ((B.toDrive.right v i (s t.toNNReal)+d:ℝ):ℂ) := by
    rw [←hXr i t ht]
    exact ambient_record_mark_transport hW hW0 p hl hr hra hK hφ hs hclock X (.inr (Rcast i))
      ((recordRight_continuous hW _).comp continuous_real_toNNReal)
      (fun u hu => by rw [hXr i u hu]; exact hretR i u hu) d (hVR i) t ht
  exact ambient_stage_loss_read A B w v hA hB hW hW0 p hT hl hr hra hK hφ lEmb rEmb hweightL hweightR
    (fun i => (hLc i).comp continuous_real_toNNReal) (fun i => (hRc i).comp continuous_real_toNNReal)
    hretL hretR hδ hgapL hgapR d ha₀c ha₀ ha₀lim hs hclock hTl hSl hBW hBL hBR hz.1 hz.2 hSw

end IGBlueprint.Lib.N4_1
