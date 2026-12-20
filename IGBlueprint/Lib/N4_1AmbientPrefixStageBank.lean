import IGBlueprint.Lib.N4_1ProtectedCenteredMean
import IGBlueprint.Lib.N4_1TerminalRemoteForce
import IGBlueprint.Lib.N4_1AmbientRecordForceBounds
import IGBlueprint.Lib.N4_1PrefixWordPath
import IGBlueprint.Lib.N4_1RecordImageReads

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex QuantumZipper InteractingSLE ConformalImage Zhan.Retarget
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 1000000 in
theorem ambient_prefix_stage_bank {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}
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
    (hLo : ∀ i,i∉range (Fin.castLEEmb eL) → w.xL i<l)
    (hRo : ∀ i,i∉range (Fin.castLEEmb eR) → r<w.xR i)
    (hLc : ∀ i, Continuous (A.toDrive.left w i))
    (hRc : ∀ i, Continuous (A.toDrive.right w i))
    (d : ℝ) {a₀ : ℂ → ℝ}
    (ha₀c : ContinuousOn a₀ (H∩(Sec7.targetChange a) ⁻¹' Kᶜ))
    (ha₀ : ∀ z∈H∩(Sec7.targetChange a) ⁻¹' Kᶜ, ArgOf (a₀ z) (deriv (φ ∘ Sec7.targetChange a) z))
    (ha₀lim : Tendsto a₀ (𝓝[H] (l:ℂ)) (𝓝 0))
    {S : ℝ≥0} (hS : 0<S) (hclock : (S:ℝ)=p.s (p.C T))
    (hTl : (T:ℝ≥0∞)≤A.life) (hSl : (S:ℝ≥0∞)≤B.life)
    (hBW : ∀ u ≤ S, B.W u=p.U u-d)
    (hfA : A.toDrive.frozen w) :
    let v := prefixWord w eL eR g
    let Lcast := Fin.cast (prefixWord_left_length (w:=w) (hL:=eL) (hR:=eR) (g:=g))
    let Rcast := Fin.cast (prefixWord_right_length (w:=w) (hL:=eL) (hR:=eR) (g:=g))
    let X := fun t : ℝ => retainedRecordForces w.xL w.xR (Fin.castLEEmb eL) (Fin.castLEEmb eR) A.W t.toNNReal
    IsIntegratedSLEPath q v.xL v.xR v.ρL v.ρR B.W (fun i => B.toDrive.left v i)
      (fun j => B.toDrive.right v j) B₀ B.life →
    B.toDrive.frozen v →
    (∀ i u, u ≤ S → B.toDrive.left v i u=chartImageForces T (p.s ∘ p.C)
      (fun t => canonicalChart a K A.W t.toNNReal) X u (.inl (Lcast i))-d) →
    (∀ i u, u ≤ S → B.toDrive.right v i u=chartImageForces T (p.s ∘ p.C)
      (fun t => canonicalChart a K A.W t.toNNReal) X u (.inr (Rcast i))-d) →
    ∀ y : ℝ, y+A.W T∈Icc (gmap (Ito.rpath A.W) T l).re (gmap (Ito.rpath A.W) T r).re →
      Tendsto (centeredMeanDiscrepancy q A B w v T S (fun z => φ (Sec7.targetChange a z)-(d:ℂ)) a₀)
        (𝓝[H] (y:ℂ)) (𝓝 0) := by
  intro v Lcast Rcast X hB hfB hVL hVR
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
    (fun i hi => (hLo i (hlrange ▸ hi)).le) (fun i hi => (hRo i (hrrange ▸ hi)).le)
    (fun i t ht => hLe i ⟨bot_le,ht⟩) (fun i t ht => hRe i ⟨bot_le,ht⟩)
  have hXl (i : Fin v.left.length) (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) :
      X t (.inl (Lcast i))=A.toDrive.left w (lEmb i) t.toNNReal := by
    rw [hLe (lEmb i) ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht.2⟩,hle]
    rfl
  have hXr (i : Fin v.right.length) (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) :
      X t (.inr (Rcast i))=A.toDrive.right w (rEmb i) t.toNNReal := by
    rw [hRe (rEmb i) ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht.2⟩,hre]
    rfl
  have hWc := hW.comp continuous_real_toNNReal
  have hWz : Ito.rpath A.W 0=0 := by simpa [Ito.rpath] using hW0
  have hTI : (T:ℝ)∈Icc 0 (T:ℝ) := ⟨T.coe_nonneg,le_rfl⟩
  have hreads := p.record_image_reads hW hW0 hl hr hra hK hφ w.xL w.xR (Fin.castLEEmb eL) (Fin.castLEEmb eR) T le_rfl
  have hBS : B.W S=(canonicalChart a K A.W T (A.W T:ℂ)).re-d := by
    have he := hreads.2.1
    change recordImageValue a K A.W T=p.U (p.s (p.C T)) at he
    rw [←hclock] at he
    rw [hBW S le_rfl,←he] <;> rfl
  have hBL (i : Fin v.left.length) :
      canonicalChart a K A.W T (A.toDrive.left w (lEmb i) T:ℂ)=
        ((B.toDrive.left v i S+d:ℝ):ℂ) := by
    have he := hreads.2.2 (.inl (Lcast i))
    change recordImageMark a K w.xL w.xR (Fin.castLEEmb eL) (Fin.castLEEmb eR) A.W T (.inl (Lcast i)) =
      chartImageForces T (p.s ∘ p.C) (fun t => canonicalChart a K A.W t.toNNReal) X (p.s (p.C T)) (.inl (Lcast i)) at he
    rw [←hclock] at he
    have ht := hVL i S le_rfl
    rw [←he] at ht
    have hXeq := hXl i T hTI
    unfold X at hXeq
    rw [Real.toNNReal_coe] at hXeq
    unfold recordImageMark at ht
    rw [hXeq] at ht
    have hreal := (p.contact hWc hWz hl hr hra hK hφ ((hLc (lEmb i)).comp continuous_real_toNNReal) (hretL i)).2.2.1 T hTI
    apply Complex.ext
    · simp only [ofReal_re]
      linarith
    · simpa only [Ito.rpath,Function.comp_apply,Real.toNNReal_coe,ofReal_im] using hreal
  have hBR (i : Fin v.right.length) :
      canonicalChart a K A.W T (A.toDrive.right w (rEmb i) T:ℂ)=
        ((B.toDrive.right v i S+d:ℝ):ℂ) := by
    have he := hreads.2.2 (.inr (Rcast i))
    change recordImageMark a K w.xL w.xR (Fin.castLEEmb eL) (Fin.castLEEmb eR) A.W T (.inr (Rcast i)) =
      chartImageForces T (p.s ∘ p.C) (fun t => canonicalChart a K A.W t.toNNReal) X (p.s (p.C T)) (.inr (Rcast i)) at he
    rw [←hclock] at he
    have ht := hVR i S le_rfl
    rw [←he] at ht
    have hXeq := hXr i T hTI
    unfold X at hXeq
    rw [Real.toNNReal_coe] at hXeq
    unfold recordImageMark at ht
    rw [hXeq] at ht
    have hreal := (p.contact hWc hWz hl hr hra hK hφ ((hRc (rEmb i)).comp continuous_real_toNNReal) (hretR i)).2.2.1 T hTI
    apply Complex.ext
    · simp only [ofReal_re]
      linarith
    · simpa only [Ito.rpath,Function.comp_apply,Real.toNNReal_coe,ofReal_im] using hreal
  obtain ⟨hremoteL,hremoteR⟩ := terminal_remote_force_bounds hfA hA hT hTl hl hr p.leftFlow p.rightFlow
  obtain ⟨hoA,_,_⟩ := terminal_force_order hfA hA hT hTl
  obtain ⟨hoB,_,_⟩ := terminal_force_order hfB hB hS hSl
  exact p.centered_terminal_mean_limit hW hW0 hT hl hr hra hK hφ ha₀c ha₀ ha₀lim q w v lEmb rEmb
    hweightL hweightR hclock d hBW hBS hBL hBR
    (fun i => by
      change A.toDrive.left w (lEmb i) T∈Icc (gmap (Ito.rpath A.W) T l).re (gmap (Ito.rpath A.W) T r).re
      simpa only [Real.toNNReal_coe] using hretL i T hTI)
    (fun i => by
      change A.toDrive.right w (rEmb i) T∈Icc (gmap (Ito.rpath A.W) T l).re (gmap (Ito.rpath A.W) T r).re
      simpa only [Real.toNNReal_coe] using hretR i T hTI)
    (fun i hi => hremoteL i (hLo i (hlrange ▸ hi))) (fun i hi => hremoteR i (hRo i (hrrange ▸ hi))) hoA hoB

end IGBlueprint.Lib.N4_1
