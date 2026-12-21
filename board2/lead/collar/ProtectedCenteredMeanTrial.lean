import IGBlueprint.Lib.N4_1ProtectedTerminalMean
import IGBlueprint.Lib.N4_1AmbientAffineRead
import InteractingSLE.Spec.Ito.Loewner

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

/-- The terminal mean discrepancy expressed in the original centered
coordinate, with the two actual stopped driver logarithms. -/
def centeredMeanDiscrepancy (q : ℝ) (A B : Stage) (w v : Word) (T S : ℝ≥0)
    (ψ : ℂ → ℂ) (a₀ : ℂ → ℝ) (y : ℂ) : ℝ :=
  let W := fun r : ℝ => A.W r.toNNReal
  let V := fun r : ℝ => B.W r.toNNReal
  let z := fwdMapInv W T y
  ((A.reword w T).mean q y-chi q*(logDerivFwd W T z).im)-
    ((B.reword v S).mean q (fwdMap V S (ψ z))-chi q*((logDerivFwd V S (ψ z)).im+a₀ z))

set_option maxHeartbeats 900000 in
theorem ProtectedChartGeometry.centered_terminal_mean_limit
    {A B : Stage} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}
    (hW : Continuous A.W) (hW0 : A.W 0=0)
    (p : ProtectedChartGeometry (fun t : ℝ => A.W t.toNNReal) T a l r K φ)
    (hT : 0<T) (hl : l<0) (hr : 0<r) (hra : r<a) (hK : IsHPHull K) (hφ : IsMapOut K φ)
    {a₀ : ℂ → ℝ} (ha₀c : ContinuousOn a₀ (H∩(Sec7.targetChange a)⁻¹' Kᶜ))
    (ha₀ : ∀ z∈H∩(Sec7.targetChange a)⁻¹' Kᶜ, ArgOf (a₀ z) (deriv (φ ∘ Sec7.targetChange a) z))
    (ha₀lim : Tendsto a₀ (𝓝[H] (l:ℂ)) (𝓝 0))
    (q : ℝ) (w v : Word) (eL : Fin v.left.length ↪ Fin w.left.length)
    (eR : Fin v.right.length ↪ Fin w.right.length)
    (hweightL : ∀ j, v.ρL j=w.ρL (eL j)) (hweightR : ∀ j, v.ρR j=w.ρR (eR j))
    {S : ℝ≥0} (hS : (S:ℝ)=p.s (p.C T)) (d : ℝ) :
    let W := fun t : ℝ => A.W t.toNNReal
    let G := canonicalChart a K A.W T
    let ψ := fun z => φ (Sec7.targetChange a z)-d
    (∀ u≤S, B.W u=p.U u-d) →
    (B.W S=(G (A.W T:ℂ)).re-d) →
    (∀ j, G (A.toDrive.left w (eL j) T:ℂ)=(B.toDrive.left v j S+d:ℝ)) →
    (∀ j, G (A.toDrive.right w (eR j) T:ℂ)=(B.toDrive.right v j S+d:ℝ)) →
    (∀ j, A.toDrive.left w (eL j) T∈Icc (gmap W T l).re (gmap W T r).re) →
    (∀ j, A.toDrive.right w (eR j) T∈Icc (gmap W T l).re (gmap W T r).re) →
    (∀ i, i∉range eL → A.toDrive.left w i T<(gmap W T l).re) →
    (∀ i, i∉range eR → (gmap W T r).re<A.toDrive.right w i T) →
    (A.reword w T).ordered → (B.reword v S).ordered →
    ∀ y : ℝ, y+A.W T∈Icc (gmap W T l).re (gmap W T r).re →
      Tendsto (centeredMeanDiscrepancy q A B w v T S ψ a₀) (𝓝[H] (y:ℂ)) (𝓝 0) := by
  intro W G ψ hpref hBW hBL hBR hretL hretR hgapL hgapR hordA hordB y hy
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hWz : W 0=0 := by simpa [W] using hW0
  let V := fun t : ℝ => B.W t.toNNReal
  let V₀ := fun t : ℝ => p.U t-d
  have hEq : EqOn V V₀ (Icc 0 (S:ℝ)) := by
    intro z hz
    change B.W z.toNNReal=p.U z-d
    exact (hpref _ (Real.toNNReal_le_iff_le_coe.2 hz.2)).trans (by rw [Real.coe_toNNReal _ hz.1])
  have hmap (z : ℂ) : fwdMap V S (ψ z)=fwdMap p.U (p.s (p.C T)) (φ (Sec7.targetChange a z)) := by
    rw [Ito.fwdMap_congr_of_eqOn hEq]
    have h := (ambient_normalized_driver_read p.U (c:=1) one_pos d S.coe_nonneg (φ (Sec7.targetChange a z))).1
    simpa only [one_pow,one_mul,div_one,ofReal_one,hS,V₀,ψ] using h
  have hlog (z : ℂ) : logDerivFwd V S (ψ z)=logDerivFwd p.U (p.s (p.C T)) (φ (Sec7.targetChange a z)) := by
    rw [Ito.logDerivFwd_congr_of_eqOn hEq S.coe_nonneg le_rfl]
    have h := (ambient_normalized_driver_read p.U (c:=1) one_pos d S.coe_nonneg (φ (Sec7.targetChange a z))).2
    simpa only [one_pow,one_mul,div_one,ofReal_one,hS,V₀,ψ] using h
  have hDriver : (fun u : ℝ≥0 => W u)=A.W := by funext u; simp [W]
  have hWT : W T=A.W T := by simp [W]
  have hS' : (p.s (p.C T)).toNNReal=S := by rw [←hS,Real.toNNReal_coe]
  have h := p.terminal_restarted_mean_limit hWc hWz hT hl hr hra hK hφ ha₀c ha₀ ha₀lim
    q A B w v eL eR hweightL hweightR hWT.symm hretL hretR hgapL hgapR (c:=1) one_pos d
  simp only [hDriver,hS',hWT,div_one,ofReal_one,one_mul] at h
  have h' := h hBW hBL hBR hordA hordB (y+A.W T) hy
  let sh := fun z : ℂ => z+(A.W T:ℂ)
  have hsh : Tendsto sh (𝓝[H] (y:ℂ)) (𝓝[H] ((y+A.W T:ℝ):ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · have hcont : Continuous sh := continuous_id.add continuous_const
      rw [ofReal_add]
      exact (hcont.tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      change 0<(z+(A.W T:ℂ)).im
      rw [add_im,ofReal_im,add_zero]
      exact hz
  have hlim := h'.comp hsh
  obtain ⟨_,hnear,_,_⟩ := p.terminal_collar_data hWc hWz hT hl hr hra hK hφ ha₀c ha₀ ha₀lim
  have hnear' := hsh.eventually (hnear (y+A.W T) hy)
  apply hlim.congr'
  filter_upwards [hnear'] with z hz
  have hF : fwdMapInv W T (sh z-W T)=fwdMapInv W T z := by simp [sh,hWT]
  have hzc : fwdMapInv W T z∈H\fwdHull W T ∧
      gmap W T (fwdMapInv W T z)=sh z ∧ Sec7.targetChange a (fwdMapInv W T z)∉K := by
    change fwdMapInv W T (sh z-W T)∈H\fwdHull W T ∧
      gmap W T (fwdMapInv W T (sh z-W T))=sh z ∧
      Sec7.targetChange a (fwdMapInv W T (sh z-W T))∉K ∧ _ at hz
    rw [hF] at hz
    exact ⟨hz.1,hz.2.1,hz.2.2.1⟩
  have hcenter := p.ambient_centered_read (t:=T) le_rfl hzc.1 hzc.2.2
  have hcenter' : fwdMap p.U (p.s (p.C T)) (φ (Sec7.targetChange a (fwdMapInv W T z)))=
      G (sh z)-G (A.W T:ℂ) := by
    change _ = ((reflectMapOut (mapOut (obstacle p.V K (p.C T))) ∘ mobC a (fun t => W t) p.vk T)
      (gmap W T (fwdMapInv W T z))-
      (reflectMapOut (mapOut (obstacle p.V K (p.C T))) ∘ mobC a (fun t => W t) p.vk T)
       (W T:ℂ)) at hcenter
    rw [←p.canonical_eq hWc hK (t:=T) le_rfl,hDriver,hzc.2.1,hWT] at hcenter
    have hclk : p.C T=clk (rate a A.W p.vk) T := by unfold ProtectedChartGeometry.C; rw [hDriver]
    rw [hclk]
    exact hcenter
  rw [hWT] at hF
  change ((A.reword w T).mean q (sh z-A.W T)-chi q*(logDerivFwd W T (fwdMapInv W T (sh z-A.W T))).im)-
      ((B.reword v S).mean q (G (sh z)-G (A.W T:ℂ))-chi q*((logDerivFwd p.U (p.s (p.C T))
      (φ (Sec7.targetChange a (fwdMapInv W T (sh z-A.W T))))).im+a₀ (fwdMapInv W T (sh z-A.W T))))=
      centeredMeanDiscrepancy q A B w v T S ψ a₀ z
  rw [hF,←hcenter']
  unfold centeredMeanDiscrepancy
  change _ = ((A.reword w T).mean q z-chi q*(logDerivFwd W T (fwdMapInv W T z)).im)-
    ((B.reword v S).mean q (fwdMap V S (ψ (fwdMapInv W T z)))-chi q*
      ((logDerivFwd V S (ψ (fwdMapInv W T z))).im+a₀ (fwdMapInv W T z)))
  rw [hmap,hlog]
  simp [sh]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.centeredMeanDiscrepancy
#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.centered_terminal_mean_limit
