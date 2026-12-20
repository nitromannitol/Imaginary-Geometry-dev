import IGBlueprint.Lib.N4_1ProtectedTerminalCollar
import IGBlueprint.Lib.N4_1AmbientProtectedMeanLoss

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
open scoped Real
namespace IGBlueprint.Lib.N4_1
open N2_2Green

set_option maxHeartbeats 1000000 in
/-- The actual restarted mean difference against the normalized
reference has zero boundary limit along the entire protected interval
when the remote force marks lie strictly beyond its endpoints. -/
theorem ProtectedChartGeometry.terminal_restarted_mean_limit {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ}
    {K : Set ℂ} {φ : ℂ → ℂ} (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K φ) (hT : 0<T) (hl : l<0) (hr : 0<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ)
    {a₀ : ℂ → ℝ} (ha₀c : ContinuousOn a₀ (H∩(Sec7.targetChange a)⁻¹' Kᶜ))
    (ha₀ : ∀ z∈H∩(Sec7.targetChange a)⁻¹' Kᶜ, ArgOf (a₀ z) (deriv (φ ∘ Sec7.targetChange a) z))
    (ha₀lim : Tendsto a₀ (𝓝[H] (l:ℂ)) (𝓝 0))
    (q : ℝ) (A B : Stage) (w v : Word) (eL : Fin v.left.length ↪ Fin w.left.length)
    (eR : Fin v.right.length ↪ Fin w.right.length)
    (hweightL : ∀ j, v.ρL j=w.ρL (eL j)) (hweightR : ∀ j, v.ρR j=w.ρR (eR j))
    (hOldW : A.W T=W T)
    (hretL : ∀ j, A.toDrive.left w (eL j) T∈Icc (gmap W T l).re (gmap W T r).re)
    (hretR : ∀ j, A.toDrive.right w (eR j) T∈Icc (gmap W T l).re (gmap W T r).re)
    (hgapL : ∀ i, i∉range eL → A.toDrive.left w i T<(gmap W T l).re)
    (hgapR : ∀ i, i∉range eR → (gmap W T r).re<A.toDrive.right w i T)
    {c : ℝ} (hc : 0<c) (d : ℝ) :
    let G := canonicalChart a K (fun u => W u) T
    let s := (p.s (p.C T)).toNNReal
    let F := fun z : ℂ => fwdMapInv W T (z-W T)
    let y := fun z => (G z-G (W T:ℂ))/c
    (B.W s=((G (W T:ℂ)).re-d)/c) →
    (∀ j, G (A.toDrive.left w (eL j) T:ℂ)=((c*B.toDrive.left v j s+d:ℝ):ℂ)) →
    (∀ j, G (A.toDrive.right w (eR j) T:ℂ)=((c*B.toDrive.right v j s+d:ℝ):ℂ)) →
    (A.reword w T).ordered → (B.reword v s).ordered →
    ∀ x∈Icc (gmap W T l).re (gmap W T r).re,
      Tendsto (fun z =>
        ((A.reword w T).mean q (z-W T)-chi q*(logDerivFwd W T (F z)).im)-
        ((B.reword v s).mean q (y z)-chi q*((logDerivFwd p.U (p.s (p.C T)) (φ (Sec7.targetChange a (F z)))).im+a₀ (F z))))
        (𝓝[H] (x:ℂ)) (𝓝 0) := by
  intro G s F y hBW hBL hBR hordA hordB x hx
  let C := Icc (gmap W T l).re (gmap W T r).re
  let L := 𝓝[H] (x:ℂ)
  obtain ⟨hreal,hnear,hwind,hjump⟩ := p.terminal_collar_data hW hW0 hT hl hr hra hK hφ ha₀c ha₀ ha₀lim
  have hWmem : W T∈C := Ioo_subset_Icc_self
    ((canonical_force_bounds hW hW0 T.coe_nonneg hl hr p.leftFlow p.rightFlow).1 T ⟨T.coe_nonneg,le_rfl⟩)
  have hGW : G (W T:ℂ)=((G (W T:ℂ)).re:ℂ) := Complex.ext (by simp) (by rw [hreal _ hWmem,ofReal_im])
  have hupper : ∀ᶠ z in L, z-(W T:ℂ)∈H ∧ y z∈H := by
    filter_upwards [self_mem_nhdsWithin,hnear x hx] with z hz hG
    refine ⟨by change 0<(z-(W T:ℂ)).im; rw [sub_im,ofReal_im,sub_zero]; exact hz,?_⟩
    change 0<((G z-G (W T:ℂ))/c).im
    rw [div_eq_mul_inv,←ofReal_inv,mul_comm,im_ofReal_mul,sub_im,hreal _ hWmem,sub_zero]
    exact mul_pos (inv_pos.2 hc) hG.2.2.2
  have hdriver : Tendsto (fun z => arg (z-W T)-arg (y z)) L (𝓝 0) := by
    have h := (hjump x hx (W T) hWmem).neg
    rw [neg_zero] at h
    refine h.congr fun z => ?_
    change -(arg (G z-G (W T:ℂ))-arg (z-W T))=_
    rw [show arg (y z)=arg (G z-G (W T:ℂ)) from ambient_arg_div_positive hc _]
    ring
  have hw' := (hwind x hx).neg
  rw [neg_zero] at hw'
  have hwl : Tendsto (fun z => (logDerivFwd W T (F z)).im-
      ((logDerivFwd p.U (p.s (p.C T)) (φ (Sec7.targetChange a (F z)))).im+a₀ (F z))) L (𝓝 0) :=
    hw'.congr fun z => by dsimp [F]; ring
  have hlimRe : Tendsto Complex.re L (𝓝 x) := by
    simpa using (continuous_re.tendsto (x:ℂ)).mono_left nhdsWithin_le_nhds
  have hlimIm : Tendsto Complex.im L (𝓝 0) := by
    simpa using (continuous_im.tendsto (x:ℂ)).mono_left nhdsWithin_le_nhds
  have hleft := ambient_bank_limit (L:=L) eL w.ρL
    (F:=fun i z => arg (z-(A.toDrive.left w i T:ℂ)))
    (G:=fun j z => arg (G z-G (A.toDrive.left w (eL j) T:ℂ))) (by
      intro j
      have h := (hjump x hx _ (hretL j)).neg
      rw [neg_zero] at h
      exact h.congr fun z => by dsimp [G]; ring) (by
      intro i hi
      let ε := (x-A.toDrive.left w i T)/2
      have hε : 0<ε := by dsimp [ε]; linarith [hx.1,hgapL i hi]
      exact ambient_remote_left_limit hε (v:=fun _ => A.toDrive.left w i T)
        ((hlimRe.eventually (eventually_gt_nhds (show A.toDrive.left w i T+ε<x by dsimp [ε]; linarith [hx.1,hgapL i hi]))).mono fun z hz => hz.le) hlimIm)
  have hright := ambient_bank_limit (L:=L) eR w.ρR
    (F:=fun i z => π-arg (z-(A.toDrive.right w i T:ℂ)))
    (G:=fun j z => π-arg (G z-G (A.toDrive.right w (eR j) T:ℂ))) (by
      intro j
      exact (hjump x hx _ (hretR j)).congr fun z => by dsimp [G]; ring) (by
      intro i hi
      let ε := (A.toDrive.right w i T-x)/2
      have hε : 0<ε := by dsimp [ε]; linarith [hx.2,hgapR i hi]
      have hg := hlimRe.eventually (eventually_lt_nhds (show x<A.toDrive.right w i T-ε by dsimp [ε]; linarith [hx.2,hgapR i hi]))
      refine ambient_remote_right_limit hε (v:=fun _ => A.toDrive.right w i T) ?_ hlimIm
      filter_upwards [hg,self_mem_nhdsWithin] with z hz hH
      exact ⟨by linarith, hH⟩)
  apply ambient_corrected_restart_limit (L:=L) q A B w v (fun _ => T) (fun _ => s) (fun z : ℂ => z-(W T:ℂ)) y
    (fun z => (logDerivFwd W T (F z)).im) (fun z => (logDerivFwd p.U (p.s (p.C T)) (φ (Sec7.targetChange a (F z)))).im+a₀ (F z))
    (hupper.mono fun _ h => ⟨hordA,hordB,h.1,h.2⟩) hdriver hwl
  · refine hleft.congr fun z => ?_
    have hread (j : Fin v.left.length) : arg (y z-((B.toDrive.left v j s-B.W s:ℝ):ℂ))=
        arg (G z-G (A.toDrive.left w (eL j) T:ℂ)) := by
      have he : y z-((B.toDrive.left v j s-B.W s:ℝ):ℂ)=(G z-G (A.toDrive.left w (eL j) T:ℂ))/c := by
        rw [hBL j,hBW]
        dsimp only [y]
        rw [hGW]
        simp only [ofReal_re]
        push_cast
        field_simp [ofReal_ne_zero.2 hc.ne']
        ring
      rw [he,ambient_arg_div_positive hc]
    simp only [hOldW,←hweightL,hread]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    congr 2
    push_cast
    ring
  · refine hright.congr fun z => ?_
    have hread (j : Fin v.right.length) : arg (y z-((B.toDrive.right v j s-B.W s:ℝ):ℂ))=
        arg (G z-G (A.toDrive.right w (eR j) T:ℂ)) := by
      have he : y z-((B.toDrive.right v j s-B.W s:ℝ):ℂ)=(G z-G (A.toDrive.right w (eR j) T:ℂ))/c := by
        rw [hBR j,hBW]
        dsimp only [y]
        rw [hGW]
        simp only [ofReal_re]
        push_cast
        field_simp [ofReal_ne_zero.2 hc.ne']
        ring
      rw [he,ambient_arg_div_positive hc]
    simp only [hOldW,←hweightR,hread]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    congr 3
    push_cast
    ring

end IGBlueprint.Lib.N4_1
