import IGBlueprint.Lib.N27_5CommonSlitChart
import IGBlueprint.Lib.N27_5GateFlankTransfer

/-! Extend the original individual opening's inverse through the
real common start. The extension agrees with the full analytic slit
coordinate, so it can map long common-coordinate caps. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical ComplexConjugate

namespace IGBlueprint.Lib.N27_5ExtendedSlitRead
open N27_5GateFlankTransfer N4_6PositiveReal

/-- Glue the actual full upper coordinate to the reflected local
inverse on the real collar. Its real branch stays increasing. -/
theorem exists_extended {L T : ℂ→ℂ} {s x : ℝ}
    (hs : 0<s) (hL : DifferentiableOn ℂ L H) (hi : InjOn L H) (hM : MapsTo L H H)
    (hT : DifferentiableOn ℂ T (ball (0:ℂ) s))
    (hR : ∀ w∈ball (0:ℂ) s,w.im=0→(T w).im=0)
    (hTM : MapsTo T (halfDisk s) H) (hTI : InjOn T (halfDisk s))
    (h0 : T 0=(x:ℂ)) (hInv : ∀ w∈halfDisk s,L (T w)=w) :
    ∃ δ>0,∃ g : ℂ→ℂ,
      DifferentiableOn ℂ g (H∪ball (0:ℂ) δ) ∧
      EqOn g (fun w=>L (w+x)) H ∧
      g 0=0 ∧ MapsTo g H H ∧
      InjOn g (H∪Complex.ofReal '' Ioo (-δ) δ) ∧
      (∀ t∈Ioo (-δ) δ,(g t).im=0) ∧
      StrictMonoOn (fun t : ℝ=>(g t).re) (Ioo (-δ) δ) ∧
      ∀ t∈Ioo (-δ) δ,∃ d : ℝ,0<d ∧ deriv g t=(d:ℂ) := by
  have hUpper : MapsTo T (ball (0:ℂ) s∩H) H := fun _ hz=>hTM ⟨hz.2,hz.1⟩
  have hUpperI : InjOn T (ball (0:ℂ) s∩H) := hTI.mono fun _ hz=>⟨hz.2,hz.1⟩
  obtain ⟨p,hp,hDeriv⟩ := reflected_deriv_positive hs hT hR hUpper hUpperI
  obtain ⟨r,hr,hrs,R,hRR,_,Q,hQ,hQi,hQconj,hTr,_,hQT,hTQ,_,_,_⟩ :=
    N59_2.reflected_inverse_collar hs (show (0:ℝ)<1 by norm_num) hT
      (conjugate_of_real hs hT hR) hUpper h0 hp hDeriv
  have hQ0 : Q x=0 := by rw [←h0];exact hQT 0 (mem_ball_self hr)
  have hQc := (hQ.differentiableAt (ball_mem_nhds _ hRR)).continuousAt
  obtain ⟨η,hη,hηr⟩ := Metric.eventually_nhds_iff.1 (hQc.tendsto.eventually (show ball (0:ℂ) r∈𝓝 (Q x) by rw [hQ0];exact ball_mem_nhds _ hr))
  let R' := min R η/2
  have hR' : 0<R' := half_pos (lt_min hRR hη)
  have hR'R : R'<R := (half_lt_self (lt_min hRR hη)).trans_le (min_le_left _ _)
  have hR'η : R'<η := (half_lt_self (lt_min hRR hη)).trans_le (min_le_right _ _)
  have hQr : MapsTo Q (ball (x:ℂ) R') (ball (0:ℂ) r) := fun w hw=>hηr (ball_subset_ball hR'η.le hw)
  have hQreal (w : ℂ) (hw : w∈ball (x:ℂ) R') (hw₀ : w.im=0) : (Q w).im=0 := by
    have h := hQconj w (ball_subset_ball hR'R.le hw)
    rw [conj_eq_iff_im.2 hw₀] at h
    exact conj_eq_iff_im.1 h.symm
  have hQH : MapsTo Q (ball (x:ℂ) R'∩H) H := by
    intro w hw
    have hQr' := ball_subset_ball hrs.le (hQr hw.1)
    have hTw := hTQ w (ball_subset_ball hR'R.le hw.1)
    change 0<(Q w).im
    by_contra! hn
    rcases lt_or_eq_of_le hn with hneg|hzero
    · have hSide : conj (Q w)∈H := by change 0<(conj (Q w)).im;rw [conj_im];linarith
      have h := hUpper ⟨N4_1.conj_mem_ball hQr',hSide⟩
      rw [conjugate_of_real hs hT hR _ hQr',hTw] at h
      change 0<(conj w).im at h
      rw [conj_im] at h
      linarith [hw.2]
    · have h := hR _ hQr' hzero
      rw [hTw] at h
      exact hw.2.ne' h
  have hLQ : EqOn L Q (ball (x:ℂ) R'∩H) := by
    intro w hw
    rw [←hTQ w (ball_subset_ball hR'R.le hw.1)]
    exact hInv _ ⟨hQH hw,ball_subset_ball hrs.le (hQr hw.1)⟩
  let f (w : ℂ) := if w∈H then L w else Q w
  have hFH : EqOn f L H := fun w hw=>if_pos hw
  have hFQ : EqOn f Q (ball (x:ℂ) R') := by
    intro w hw
    by_cases he : w∈H
    · exact (if_pos he : f w=L w).trans (hLQ ⟨hw,he⟩)
    · exact if_neg he
  let g (w : ℂ) := f (w+x)
  have hBall (w : ℂ) (hw : w∈ball (0:ℂ) R') : w+(x:ℂ)∈ball (x:ℂ) R' := by
    simpa [mem_ball,dist_eq_norm] using hw
  have hHshift (w : ℂ) (hw : w∈H) : w+(x:ℂ)∈H := by change 0<(w+(x:ℂ)).im;simpa using hw
  have hGdiff : DifferentiableOn ℂ g (H∪ball (0:ℂ) R') := by
    intro w hw
    rcases hw with hw|hw
    · apply DifferentiableAt.differentiableWithinAt
      refine (((hL.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hHshift w hw))).comp w (differentiable_id.add_const _ w))).congr_of_eventuallyEq ?_
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hw] with u hu
      exact hFH (hHshift u hu)
    · apply DifferentiableAt.differentiableWithinAt
      refine (((hQ.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR'R.le (hBall w hw)))).comp w (differentiable_id.add_const _ w))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hw] with u hu
      exact hFQ (hBall u hu)
  have hG0 : g 0=0 := by
    change f (0+(x:ℂ))=0
    rw [zero_add,hFQ (mem_ball_self hR'),hQ0]
  have hLocal : EqOn g (fun w=>Q (w+x)) (ball (0:ℂ) R') := fun w hw=>hFQ (hBall w hw)
  have hGreal : ∀ w∈ball (0:ℂ) R',w.im=0→(g w).im=0 := by
    intro w hw hwr
    rw [hLocal hw]
    exact hQreal _ (hBall w hw) (by simpa using hwr)
  have hGH : MapsTo g H H := fun w hw=>hFH (hHshift w hw) ▸ hM (hHshift w hw)
  have hGI : InjOn g H := by
    intro u hu v hv he
    change f (u+x)=f (v+x) at he
    rw [hFH (hHshift u hu),hFH (hHshift v hv)] at he
    exact add_right_cancel (hi (hHshift u hu) (hHshift v hv) he)
  have hGdiff' := hGdiff.mono (show ball (0:ℂ) R'⊆H∪ball (0:ℂ) R' from subset_union_right)
  obtain ⟨δ,hδ,hδR,hMono⟩ := reflected_real_mono_near hR' hGdiff' hGreal
    (fun w hw=>hGH hw.2) (hGI.mono inter_subset_right)
  have hRealBall (t : ℝ) (ht : t∈Ioo (-δ) δ) : (t:ℂ)∈ball (0:ℂ) R' := by
    rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs]
    exact (abs_lt.2 ht).trans hδR
  have hGreal' (t : ℝ) (ht : t∈Ioo (-δ) δ) := hGreal _ (hRealBall t ht) (ofReal_im t)
  have hGinj : InjOn g (H∪Complex.ofReal '' Ioo (-δ) δ) := by
    intro u hu v hv he
    rcases hu with hu|⟨t,ht,rfl⟩ <;> rcases hv with hv|⟨w,hw,rfl⟩
    · exact hGI hu hv he
    · exact ((hGH hu).ne' ((congrArg Complex.im he).trans (hGreal' w hw))).elim
    · exact ((hGH hv).ne' ((congrArg Complex.im he.symm).trans (hGreal' t ht))).elim
    · exact congrArg Complex.ofReal (hMono.injOn (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hw) (congrArg Complex.re he))
  refine ⟨δ,hδ,g,hGdiff.mono (union_subset_union_right _ (ball_subset_ball hδR.le)),
    fun w hw=>hFH (hHshift w hw),hG0,hGH,hGinj,hGreal',hMono.mono Ioo_subset_Icc_self,?_⟩
  intro t ht
  obtain ⟨b,hb,hbSub⟩ := Metric.isOpen_iff.1 isOpen_ball (t:ℂ) (hRealBall t ht)
  exact reflected_deriv_positive hb (hGdiff'.mono hbSub)
    (fun w hw=>hGreal w (hbSub hw)) (fun w hw=>hGH hw.2) (hGI.mono inter_subset_right)

end IGBlueprint.Lib.N27_5ExtendedSlitRead

#print axioms IGBlueprint.Lib.N27_5ExtendedSlitRead.exists_extended
