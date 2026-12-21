import IGBlueprint.Lib.N3_2CombinedForwardFlow
import IGBlueprint.Lib.N3_2ActualRetargetMarks

set_option autoImplicit false
noncomputable section
open Set Topology Complex
namespace IGBlueprint.Lib.N3_2
open QuantumZipper InteractingSLE.ZhanGT4 InteractingSLE.Zhan.Retarget

/-- Every surviving point of the actual frozen image hull follows
the target-normalized driver from the stochastic column theorem,
with the very same combined capacity clock. -/
theorem actual_column_forward_flow {H₁ H₂ : Set ℂ} {δ p q dd Tm S T : ℝ}
    {W₁ W₂ V₁ V₂ : ℝ→ℝ} (h : OneSeedViewSetup H₁ H₂ δ p q dd Tm W₁ W₂ S T)
    (h0 : ((0:ℝ):ℂ)∈closure H₁)
    (hV₁ : IsSeedCoordinate W₁ V₁ S) (hV₂ : IsSeedCoordinate W₂ V₂ T)
    (hord₁ : ∀ x∈Icc 0 S,W₁ x≤V₁ x) (hord₂ : ∀ y∈Icc 0 T,V₂ y≤W₂ y)
    (hsep₁ : ∀ x∈Ioc 0 S,W₁ x<V₁ x) (hsep₂ : ∀ y∈Ioc 0 T,V₂ y<W₂ y)
    {y : ℝ} (hy : y∈Ioc 0 T) {b : ℝ} (hb : b∈Icc 0 S) {z : ℂ} :
    let U := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
    let a := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
    let c t := intermediateCornerAt W₁ U a V₁ (frzChart W₂ y) (V₂ y) (W₂ y) t
    let A t := (c t).A
    let J t := (c t).A1
    let O t := (c t).O
    let α := combinedRetargetAlpha A J O
    let β := combinedRetargetBeta A J O
    let v t := (α t*J t/(O t-A t)^2)^2
    let D t := β t+α t/(O t-A t)
    let G t := (β t:ℂ)+(α t:ℂ)/((O t:ℂ)-(fwdMap U (a t) z+(U (a t):ℂ)))
    z∈H\fwdHull U (a b)→
      IsForwardSol (fun r=>D (invClk v r)) (G 0) (clk v b)
        (fun r=>G (invClk v r)-(D (invClk v r):ℂ)) := by
  intro U a c A J O α β v D G hz
  obtain ⟨hs,-⟩ := h.sOwn (Ioc_subset_Icc_self hy)
  obtain ⟨hmc,hmd⟩ := column_fixed_parameters_regular h h0 hV₁ hV₂ hord₁ hord₂ hsep₁ hsep₂ hy
  obtain ⟨γ,hγ,hGap⟩ := exists_actual_corner_gap (Tm:=Tm) h.pp
  have hA : ContinuousOn A (Icc 0 S) := hs.continuousOn_frzA 0
  have hJ : ContinuousOn J (Icc 0 S) := hs.continuousOn_frzA 1
  have hJp (t : ℝ) (ht : t∈Icc 0 S) : 0<J t := hs.frzA_one_pos ht
  have hO : ContinuousOn O (Icc 0 S) := by
    simpa [O,c,intermediateCornerAt,intermediateFixedParameter] using (continuousOn_pi.1 hmc (5:Fin 10))
  have hAO (t : ℝ) (ht : t∈Icc 0 S) : A t<O t := by
    obtain ⟨hAB,hBC,-,-,hCO⟩ := hGap h hV₁ hV₂ hord₁ hord₂ t ht y (Ioc_subset_Icc_self hy)
    exact hAB.trans_lt ((sub_pos.1 (hγ.trans_le hBC)).trans (hCO (hsep₂ y hy)))
  have hOd (t : ℝ) (ht : t∈Ioc 0 S) :
      HasDerivWithinAt O (2*J t^2/(O t-A t)) (Icc 0 S) t := by
    simpa [O,A,J,c,intermediateCornerAt,intermediateFixedParameter,intermediateFixedParameterTime] using
      (hasDerivWithinAt_pi.1 (hmd t ht).1 (5:Fin 10))
  have hsub : Icc 0 b⊆Icc 0 S := Icc_subset_Icc_right hb.2
  have hab : 0≤a b := (hs.mapsTo_clock hb).1
  have hmaps : MapsTo a (Icc 0 b) (Icc 0 (a b)) := by
    intro t ht
    exact ⟨(hs.mapsTo_clock (hsub ht)).1,hs.mono.monotoneOn (hsub ht) hb ht.2⟩
  obtain ⟨u,hu⟩ := exists_isForwardSol_of_not_mem_fwdHull hab hz.1 hz.2
  let Z t := fwdMap U (a t) z+(U (a t):ℂ)
  have hZ : ContinuousOn Z (Icc 0 b) :=
    ((continuousOn_fwdMap_time hs.contW' hab hz).add
      (Complex.continuous_ofReal.comp_continuousOn hs.contW'.continuousOn)).comp (hs.contA.mono hsub) hmaps
  have hZi (t : ℝ) (ht : t∈Icc 0 b) : 0<(Z t).im := by
    simp only [Z,add_im,ofReal_im,add_zero,fwdMap_eq_of_isForwardSol hu (hmaps ht)]
    exact (im_isForwardSol_le hs.contW' hz.1 hu).2 _ (hmaps ht)
  have hZd (t : ℝ) (ht : t∈Icc 0 b) :
      HasDerivWithinAt Z (2*(J t:ℂ)^2/(Z t-A t)) (Icc 0 b) t := by
    have he : Z t-(A t:ℂ)=fwdMap U (a t) z := by
      change fwdMap U (a t) z+(U (a t):ℂ)-(frzA W₁ U a (frzChart W₂ y) 0 t:ℂ)=_
      rw [hs.frzA_zero (hsub ht)];ring
    rw [he]
    have hd := hasDerivWithinAt_gmap_clock hs.contW' hu hmaps ht ((hs.hasDerivWithinAt_clock (hsub ht)).1.mono hsub)
    apply hd.congr_deriv
    dsimp [J,c,intermediateCornerAt,frzA]
    push_cast
    ring
  exact combined_forward_flow hb.1 (hA.mono hsub) (hJ.mono hsub) (fun t ht=>hJp t (hsub ht))
    (hO.mono hsub) (fun t ht=>hAO t (hsub ht)) hZ hZi
    (fun t ht=>(hOd t ⟨ht.1,ht.2.trans hb.2⟩).mono hsub) hZd

end IGBlueprint.Lib.N3_2
