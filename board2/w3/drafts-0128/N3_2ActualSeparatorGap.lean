import IGBlueprint.Lib.N3_2SeparatorRealFlow

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper

/-- The genuine union-chart real image separates the two transported
one-force marks, uniformly over the whole protected real disc. -/
theorem OneSeedViewSetup.real_separator_between_marks
    {H₁ H₂ : Set ℂ} {δ p q d Tm S T : ℝ} {W₁ W₂ V₁ V₂ : ℝ→ℝ}
    (h : OneSeedViewSetup H₁ H₂ δ p q d Tm W₁ W₂ S T)
    (hV₁ : IsSeedCoordinate W₁ V₁ S) (hV₂ : IsSeedCoordinate W₂ V₂ T)
    {x y : ℝ} (hx : x∈Icc 0 S) (hy : y∈Icc 0 T)
    {G : ℂ→ℂ} (hGc : ContinuousOn G (ball (q:ℂ) d))
    (hG : EqOn G
      (fun z=>fwdMap (sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y)
        (sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y x) (frzChart W₂ y z)+
        sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
          (sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y x))
      (ball (q:ℂ) d∩H))
    {z : ℝ} (hz : (z:ℂ)∈ball (q:ℂ) d) :
    let a := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
    let U := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
    let B := (ownExt W₁ U a (frzChart W₂ y) x (V₁ x)).re
    let C := frzImg U a (V₂ y) x
    B < (G z).re ∧ (G z).re < C := by
  intro a U B C
  let b := tSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) x
  let R := tSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) x
  let c := W₂ 0
  obtain ⟨hs,-⟩ := h.sOwn hy
  obtain ⟨ht,-⟩ := h.tOwn hx
  obtain ⟨r₁,r₂,hr₁,hr₂,hclear₁,hclear₂⟩ := h.both_seed_clearances hV₁ hV₂
  obtain ⟨v₁,hv₁,hrd₁⟩ := OwnData.seed_access_value_deriv_translated
    (fun t ht=>(h.sOwn ht).1) hx ht hr₁
    (fun t ht=>hclear₁ x hx t ht (V₁ x) right_mem_uIcc)
  obtain ⟨v₂,hv₂,hrd₂⟩ := second_seed_access_value_deriv hs
    (fun s hs=>(h.tOwn hs).1) hy hr₂
    (fun s hs=>hclear₂ s hs y hy (V₂ y-W₂ 0) right_mem_uIcc)
  have hsep := disjoint_closure_of_le_norm_sub h.pp.sep_pos h.pp.sep
  have hKx : fwdHull W₁ x⊆H₁ := ((fwdHull_mono).1 hx.2).trans h.K₁
  have hKy : fwdHull W₂ y⊆H₂ := ((fwdHull_mono).1 hy.2).trans h.K₂
  have hsep₀ : Disjoint (ball (q:ℂ) d) (fwdHull W₁ x∪fwdHull W₂ y) :=
    (h.pp.prot.mono_left (ball_subset_ball (by linarith [h.pp.rad_pos]))).mono_right (union_subset_union hKx hKy)
  have hzW := h.separator_real_between hz
  have hstart₁ : ((W₁ 0:ℝ):ℂ)∈closure H₁ :=
    closure_mono h.K₁ (start_mem_closure_fwdHull h.cont₁ h.pos₁)
  have hstart₂ : ((W₂ 0:ℝ):ℂ)∈closure H₂ := by rw [h.zero₂];exact h.pp.src
  obtain ⟨u,v,hu,hv⟩ := protected_real_two_flows h.pp.hull₁ h.pp.hull₂ hsep h.pp.rad_pos h.pp.prot hz
    hs ⟨h.pos₁.le,le_rfl⟩ hy.1 h.cont₂ hstart₂ h.K₁ hKy hzW.2.ne
  have hread := real_union_map_read hs hx h.cont₂ hy.1 hz hGc hG hsep₀ hu hv
  have hax := hs.mapsTo_clock hx
  have hby := ht.mapsTo_clock hy
  have hright := real_image_lt_remote_seed h.cont₂ hV₂ hy hzW.2 hu
    (isForwardSol_restrict hv hax.2) (isForwardSol_restrict hv₂ hax.2) hs.contW' hax.1
  have hReal : (G z).re=frzImg U a ((u y).re+W₂ y) x := by rw [hread];simp
  have hGupper : (G z).re<C := by rw [hReal];exact hright
  let H₁' := transl (-c) H₂
  let H₂' := transl (-c) H₁
  have hsep' : ∀ a∈H₂',∀ z∈H₁',2*δ≤‖a-z‖ :=
    sep_transl (fun a ha z hz=>by rw [norm_sub_rev];exact h.pp.sep z hz a ha) (-c)
  have hsep'' := disjoint_closure_of_le_norm_sub h.pp.sep_pos hsep'
  have hqH' : Disjoint (ball ((q-c:ℝ):ℂ) (2*d)) (H₁'∪H₂') := by
    simpa [H₁',H₂',transl,Set.image_union,Set.union_comm,sub_eq_add_neg] using
      disjoint_ball_transl h.pp.prot (-c)
  have hz' : ((z-c:ℝ):ℂ)∈ball ((q-c:ℝ):ℂ) d := by
    rw [mem_ball,dist_eq_norm] at hz ⊢
    convert hz using 2 <;> push_cast <;> ring
  have hstart₁' : (((W₁ 0-c:ℝ):ℂ))∈closure H₂' := by
    simpa [H₂',sub_eq_add_neg] using mem_closure_transl hstart₁ (-c)
  obtain ⟨u',v',hu',hv'⟩ := protected_real_two_flows
    (isHPHull_transl h.pp.hull₂ (-c)) (isHPHull_transl h.pp.hull₁ (-c)) hsep''
    h.pp.rad_pos hqH' hz' ht ⟨h.pos₂.le,le_rfl⟩ hx.1
    (h.cont₁.sub continuous_const) hstart₁' (fwdHull_sub_const_subset h.K₂)
    (fwdHull_sub_const_subset hKx) (by intro he;linarith [hzW.1])
  let G' := fun z : ℂ=>G (z+c)-(c:ℂ)
  have hballmap : MapsTo (fun w : ℂ=>w+c) (ball ((q-c:ℝ):ℂ) d) (ball (q:ℂ) d) := by
    intro w hw
    rw [mem_ball,dist_eq_norm] at hw ⊢
    convert hw using 2 <;> push_cast <;> ring
  have hG'c : ContinuousOn G' (ball ((q-c:ℝ):ℂ) d) :=
    (hGc.comp (continuous_id.add continuous_const).continuousOn hballmap).sub continuousOn_const
  have hKx' := fwdHull_sub_const_subset (c:=c) hKx
  have hKy' := fwdHull_sub_const_subset (c:=c) hKy
  have hsep₀' : Disjoint (ball ((q-c:ℝ):ℂ) d)
      (fwdHull (fun u=>W₂ u-c) y∪fwdHull (fun u=>W₁ u-c) x) :=
    (hqH'.mono_left (ball_subset_ball (by linarith [h.pp.rad_pos]))).mono_right
      (union_subset_union hKy' hKx')
  have hG'e : EqOn G' (fun z=>fwdMap R (b y) (frzChart (fun u=>W₁ u-c) x z)+R (b y))
      (ball ((q-c:ℝ):ℂ) d∩H) := by
    intro w hw
    have hwH : w+c∈H := by simpa [H,Complex.add_im] using hw.2
    have hwb := hballmap hw.1
    have hmem : w+c∈H\(fwdHull W₁ x∪fwdHull W₂ y) :=
      ⟨hwH,fun hh=>Set.disjoint_left.1 hsep₀ hwb hh⟩
    have e := (hG ⟨hwb,hwH⟩).trans (two_union_maps_eq hs ht hx hy hmem)
    dsimp [G']
    rw [e,add_sub_cancel_right,add_sub_cancel_right]
  have hread' := real_union_map_read ht hy (h.cont₁.sub continuous_const) hx.1 hz'
    hG'c hG'e hsep₀' hu' hv'
  have hleft := remote_seed_lt_real_image (h.cont₁.sub continuous_const)
    (seed_coordinate_sub_const (c:=c) hV₁) hx (by have := hzW.1;dsimp;linarith) hu'
    (isForwardSol_restrict hv' hby.2) (isForwardSol_restrict hv₁ hby.2) ht.contW' hby.1
  have hGleft : B<(G z).re := by
    have hval := congrArg Complex.re hread'
    have hB : B=frzImg R b (V₁ x-c) y+c := (hrd₁ y hy).1
    dsimp [G'] at hval
    push_cast at hval
    rw [sub_add_cancel] at hval
    simp only [Complex.sub_re,Complex.ofReal_re] at hval
    rw [hB]
    linarith
  exact ⟨hGleft,hGupper⟩

end IGBlueprint.Lib.N3_2
