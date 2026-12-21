import IGBlueprint.Lib.N28_2PastPairCalibration

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1

/-- One continuous divided-difference logarithm on the complete
live time square, normalized by its positive remote-past diagonal.
The normalization is independent of the later cutoff used for
the right-half-plane estimate. -/
theorem normalized_pair_log {I : Set ℝ} (hI : IsOpen I) (hIn : I.Nonempty)
    (hDown : ∀ t∈I,Iic t⊆I) {Q : ℝ×ℝ→ℂ}
    (hQ : ContinuousOn Q (I×ˢI)) (hNz : ∀ p∈I×ˢI,Q p≠0)
    (hPos : ∀ t∈I,∃ m≤t,∀ u≤m,∀ v,u≤v→v≤t→0<(Q (u,v)).re) :
    ∃ L : ℝ→ℝ→ℝ,ContinuousOn (Function.uncurry L) (I×ˢI) ∧
      (∀ p∈I×ˢI,ArgOf (L p.1 p.2) (Q p)) ∧
      (∀ t∈I,∀ᶠ u in atBot,|L u t|<Real.pi/2) ∧
      (∀ᶠ u in atBot,L u u=(Q (u,u)).arg) := by
  have hIc : Convex ℝ I := convex_iff_ordConnected.2 ⟨fun x hx y hy z hz=>hDown y hy hz.2⟩
  obtain ⟨t₀,ht₀⟩ := hIn
  have hSq : IsSimplyConnected (I×ˢI) := by
    letI := (hIc.prod hIc).contractibleSpace ⟨(t₀,t₀),ht₀,ht₀⟩
    exact (inferInstance : SimplyConnectedSpace (I×ˢI))
  obtain ⟨G,hG,hGe⟩ := Complex.exists_continuousOn_eqOn_exp_comp hSq (hI.prod hI) hQ
    (by rintro ⟨p,hp,he⟩;exact hNz p hp he)
  obtain ⟨m₀,hm₀,hP₀⟩ := hPos t₀ ht₀
  have hmI : m₀∈I := hDown t₀ ht₀ hm₀
  let p₀ : ℝ×ℝ := (m₀,m₀)
  have hp₀ : p₀∈I×ˢI := ⟨hmI,hmI⟩
  have hArg (p : ℝ×ℝ) (hp : p∈I×ˢI) : ArgOf (G p).im (Q p) := by
    have he : Complex.exp (G p)=Q p := hGe hp
    rw [←he]
    exact argOf_exp_im _
  obtain ⟨n,hn⟩ := ArcTurn.argOf_sub (hArg p₀ hp₀)
    (show ArgOf (Q p₀).arg (Q p₀) from ⟨hNz p₀ hp₀,(Complex.norm_mul_exp_arg_mul_I _).symm⟩)
  let L := fun u v=>(G (u,v)).im-(n:ℝ)*fullTurn
  have hLc : ContinuousOn (Function.uncurry L) (I×ˢI) :=
    (Complex.continuous_im.comp_continuousOn hG).sub continuousOn_const
  have hLa (p : ℝ×ℝ) (hp : p∈I×ˢI) : ArgOf (L p.1 p.2) (Q p) := by
    simpa [L,sub_eq_add_neg] using (argOf_add_int_mul (-n)).2 (hArg p hp)
  have hAnchor : L m₀ m₀=(Q (m₀,m₀)).arg := by
    dsimp [L]
    change (G (m₀,m₀)).im-(Q (m₀,m₀)).arg=(n:ℝ)*fullTurn at hn
    linarith
  have hDiag (u : ℝ) (hu : u≤m₀) : L u u=(Q (u,u)).arg := by
    let D := Icc u m₀
    have hMap : MapsTo (fun v : ℝ=>(v,v)) D (I×ˢI) := fun v hv=>
      ⟨hDown m₀ hmI hv.2,hDown m₀ hmI hv.2⟩
    have hC : ContinuousOn (fun v : ℝ=>(v,v)) D := (continuous_id.prodMk continuous_id).continuousOn
    have hc := hLc.comp hC hMap
    have hQc := hQ.comp hC hMap
    have hp (v : ℝ) (hv : v∈D) : 0<(Q (v,v)).re := hP₀ v hv.2 v le_rfl (hv.2.trans hm₀)
    have hPc := Complex.continuousOn_arg.comp hQc (fun v hv=>Complex.mem_slitPlane_iff.2 (Or.inl (hp v hv)))
    have hArgs (v : ℝ) (hv : v∈D) : ArgOf (L v v) (Q (v,v)) ∧ ArgOf (Q (v,v)).arg (Q (v,v)) :=
      ⟨hLa _ (hMap hv),⟨hNz _ (hMap hv),(Complex.norm_mul_exp_arg_mul_I _).symm⟩⟩
    have he := arg_lifts_sub_const isPreconnected_Icc hc hPc hArgs
      (left_mem_Icc.2 hu) (right_mem_Icc.2 hu)
    change L u u-(Q (u,u)).arg=L m₀ m₀-(Q (m₀,m₀)).arg at he
    linarith
  refine ⟨L,hLc,hLa,?_,?_⟩
  · apply eventually_small_past_pair
    intro t ht
    obtain ⟨m,hm,hP⟩ := hPos t ht
    let v := min m m₀
    have hv : v≤t := (min_le_left _ _).trans hm
    let D : Set (ℝ×ℝ) := {p|p.1≤v ∧ p.1≤p.2 ∧ p.2≤t}
    have hD : D⊆I×ˢI := fun p hp=>⟨hDown t ht (hp.2.1.trans hp.2.2),hDown t ht hp.2.2⟩
    exact ⟨v,hv,hQ.mono hD,hLc.mono hD,
      fun p hp=>hP p.1 (hp.1.trans (min_le_left _ _)) p.2 hp.2.1 hp.2.2,
      fun p hp=>hLa p (hD hp),hDiag v (min_le_right _ _)⟩
  · filter_upwards [eventually_le_atBot m₀] with u hu
    exact hDiag u hu

end IGBlueprint.Lib.N28_2
