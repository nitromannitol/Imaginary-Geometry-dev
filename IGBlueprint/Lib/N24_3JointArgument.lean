import IGBlueprint.Lib.N24_3CombinedLogExtension

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N29_1

/-- A nonzero jointly continuous phase on a closed reciprocal collar
extends its actual interior absolute argument jointly in time and space.
A single fixed interior reference point is used throughout the local
parameter neighborhood, retaining the integer lift. -/
theorem joint_absolute_arg_extension {Ω : Type} [TopologicalSpace Ω]
    {S : Set Ω} {t : Ω} (ht : t∈S) {q : ℂ} (hq : ‖q‖=1) {r : ℝ} (hr : 0< r)
    {E : Ω× ℂ→ℂ} {b : Ω× ℂ→ℝ}
    (hE : ContinuousOn E (S×ˢ(closedBall 0 1∩ball q r))) (hE0 : E (t,q)≠0)
    (hb : ContinuousOn b (S×ˢ(D∩ball q r)))
    (hArg : ∀ x∈S×ˢ(D∩ball q r),ArgOf (b x) (E x)) :
    ∃ A : Set Ω,A∈𝓝[S] t ∧ t∈A ∧ A⊆S ∧ ∃ δ>0,δ≤ r ∧ ∃ M : Ω× ℂ→ℝ,
      ContinuousOn M (A×ˢ(closedBall 0 1∩ball q δ)) ∧
      EqOn M b (A×ˢ(D∩ball q δ)) := by
  classical
  let U := closedBall (0:ℂ) 1∩ball q r
  have hqU : q∈U := ⟨mem_closedBall_zero_iff.2 hq.le,mem_ball_self hr⟩
  have hC := (hE (t,q) ⟨ht,hqU⟩).div_const (E (t,q))
  have hSlit : E (t,q)/E (t,q)∈Complex.slitPlane := by rw [div_self hE0];exact Complex.one_mem_slitPlane
  have he := hC.tendsto.eventually (Complex.isOpen_slitPlane.mem_nhds hSlit)
  rw [nhdsWithin_prod_eq] at he
  obtain ⟨A,hAt,V,hV,hAV⟩ := Filter.mem_prod_iff.1 he
  obtain ⟨Z,hZ,hZsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hV
  obtain ⟨δ₀,hδ₀,hδZ⟩ := Metric.mem_nhds_iff.1 hZ
  let A' := A∩S
  have hA' : A'∈𝓝[S] t := inter_mem hAt self_mem_nhdsWithin
  have hAS : A'⊆S := inter_subset_right
  have htA : t∈A' := mem_of_mem_nhdsWithin ht hA'
  let δ := min δ₀ r
  have hδ : 0<δ := lt_min hδ₀ hr
  let W := closedBall (0:ℂ) 1∩ball q δ
  let D' := D∩ball q δ
  have hWU : W⊆U := inter_subset_inter_right _ (ball_subset_ball (min_le_right _ _))
  have hD'W : D'⊆W := inter_subset_inter_left _ ball_subset_closedBall
  have hAA : A'⊆A := inter_subset_left
  have hSl (x : Ω× ℂ) (hx : x∈A'×ˢW) : E x/E (t,q)∈Complex.slitPlane :=
    hAV ⟨hAA hx.1,hZsub ⟨hδZ (ball_subset_ball (min_le_left _ _) hx.2.2),hWU hx.2⟩⟩
  let L := fun x=>Complex.log (E x/E (t,q))
  have hLc : ContinuousOn L (A'×ˢW) := ((hE.mono (prod_mono hAS hWU)).div_const _).clog hSl
  have hqcl : q∈closure D := by rw [show (D:Set ℂ)=Metric.ball 0 1 from rfl,closure_ball (0:ℂ) one_ne_zero];exact mem_closedBall_zero_iff.2 hq.le
  obtain ⟨w,hwB,hwD⟩ := mem_closure_iff_nhds.1 hqcl (ball q δ) (ball_mem_nhds _ hδ)
  have hwW : w∈W := hD'W ⟨hwD,hwB⟩
  let M (x : Ω× ℂ) := b (x.1,w)-(L (x.1,w)).im+(L x).im
  have hRef : MapsTo (fun x : Ω× ℂ=>(x.1,w)) (A'×ˢW) (A'×ˢW) := fun x hx=>⟨hx.1,hwW⟩
  have hRefB : MapsTo (fun x : Ω× ℂ=>(x.1,w)) (A'×ˢW) (S×ˢ(D∩ball q r)) :=
    fun x hx=>⟨hAS hx.1,hwD,ball_subset_ball (min_le_right _ _) hwB⟩
  have hMc : ContinuousOn M (A'×ˢW) :=
    ((hb.comp (continuous_fst.prodMk continuous_const).continuousOn hRefB).sub
      (Complex.continuous_im.comp_continuousOn (hLc.comp (continuous_fst.prodMk continuous_const).continuousOn hRef))).add
      (Complex.continuous_im.comp_continuousOn hLc)
  refine ⟨A',hA',htA,hAS,δ,hδ,min_le_right _ _,M,hMc,?_⟩
  intro x hx
  let a := x.1
  have ha : a∈A' := hx.1
  let R (z : ℂ) := M (a,z)
  let B (z : ℂ) := b (a,z)
  have hRc : ContinuousOn R D' := hMc.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun z hz=>⟨ha,hD'W hz⟩)
  have hBc : ContinuousOn B D' := hb.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun z hz=>⟨hAS ha,hz.1,ball_subset_ball (min_le_right _ _) hz.2⟩)
  have hPhase (z : ℂ) (hz : z∈D') : cis (B z)=(E (t,q)/(‖E (t,q)‖:ℂ))*cis (L (a,z)).im := by
    have h₁ := hArg (a,z) ⟨hAS ha,hz.1,ball_subset_ball (min_le_right _ _) hz.2⟩
    have h₂ := argOf_exp_im (L (a,z))
    rw [show Complex.exp (L (a,z))=E (a,z)/E (t,q) from Complex.exp_log (div_ne_zero h₁.1 hE0)] at h₂
    have h₃ := congrArg (fun w : ℂ=>w*E (t,q)) h₂.2
    rw [norm_div,Complex.ofReal_div,div_mul_cancel₀ _ hE0] at h₃
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.2 h₁.1).ne')
    refine h₁.2.symm.trans (h₃.trans ?_)
    ring
  have hEq (z : ℂ) (hz : z∈D') : cis (R z)=cis (B z) := by
    have hw : w∈D' := ⟨hwD,hwB⟩
    change cis (B w-(L (a,w)).im+(L (a,z)).im)=cis (B z)
    rw [N21_2.cis_add,sub_eq_add_neg,N21_2.cis_add,SW.cis_neg,hPhase w hw,hPhase z hz]
    have hcn : cis (L (a,w)).im≠0 := Complex.exp_ne_zero _
    field_simp [hcn]
  haveI : PreconnectedSpace D' := Subtype.preconnectedSpace
    (s:=D') ((convex_ball (0:ℂ) 1).inter (convex_ball q δ)).isPreconnected
  let f (z : D') : ℂ := (R z:ℂ)*Complex.I
  let g (z : D') : ℂ := (B z:ℂ)*Complex.I
  have hfg : f=g := Complex.isCoveringMap_exp.eq_of_comp_eq
    ((Complex.continuous_ofReal.comp_continuousOn hRc).mul continuousOn_const).domRestrict
    ((Complex.continuous_ofReal.comp_continuousOn hBc).mul continuousOn_const).domRestrict
    (funext fun z=>Subtype.ext (hEq z z.2)) ⟨w,⟨hwD,hwB⟩⟩ (by simp [f,g,R,B,M])
  have h := congrArg Complex.im (congrFun hfg ⟨x.2,hx.2⟩)
  simpa [f,g,R,B,a,Complex.mul_im] using h

end IGBlueprint.Lib.N24_3
