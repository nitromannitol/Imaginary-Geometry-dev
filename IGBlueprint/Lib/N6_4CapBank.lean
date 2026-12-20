import IGBlueprint.Lib.N6_4Bank
import IGBlueprint.Lib.N37_3MushParams
import IGBlueprint.Lib.N4_1Meas

/-! Node 6.4, matched bank views over an arbitrary valid cap. An affine image
of a valid cap whose closure lies in the window of a matched chart, and whose
flat lies over a mark-free matched interval of one ray, gives two good bank
views with matching angle limits and equal readings. Thin sheared caps then
reach interior points high above the real line. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N6_4
open IGBlueprint IGBlueprint.Lib

/-- An admissible affine image of a valid cap. -/
structure CapFitsOn {v w : Word} (M : MatchChart v w) (s : Side) (C : Cap) (x ρ : ℝ) : Prop where
  pos : 0 < ρ
  ray : Icc (ρ * C.l + x) (ρ * C.r + x) ⊆ s.ray
  free : Disjoint (Icc (ρ * C.l + x) (ρ * C.r + x)) v.marks
  flat : Icc (ρ * C.l + x) (ρ * C.r + x) ⊆ M.I
  disk : ∀ z : ℂ, pt z ∈ closure (onSphere C.inside) → 0 < z.im → aff x ρ z ∈ points M.W

theorem aff_flat_on {C : Cap} {x ρ : ℝ} (hρ : 0 < ρ) {y : ℝ} (hy : y ∈ Icc C.l C.r) :
    ρ * y + x ∈ Icc (ρ * C.l + x) (ρ * C.r + x) :=
  ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩

/-- Points of the closed inside of a valid cap. -/
theorem cap_closure_pt {C : Cap} (hC : C.valid) {y : Sph} (hy : y ∈ closure (onSphere C.inside)) :
    ∃ q : ℂ, y = pt q ∧ (0 < q.im ∨ (q.im = 0 ∧ q.re ∈ Icc C.l C.r)) := by
  have hne : y ≠ pole := fun he => hC.2.2.2.2.2.2.2 (he ▸ hy)
  obtain ⟨q,rfl⟩ := OnePoint.ne_infty_iff_exists.1 hne
  exact ⟨q,rfl,N37_3Mu.closure_pt hC hy⟩

theorem cap_closure_eq {C : Cap} (hC : C.valid) :
    closure (onSphere C.inside) = (fun q : ℂ => pt q) '' {q : ℂ | pt q ∈ closure (onSphere C.inside)} := by
  ext y
  constructor
  · intro hy
    obtain ⟨q,rfl,-⟩ := cap_closure_pt hC hy
    exact ⟨q,hy,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact hq

theorem onSphere_sub_half {C : Cap} (hC : C.valid) : onSphere C.inside ⊆ half := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z,IGBlueprint.Lib.N4_1.inside_le_hWin hC hz,rfl⟩

theorem inside_pt_closure {C : Cap} {z : ℂ} (hz : z ∈ points C.inside) :
    pt z ∈ closure (onSphere C.inside) :=
  subset_closure ⟨z,hz,rfl⟩

theorem inside_im_pos {C : Cap} (hC : C.valid) {z : ℂ} (hz : z ∈ points C.inside) : 0 < z.im :=
  IGBlueprint.Lib.N4_1.inside_le_hWin hC hz

section FitsOn

variable {v w : Word} {M : MatchChart v w} {s : Side} {C : Cap} {x ρ : ℝ}

theorem CapFitsOn.aff_closure (h : CapFitsOn M s C x ρ) (hC : C.valid) {q : ℂ}
    (hq : pt q ∈ closure (onSphere C.inside)) :
    aff x ρ q ∈ points M.W ∪ Complex.ofReal '' M.I := by
  rcases N37_3Mu.closure_pt hC hq with h0 | ⟨h0,hre⟩
  · exact Or.inl (h.disk q hq h0)
  · right
    have hqr : q = (q.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    refine ⟨ρ * q.re + x,h.flat (aff_flat_on h.pos hre),?_⟩
    rw [hqr,aff_real,Complex.ofReal_re]

theorem CapFitsOn.Φ_aff (h : CapFitsOn M s C x ρ) (hC : C.valid) {q : ℂ}
    (hq : pt q ∈ closure (onSphere C.inside)) :
    (M.Φ ∘ capMap x ρ) (pt q) = pt (M.f (aff x ρ q)) :=
  M.Φ_pt _ (h.aff_closure hC hq)

theorem CapFitsOn.Φ_real (h : CapFitsOn M s C x ρ) (hC : C.valid) {y : ℝ} (hy : y ∈ Icc C.l C.r) :
    (M.Φ ∘ capMap x ρ) (realPt y) = pt (M.f ((ρ * y + x : ℝ) : ℂ)) ∧ ρ * y + x ∈ M.I := by
  refine ⟨?_,h.flat (aff_flat_on h.pos hy)⟩
  rw [show realPt y = pt (y : ℂ) from rfl,h.Φ_aff hC (IGBlueprint.Lib.N4_1.realPt_mem_closure hC hy),
    aff_real]

end FitsOn

/-- **The first bank view is good over a valid cap.** -/
theorem bankA_good_on {v : Word} (hv : v.ready) {s : Side} {C : Cap} (hC : C.valid) {x ρ : ℝ}
    (hρ : 0 < ρ) (hs : Icc (ρ * C.l + x) (ρ * C.r + x) ⊆ s.ray)
    (hm : Disjoint (Icc (ρ * C.l + x) (ρ * C.r + x)) v.marks) :
    (bankA v x ρ).good C (v.cum s |ρ * C.l + x|) s := by
  simp only [BankView.good]
  refine ⟨hv,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (N17_2Chart.continuous_aff hρ x).continuousOn
  · intro y hy y' hy' he
    obtain ⟨q,rfl,-⟩ := cap_closure_pt hC hy
    obtain ⟨q',rfl,-⟩ := cap_closure_pt hC hy'
    change pt (aff x ρ q) = pt (aff x ρ q') at he
    rw [injective_aff hρ (OnePoint.coe_injective he)]
  · intro y hy
    exact N17_2Chart.mapsTo_aff_half hρ x (onSphere_sub_half hC hy)
  · rintro ⟨y,hy,he⟩
    obtain ⟨q,rfl,-⟩ := cap_closure_pt hC hy
    exact OnePoint.coe_ne_infty _ he
  · exact (differentiable_aff x ρ).differentiableOn
  · refine ⟨continuousOn_const,fun z _ => ?_⟩
    change ArgOf 0 (deriv (aff x ρ) z)
    rw [deriv_aff]
    exact N4_5X.argOf_pos hρ
  · intro a ha b hb hab
    change (aff x ρ (a : ℂ)).re < (aff x ρ (b : ℂ)).re
    rw [aff_real,aff_real,Complex.ofReal_re,Complex.ofReal_re]
    nlinarith
  · intro y hy
    have hy' : y ∈ Icc C.l C.r := Ioo_subset_Icc_self hy
    have hyI := aff_flat_on (x := x) hρ hy'
    refine ⟨ρ * y + x,hs hyI,?_,disjoint_left.1 hm hyI,?_⟩
    · change pt (aff x ρ (y : ℂ)) = pt ((ρ * y + x : ℝ) : ℂ)
      rw [aff_real]
    · exact cum_const_of_noMarks hv.1 hs hm hyI

/-- **The second bank view is good over a valid cap**, with the same
cumulative weight. -/
theorem bankB_good_on {v w : Word} (hv : v.ordered) (hw : w.ready) {M : MatchChart v w}
    {s : Side} {C : Cap} (hC : C.valid) {x ρ : ℝ} (h : CapFitsOn M s C x ρ) :
    (bankB M x ρ).good C (v.cum s |ρ * C.l + x|) s := by
  have hρ := h.pos
  simp only [BankView.good]
  refine ⟨hw,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [cap_closure_eq hC]
    refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff
      (g := (bankB M x ρ).f) (s := {q : ℂ | pt q ∈ closure (onSphere C.inside)})).2 ?_
    refine (OnePoint.continuous_coe.comp_continuousOn
      (M.cont.comp (continuous_aff x ρ).continuousOn fun q hq => h.aff_closure hC hq)).congr ?_
    intro q hq
    exact h.Φ_aff hC hq
  · intro y hy y' hy' he
    obtain ⟨q,rfl,-⟩ := cap_closure_pt hC hy
    obtain ⟨q',rfl,-⟩ := cap_closure_pt hC hy'
    change (M.Φ ∘ capMap x ρ) (pt q) = (M.Φ ∘ capMap x ρ) (pt q') at he
    rw [h.Φ_aff hC hy,h.Φ_aff hC hy'] at he
    have e := M.inj (h.aff_closure hC hy) (h.aff_closure hC hy') (OnePoint.coe_injective he)
    rw [injective_aff hρ e]
  · rintro _ ⟨q,hq,rfl⟩
    change (M.Φ ∘ capMap x ρ) (pt q) ∈ half
    rw [h.Φ_aff hC (inside_pt_closure hq)]
    exact ⟨_,M.maps (h.disk q (inside_pt_closure hq) (inside_im_pos hC hq)),rfl⟩
  · rintro ⟨y,hy,he⟩
    obtain ⟨q,rfl,-⟩ := cap_closure_pt hC hy
    change (M.Φ ∘ capMap x ρ) (pt q) = pole at he
    rw [h.Φ_aff hC hy] at he
    exact OnePoint.coe_ne_infty _ he
  · refine (M.diff.comp (differentiable_aff x ρ).differentiableOn
      fun q hq => h.disk q (inside_pt_closure hq) (inside_im_pos hC hq)).congr ?_
    intro q hq
    change value ((M.Φ ∘ capMap x ρ) (pt q)) = M.f (aff x ρ q)
    rw [h.Φ_aff hC (inside_pt_closure hq)]
    rfl
  · refine ⟨M.lift.1.comp (continuous_aff x ρ).continuousOn
      fun q hq => h.disk q (inside_pt_closure hq) (inside_im_pos hC hq),fun q hq => ?_⟩
    have heq : EqOn (localCoord (M.Φ ∘ capMap x ρ)) (M.f ∘ aff x ρ) (points C.inside) := by
      intro q' hq'
      change value ((M.Φ ∘ capMap x ρ) (pt q')) = M.f (aff x ρ q')
      rw [h.Φ_aff hC (inside_pt_closure hq')]
      rfl
    have hqW := h.disk q (inside_pt_closure hq) (inside_im_pos hC hq)
    have hd : deriv (localCoord (M.Φ ∘ capMap x ρ)) q = deriv M.f (aff x ρ q) * ρ := by
      rw [(heq.eventuallyEq_of_mem (C.inside.isOpen.mem_nhds hq)).deriv_eq]
      have hfa : DifferentiableAt ℂ M.f (aff x ρ q) :=
        (M.diff _ hqW).differentiableAt (M.W.isOpen.mem_nhds hqW)
      rw [deriv_comp q hfa ((differentiable_aff x ρ) q),deriv_aff]
    change ArgOf (M.a (aff x ρ q)) (deriv (localCoord (M.Φ ∘ capMap x ρ)) q)
    rw [hd,mul_comm]
    exact N5_3LiftCayley.argOf_pos_rescale (M.lift.2 _ hqW) hρ
  · intro a ha b hb hab
    obtain ⟨ea,ha'⟩ := h.Φ_real hC ha
    obtain ⟨eb,hb'⟩ := h.Φ_real hC hb
    change (value ((M.Φ ∘ capMap x ρ) (realPt a))).re <
      (value ((M.Φ ∘ capMap x ρ) (realPt b))).re
    rw [ea,eb]
    exact M.mono ha' hb' (by nlinarith)
  · intro y hy
    have hy' : y ∈ Icc C.l C.r := Ioo_subset_Icc_self hy
    have hyI := aff_flat_on (x := x) hρ hy'
    obtain ⟨ey,hyM⟩ := h.Φ_real hC hy'
    have ht : ρ * y + x ∉ v.marks := disjoint_left.1 h.free hyI
    refine ⟨(M.f ((ρ * y + x : ℝ) : ℂ)).re,M.side _ hyM s (h.ray hyI),?_,
      M.marks _ hyM ht,?_⟩
    · change (M.Φ ∘ capMap x ρ) (realPt y) = pt (((M.f ((ρ * y + x : ℝ) : ℂ)).re : ℝ) : ℂ)
      rw [ey]
      congr 1
      exact Complex.ext (Complex.ofReal_re _).symm
        (by rw [Complex.ofReal_im]; exact M.real _ hyM)
    · change w.cum s _ = _
      rw [← M.cum _ hyM s (h.ray hyI)]
      exact cum_const_of_noMarks hv h.ray h.free hyI

/-- The angle limits of the two bank views over a valid cap agree. -/
theorem bank_angle_on {v w : Word} {M : MatchChart v w} {s : Side} {C : Cap} (hC : C.valid)
    {x ρ : ℝ} (h : CapFitsOn M s C x ρ) :
    ∀ y ∈ Ioo C.l C.r, ∃ l,
      Tendsto (bankB M x ρ).a (𝓝[points C.inside] (y : ℂ)) (𝓝 l) ∧
      Tendsto (bankA v x ρ).a (𝓝[points C.inside] (y : ℂ)) (𝓝 l) := by
  intro y hy
  have hy' : y ∈ Icc C.l C.r := Ioo_subset_Icc_self hy
  obtain ⟨-,hyM⟩ := h.Φ_real hC hy'
  refine ⟨0,?_,tendsto_const_nhds⟩
  have hmaps : MapsTo (aff x ρ) (points C.inside) (points M.W) :=
    fun q hq => h.disk q (inside_pt_closure hq) (inside_im_pos hC hq)
  have ht : Tendsto (aff x ρ) (𝓝[points C.inside] (y : ℂ)) (𝓝[points M.W] (aff x ρ y)) :=
    (continuous_aff x ρ).continuousWithinAt.tendsto_nhdsWithin hmaps
  rw [aff_real] at ht
  exact (M.arg_lim _ hyM).comp ht

/-- **Equal readings over a valid cap.** -/
theorem bank_read_on {k : ℝ} {v w : Word} {M : MatchChart v w} {s : Side} {C : Cap}
    (hC : C.valid) {x ρ : ℝ} (h : CapFitsOn M s C x ρ) {hv hw : HField}
    (hrel : restrictField M.W hv = coordField M.W M.f M.a (chi k) hw) :
    (bankB M x ρ).read C k hw = (bankA v x ρ).read C k hv := by
  have hρ := h.pos
  have hWU : M.W ≤ hWin := fun z hz => M.W_sub hz
  have hmaps : MapsTo (aff x ρ) (points C.inside) (points M.W) :=
    fun q hq => h.disk q (inside_pt_closure hq) (inside_im_pos hC hq)
  have hdg : DifferentiableOn ℂ (aff x ρ) (points C.inside) :=
    (differentiable_aff x ρ).differentiableOn
  have hig : InjOn (aff x ρ) (points C.inside) := (injective_aff hρ).injOn
  have hb0 : ContinuousOn (fun _ : ℂ => -chi k * 0) (points C.inside) := continuousOn_const
  have hfW : InjOn M.f (points M.W) := M.inj.mono subset_union_left
  have ha : ContinuousOn (fun z => -chi k * M.a z) (points M.W) :=
    continuousOn_const.mul M.lift.1
  have eA : (bankA v x ρ).read C k hv =
      pullAdd C.inside (aff x ρ) (fun _ => -chi k * 0) (restrictField M.W hv) := by
    rw [← N21_2.pullAdd_id_restrict hWU,
      N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) hWU continuousOn_const
        hdg hig hmaps hb0]
    unfold BankView.read coordField
    apply N4_6FieldRead.pullAdd_congr_on
    · intro q _
      rfl
    · intro q _
      change -chi k * 0 = 0 + -chi k * 0
      ring
  have eB : (bankB M x ρ).read C k hw =
      pullAdd C.inside (aff x ρ) (fun _ => -chi k * 0)
        (pullAdd M.W M.f (fun z => -chi k * M.a z) hw) := by
    have hfm : MapsTo M.f (points M.W) (points hWin) := fun z hz => M.maps hz
    rw [N4_6FieldCompose.pullAdd_comp M.diff hfW hfm ha hdg hig hmaps hb0]
    unfold BankView.read coordField
    apply N4_6FieldRead.pullAdd_congr_on
    · intro q hq
      change value ((M.Φ ∘ capMap x ρ) (pt q)) = M.f (aff x ρ q)
      rw [h.Φ_aff hC (inside_pt_closure hq)]
      rfl
    · intro q _
      change -chi k * M.a (aff x ρ q) = -chi k * M.a (aff x ρ q) + -chi k * 0
      ring
  rw [eA,eB,hrel]
  rfl

end IGBlueprint.Lib.N6_4
