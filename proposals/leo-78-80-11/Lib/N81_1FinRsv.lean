import IGBlueprint.Lib.N81_1FinRsvA

/-!
# Node 81.1: `ResamplingReversal`, second part: lenses, and the theorem

Taken over from `81.1/P18_resamplingReversal.lean` of the other group (lines 1078 to 1779), text and names unchanged.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root811

-- the curve space keeps only the topology of its metric, as elsewhere in the library
attribute [-instance] curveTopology

namespace Piece

open IGBlueprint.Lib

section Lines

open Function IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin

/-! ### The half turn of the log plane -/

/-- The half turn in the compactified coordinates. -/
def nS : Sph ≃ₜ Sph := (Homeomorph.neg ℂ).onePointCongr

theorem nS_pt (w : ℂ) : nS (pt w) = pt (-w) := rfl

theorem pk_neg (z : ℂ) : pk (-z) = -pk z := by
  refine Complex.ext ?_ ?_
  · rw [pk_re,Complex.neg_re,Complex.neg_re,squeeze_neg,pk_re]
  · rw [pk_im,Complex.neg_re,Complex.neg_im,Complex.neg_im,squeeze_neg,squeeze_neg,abs_neg,pk_im]; ring

theorem exp_neg {w : ℂ} (hw : w ∈ Diam ∨ w = 1 ∨ w = -1) :
    expPacked (nS (pt w)) = invert (expPacked (pt w)) := by
  rw [nS_pt]
  rcases hw with hw | rfl | rfl
  · rw [←pk_unpk hw,←pk_neg,xp_pk,xp_pk,
      SphereTopology.invert_pt_of_ne (Complex.exp_ne_zero _),Complex.exp_neg]
  · rw [xp_one,xp_neg,SphereTopology.invert_pole]
  · rw [neg_neg,xp_one,xp_neg,SphereTopology.invert_pt_zero]

theorem arc_ngl (f : ℝ → ℂ) (t : ℝ) : pt (lineArc (ngl f) t) = nS (pt (lineArc f (1-t))) := by
  rw [nS_pt]
  by_cases h0 : t ≤ 0
  · rw [lineArc,lineArc,ite_eq_left h0,ite_eq_right (by linarith),ite_eq_left (by linarith)]
  · by_cases h1 : 1 ≤ t
    · rw [lineArc,lineArc,ite_eq_right h0,ite_eq_left h1,ite_eq_left (by linarith),neg_neg]
    · have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨not_le.1 h0,not_le.1 h1⟩
      rw [lineArc_mid ht,lineArc_mid ⟨by linarith [ht.2],by linarith [ht.1]⟩,lt_one_sub ht,←pk_neg]
      rfl

/-- The half turn of a passage, run backwards. -/
def ng (a : Passage) : Passage := ⟨univ,ngl a.pos,0,0⟩

theorem rev_fun {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) :
    (Curve.ofFun F).rev = Curve.ofFun fun t => F (1-t) := by
  let p : RawCurve := ⟨fun u => F u,hF.domRestrict⟩
  rw [N1_2.ofFun_eq_ofRaw (q := p) fun _ => rfl,N17_2Rev.rev_ofRaw]
  exact (N1_2.ofFun_eq_ofRaw (q := N17_2Rev.revRaw p) fun u => rfl).symm

theorem mem_arc (f : ℝ → ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    lineArc f t ∈ Diam ∨ lineArc f t = 1 ∨ lineArc f t = -1 := by
  rcases Icc_cases ht with rfl | rfl | h
  · exact Or.inr (Or.inr lineArc_zero)
  · exact Or.inr (Or.inl lineArc_one)
  · exact Or.inl (lineArc_mem h)

/-- The reversed curve is lifted by the half turn of a lift. -/
theorem ng_lifts {a : Passage} {A : Curve} (ha : a.lifts A) : (ng a).lifts (invertedReverse A) := by
  have pa := (proper_of_line ha.1).1
  have pn := proper_ngl pa
  refine ⟨⟨rfl,pn.cont,pn.inj,pn.lo,pn.hi⟩,?_⟩
  have h1 : ContinuousOn (fun t => expPacked (pt (lineArc a.pos (1-t)))) unitInterval :=
    (exp_arc_cont pa).comp (continuous_const.sub continuous_id).continuousOn
      fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩
  rw [exp_fun (a := ng a) pn,←ha.2,exp_fun pa]
  unfold invertedReverse
  rw [rev_fun (exp_arc_cont pa),N62_7Fin.map_ofFun h1 (SphereTopology.continuous_invert.comp_continuousOn h1)]
  refine N1_2.ofFun_congr fun t ht => ?_
  rw [show (ng a).pos = ngl a.pos from rfl,arc_ngl,exp_neg (mem_arc a.pos ⟨by linarith [ht.2],by linarith [ht.1]⟩)]

/-- A lift on another sheet is a lift. -/
theorem trans_lifts {a : Passage} {A : Curve} (ha : a.lifts A) (n : ℤ) : (a.translate n).lifts A := by
  have pa := (proper_of_line ha.1).1
  have h := proper_deck pa n
  refine ⟨⟨ha.1.1,h.cont,h.inj,h.lo,h.hi⟩,?_⟩
  rw [exp_fun (a := a.translate n) h,←ha.2,exp_fun pa]
  refine N1_2.ofFun_congr fun t _ => ?_
  rw [N36_2Fin.arc_deck (j := n) (f := a.pos) (g := (a.translate n).pos) rfl,N36_2Fin.expPacked_dk]

/-! ### Lenses at another scale -/

theorem dil_entry (l : Lens) (r : ℝ) : (dil l r).entry = l.entry := by
  show (dil l r).chart (pt 0) = l.chart (pt 0)
  rw [dil_pt,mul_zero]

/-- Crossings do not see the scale. -/
theorem crosses_dil {l : Lens} {r : ℝ} {q : Curve} (h : (dil l r).crosses q) : l.crosses q := by
  unfold Lens.crosses at h ⊢
  rw [dil_entry] at h
  exact h

/-- The traversal in the chart of another scale. -/
theorem trav_dil {l : Lens} (hv : l.valid) {r : ℝ} (hr : 0 < r) {q : Curve} (hq : l.crosses q) :
    ((dil l r).traversal q).map (dilation r) = l.traversal q := by
  have hv' := valid_dil hr hv
  have htr : (q.between l.entry l.exit).trace ⊆ closure l.room := by rw [hq.2.1]; exact inter_subset_right
  have hc := N61_1.continuous_dilation hr.ne'
  have e : (dil l r).traversal q = (q.between l.entry l.exit).map (InverseOn (dil l r).chart (closure half)) := by
    unfold Lens.traversal
    rw [dil_entry]; rfl
  rw [e,cmap_comp ((N29_8Prop.continuousOn_inverse hv').mono htr) hc.continuousOn]
  refine cmap_congr fun x hx => ?_
  obtain ⟨y,hy,rfl⟩ := hv'.2.2.2.1.surjOn (show x ∈ closure (dil l r).room from htr hx)
  rw [Function.comp_apply,N6_4Fin.inverseOn_eq hv'.2.2.2.1.injOn hy]
  exact (N6_4Fin.inverseOn_eq hv.2.2.2.1.injOn (PocketExist.mapsTo_dil_closure hr hy)).symm

/-- The chordal law with the two weights at the seed does not depend on the scale. -/
theorem adj_scale {k : ℝ} (hk : 0 < k) (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    (chordal k (.adjacent a b)).map (fun A => A.map (dilation r)) = chordal k (.adjacent a b) := by
  have h1 := N61_1.chordal_wdil' (w := .adjacent a b) hk (N3_2.ordered_adj a b) hr
  have h2 : N61_1.wdil r (.adjacent a b) = .adjacent a b := by simp [N61_1.wdil,Word.adjacent]
  rw [h2] at h1
  exact h1.symm

/-- Under the component law the first path has an ordered partner. -/
theorem partner {p : PairParameters} {A : Curve} {M : Measure Curve} [IsProbabilityMeasure M]
    (h : pairComponents p A M) : ∃ B, orderedLifts (heldLift A) (relativeLift (heldLift A) B) (A,B) := by
  obtain ⟨B,hB,-⟩ := h.2.2.2.exists
  exact ⟨B,hB⟩

/-- The laws of the component rule hold for all incident lenses, scaled or not. -/
theorem laws_all {p : PairParameters} {A : Curve} {M : Measure Curve} (hk : 0 < p.q) [IsProbabilityMeasure M]
    (h : pairComponents p A M) :
    (∀ l : Lens, l.incident (heldLift A) ((heldLift A).translate 1) →
      HasLawOn M (fun B => l.traversal (relativeLift (heldLift A) B).packedLine) (chordal p.q p.word)) ∧
    AcrossLenses M (fun l => l.incident (heldLift A) ((heldLift A).translate 1))
      fun l B => l.traversal (relativeLift (heldLift A) B).packedLine := by
  obtain ⟨B₀,hB₀⟩ := partner h
  obtain ⟨-,h1,h2,h3⟩ := h
  set a := heldLift A
  have ha := (core_of_ordered hB₀).lf
  have ha1 := proper_deck ha 1
  have key (l : Lens) (hl : l.incident a (a.translate 1)) :
      ∃ r : ℝ, 0 < r ∧ (dil l r) ∈ {l : Lens | l.incident a (a.translate 1) ∧ l.scaled} := by
    obtain ⟨r,hr,hs⟩ := scale_exists (exists_walls (a := a) (c := a.translate 1) ha ha1 hl.1 hl.2.2).1
    exact ⟨r,hr,incident_dil hr hl,hs⟩
  have hae (l : Lens) (hl : l.incident a (a.translate 1)) {r : ℝ} (hr : 0 < r)
      (hd : (dil l r) ∈ {l : Lens | l.incident a (a.translate 1) ∧ l.scaled}) :
      (fun B => ((dil l r).traversal (relativeLift a B).packedLine).map (dilation r)) =ᵐ[M]
        fun B => l.traversal (relativeLift a B).packedLine := by
    filter_upwards [h3] with B hB
    exact trav_dil hl.1 hr (crosses_dil (hB.2.1 _ hd))
  constructor
  · intro l hl
    obtain ⟨r,hr,hd⟩ := key l hl
    obtain ⟨h4,h5⟩ := h1 _ hd
    have hm := N61_1.measurable_cmap (N61_1.continuous_dilation hr.ne')
    refine ⟨(hm.comp_aemeasurable h4).congr (hae l hl hr hd),?_⟩
    rw [←Measure.map_congr (hae l hl hr hd)]
    have h6 : M.map (fun B => ((dil l r).traversal (relativeLift a B).packedLine).map (dilation r)) =
        (M.map fun B => (dil l r).traversal (relativeLift a B).packedLine).map fun X => X.map (dilation r) :=
      (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable h4).symm
    rw [h6,h5]
    exact adj_scale hk _ _ hr
  · intro n l hl hi
    choose r hr hd using fun i => key (l i) (hl i)
    have h4 := h2 n (fun i => dil (l i) (r i)) hd hi
    have h5 := h4.comp (fun i (X : Curve) => X.map (dilation (r i)))
      fun i => N61_1.measurable_cmap (N61_1.continuous_dilation (hr i).ne')
    exact h5.congr fun i => hae (l i) (hl i) (hr i) (hd i)

/-! ### A lens after the half turn -/

/-- The half turn of a lens. -/
def nl (l : Lens) : Lens :=
  ⟨⟨(Homeomorph.neg ℂ) '' points l.dom,(Homeomorph.neg ℂ).isOpenMap _ l.dom.isOpen⟩,
    fun x => nS (l.chart (exchange x)),
    fun z w => l.turn (-z⁻¹) (-w⁻¹) + (Real.pi - z.arg - w.arg)⟩

section HalfTurnLens

variable {l : Lens}

theorem room_nl (l : Lens) : (nl l).room = nS '' l.room := by
  show packed '' ((Homeomorph.neg ℂ) '' points l.dom) = nS '' (packed '' points l.dom)
  rw [image_image,image_image]
  exact image_congr fun w _ => (congrArg pt (pk_neg w))

theorem entry_nl (l : Lens) : (nl l).entry = nS l.exit := by
  show nS (l.chart (exchange (pt 0))) = _
  rw [N6_3.exchange_zero]; rfl

theorem exit_nl (l : Lens) : (nl l).exit = nS l.entry := by
  show nS (l.chart (exchange pole)) = _
  rw [N6_3.exchange_pole]; rfl

theorem inv_mem {z : ℂ} (hz : z ∈ closure H \ {0}) : -z⁻¹ ∈ closure H \ {0} := by
  have h0 : z ≠ 0 := hz.2
  refine ⟨mem_clH.2 ?_,neg_ne_zero.2 (inv_ne_zero h0)⟩
  rw [Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
  exact div_nonneg (mem_clH.1 hz.1) (Complex.normSq_nonneg _)

theorem inv_memH {z : ℂ} (hz : z ∈ H) : -z⁻¹ ∈ H := by
  have h1 : 0 < z.im := hz
  have h0 : z ≠ 0 := by rintro rfl; simp at h1
  show 0 < (-z⁻¹).im
  rw [Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
  exact div_pos h1 (Complex.normSq_pos.2 h0)

theorem liftMap_nl (h : LiftOK l) {z : ℂ} (hz : z ∈ closure H \ {0}) :
    (nl l).liftMap z = -l.liftMap (-z⁻¹) := by
  show unpack (nS (l.chart (exchange (pt z)))) = _
  rw [N6_3.exchange_pt hz.2,h.chart _ (inv_mem hz),nS_pt,←pk_neg,unpack_pk]

theorem bij_exchange {S : Set Sph} (h : MapsTo exchange S S) : BijOn exchange S S :=
  ⟨h,(show Involutive exchange from N3_2.exchange_exchange).injective.injOn,
    fun x hx => ⟨exchange x,h hx,N3_2.exchange_exchange x⟩⟩

theorem turn_nl {z w : ℂ} {t : ℝ} {f : ℂ → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (hzw : z ≠ w)
    (h : ArgOf t ((f (-w⁻¹) - f (-z⁻¹))/(-w⁻¹ - -z⁻¹))) :
    ArgOf (t + (Real.pi - z.arg - w.arg)) ((-f (-w⁻¹) - -f (-z⁻¹))/(w-z)) := by
  have hzw' : w - z ≠ 0 := sub_ne_zero.2 (Ne.symm hzw)
  set q := (f (-w⁻¹) - f (-z⁻¹))/(-w⁻¹ - -z⁻¹) with hq
  have e : (-f (-w⁻¹) - -f (-z⁻¹))/(w-z) = -(q*(z⁻¹*w⁻¹)) := by
    have h1 : -w⁻¹ - -z⁻¹ = (w-z)*(z⁻¹*w⁻¹) := by field_simp; ring
    have h2 : (w-z)*(z⁻¹*w⁻¹) ≠ 0 := mul_ne_zero hzw' (mul_ne_zero (inv_ne_zero hz) (inv_ne_zero hw))
    have h3 : f (-w⁻¹) - f (-z⁻¹) = q*((w-z)*(z⁻¹*w⁻¹)) := by rw [hq,h1,div_mul_cancel₀ _ h2]
    rw [show -f (-w⁻¹) - -f (-z⁻¹) = -(f (-w⁻¹) - f (-z⁻¹)) by ring,h3]
    field_simp
  obtain ⟨h1,h2⟩ := h
  have cinv (u : ℂ) (hu : u ≠ 0) : u⁻¹ = ((‖u‖⁻¹ : ℝ) : ℂ) * Complex.exp (((-u.arg : ℝ) : ℂ)*Complex.I) := by
    conv_lhs => rw [←Complex.norm_mul_exp_arg_mul_I u]
    rw [mul_inv,←Complex.exp_neg]; push_cast; ring_nf
  rw [e]
  refine ⟨neg_ne_zero.2 (mul_ne_zero h1 (mul_ne_zero (inv_ne_zero hz) (inv_ne_zero hw))),?_⟩
  rw [norm_neg,norm_mul,norm_mul,norm_inv,norm_inv]
  conv_lhs => rw [h2,cinv z hz,cinv w hw]
  have hpi : (-1 : ℂ) = Complex.exp ((Real.pi : ℂ)*Complex.I) := Complex.exp_pi_mul_I.symm
  have hc : cis (t + (Real.pi - z.arg - w.arg)) = cis t * (Complex.exp ((Real.pi : ℂ)*Complex.I) *
      (Complex.exp (((-z.arg : ℝ) : ℂ)*Complex.I) * Complex.exp (((-w.arg : ℝ) : ℂ)*Complex.I))) := by
    unfold cis
    rw [←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
    congr 1; push_cast; ring
  rw [hc,←hpi]
  push_cast; ring

theorem arg_cont : ContinuousOn Complex.arg (closure H \ {0}) := by
  intro z hz
  rcases (mem_clH.1 hz.1).eq_or_lt with h | h
  · by_cases hr : 0 < z.re
    · exact (Complex.continuousAt_arg (Or.inl hr)).continuousWithinAt
    · have hr' : z.re < 0 := lt_of_le_of_ne (not_lt.1 hr) fun h0 => hz.2 (Complex.ext h0 h.symm)
      exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero hr' h.symm).mono fun w hw => mem_clH.1 hw.1
  · exact (Complex.continuousAt_arg (Or.inr h.ne')).continuousWithinAt

/-- The half turn of a lens is a lens. -/
theorem valid_nl (hv : l.valid) (h : LiftOK l) : (nl l).valid := by
  obtain ⟨⟨hH,hU,hbij,hcont,hdiff⟩,h2,h3,h4,h5⟩ := hv
  have mh := N17_2Raw.mapsTo_exchange_half
  have he : EqOn (pt ∘ unpack ∘ (nl l).chart) (nS ∘ (pt ∘ unpack ∘ l.chart) ∘ exchange) half := by
    rintro _ ⟨z,hz,rfl⟩
    have hz' := N36_2Fin.H_sub hz
    show pt ((nl l).liftMap z) = nS (pt (unpack (l.chart (exchange (pt z)))))
    rw [liftMap_nl h hz',N6_3.exchange_pt hz'.2]; rfl
  have hon : onSphere (nl l).dom = nS '' onSphere l.dom := by
    show pt '' ((Homeomorph.neg ℂ) '' points l.dom) = nS '' (pt '' points l.dom)
    rw [image_image,image_image]; rfl
  refine ⟨⟨hH,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · rw [hon]
    exact ⟨nS.isOpenMap _ hU.1,hU.2.image _ nS.continuous.continuousOn⟩
  · rw [hon]
    exact ((nS.injective.injOn.bijOn_image).comp (hbij.comp (bij_exchange mh))).congr he.symm
  · exact (nS.continuous.comp_continuousOn (hcont.comp N17_2Rev.continuous_exchange.continuousOn mh)).congr he
  · rintro z hz -
    obtain ⟨z',hz',e⟩ := hz
    obtain rfl : z' = z := OnePoint.coe_injective e
    have h0 := (N36_2Fin.H_sub hz').2
    have h6 : DifferentiableAt ℂ l.liftMap (-z'⁻¹) := hdiff _ ⟨_,inv_memH hz',rfl⟩ (OnePoint.coe_ne_infty _)
    have h7 : (nl l).liftMap =ᶠ[𝓝 z'] fun w => -l.liftMap (-w⁻¹) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz'] with w hw
      exact liftMap_nl h (N36_2Fin.H_sub hw)
    have h8 : DifferentiableAt ℂ (fun w : ℂ => -w⁻¹) z' := (differentiableAt_inv h0).neg
    have h9 : DifferentiableAt ℂ (fun w => -l.liftMap (-w⁻¹)) z' := (h6.comp z' h8).neg
    exact h9.congr_of_eventuallyEq h7
  · intro x hx
    obtain ⟨w,hw,e⟩ := h2 (mh hx)
    refine ⟨-w,mem_image_of_mem _ hw,?_⟩
    show pt (pk (-w)) = nS (l.chart (exchange x))
    rw [pk_neg,←e]; rfl
  · exact nS.continuous.comp_continuousOn (h3.comp N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange)
  · rw [room_nl,←nS.image_closure]
    exact (nS.injective.injOn.bijOn_image).comp (h4.comp (bij_exchange N3_2.mapsTo_exchange))
  · have hi : ContinuousOn (fun z : ℂ => -z⁻¹) (closure H \ {0}) :=
      fun z hz => (continuousAt_inv₀ hz.2).neg.continuousWithinAt
    have h6 : ContinuousOn (fun q : ℂ × ℂ => ((-q.1⁻¹,-q.2⁻¹) : ℂ × ℂ))
        {z | z.1 ∈ closure H \ {0} ∧ z.2 ∈ closure H \ {0} ∧ z.1 ≠ z.2} :=
      (hi.comp continuousOn_fst fun q hq => hq.1).prodMk (hi.comp continuousOn_snd fun q hq => hq.2.1)
    refine (h5.1.comp h6 fun q hq => ⟨inv_mem hq.1,inv_mem hq.2.1,
      fun e => hq.2.2 (inv_injective (neg_injective e))⟩).add
      ((continuousOn_const.sub (arg_cont.comp continuousOn_fst fun q hq => hq.1)).sub
        (arg_cont.comp continuousOn_snd fun q hq => hq.2.1))
  · intro z hz w hw hzw
    obtain ⟨h6,h7⟩ := h5.2 _ (inv_mem hz) _ (inv_mem hw) fun e => hzw (inv_injective (neg_injective e))
    refine ⟨?_,?_⟩
    · rw [liftMap_nl h hz,liftMap_nl h hw]
      exact turn_nl hz.2 hw.2 hzw h6
    · show l.turn _ _ + _ = l.turn _ _ + _
      rw [h7]; ring

theorem flip_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1-t ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [ht.2],by linarith [ht.1]⟩

theorem arc_flip (f : ℝ → ℂ) (t : ℝ) : pt (lineArc (ngl f) (1-t)) = nS (pt (lineArc f t)) := by
  rw [arc_ngl,sub_sub_cancel]

/-- The bank on one side becomes the bank on the other side. -/
theorem bank_nl (l : Lens) (s : Side) : bank (nl l).chart s = nS '' bank l.chart s.opp := by
  unfold bank
  rw [show (nl l).chart = nS ∘ l.chart ∘ exchange from rfl,image_comp,image_comp]
  congr 2
  have h := DefectA03.image_exchange_ray s
  rw [←h,image_image]
  simp only [N3_2.exchange_exchange,image_id']

/-- One wall after the half turn. -/
theorem wall_nl (hv : l.valid) {a : Passage} (ha : ProperLine a.pos) {s : Side}
    (hp : a.packedLine.precedes l.entry l.exit)
    (hb : (a.packedLine.between l.entry l.exit).openTrace = bank l.chart s) :
    (ng a).packedLine.precedes (nl l).entry (nl l).exit ∧
      ((ng a).packedLine.between (nl l).entry (nl l).exit).openTrace = bank (nl l).chart s.opp := by
  obtain ⟨s₀,s₁,h0,h01,h1,hen,hex,hbk⟩ := wall_times ha (entry_ne_exit hv) hp hb
  have m0 : s₀ ∈ Icc (0 : ℝ) 1 := ⟨h0,h01.le.trans h1⟩
  have m1 : s₁ ∈ Icc (0 : ℝ) 1 := ⟨h0.trans h01.le,h1⟩
  have pn : ProperLine (ng a).pos := proper_ngl ha
  have e1 : (nl l).entry = pt (lineArc (ng a).pos (1-s₁)) := by
    rw [entry_nl,hex]; exact (arc_flip a.pos s₁).symm
  have e2 : (nl l).exit = pt (lineArc (ng a).pos (1-s₀)) := by
    rw [exit_nl,hen]; exact (arc_flip a.pos s₀).symm
  have h2 : 1-s₁ < 1-s₀ := by linarith
  rw [e1,e2]
  refine ⟨(precedes_iff pn (flip_Icc m1) (flip_Icc m0)).2 h2.le,?_⟩
  rw [(between_eq pn (flip_Icc m1) (flip_Icc m0) h2).2,bank_nl,show s.opp.opp = s by cases s <;> rfl,hbk]
  ext x; constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨_,⟨_,⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,rfl⟩,rfl⟩,(arc_ngl a.pos t).symm⟩
  · rintro ⟨_,⟨_,⟨t,ht,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,rfl⟩,arc_flip a.pos t⟩

/-- The half turn of a lens lies between the reversed lines. -/
theorem incident_nl {a c : Passage} (ha : ProperLine a.pos) (hc : ProperLine c.pos) (h : l.incident a c) :
    (nl l).incident (ng c) (ng a) := by
  obtain ⟨hv,hC,hw⟩ := h
  have hok := (exists_walls ha hc hv hw).1
  obtain ⟨a1,a2⟩ := wall_nl hv ha hw.1 hw.2.2.1
  obtain ⟨c1,c2⟩ := wall_nl hv hc hw.2.1 hw.2.2.2
  refine ⟨valid_nl hv hok,?_,c1,a1,c2,a2⟩
  have hg : (ng c).gapRegion (ng a) = (Homeomorph.neg ℂ) '' a.gapRegion c := by
    ext z; constructor
    · intro hz
      exact ⟨-z,⟨(down_ngl a.pos z).1 hz.2,(up_ngl c.pos z).1 hz.1⟩,neg_neg z⟩
    · rintro ⟨w,hw,rfl⟩
      refine ⟨(up_ngl c.pos (-w)).2 ?_,(down_ngl a.pos (-w)).2 ?_⟩
      · rw [neg_neg]; exact hw.2
      · rw [neg_neg]; exact hw.1
  rw [hg]
  exact N30_1ExteriorNormalization.isComp_image_equiv hC (Homeomorph.neg ℂ).toEquiv
    (Homeomorph.neg ℂ).continuous.continuousOn (Homeomorph.neg ℂ).symm.continuous.continuousOn

/-- The traversal of a line on another sheet. -/
theorem trav_dl (hv : l.valid) (h : LiftOK l) {b : Passage} (hb : ProperLine b.pos) (hq : l.crosses b.packedLine)
    (j : ℤ) : (N36_2Fin.dl l j).traversal (b.translate j).packedLine = l.traversal b.packedLine := by
  obtain ⟨hp,htr,-⟩ := hq
  have hv' := N36_2Fin.valid_dl hv h j
  obtain ⟨S,hS,hSe⟩ := packed_point hb hp.1
  obtain ⟨S',hS',hSe'⟩ := packed_point hb hp.2.1
  have hle : S ≤ S' := by rw [hSe,hSe'] at hp; exact (precedes_iff hb hS hS').1 hp
  have hlt : S < S' := lt_of_le_of_ne hle fun h => entry_ne_exit hv (by rw [hSe,hSe',h])
  have pn : ProperLine (b.translate j).pos := proper_deck hb j
  have ed (t : ℝ) : pt (lineArc (b.translate j).pos t) = N36_2Fin.dk j (pt (lineArc b.pos t)) :=
    N36_2Fin.arc_deck rfl t
  obtain ⟨φ,hφ⟩ := packed_par hb
  obtain ⟨ψ,hψ⟩ := packed_par pn
  have e1 : (N36_2Fin.dl l j).entry = pt (lineArc (b.translate j).pos S) := by rw [ed,←hSe]; rfl
  have e2 : (N36_2Fin.dl l j).exit = pt (lineArc (b.translate j).pos S') := by rw [ed,←hSe']; rfl
  have hin (t : ℝ) (ht : t ∈ Icc S S') : pt (lineArc b.pos t) ∈ closure l.room := by
    have h1 : pt (lineArc b.pos t) ∈ (b.packedLine.between l.entry l.exit).trace := by
      rw [hSe,hSe',(between_eq hb hS hS' hlt).1]; exact ⟨_,⟨t,ht,rfl⟩,rfl⟩
    rw [htr] at h1; exact h1.2
  have hin' (t : ℝ) (ht : t ∈ Icc S S') : pt (lineArc (b.translate j).pos t) ∈ closure (N36_2Fin.dl l j).room := by
    rw [N36_2Fin.room_dl,←(N36_2Fin.dk j).image_closure,ed]
    exact ⟨_,hin t ht,rfl⟩
  have hc1 : ContinuousOn (InverseOn l.chart (closure half)) ((fun t => pt (lineArc b.pos t)) '' Icc S S') :=
    (N29_8Prop.continuousOn_inverse hv).mono (by rintro _ ⟨t,ht,rfl⟩; exact hin t ht)
  have hc2 : ContinuousOn (InverseOn (N36_2Fin.dl l j).chart (closure half))
      ((fun t => pt (lineArc (b.translate j).pos t)) '' Icc S S') :=
    (N29_8Prop.continuousOn_inverse hv').mono (by rintro _ ⟨t,ht,rfl⟩; exact hin' t ht)
  have hd := sub_pos.2 hlt
  unfold Lens.traversal
  rw [hSe,hSe',N29_8Prop.par_between_map hφ hS hS' hlt hc1,e1,e2,N29_8Prop.par_between_map hψ hS hS' hlt hc2]
  refine N1_2.ofFun_congr fun x hx => ?_
  have mx : S+(S'-S)*x ∈ Icc S S' := by
    constructor
    · have := mul_nonneg hd.le hx.1; linarith
    · have := mul_le_of_le_one_right hd.le hx.2; linarith
  obtain ⟨y,hy,hye⟩ := hv.2.2.2.1.surjOn (hin _ mx)
  rw [ed,←hye,N6_4Fin.inverseOn_eq hv.2.2.2.1.injOn hy]
  exact N6_4Fin.inverseOn_eq hv'.2.2.2.1.injOn hy

/-- The traversal of the reversed line is the reversed traversal in the exchanged chart. -/
theorem trav_nl (hv : l.valid) (h : LiftOK l) {b : Passage} (hb : ProperLine b.pos) (hq : l.crosses b.packedLine) :
    (nl l).traversal (ng b).packedLine = (l.traversal b.packedLine).rev.map exchange := by
  obtain ⟨hp,htr,-⟩ := hq
  have hv' := valid_nl hv h
  obtain ⟨S,hS,hSe⟩ := packed_point hb hp.1
  obtain ⟨S',hS',hSe'⟩ := packed_point hb hp.2.1
  have hle : S ≤ S' := by rw [hSe,hSe'] at hp; exact (precedes_iff hb hS hS').1 hp
  have hlt : S < S' := lt_of_le_of_ne hle fun h => entry_ne_exit hv (by rw [hSe,hSe',h])
  have pn : ProperLine (ng b).pos := proper_ngl hb
  obtain ⟨φ,hφ⟩ := packed_par hb
  obtain ⟨ψ,hψ⟩ := packed_par pn
  have e1 : (nl l).entry = pt (lineArc (ng b).pos (1-S')) := by
    rw [entry_nl,hSe']; exact (arc_flip b.pos S').symm
  have e2 : (nl l).exit = pt (lineArc (ng b).pos (1-S)) := by
    rw [exit_nl,hSe]; exact (arc_flip b.pos S).symm
  have hin (t : ℝ) (ht : t ∈ Icc S S') : pt (lineArc b.pos t) ∈ closure l.room := by
    have h1 : pt (lineArc b.pos t) ∈ (b.packedLine.between l.entry l.exit).trace := by
      rw [hSe,hSe',(between_eq hb hS hS' hlt).1]; exact ⟨_,⟨t,ht,rfl⟩,rfl⟩
    rw [htr] at h1; exact h1.2
  have hin' (t : ℝ) (ht : t ∈ Icc (1-S') (1-S)) : pt (lineArc (ng b).pos t) ∈ closure (nl l).room := by
    rw [room_nl,←nS.image_closure]
    exact ⟨_,hin (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩,(arc_ngl b.pos t).symm⟩
  have hc1 : ContinuousOn (InverseOn l.chart (closure half)) ((fun t => pt (lineArc b.pos t)) '' Icc S S') :=
    (N29_8Prop.continuousOn_inverse hv).mono (by rintro _ ⟨t,ht,rfl⟩; exact hin t ht)
  have hc2 : ContinuousOn (InverseOn (nl l).chart (closure half))
      ((fun t => pt (lineArc (ng b).pos t)) '' Icc (1-S') (1-S)) :=
    (N29_8Prop.continuousOn_inverse hv').mono (by rintro _ ⟨t,ht,rfl⟩; exact hin' t ht)
  have h2 : 1-S' < 1-S := by linarith
  have hd := sub_pos.2 hlt
  have mt {x : ℝ} (hx : x ∈ unitInterval) : S+(S'-S)*x ∈ Icc S S' := by
    constructor
    · have := mul_nonneg hd.le hx.1; linarith
    · have := mul_le_of_le_one_right hd.le hx.2; linarith
  have hF : ContinuousOn (fun x => InverseOn l.chart (closure half) (pt (lineArc b.pos (S+(S'-S)*x))))
      unitInterval := by
    refine hc1.comp ((arc_cont hb).comp (by fun_prop) fun x hx => ?_) fun x hx => ⟨_,mt hx,rfl⟩
    exact ⟨hS.1.trans (mt hx).1,(mt hx).2.trans hS'.2⟩
  have hF' : ContinuousOn (fun x => InverseOn l.chart (closure half) (pt (lineArc b.pos (S+(S'-S)*(1-x)))))
      unitInterval :=
    hF.comp (f := fun x : ℝ => 1-x) (s := unitInterval) (continuous_const.sub continuous_id).continuousOn
      fun x hx => flip_Icc hx
  unfold Lens.traversal
  rw [hSe,hSe',N29_8Prop.par_between_map hφ hS hS' hlt hc1,e1,e2,
    N29_8Prop.par_between_map hψ (flip_Icc hS') (flip_Icc hS) h2 hc2,rev_fun hF,
    N62_7Fin.map_ofFun hF' (N17_2Rev.continuous_exchange.comp_continuousOn hF')]
  refine N1_2.ofFun_congr fun x hx => ?_
  have e3 : pt (lineArc (ng b).pos (1-S'+(1-S-(1-S'))*x)) = nS (pt (lineArc b.pos (S+(S'-S)*(1-x)))) := by
    rw [show (ng b).pos = ngl b.pos from rfl,arc_ngl]
    congr 3; ring
  rw [e3]
  obtain ⟨y,hy,hye⟩ := hv.2.2.2.1.surjOn (hin _ (mt (flip_Icc hx)))
  rw [←hye,N6_4Fin.inverseOn_eq hv.2.2.2.1.injOn hy]
  have h3 : nS (l.chart y) = (nl l).chart (exchange y) := by
    show _ = nS (l.chart (exchange (exchange y))); rw [N3_2.exchange_exchange]
  rw [h3,N6_4Fin.inverseOn_eq hv'.2.2.2.1.injOn (N3_2.mapsTo_exchange hy)]

end HalfTurnLens

/-! ### Chordal reversibility in one lens -/

/-- The reversed traversal in the exchanged chart. -/
def E (X : Curve) : Curve := X.rev.map exchange

theorem meas_rev : Measurable fun X : Curve => X.rev := N17_2Rev.continuous_rev.measurable

theorem meas_E : Measurable E := (N61_1.measurable_cmap N17_2Rev.continuous_exchange).comp meas_rev

theorem E_E (X : Curve) : E (E X) = X := by
  have hi := N17_2Rev.continuous_exchange
  unfold E
  rw [N3_2.rev_map isCompact_univ (subset_univ _) hi.continuousOn,N73_1Fin.map_map_univ _ hi hi,N14_1.rev_rev_curve,
    show exchange ∘ exchange = id from funext N3_2.exchange_exchange,N61_1.map_id_curve]

/-- Chordal reversibility: the reversed traversal in the exchanged chart has the chordal law with
the two weights exchanged. -/
theorem law_E {p : PairParameters} (hp : p.good) : (chordal p.q p.word).map E = chordal p.q p.swap.word := by
  have hl := N14_1.lam_pos' hp.1.1
  have h1 : -2 < p.left := by
    have : 0 < (p.r-p.d)/lam p.q := div_pos (sub_pos.2 hp.2.2) hl
    unfold PairParameters.left; linarith
  have h2 : -2 < p.right := by
    have : 0 < p.d/lam p.q := div_pos hp.2.1 hl
    unfold PairParameters.right; linarith
  have h3 := (IGBlueprint.Lib.N3_2.Closed.n3_2 p.q p.left p.right hp.1 h1 h2).1
  have me := N61_1.measurable_cmap N17_2Rev.continuous_exchange
  have h4 : p.swap.word = .adjacent p.right p.left := by
    unfold PairParameters.word PairParameters.swap PairParameters.left PairParameters.right
    congr 3; ring
  rw [h4]
  have h5 : (chordal p.q p.word).map E = (backwards (adjLaw p.q p.left p.right)).map fun c => c.map exchange :=
    (Measure.map_map me meas_rev).symm
  rw [h5,h3]
  show ((chordal p.q (.adjacent p.right p.left)).map fun c => c.map exchange).map (fun c => c.map exchange) = _
  rw [Measure.map_map me me]
  have h6 : (fun c : Curve => c.map exchange) ∘ (fun c => c.map exchange) = id := funext fun c => by
    show (c.map exchange).map exchange = c
    rw [N73_1Fin.map_map_univ _ N17_2Rev.continuous_exchange N17_2Rev.continuous_exchange,
      show exchange ∘ exchange = id from funext N3_2.exchange_exchange,N61_1.map_id_curve]
  rw [h6,Measure.map_id]

section MatchLens

variable {l : Lens} {a b c : Passage}

theorem trans_zero (a : Passage) : a.translate 0 = a := by
  show ({a with pos := deck 0 ∘ a.pos} : Passage) = a
  rw [deck_zero_comp]

/-- The second line crosses the lenses. -/
theorem cross_of_core (h : Core a.pos b.pos) (hl : l.incident a (a.translate 1)) : l.crosses b.packedLine := by
  have hp := logPartition_of (a := a) (b := b) (c := a.translate 1) h.lf h.lg rfl h.lo h.hi (noShare_of h.n1)
    fun x y x' y' _ hxy' he => h.n2 x' y' hxy' (he ▸ image_subset_range _ _)
  exact hp.2.2.2.2.2.1 l hl

/-- The place of a lens only depends on the ranges and the packed lines. -/
theorem incident_time {a' c' : Passage} (ha : ProperLine a.pos) (hc : ProperLine c.pos) (o o' : ℝ ≃o ℝ)
    (ea : a'.pos = a.pos ∘ o) (ec : c'.pos = c.pos ∘ o') (h : l.incident a c) : l.incident a' c' := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨h1,?_,?_⟩
  · have e1 : a'.above = a.above := up_congr (by rw [ea,range_time])
    have e2 : c'.below = c.below := down_congr (by rw [ec,range_time])
    unfold Passage.gapRegion at h2 ⊢
    rwa [e1,e2]
  · rwa [packed_time ha o ea,packed_time hc o' ec]

/-- The change of time after the half turn. -/
def ot (o : ℝ ≃o ℝ) : ℝ ≃o ℝ where
  toFun t := -o (-t)
  invFun t := -o.symm (-t)
  left_inv t := by simp
  right_inv t := by simp
  map_rel_iff' {s t} := by
    show -o (-s) ≤ -o (-t) ↔ s ≤ t
    rw [neg_le_neg_iff,o.le_iff_le,neg_le_neg_iff]

/-- The lens of the line that belongs to a lens of the reversed line. -/
def bk (n : ℤ) (l : Lens) : Lens := nl (N36_2Fin.dl l (-(n+1)))

theorem bk_dom (n : ℤ) {l j : Lens} (h : (bk n l).dom = (bk n j).dom) : l.dom = j.dom := by
  have h1 : points (bk n l).dom = points (bk n j).dom := by rw [h]
  have h2 := (Homeomorph.neg ℂ).injective.image_injective h1
  have h3 := (N36_2Fin.dH (-(n+1))).injective.image_injective h2
  exact TopologicalSpace.Opens.ext h3

/-- A lens of the reversed line is the half turn of a lens of the line, and the traversals
correspond. -/
theorem match_lens {a₁ : Passage} (ha : ProperLine a.pos) {n : ℤ} {o : ℝ ≃o ℝ} (e : a₁.pos = deck n ∘ ngl a.pos ∘ o)
    (hl : l.incident a₁ (a₁.translate 1)) : (bk n l).incident a (a.translate 1) ∧ ∀ b : Passage, Core a.pos b.pos →
      l.traversal ((ng b).translate (n+1)).packedLine = E ((bk n l).traversal b.packedLine) := by
  have pn := proper_ngl ha
  have pa₁ : ProperLine a₁.pos := by rw [e]; exact proper_deck (proper_time pn o) n
  have pc₁ : ProperLine (a₁.translate 1).pos := proper_deck pa₁ 1
  set j : ℤ := -(n+1) with hj
  set a' := a₁.translate j with ha'
  set c' := (a₁.translate 1).translate j with hc'
  have pa' : ProperLine a'.pos := proper_deck pa₁ j
  have pc' : ProperLine c'.pos := proper_deck pc₁ j
  obtain ⟨hok,h1⟩ := N36_2Fin.incident_dl (j := j) pa₁ pa' pc₁ pc' rfl rfl hl
  have hok' : LiftOK (N36_2Fin.dl l j) := (exists_walls pa' pc' h1.1 h1.2.2).1
  have h2 := incident_nl pa' pc' h1
  have ea : a'.pos = deck (-1) ∘ ngl a.pos ∘ o := by
    show deck j ∘ a₁.pos = _
    rw [e,deck_comp]; congr 2; omega
  have ec : c'.pos = ngl a.pos ∘ o := by
    show deck j ∘ deck 1 ∘ a₁.pos = _
    rw [e,deck_comp,deck_comp,show j+1+n = 0 by omega,deck_zero_comp]
  have en : ngl (ngl a.pos ∘ o) = a.pos ∘ ot o := by
    funext t
    show - -a.pos (-(o (-t))) = a.pos (-o (-t))
    rw [neg_neg]
  have ga : (ng a').pos = (a.translate 1).pos ∘ ot o := by
    show ngl a'.pos = _
    rw [ea,ngl_deck,en]; rfl
  have gc : (ng c').pos = a.pos ∘ ot o := by
    show ngl c'.pos = _
    rw [ec,en]
  constructor
  · refine incident_time (proper_ngl pc') (proper_ngl pa') (ot o).symm (ot o).symm ?_ ?_ h2
    · rw [gc]; funext t; simp
    · rw [ga]; funext t; simp
  · intro b hb
    have k1 : Core (ngl a.pos ∘ o) (deck 1 ∘ ngl b.pos) := by simpa using hb.neg.time o (OrderIso.refl ℝ)
    have k2 : Core a₁.pos ((ng b).translate (n+1)).pos := by
      have := k1.trans n
      rw [deck_comp] at this
      rw [e]; exact this
    have k3 : Core a'.pos (((ng b).translate (n+1)).translate j).pos := k2.trans j
    have eb : (((ng b).translate (n+1)).translate j).pos = ngl b.pos := by
      show deck j ∘ deck (n+1) ∘ ngl b.pos = _
      rw [deck_comp,show j+(n+1) = 0 by omega,deck_zero_comp]
    have pk : (((ng b).translate (n+1)).translate j).packedLine = (ng b).packedLine := by
      rw [packed_fun,packed_fun,eb]; rfl
    have t1 := trav_dl hl.1 hok k2.lg (cross_of_core k2 hl) j
    have c1 : (N36_2Fin.dl l j).incident a' (a'.translate 1) := by
      refine incident_time pa' pc' (OrderIso.refl ℝ) (OrderIso.refl ℝ) rfl ?_ h1
      show deck 1 ∘ deck j ∘ a₁.pos = deck j ∘ deck 1 ∘ a₁.pos
      rw [deck_comp,deck_comp,add_comm]
    have t2 := trav_nl h1.1 hok' (proper_ngl hb.lg) (b := ng b) (pk ▸ cross_of_core k3 c1)
    have eb2 : (ng (ng b)).packedLine = b.packedLine := by
      rw [packed_fun,packed_fun]
      show (Curve.ofFun fun t => pt (lineArc (ngl (ngl b.pos)) t)) = _
      rw [ngl_ngl]
    rw [eb2] at t2
    rw [←t1,pk]
    show _ = E ((nl (N36_2Fin.dl l j)).traversal b.packedLine)
    rw [t2]
    exact (E_E _).symm

end MatchLens

/-- Independence after a measurable equivalence. -/
theorem indep_map {ι X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {M : Measure X} (T : X ≃ᵐ X)
    {f : ι → X → Y} (h : iIndepFun (fun i x => f i (T x)) M) : iIndepFun f (M.map T) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S s hs
  simp only [T.map_apply]
  rw [preimage_iInter₂]
  exact h S hs

theorem law_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {M : Measure X} (T : X ≃ᵐ X) {f : X → Y}
    {μ : Measure Y} (h : HasLawOn M (fun x => f (T x)) μ) : HasLawOn (M.map T) f μ := by
  have h1 : AEMeasurable f (M.map T) := T.measurableEmbedding.aemeasurable_map_iff.2 h.1
  refine ⟨h1,?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable h1 T.measurable.aemeasurable]
  exact h.2

/-- The geometric core: inversion with reversal carries the rule of the lens components for one
parameter set to the rule with the two sides exchanged. The half turn of the log plane carries the
lifts of a curve to lifts of the reversed curve and the lenses to lenses; in each lens chordal
reversibility exchanges the two weights. -/
theorem pairComponents_reverse {p : PairParameters} (hp : p.good) {A : Curve} {M : Measure Curve}
    [IsProbabilityMeasure M] (h : pairComponents p A M) :
    pairComponents p.swap (invertedReverse A) (M.map invertedReverse) := by
  obtain ⟨B₀,hB₀⟩ := partner h
  obtain ⟨h1,h2⟩ := laws_all hp.1.1 h
  have h4 := h.2.2.2
  set a := heldLift A with haa
  have ha : a.lifts A := hB₀.1
  have pa := (proper_of_line ha.1).1
  obtain ⟨ha₁,n,o,e⟩ := held_spec (ng_lifts ha)
  set a₁ := heldLift (invertedReverse A) with haa₁
  have e' : a₁.pos = deck n ∘ ngl a.pos ∘ o := e
  have core (B : Curve) (hB : orderedLifts a (relativeLift a B) (A,B)) :
      Core a₁.pos ((ng (relativeLift a B)).translate (n+1)).pos := by
    have k1 : Core (ngl a.pos ∘ o) (deck 1 ∘ ngl (relativeLift a B).pos) := by
      simpa using (core_of_ordered hB).neg.time o (OrderIso.refl ℝ)
    have := k1.trans n
    rw [deck_comp] at this
    rw [e']; exact this
  have pass (B : Curve) (hB : orderedLifts a (relativeLift a B) (A,B)) :
      orderedLifts a₁ (relativeLift a₁ (invertedReverse B)) (invertedReverse A,invertedReverse B) ∧
        (relativeLift a₁ (invertedReverse B)).packedLine = ((ng (relativeLift a B)).translate (n+1)).packedLine :=
    rel_spec (ordered_of_core ha₁ (trans_lifts (ng_lifts hB.2.1) (n+1)) (core B hB))
  have k₀ := core B₀ hB₀
  have hac : Below a₁.pos (a₁.translate 1).pos := k₀.lo.trans k₀.hi
  have key (l : Lens) (hl : l.incident a₁ (a₁.translate 1)) :
      (fun B => E ((bk n l).traversal (relativeLift a B).packedLine)) =ᵐ[M]
        fun B => l.traversal (relativeLift a₁ (iRe B)).packedLine := by
    filter_upwards [h4] with B hB
    show _ = l.traversal (relativeLift a₁ (invertedReverse B)).packedLine
    rw [(pass B hB.1).2,(match_lens pa e' hl).2 _ (core_of_ordered hB.1)]
  have hJ : M.map invertedReverse = M.map iRe := rfl
  rw [hJ]
  refine ⟨?_,?_,?_,?_⟩
  · rintro U ⟨z,hz,rfl⟩
    obtain ⟨l,hl,hd⟩ := exists_incident k₀.lf (c := a₁.translate 1) rfl hac hz
    obtain ⟨r,hr,hs⟩ := scale_exists (exists_walls k₀.lf (proper_deck k₀.lf 1) hl.1 hl.2.2).1
    exact ⟨dil l r,⟨incident_dil hr hl,hs⟩,hd⟩
  · rintro l ⟨hl,-⟩
    obtain ⟨h5,h6⟩ := h1 _ (match_lens pa e' hl).1
    refine law_map iRe ⟨(meas_E.comp_aemeasurable h5).congr (key l hl),?_⟩
    rw [←Measure.map_congr (key l hl)]
    have h7 : M.map (fun B => E ((bk n l).traversal (relativeLift a B).packedLine)) =
        (M.map fun B => (bk n l).traversal (relativeLift a B).packedLine).map E :=
      (AEMeasurable.map_map_of_aemeasurable meas_E.aemeasurable h5).symm
    rw [h7,h6]
    exact law_E hp
  · intro m l hl hi
    refine indep_map iRe ?_
    have h5 := h2 m (fun i => bk n (l i)) (fun i => (match_lens pa e' (hl i).1).1)
      fun i j hij => hi (bk_dom n hij)
    exact (h5.comp (fun _ => E) fun _ => meas_E).congr fun i => key (l i) (hl i).1
  · rw [iRe.measurableEmbedding.ae_map_iff]
    filter_upwards [h4] with B hB
    have h5 := (pass B hB.1).1
    have h6 := core_of_ordered h5
    refine ⟨h5,fun l hl => cross_of_core h6 hl.1,fun l j hl hj hlj => ?_⟩
    have h7 := (h5.2.2 0).2.2.2.2
    rw [trans_zero,trans_zero] at h7
    exact (h7.2.2.2.2.2.2 l j hl.1 hj.1 hlj).2

end Lines

end Piece

theorem resamplingReversal : ResamplingReversal := by
  intro p hp P hP
  obtain ⟨hprob, hprop, h1, h2⟩ := hP
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [← Piece.dRe_coe, Piece.dRe.measurableEmbedding.ae_map_iff]
    filter_upwards [hprop] with x hx
    exact ⟨Piece.proper_iR hx.1, Piece.proper_iR hx.2⟩
  · exact Piece.conditional_reverse measurable_fst measurable_snd (fun _ => rfl) (fun _ => rfl) h1
      (fun A M hM h => Piece.pairComponents_reverse hp h)
  · have := Piece.conditional_reverse measurable_snd measurable_fst (fun _ => rfl) (fun _ => rfl) h2
      (R' := pairComponents p.swap.swap)
      (fun A M hM h => Piece.pairComponents_reverse (Piece.swap_good hp) h)
    exact this

end IGBlueprint.Root811
