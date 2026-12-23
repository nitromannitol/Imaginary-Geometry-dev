import IGBlueprint.Lib.N77_2FinRlf
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N15_8FinCouple

/-!
# Node 77.2: the half turn of the log plane

The half turn `z ↦ -z` of the log plane is the inversion of the plane. In the compactified coordinates it is the map `nS`.
`ng_lifts`: the half turn of a lift of `A`, run backwards, is a lift of `invertedReverse A`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

local notation "I" => unitInterval

/-- The half turn in the compactified coordinates. -/
def nS : Sph ≃ₜ Sph := (Homeomorph.neg ℂ).onePointCongr

theorem nS_pt (w : ℂ) : nS (pt w) = pt (-w) := rfl

theorem nS_nS (x : Sph) : nS (nS x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe w => show pt (- -w) = pt w; rw [neg_neg]

theorem pk_neg (z : ℂ) : pk (-z) = -pk z := by
  refine Complex.ext ?_ ?_
  · rw [pk_re,Complex.neg_re,Complex.neg_re,squeeze_neg,pk_re]
  · rw [pk_im,Complex.neg_re,Complex.neg_im,Complex.neg_im,squeeze_neg,squeeze_neg,abs_neg,pk_im]; ring

theorem exp_neg {w : ℂ} (hw : w ∈ Diam ∨ w = 1 ∨ w = -1) : expPacked (nS (pt w)) = invert (expPacked (pt w)) := by
  rw [nS_pt]
  rcases hw with hw | rfl | rfl
  · rw [←pk_unpk hw,←pk_neg,N37_4Fin.exp_pk,N37_4Fin.exp_pk,
      SphereTopology.invert_pt_of_ne (Complex.exp_ne_zero _),Complex.exp_neg]
  · rw [N42_4Fin.expPacked_one,N42_4Fin.expPacked_neg,SphereTopology.invert_pole]
  · rw [neg_neg,N42_4Fin.expPacked_one,N42_4Fin.expPacked_neg,SphereTopology.invert_pt_zero]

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

theorem rev_fun {F : ℝ → Sph} (hF : ContinuousOn F I) : (Curve.ofFun F).rev = Curve.ofFun fun t => F (1-t) := by
  let p : RawCurve := ⟨fun u => F u,hF.domRestrict⟩
  rw [N1_2.ofFun_eq_ofRaw (q := p) fun _ => rfl,N17_2Rev.rev_ofRaw]
  exact (N1_2.ofFun_eq_ofRaw (q := N17_2Rev.revRaw p) fun u => rfl).symm

theorem ng_packed {a : Passage} (ha : ProperLine a.pos) : (ng a).packedLine = a.packedLine.rev.map nS := by
  have h1 : ContinuousOn (fun t => pt (lineArc a.pos (1-t))) I :=
    (arc_cont ha).comp (continuous_const.sub continuous_id).continuousOn fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩
  rw [packed_fun,packed_fun,rev_fun (arc_cont ha),N62_7Fin.map_ofFun h1 (nS.continuous.comp_continuousOn h1)]
  exact N1_2.ofFun_congr fun t _ => arc_ngl a.pos t

theorem mem_arc (f : ℝ → ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : lineArc f t ∈ Diam ∨ lineArc f t = 1 ∨ lineArc f t = -1 := by
  rcases Icc_cases ht with rfl | rfl | h
  · exact Or.inr (Or.inr lineArc_zero)
  · exact Or.inr (Or.inl lineArc_one)
  · exact Or.inl (lineArc_mem h)

/-- **The reversed curve is lifted by the half turn.** -/
theorem ng_lifts {a : Passage} {A : Curve} (ha : a.lifts A) : (ng a).lifts (invertedReverse A) := by
  have pa := (proper_of_line ha.1).1
  have pn := proper_ngl pa
  refine ⟨⟨rfl,pn.cont,pn.inj,pn.lo,pn.hi⟩,?_⟩
  have h1 : ContinuousOn (fun t => expPacked (pt (lineArc a.pos (1-t)))) I :=
    (exp_arc_cont pa).comp (continuous_const.sub continuous_id).continuousOn fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩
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

theorem trans_packed {a : Passage} (ha : ProperLine a.pos) (n : ℤ) :
    (a.translate n).packedLine = a.packedLine.map (N36_2Fin.dk n) := by
  rw [packed_fun,packed_fun,N62_7Fin.map_ofFun (arc_cont ha) ((N36_2Fin.dk n).continuous.comp_continuousOn (arc_cont ha))]
  exact N1_2.ofFun_congr fun t _ => N36_2Fin.arc_deck (j := n) (f := a.pos) (g := (a.translate n).pos) rfl t

/-- A lifted curve is a proper curve. -/
theorem proper_of_lift {a : Passage} {A : Curve} (ha : a.lifts A) : A ∈ properCurves := by
  have pa := (proper_of_line ha.1).1
  obtain ⟨E,h1,h2,h3,h4,h5⟩ := line_clock pa
  rw [ha.2] at h5
  refine ⟨?_,?_,?_⟩
  · have := h5 0
    rw [h3] at this
    exact this.trans ((congrArg (fun w => expPacked (pt w)) lineArc_zero).trans N42_4Fin.expPacked_neg)
  · have := h5 1
    rw [h4] at this
    exact this.trans ((congrArg (fun w => expPacked (pt w)) lineArc_one).trans N42_4Fin.expPacked_one)
  · rw [Set.disjoint_left]
    rintro _ ⟨t,ht,rfl⟩ hx
    obtain ⟨u,hu⟩ := E.surjective ⟨t,Ioo_subset_Icc_self ht⟩
    have hu' : (u : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · refine lt_of_le_of_ne u.2.1 fun h => ?_
        have : u = 0 := Subtype.ext h.symm
        rw [this,h3] at hu
        exact ht.1.ne (congrArg Subtype.val hu)
      · refine lt_of_le_of_ne u.2.2 fun h => ?_
        have : u = 1 := Subtype.ext h
        rw [this,h4] at hu
        exact ht.2.ne' (congrArg Subtype.val hu)
    have h6 := h5 u
    rw [hu,N37_4Fin.exp_arc hu'] at h6
    change A.run t = _ at h6
    rw [h6] at hx
    rcases hx with hx | hx
    · exact Complex.exp_ne_zero _ (OnePoint.coe_injective hx)
    · exact OnePoint.coe_ne_infty _ hx

theorem invert_invert (x : Sph) : invert (invert x) = x := by
  induction x using OnePoint.rec with
  | infty => exact (congrArg invert SphereTopology.invert_pole).trans SphereTopology.invert_pt_zero
  | coe w =>
    show invert (invert (pt w)) = pt w
    by_cases h : w = 0
    · rw [h,SphereTopology.invert_pt_zero,SphereTopology.invert_pole]
    · rw [SphereTopology.invert_pt_of_ne h,SphereTopology.invert_pt_of_ne (inv_ne_zero h),inv_inv]

/-- The reversal is an involution. -/
theorem inv_invol (A : Curve) : invertedReverse (invertedReverse A) = A := by
  have hi := SphereTopology.continuous_invert
  unfold invertedReverse
  rw [N3_2.rev_map isCompact_univ (subset_univ _) hi.continuousOn,N73_1Fin.map_map_univ _ hi hi,N14_1.rev_rev_curve,
    show invert ∘ invert = id from funext invert_invert,N61_1.map_id_curve]

theorem meas_inv : Measurable invertedReverse :=
  (N61_1.measurable_cmap SphereTopology.continuous_invert).comp N15_8Fin.measurable_rev

/-- The reversal as a measurable equivalence. -/
def J : Curve ≃ᵐ Curve where
  toFun := invertedReverse
  invFun := invertedReverse
  left_inv := inv_invol
  right_inv := inv_invol
  measurable_toFun := meas_inv
  measurable_invFun := meas_inv

end IGBlueprint.Lib.N77_2Fin
