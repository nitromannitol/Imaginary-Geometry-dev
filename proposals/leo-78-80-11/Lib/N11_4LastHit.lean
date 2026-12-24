import IGBlueprint.Lib.S2_N11_4MiddleCut
import IGBlueprint.Lib.S2_N11_4Access

/-!
# Node 11.4: the completion of the middle, after its last hit of the flanks

The reference completion of the middle is one curve from the end to `v`, fixed once for the label.
Deep near the end a flank does anything, so no fixed curve avoids every flank there.  Only the piece
after the last hit of the flanks is cut out.  Its last hit is a Borel function of the record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4

local instance : BorelSpace Sph := ⟨rfl⟩

/-- The part of the boundary of the half plane and the flanks moved by the height `s`. -/
def flankSet (s : ℝ) (k : Key) : Set Sph :=
  halfᶜ ∪ ⋃ j, dilation (Real.exp s) '' (k.1 j).trace

/-- The times at which `R`, moved by the height `t`, is on `A`. -/
def hitTimes (R : Curve) (t : ℝ) (A : Set Sph) : Set ℝ :=
  {u | u ∈ unitInterval ∧ dilation (Real.exp t) (R.run u) ∈ A}

def lastHit (R : Curve) (t : ℝ) (A : Set Sph) : ℝ := sSup (insert 0 (hitTimes R t A))

/-- The piece of `R` from the time `a` on. -/
def afterHit (R : Curve) (a : ℝ) : Set Sph := R.run '' Icc a 1

theorem isClosed_flankSet (s : ℝ) (k : Key) : IsClosed (flankSet s k) := by
  have : Finite Side :=
    Finite.of_surjective (fun b : Bool => if b then Side.left else Side.right) fun s => by
      cases s
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  have ht : ∀ c : Curve, IsClosed c.trace := fun c =>
    (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run _)).isClosed
  exact N17_2Far.isOpen_half.isClosed_compl.union (isClosed_iUnion_of_finite fun j =>
    (Lib.N14_2.dilationHomeo (Real.exp_pos _)).isClosedMap _ (ht _))

theorem hitTimes_subset (R : Curve) (t : ℝ) (A : Set Sph) : hitTimes R t A ⊆ unitInterval :=
  fun _ h => h.1

theorem bddAbove_hit (R : Curve) (t : ℝ) (A : Set Sph) : BddAbove (insert 0 (hitTimes R t A)) :=
  (bddAbove_Icc.mono (hitTimes_subset R t A)).insert 0

theorem lastHit_mem (R : Curve) (t : ℝ) (A : Set Sph) : lastHit R t A ∈ unitInterval :=
  ⟨le_csSup (bddAbove_hit R t A) (mem_insert _ _),
    csSup_le (insert_nonempty _ _) fun u hu => by
      rcases hu with rfl | hu
      · exact zero_le_one
      · exact hu.1.2⟩

theorem isCompact_afterHit (R : Curve) {a : ℝ} (ha : 0 ≤ a) : IsCompact (afterHit R a) :=
  isCompact_Icc.image_of_continuousOn
    ((N1_2.continuousOn_run R).mono (Icc_subset_Icc_left ha))

/-- After its last hit the curve stays off the set. -/
theorem notMem_after (R : Curve) (t : ℝ) (A : Set Sph) {u : ℝ} (hu : lastHit R t A < u)
    (h1 : u ≤ 1) : dilation (Real.exp t) (R.run u) ∉ A := by
  intro h
  refine absurd (le_csSup (bddAbove_hit R t A) (mem_insert_of_mem 0 ?_)) (not_le.2 hu)
  exact ⟨⟨(lastHit_mem R t A).1.trans hu.le, h1⟩, h⟩

theorem le_lastHit_iff (R : Curve) (t : ℝ) {A : Set Sph} (hA : IsClosed A) {c : ℝ} (hc : 0 < c) :
    c ≤ lastHit R t A ↔ ∃ u ∈ Icc c 1, dilation (Real.exp t) (R.run u) ∈ A := by
  constructor
  · intro h
    have hne : (hitTimes R t A).Nonempty := by
      rcases (hitTimes R t A).eq_empty_or_nonempty with he | he
      · rw [lastHit, he, insert_empty_eq, csSup_singleton] at h
        exact absurd h (not_le.2 hc)
      · exact he
    have hcl : IsClosed (hitTimes R t A) :=
      ((Lib.N14_2.dilationHomeo (Real.exp_pos t)).continuous.comp_continuousOn
        (N1_2.continuousOn_run R)).preimage_isClosed_of_isClosed isClosed_Icc hA
    have hcp : IsCompact (hitTimes R t A) :=
      isCompact_Icc.of_isClosed_subset hcl (hitTimes_subset R t A)
    have hm := hcp.sSup_mem hne
    have e : lastHit R t A = sSup (hitTimes R t A) := by
      rw [lastHit, csSup_insert (bddAbove_Icc.mono (hitTimes_subset R t A)) hne]
      exact max_eq_right hm.1.1
    exact ⟨_, ⟨e ▸ h, hm.1.2⟩, hm.2⟩
  · rintro ⟨u, hu, h⟩
    exact hu.1.trans (le_csSup (bddAbove_hit R t A)
      (mem_insert_of_mem 0 ⟨⟨hc.le.trans hu.1, hu.2⟩, h⟩))

/-- Meeting a closed set is measurable in the curve. -/
theorem measurableSet_trace_meets_closed {C : Set Sph} (hC : IsClosed C) :
    MeasurableSet {c : Curve | (c.trace ∩ C).Nonempty} := by
  have he : {c : Curve | (c.trace ∩ C).Nonempty} =
      (Curve.rep ⁻¹' {p : RawCurve | ∀ u, p u ∈ Cᶜ})ᶜ := by
    ext c
    simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage, not_forall, not_not]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
      refine ⟨⟨t, ht⟩, ?_⟩
      unfold Curve.run at h
      rwa [dif_pos ht] at h
    · rintro ⟨u, h⟩
      refine ⟨c.run u, ⟨(u : ℝ), u.2, rfl⟩, ?_⟩
      unfold Curve.run
      rwa [dif_pos u.2]
  rw [he]
  have ho : IsOpen {p : RawCurve | ∀ u, p u ∈ Cᶜ} := by
    have h := ContinuousMap.isOpen_setOfPred_mapsTo (X := unitInterval) (Y := Sph)
      (isCompact_univ) hC.isOpen_compl
    simpa only [mapsTo_univ_iff] using h
  exact (CurveRepMeasurable.measurable_rep ho.measurableSet).compl

theorem dilation_exp_add (a b : ℝ) (p : Sph) :
    dilation (Real.exp a) (dilation (Real.exp b) p) = dilation (Real.exp (a + b)) p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show pt ((Real.exp a : ℂ) * ((Real.exp b : ℂ) * w)) = pt ((Real.exp (a + b) : ℂ) * w)
    rw [Real.exp_add, Complex.ofReal_mul, mul_assoc]

theorem dilation_exp_mem_half (t : ℝ) (p : Sph) : dilation (Real.exp t) p ∈ half ↔ p ∈ half :=
  Lib.N11_4.dilationHomeo_mem_half (Real.exp_pos t) p

theorem measurable_lastHit (R : Curve) {α : Type} [MeasurableSpace α] {s t : α → ℝ} {k : α → Key}
    (hs : Measurable s) (ht : Measurable t) (hk : Measurable k) :
    Measurable fun z => lastHit R (t z) (flankSet (s z) (k z)) := by
  refine measurable_of_Ici fun c => ?_
  rcases le_or_gt c 0 with hc | hc
  · convert MeasurableSet.univ
    exact eq_univ_of_forall fun z => hc.trans (lastHit_mem _ _ _).1
  have : Countable Side :=
    Function.Surjective.countable
      (f := fun b : Bool => if b then Side.left else Side.right) fun s => by
      cases s
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  have e : (fun z => lastHit R (t z) (flankSet (s z) (k z))) ⁻¹' Ici c =
      {_z : α | ∃ u ∈ Icc c 1, R.run u ∉ half} ∪
        ⋃ j, {z | ((zoomEnd .bottom (s z - t z) ((k z).1 j)).trace ∩
          R.run '' Icc c 1).Nonempty} := by
    ext z
    have tr : ∀ j, (zoomEnd .bottom (s z - t z) ((k z).1 j)).trace =
        dilation (Real.exp (s z - t z)) '' ((k z).1 j).trace := fun j => by
      have e1 : Real.exp (-(End.sign .bottom * (s z - t z))) = Real.exp (s z - t z) := by
        show Real.exp (-((-1 : ℝ) * (s z - t z))) = _
        rw [neg_one_mul, neg_neg]
      show (((k z).1 j).map (dilation (Real.exp (-(End.sign .bottom * (s z - t z)))))).trace = _
      rw [e1]
      exact Lib.N30_2Trace.trace_map _ (N17_2Rev.continuous_dilation (Real.exp_pos _))
    have key : ∀ (j : Side) (u : ℝ),
        dilation (Real.exp (t z)) (R.run u) ∈ dilation (Real.exp (s z)) '' ((k z).1 j).trace ↔
          R.run u ∈ (zoomEnd .bottom (s z - t z) ((k z).1 j)).trace := by
      intro j u
      rw [tr]
      constructor
      · rintro ⟨p, hp, e⟩
        refine ⟨p, hp, ?_⟩
        have := congrArg (dilation (Real.exp (-t z))) e
        rw [dilation_exp_add, dilation_exp_add, neg_add_cancel, neg_add_eq_sub] at this
        rw [this, Real.exp_zero]
        induction R.run u using OnePoint.rec with
        | infty => rfl
        | coe w =>
          show pt (((1 : ℝ) : ℂ) * w) = pt w
          rw [Complex.ofReal_one, one_mul]
      · rintro ⟨p, hp, e⟩
        refine ⟨p, hp, ?_⟩
        rw [← e, dilation_exp_add, add_sub_cancel]
    simp only [mem_preimage, mem_Ici, le_lastHit_iff R (t z) (isClosed_flankSet _ _) hc,
      mem_union, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨u, hu, h | h⟩
      · exact Or.inl ⟨u, hu, fun hh => h ((dilation_exp_mem_half _ _).2 hh)⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact Or.inr ⟨j, _, (key j u).1 hj, u, hu, rfl⟩
    · rintro (⟨u, hu, h⟩ | ⟨j, p, hp, u, hu, rfl⟩)
      · exact ⟨u, hu, Or.inl fun hh => h ((dilation_exp_mem_half _ _).1 hh)⟩
      · exact ⟨u, hu, Or.inr (mem_iUnion.2 ⟨j, (key j u).2 hp⟩)⟩
  rw [e]
  refine (MeasurableSet.const _).union (MeasurableSet.iUnion fun j => ?_)
  have hcp : IsCompact (R.run '' Icc c 1) := isCompact_afterHit R hc.le
  have hc' : Measurable fun z => (k z).1 j :=
    (measurable_pi_apply j).comp (measurable_fst.comp hk)
  exact (measurableSet_trace_meets_closed hcp.isClosed).preimage
    (measurable_zoom_comp .bottom (hs.sub ht) hc')

/-- Meeting an open set after the dilation is measurable for the piece after a measurable time. -/
theorem measurableSet_afterHit_meets (R : Curve) {α : Type} [MeasurableSpace α] {a t : α → ℝ}
    (ha : Measurable a) (ha1 : ∀ z, a z ∈ unitInterval) (ht : Measurable t) {V : Set Sph}
    (hV : IsOpen V) :
    MeasurableSet {z | (dilation (Real.exp (t z)) '' afterHit R (a z) ∩ V).Nonempty} := by
  have hrun : Continuous fun u : ℝ => R.run u := by
    have e : (fun u : ℝ => R.run u) = R.run ∘ fun u => (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) := by
      funext u
      rcases le_or_gt u 0 with h0 | h0
      · rcases h0.lt_or_eq with h0 | rfl
        · rw [Function.comp_apply, projIcc_of_le_left _ h0.le]
          unfold Curve.run
          rw [dif_neg (fun h => not_le.2 h0 h.1), if_pos h0, dif_pos (by constructor <;> norm_num)]
          rfl
        · rw [Function.comp_apply, projIcc_left]
      rcases le_or_gt u 1 with h1 | h1
      · rw [Function.comp_apply, projIcc_of_mem _ ⟨h0.le, h1⟩]
      · rw [Function.comp_apply, projIcc_of_right_le _ h1.le]
        unfold Curve.run
        rw [dif_neg (fun h => not_le.2 h1 h.2), if_neg (not_lt.2 h0.le),
          dif_pos (by constructor <;> norm_num)]
        rfl
    rw [e]
    exact (N1_2.continuousOn_run R).comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun u => (projIcc (0 : ℝ) 1 _ u).2
  have hm : ∀ u : α → ℝ, Measurable u →
      MeasurableSet {z | dilation (Real.exp (t z)) (R.run (u z)) ∈ V} := by
    intro u hu
    have h : Measurable fun z => (t z, R.run (u z)) := ht.prodMk (hrun.measurable.comp hu)
    exact (continuous_dilation_exp.measurable.comp h) hV.measurableSet
  have e : {z | (dilation (Real.exp (t z)) '' afterHit R (a z) ∩ V).Nonempty} =
      {z | dilation (Real.exp (t z)) (R.run (a z)) ∈ V} ∪
        {z | dilation (Real.exp (t z)) (R.run 1) ∈ V} ∪
        ⋃ q : ℚ, {z | a z ≤ q ∧ (q : ℝ) ≤ 1 ∧ dilation (Real.exp (t z)) (R.run q) ∈ V} := by
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_iUnion]
    constructor
    · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, hv⟩
      rcases hu.1.lt_or_eq with h0 | h0
      swap
      · exact Or.inl (Or.inl (h0 ▸ hv))
      rcases hu.2.lt_or_eq with h1 | h1
      swap
      · exact Or.inl (Or.inr (h1 ▸ hv))
      have ho : IsOpen (Ioo (a z) 1 ∩ (fun x => dilation (Real.exp (t z)) (R.run x)) ⁻¹' V) :=
        isOpen_Ioo.inter (hV.preimage
          ((Lib.N14_2.dilationHomeo (Real.exp_pos (t z))).continuous.comp hrun))
      obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨u, ⟨h0, h1⟩, hv⟩
      exact Or.inr ⟨q, hq.1.1.le, hq.1.2.le, hq.2⟩
    · have mk : ∀ u, a z ≤ u → u ≤ 1 → dilation (Real.exp (t z)) (R.run u) ∈ V →
          (dilation (Real.exp (t z)) '' afterHit R (a z) ∩ V).Nonempty := fun u h0 h1 hv =>
        ⟨_, ⟨_, ⟨u, ⟨h0, h1⟩, rfl⟩, rfl⟩, hv⟩
      rintro ((h | h) | ⟨q, h0, h1, h⟩)
      · exact mk _ le_rfl (ha1 z).2 h
      · exact mk _ (ha1 z).2 le_rfl h
      · exact mk _ h0 h1 h
  rw [e]
  refine ((hm a ha).union (hm (fun _ => 1) measurable_const)).union
    (MeasurableSet.iUnion fun q => ?_)
  exact (measurableSet_le ha measurable_const).inter
    ((MeasurableSet.const _).inter (hm (fun _ => (q : ℝ)) measurable_const))

end Lib.N11_4F
end IGBlueprint
