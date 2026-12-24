import IGBlueprint.Lib.N11_4TrimRoot
import IGBlueprint.Lib.N11_4MiddleGood
import IGBlueprint.Lib.N11_4MiddleChart
import IGBlueprint.Lib.N1_1RestartJoin

/-!
# Node 11.4: the chart of the alternative chord of the trimmed middle comparison

The trimmed flank of a label floats: it starts and ends on the gates of its labels.  It is closed up
to the boundary by the flank of one fixed chord `x₀` of the path, cut at the same gate and moved to
the height of the record, followed by the piece of `v` of that label between the two cut points.  A
flank along the wall needs nothing: it is cut on the wall.  The region of the alternative chord is
the component of the complement of this set and of `midCut` of the trimmed record; its chart is
Borel in the record, and the chord is good once the chart is normal and the word is ready.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex Function

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2
  IGBlueprint.Lib.N11_4BorelChart

local instance : BorelSpace Sph := ⟨rfl⟩

/-- The end of a trimmed flank which lies on the gate of the end `e`. -/
def cutPoint (e : End) (c : Curve) : Sph := if e = .bottom then c.start else c.finish

theorem measurable_cutPoint (e : End) : Measurable (cutPoint e) := by
  unfold cutPoint
  split
  · exact Lib.N1_1.measurable_start
  · exact N1_1.measurable_finish

/-- The height in `v` of the point `p` of the gate at the height `d`. -/
def gateHeight (B : EndBox) (e : End) (d : ℝ) (p : Sph) : ℝ :=
  vHeight B (dilation (Real.exp (-(e.sign * d))) p)

/-- The point of the gate at the height `d`, at the fraction `u` from `p` to `q`. -/
def linkPoint (B : EndBox) (e : End) (d : ℝ) (p q : Sph) (u : ℝ) : Sph :=
  dilation (Real.exp (e.sign * d)) (vPoint B (gateHeight B e d p) (gateHeight B e d q) u)

/-- The piece of the gate at the height `d` between `p` and `q`. -/
def link (B : EndBox) (e : End) (d : ℝ) (p q : Sph) : Set Sph := linkPoint B e d p q '' Icc 0 1

theorem continuous_linkPoint {B : EndBox} (hB : B.valid) (e : End) (d : ℝ) (p q : Sph) :
    Continuous (linkPoint B e d p q) := by
  refine (N17_2Rev.continuous_dilation (Real.exp_pos _)).comp ?_
  exact (continuous_vPoint hB).comp (by fun_prop :
    Continuous fun u : ℝ => ((gateHeight B e d p, gateHeight B e d q), u))

/-- The arc from `p` to the end point of `e` along the ray through `p`. -/
def endRay (e : End) (p : Sph) : Set Sph :=
  range fun r : unitInterval => e.turn (dilation (r : ℝ) (e.turn p))

/-- The flank of the fixed chord from its gate back to its first arrival at the level `10L` beyond the
height of the label. -/
def farTail (J : Junction) (κ : Shape) (c₀ : Curve) (D₀ : ℝ) (t : Side) (P : Piece) : Curve :=
  (c₀.cutTo J.e (cutOf J κ t D₀)).rev.through (extendedLevel J.e (D₀ + P.off + 10 * J.L))

/-- What is kept of the flank of the fixed chord: `farTail`, and from there the ray to the end point.
Beyond its labels the two flanks may meet; the two rays do not. -/
def tailSet (J : Junction) (κ : Shape) (c₀ : Curve) (D₀ : ℝ) (t : Side) (P : Piece) : Set Sph :=
  (farTail J κ c₀ D₀ t P).trace ∪ endRay J.e (farTail J κ c₀ D₀ t P).finish

/-- The flank of the fixed chord `c₀`, cut at the height `D₀`, moved to the height `D`, followed by
the piece of `v` from its end to the end of the trimmed flank `c`. -/
def closing (J : Junction) (κ : Shape) (c₀ : Curve) (D₀ D : ℝ) (t : Side) (c : Curve) : Set Sph :=
  match J.flank κ t with
  | none => ∅
  | some P =>
    let a := c₀.cutTo J.e (cutOf J κ t D₀)
    let m := dilation (Real.exp (J.e.sign * (D - D₀)))
    m '' tailSet J κ c₀ D₀ t P ∪
      link P.X.B J.e (D + P.off) (m a.finish) (cutPoint J.e c)

/-- Everything which is added for the record `z`. -/
def closings (J₀ J₁ : Junction) (κ : Shape) (x₀ : MidChord) (z : MidRec) : Set Sph :=
  ⋃ t : Side, closing J₀ κ (x₀.c t) x₀.D₀ z.1.1 t (z.2.1 t) ∪
    closing J₁ κ (x₀.c t) x₀.D₁ z.1.2 t (z.2.1 t)

/-- The labels of the flanks of the shape have boxes. -/
def FlankBoxes (J : Junction) (κ : Shape) : Prop := ∀ t P, J.flank κ t = some P → P.X.B.valid

theorem isCompact_trace (c : Curve) : IsCompact c.trace :=
  isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run _)

theorem continuous_turn (e : End) : Continuous e.turn := by
  unfold End.turn
  split
  · exact continuous_id
  · exact N17_2Rev.continuous_exchange

theorem continuous_endRay (e : End) (p : Sph) :
    Continuous fun r : unitInterval => e.turn (dilation (r : ℝ) (e.turn p)) := by
  refine (continuous_turn e).comp ?_
  induction e.turn p using OnePoint.rec with
  | infty => exact continuous_const
  | coe z =>
    exact OnePoint.continuous_coe.comp
      ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)

/-- The ray to the end point meets the boundary of the half plane. -/
theorem endRay_meets_compl (e : End) (p : Sph) : (endRay e p ∩ halfᶜ).Nonempty := by
  refine ⟨_, ⟨0, rfl⟩, ?_⟩
  show e.turn (dilation (0 : ℝ) (e.turn p)) ∉ half
  have h0 : ∀ w : Sph, dilation 0 w = pt 0 ∨ dilation 0 w = pole := by
    intro w
    induction w using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe z =>
      refine Or.inl (show pt (((0 : ℝ) : ℂ) * z) = pt 0 from ?_)
      rw [Complex.ofReal_zero, zero_mul]
  have hpt : pt 0 ∉ half := by
    rintro ⟨z, hz, h⟩
    obtain rfl : z = 0 := OnePoint.coe_injective h
    exact lt_irrefl (0 : ℝ) hz
  have hpo : pole ∉ half := by
    rintro ⟨z, -, h⟩
    exact OnePoint.coe_ne_infty z h
  have ex0 : exchange (pt 0) = pole := by
    show dilation (-1) (invert (pt 0)) = pole
    rw [show invert (pt 0) = pole from if_pos rfl]
    rfl
  have ex1 : exchange pole = pt 0 := by
    show pt (((-1 : ℝ) : ℂ) * 0) = pt 0
    rw [mul_zero]
  unfold End.turn
  split
  · show dilation 0 p ∉ half
    rcases h0 p with h | h
    · rw [h]
      exact hpt
    · rw [h]
      exact hpo
  · rcases h0 (exchange p) with h | h
    · rw [h, ex0]
      exact hpo
    · rw [h, ex1]
      exact hpt

theorem isCompact_tailSet (J : Junction) (κ : Shape) (c₀ : Curve) (D₀ : ℝ) (t : Side) (P : Piece) :
    IsCompact (tailSet J κ c₀ D₀ t P) :=
  (isCompact_trace _).union (isCompact_range (continuous_endRay _ _))

theorem isCompact_closing {J : Junction} {κ : Shape} (h : FlankBoxes J κ) (c₀ : Curve)
    (D₀ D : ℝ) (t : Side) (c : Curve) : IsCompact (closing J κ c₀ D₀ D t c) := by
  unfold closing
  cases e : J.flank κ t with
  | none => exact isCompact_empty
  | some P =>
    exact ((isCompact_tailSet _ _ _ _ _ _).image (N17_2Rev.continuous_dilation (Real.exp_pos _))).union
      (isCompact_Icc.image (continuous_linkPoint (h t P e) _ _ _ _))

instance : Finite Side :=
  Finite.of_surjective (fun b : Bool => if b then Side.left else Side.right) fun s => by
    cases s
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩

theorem isCompact_closings {J₀ J₁ : Junction} {κ : Shape} (h₀ : FlankBoxes J₀ κ)
    (h₁ : FlankBoxes J₁ κ) (x₀ : MidChord) (z : MidRec) : IsCompact (closings J₀ J₁ κ x₀ z) :=
  isCompact_iUnion fun _ => (isCompact_closing h₀ _ _ _ _ _).union (isCompact_closing h₁ _ _ _ _ _)

/-- The set cut out for the record, seen from the box at the other end. -/
def trimK (J₀ J₁ : Junction) (κ : Shape) (x₀ : MidChord) (R : Curve) (z : MidRec) : Set Sph :=
  midK J₀ J₁ κ R z ∪ dilation (Real.exp (midS J₁ κ z)) '' closings J₀ J₁ κ x₀ z

theorem isClosed_trimK {J₀ J₁ : Junction} {κ : Shape} (h₀ : FlankBoxes J₀ κ)
    (h₁ : FlankBoxes J₁ κ) (hB : (J₀.box κ).F.box.valid) (x₀ : MidChord) (R : Curve)
    (z : MidRec) : IsClosed (trimK J₀ J₁ κ x₀ R z) :=
  (isClosed_midCut hB _ _ _ _).union
    ((isCompact_closings h₀ h₁ x₀ z).image
      (N17_2Rev.continuous_dilation (Real.exp_pos _))).isClosed

private theorem dil_dil (a b : ℝ) (w : Sph) : dilation a (dilation b w) = dilation (a * b) w := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show ((((a : ℂ) * ((b : ℂ) * z) : ℂ)) : Sph) = ((((a * b : ℝ) : ℂ) * z : ℂ) : Sph)
    rw [Complex.ofReal_mul, mul_assoc]

/-- Meeting `V` after the dilation of height `h` is measurable in the height, the set being fixed. -/
theorem measurableSet_dil_set_meets {V : Set Sph} (hV : IsOpen V) {α : Type} [MeasurableSpace α]
    {h : α → ℝ} (hh : Measurable h) (T : Set Sph) :
    MeasurableSet {p | (dilation (Real.exp (h p)) '' T ∩ V).Nonempty} := by
  have c : ∀ w : Sph, Continuous fun x : ℝ => dilation (Real.exp x) w := by
    intro w
    induction w using OnePoint.rec with
    | infty => exact continuous_const
    | coe z =>
      exact OnePoint.continuous_coe.comp
        ((Complex.continuous_ofReal.comp Real.continuous_exp).mul continuous_const)
  have o : IsOpen (⋃ w ∈ T, {x : ℝ | dilation (Real.exp x) w ∈ V}) :=
    isOpen_biUnion fun w _ => hV.preimage (c w)
  have e : {p | (dilation (Real.exp (h p)) '' T ∩ V).Nonempty} =
      h ⁻¹' ⋃ w ∈ T, {x : ℝ | dilation (Real.exp x) w ∈ V} := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, h'⟩
      exact ⟨w, hw, h'⟩
    · rintro ⟨w, hw, h'⟩
      exact ⟨_, ⟨w, hw, rfl⟩, h'⟩
  rw [e]
  exact hh o.measurableSet

theorem measurableSet_closing_meets {J : Junction} {κ : Shape} (h : FlankBoxes J κ) (c₀ : Curve)
    (D₀ : ℝ) (t : Side) {α : Type} [MeasurableSpace α] {s D : α → ℝ} {c : α → Curve}
    (hs : Measurable s) (hD : Measurable D) (hc : Measurable c) {V : Set Sph} (hV : IsOpen V) :
    MeasurableSet {p | (dilation (Real.exp (s p)) '' closing J κ c₀ D₀ (D p) t (c p) ∩ V).Nonempty} := by
  unfold closing
  cases e : J.flank κ t with
  | none => simp
  | some P =>
    set a := c₀.cutTo J.e (cutOf J κ t D₀) with ha
    set q : α → Sph := fun p => dilation (Real.exp (J.e.sign * (D p - D₀))) a.finish with hq
    have hqm : Measurable q := measurable_dil ((hD.sub_const _).const_mul _) measurable_const
    have hh : Measurable fun p => D p + P.off := hD.add_const _
    have hgh : ∀ {w : α → Sph}, Measurable w →
        Measurable fun p => gateHeight P.X.B J.e (D p + P.off) (w p) := fun {w} hw =>
      (measurable_vHeight (h t P e)).comp (measurable_dil (hh.const_mul _).neg hw)
    have hu := hgh hqm
    have hv := hgh ((measurable_cutPoint J.e).comp hc)
    set T := tailSet J κ c₀ D₀ t P with hT
    have set1 : MeasurableSet {p | (dilation (Real.exp (s p + J.e.sign * (D p - D₀))) '' T
        ∩ V).Nonempty} :=
      measurableSet_dil_set_meets hV (hs.add ((hD.sub_const _).const_mul _)) T
    have set2 : MeasurableSet {p | (dilation (Real.exp (s p)) ''
        link P.X.B J.e (D p + P.off) (q p) (cutPoint J.e (c p)) ∩ V).Nonempty} := by
      have key : {p | (dilation (Real.exp (s p)) ''
            link P.X.B J.e (D p + P.off) (q p) (cutPoint J.e (c p)) ∩ V).Nonempty} =
          ⋃ u ∈ {u : unitInterval | u ∈ TopologicalSpace.denseSeq unitInterval '' univ},
            {p | dilation (Real.exp (s p))
              (linkPoint P.X.B J.e (D p + P.off) (q p) (cutPoint J.e (c p)) u) ∈ V} := by
        ext p
        simp only [mem_ofPred_eq, mem_iUnion, image_univ]
        have hcont : Continuous fun u : unitInterval => dilation (Real.exp (s p))
            (linkPoint P.X.B J.e (D p + P.off) (q p) (cutPoint J.e (c p)) u) :=
          (N17_2Rev.continuous_dilation (Real.exp_pos _)).comp
            ((continuous_linkPoint (h t P e) _ _ _ _).comp continuous_subtype_val)
        constructor
        · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, hV'⟩
          obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq unitInterval).exists_mem_open
            (hV.preimage hcont) ⟨⟨u, hu⟩, hV'⟩
          exact ⟨_, ⟨n, rfl⟩, hn⟩
        · rintro ⟨u, -, hu⟩
          exact ⟨_, ⟨_, ⟨u, u.2, rfl⟩, rfl⟩, hu⟩
      rw [key]
      refine MeasurableSet.biUnion ?_ fun u _ => hV.measurableSet.preimage ?_
      · simp only [image_univ, setOf_mem_eq]
        exact countable_range _
      refine measurable_dil hs ?_
      refine measurable_dil (hh.const_mul _) ?_
      exact ((continuous_vPoint (h t P e)).measurable.comp
        ((hu.prodMk hv).prodMk measurable_const))
    have e2 : {p | (dilation (Real.exp (s p)) ''
          (dilation (Real.exp (J.e.sign * (D p - D₀))) '' T ∪
            link P.X.B J.e (D p + P.off) (q p) (cutPoint J.e (c p))) ∩ V).Nonempty} =
        {p | (dilation (Real.exp (s p + J.e.sign * (D p - D₀))) '' T ∩ V).Nonempty} ∪
        {p | (dilation (Real.exp (s p)) ''
          link P.X.B J.e (D p + P.off) (q p) (cutPoint J.e (c p)) ∩ V).Nonempty} := by
      ext p
      have comp : dilation (Real.exp (s p)) '' (dilation (Real.exp (J.e.sign * (D p - D₀))) '' T)
          = dilation (Real.exp (s p + J.e.sign * (D p - D₀))) '' T := by
        rw [image_image]
        refine image_congr fun w _ => ?_
        rw [Real.exp_add]
        exact dil_dil _ _ w
      simp only [mem_union, mem_ofPred_eq, image_union, union_inter_distrib_right, union_nonempty,
        comp]
    exact e2 ▸ set1.union set2

theorem measurableSet_trimK_meets {J₀ J₁ : Junction} {κ : Shape} (h₀ : FlankBoxes J₀ κ)
    (h₁ : FlankBoxes J₁ κ) (hB : (J₀.box κ).F.box.valid) (x₀ : MidChord) (R : Curve)
    {V : Set Sph} (hV : IsOpen V) :
    MeasurableSet {z | (trimK J₀ J₁ κ x₀ R z ∩ V).Nonempty} := by
  have hf : ∀ t : Side, Measurable fun z : MidRec => z.2.1 t := fun t =>
    (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
  have h1 : MeasurableSet {z : MidRec | (midK J₀ J₁ κ R z ∩ V).Nonempty} :=
    measurableSet_midCut_meets hB R (measurable_midS J₁ κ) (measurable_midT J₀ J₁ κ)
      measurable_snd hV
  have e : {z | (trimK J₀ J₁ κ x₀ R z ∩ V).Nonempty} =
      {z | (midK J₀ J₁ κ R z ∩ V).Nonempty} ∪ ⋃ t : Side,
        ({z : MidRec | (dilation (Real.exp (midS J₁ κ z)) ''
            closing J₀ κ (x₀.c t) x₀.D₀ z.1.1 t (z.2.1 t) ∩ V).Nonempty} ∪
          {z : MidRec | (dilation (Real.exp (midS J₁ κ z)) ''
            closing J₁ κ (x₀.c t) x₀.D₁ z.1.2 t (z.2.1 t) ∩ V).Nonempty}) := by
    ext z
    simp only [trimK, closings, mem_union, mem_ofPred_eq, mem_iUnion, union_inter_distrib_right,
      union_nonempty, image_iUnion, image_union, iUnion_inter, nonempty_iUnion]
  rw [e]
  refine h1.union (MeasurableSet.iUnion fun t => ?_)
  exact (measurableSet_closing_meets h₀ _ _ _ (measurable_midS J₁ κ)
      (measurable_fst.comp measurable_fst) (hf t) hV).union
    (measurableSet_closing_meets h₁ _ _ _ (measurable_midS J₁ κ)
      (measurable_snd.comp measurable_fst) (hf t) hV)

/-- The region of the alternative chord, seen from the box at the other end. -/
def trimU (J₀ J₁ : Junction) (κ : Shape) (x₀ : MidChord) (R : Curve) (z : MidRec) : Set Sph :=
  Lib.N11_4BorelChart.region (trimK J₀ J₁ κ x₀ R z) (midBasePoint J₁ κ)

theorem trimU_subset (J₀ J₁ : Junction) (κ : Shape) (x₀ : MidChord) (R : Curve) (z : MidRec) :
    trimU J₀ J₁ κ x₀ R z ⊆ half := by
  refine (connectedComponentIn_subset _ _).trans fun q hq => ?_
  by_contra h
  exact hq (Or.inl (Or.inl (Or.inl h)))

/-- The chart of the alternative chord, seen from the box at the other end: it is Borel in the
record, and normal wherever a normal chart exists and is the only one. -/
theorem exists_trimChart {J₀ J₁ : Junction} {κ : Shape} (h₀ : FlankBoxes J₀ κ)
    (h₁ : FlankBoxes J₁ κ) (hB : (J₀.box κ).F.box.valid) (x₀ : MidChord) (R : Curve) :
    ∃ Φ : MidRec → SphereMap, (Measurable fun x : MidRec × Sph => Φ x.1 x.2) ∧
      ∀ z, let U := trimU J₀ J₁ κ x₀ R z
        let N := Lib.N11_4BorelChart.Normal U (midTip J₀ J₁ κ z) (J₀.e.turn (pt 0))
          (J₁.e.turn (pt 0))
        (∃ f, N f) → (∀ f g, N f → N g → EqOn f g (closure half)) → N (Φ z) :=
  Lib.N11_4BorelChart.exists_borel_chart (trimK J₀ J₁ κ x₀ R)
    (fun z => isClosed_trimK h₀ h₁ hB x₀ R z)
    (fun _ hV => measurableSet_trimK_meets h₀ h₁ hB x₀ R hV)
    (midBasePoint J₁ κ) (midTip J₀ J₁ κ) (fun _ => J₀.e.turn (pt 0))
    (fun _ => J₁.e.turn (pt 0)) (measurable_midTip J₀ J₁ κ) measurable_const measurable_const

/-- The alternative chord is good once its chart is normal and its word is ready, and its region is
the region of the box at the other end, moved back. -/
theorem trimAlt_good {J₀ J₁ : Junction} {κ : Shape} {ρ : Side → Sph → ℝ} {N : ℕ}
    {Φ : MidRec → SphereMap} {x₀ : MidChord} {R : Curve} {z : MidRec}
    (h : Normal (trimU J₀ J₁ κ x₀ R z) (midTip J₀ J₁ κ z) (J₀.e.turn (pt 0)) (J₁.e.turn (pt 0))
      (Φ z))
    (hV : IsRegion (dilation (Real.exp (-midS J₁ κ z)) '' trimU J₀ J₁ κ x₀ R z))
    (hw : (midAlt J₁ κ ρ N Φ z).w.ready) :
    (midAlt J₁ κ ρ N Φ z).good ∧
      (midAlt J₁ κ ρ N Φ z).region =
        dilation (Real.exp (-midS J₁ κ z)) '' trimU J₀ J₁ κ x₀ R z := by
  have hU := trimU_subset J₀ J₁ κ x₀ R z
  have hE : Extended (midAlt J₁ κ ρ N Φ z).f half
      (dilation (Real.exp (-midS J₁ κ z)) '' trimU J₀ J₁ κ x₀ R z) :=
    extended_dilation (Real.exp_pos _) hU h.1 hV
  have e : (midAlt J₁ κ ρ N Φ z).region =
      dilation (Real.exp (-midS J₁ κ z)) '' trimU J₀ J₁ κ x₀ R z := hE.1.2.2.1.image_eq
  refine ⟨⟨hw, e ▸ hE, ?_⟩, e⟩
  rw [e]
  rintro _ ⟨p, hp, rfl⟩
  exact (dilation_exp_mem_half _ _).2 (hU hp)

end IGBlueprint.Lib.N11_4
