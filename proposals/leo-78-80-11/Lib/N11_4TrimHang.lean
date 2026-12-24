import IGBlueprint.Lib.N11_4TrimAlt
import IGBlueprint.Lib.N11_4MiddleNormal

/-!
# Node 11.4: the closed-up flanks hang from the wall, and the normal chart of the trimmed record

A trimmed flank which ends on the gates of its labels is joined to the boundary by the closings, so
the whole closed set cut out for the alternative chord is the outside of the half-plane with
finitely many connected and locally connected compact sets hanging from it.  Its region therefore
has a chart, and the Borel chart of the record is the normal chart wherever the three marked points
are local and some chart sends the three boundary points to them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex Function

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2
  IGBlueprint.Lib.N11_4BorelChart

private theorem dil_dil' (a b : ℝ) (w : Sph) : dilation a (dilation b w) = dilation (a * b) w := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show ((((a : ℂ) * ((b : ℂ) * z) : ℂ)) : Sph) = ((((a * b : ℝ) : ℂ) * z : ℂ) : Sph)
    rw [Complex.ofReal_mul, mul_assoc]

private theorem dil_one (w : Sph) : dilation 1 w = w := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show ((((1 : ℝ) : ℂ) * z : ℂ) : Sph) = (z : Sph)
    rw [Complex.ofReal_one, one_mul]

private theorem dil_back (r : ℝ) (w : Sph) :
    dilation (Real.exp r) (dilation (Real.exp (-r)) (dilation (Real.exp r) w)) =
      dilation (Real.exp r) w := by
  rw [dil_dil' (Real.exp (-r)), ← Real.exp_add, neg_add_cancel, Real.exp_zero, dil_one]

private theorem dil_neg (r : ℝ) (w : Sph) :
    dilation (Real.exp (-r)) (dilation (Real.exp r) w) = w := by
  rw [dil_dil', ← Real.exp_add, neg_add_cancel, Real.exp_zero, dil_one]

theorem linkPoint_zero {B : EndBox} (hB : B.valid) (e : End) (d : ℝ) {p : Sph} (q : Sph)
    (hp : p ∈ dilation (Real.exp (e.sign * d)) '' B.v) : linkPoint B e d p q 0 = p := by
  obtain ⟨w, hw, rfl⟩ := hp
  unfold linkPoint gateHeight
  rw [dil_neg, (vPoint_vHeight hB hw).1]

theorem linkPoint_one {B : EndBox} (hB : B.valid) (e : End) (d : ℝ) (p : Sph) {q : Sph}
    (hq : q ∈ dilation (Real.exp (e.sign * d)) '' B.v) : linkPoint B e d p q 1 = q := by
  obtain ⟨w, hw, rfl⟩ := hq
  unfold linkPoint gateHeight
  rw [dil_neg (e.sign * d) w, (vPoint_vHeight hB hw).2]

/-- A compact, connected and locally connected set. -/
structure Clump (T : Set Sph) : Prop where
  compact : IsCompact T
  connected : IsConnected T
  locConn : SphereRiemann.LocConn T

theorem clump_range {f : unitInterval → Sph} (hf : Continuous f) : Clump (range f) :=
  ⟨isCompact_range hf, isConnected_range hf, locConn_range hf⟩

theorem Clump.union {A B : Set Sph} (hA : Clump A) (hB : Clump B) (h : (A ∩ B).Nonempty) :
    Clump (A ∪ B) :=
  ⟨hA.compact.union hB.compact, IsConnected.union h hA.connected hB.connected,
    HydroTrack.locConn_union hA.compact.isClosed hB.compact.isClosed hA.locConn hB.locConn⟩

theorem clump_trace (c : Curve) : Clump c.trace := by
  rw [trace_eq_range]
  exact clump_range (continuous_run_unit c)

theorem turn_turn_end (e : End) (p : Sph) : e.turn (e.turn p) = p := by
  unfold End.turn
  split
  · rfl
  · exact N3_2.exchange_exchange p

theorem cutPoint_mem_trace (e : End) (c : Curve) : cutPoint e c ∈ c.trace := by
  unfold cutPoint
  split
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- The fixed flank, cut at the height `D₀`, ends on the gate, and so does the trimmed flank cut at
the height `D`. -/
def OnGates (J : Junction) (κ : Shape) (c₀ : Curve) (D₀ D : ℝ) (t : Side) (c : Curve) : Prop :=
  ∀ P, J.flank κ t = some P →
    (c₀.cutTo J.e (cutOf J κ t D₀)).finish ∈ P.X.gate J.e (D₀ + P.off) ∧
      cutPoint J.e c ∈ P.X.gate J.e (D + P.off)

theorem clump_union_closing {J : Junction} {κ : Shape} (h : FlankBoxes J κ) {c₀ : Curve}
    {D₀ D : ℝ} {t : Side} {c : Curve} (hg : OnGates J κ c₀ D₀ D t c) {T : Set Sph}
    (hT' : Clump T) (hc : c.trace ⊆ T) : Clump (T ∪ closing J κ c₀ D₀ D t c) := by
  unfold closing
  cases e : J.flank κ t with
  | none => simpa using hT'
  | some P =>
    have hB := h t P e
    obtain ⟨h0, h1⟩ := hg P e
    set a := c₀.cutTo J.e (cutOf J κ t D₀) with ha
    set m := dilation (Real.exp (J.e.sign * (D - D₀))) with hm
    have hfin : m a.finish ∈ dilation (Real.exp (J.e.sign * (D + P.off))) '' P.X.B.v := by
      obtain ⟨w, hw, ew⟩ := h0
      refine ⟨w, hw, ?_⟩
      rw [← ew, hm, dil_dil', ← Real.exp_add]
      congr 2
      ring_nf
    have hlink : Clump (link P.X.B J.e (D + P.off) (m a.finish) (cutPoint J.e c)) := by
      have : link P.X.B J.e (D + P.off) (m a.finish) (cutPoint J.e c) =
          range fun u : unitInterval =>
            linkPoint P.X.B J.e (D + P.off) (m a.finish) (cutPoint J.e c) u := image_eq_range _ _
      rw [this]
      exact clump_range ((continuous_linkPoint hB _ _ _ _).comp continuous_subtype_val)
    have hmc : Continuous m := N17_2Rev.continuous_dilation (Real.exp_pos _)
    set b := a.rev.through (extendedLevel J.e (D₀ + P.off + 10 * J.L)) with hb
    have hbs : b.start = a.finish := by
      rw [hb, N27_4.start_through_eq]
      exact Lib.N1_1J.part_start _ 1 0
    have hT : tailSet J κ c₀ D₀ t P = b.trace ∪ endRay J.e b.finish := rfl
    have htr : Clump (m '' b.trace) := by
      rw [trace_eq_range, ← range_comp]
      exact clump_range (hmc.comp (continuous_run_unit b))
    have hray : Clump (m '' endRay J.e b.finish) := by
      unfold endRay
      rw [← range_comp]
      exact clump_range (hmc.comp (continuous_endRay _ _))
    have hfinray : b.finish ∈ endRay J.e b.finish :=
      ⟨1, by
        show J.e.turn (dilation (1 : ℝ) (J.e.turn b.finish)) = b.finish
        rw [dil_one, turn_turn_end]⟩
    have hbf : b.finish ∈ b.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have hpre : Clump (m '' tailSet J κ c₀ D₀ t P) := by
      rw [hT, image_union]
      exact htr.union hray ⟨m b.finish, mem_image_of_mem _ hbf, mem_image_of_mem _ hfinray⟩
    have haf : a.finish ∈ tailSet J κ c₀ D₀ t P :=
      Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, hbs⟩
    have hjoin : (m '' tailSet J κ c₀ D₀ t P ∩
        link P.X.B J.e (D + P.off) (m a.finish) (cutPoint J.e c)).Nonempty :=
      ⟨m a.finish, mem_image_of_mem _ haf,
        ⟨0, ⟨le_rfl, zero_le_one⟩, linkPoint_zero hB _ _ _ hfin⟩⟩
    have hmeet : (T ∩ (m '' tailSet J κ c₀ D₀ t P ∪
        link P.X.B J.e (D + P.off) (m a.finish) (cutPoint J.e c))).Nonempty :=
      ⟨cutPoint J.e c, hc (cutPoint_mem_trace _ _),
        Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, linkPoint_one hB _ _ _ h1⟩⟩
    exact hT'.union (hpre.union hlink hjoin) hmeet

/-- A trimmed flank with its closings. -/
def flankSet (J₀ J₁ : Junction) (κ : Shape) (x₀ : MidChord) (z : MidRec) (t : Side) : Set Sph :=
  (z.2.1 t).trace ∪ closing J₀ κ (x₀.c t) x₀.D₀ z.1.1 t (z.2.1 t) ∪
    closing J₁ κ (x₀.c t) x₀.D₁ z.1.2 t (z.2.1 t)

/-- What the record has to satisfy for the region of the alternative chord to have a chart. -/
structure TrimFit (J₀ J₁ : Junction) (κ : Shape) (x₀ : MidChord) (R : Curve) (z : MidRec) :
    Prop where
  gates₀ : ∀ t, OnGates J₀ κ (x₀.c t) x₀.D₀ z.1.1 t (z.2.1 t)
  gates₁ : ∀ t, OnGates J₁ κ (x₀.c t) x₀.D₁ z.1.2 t (z.2.1 t)
  wall : ∀ t, (flankSet J₀ J₁ κ x₀ z t ∩ halfᶜ).Nonempty
  first : R.start ∉ half
  joinR : R.finish ∈ (J₀.box κ).F.box.v
  joinx : z.2.2.start ∈ (J₀.box κ).F.box.v

theorem hangs_flankSet {J₀ J₁ : Junction} {κ : Shape} (h₀ : FlankBoxes J₀ κ)
    (h₁ : FlankBoxes J₁ κ) {x₀ : MidChord} {R : Curve} {z : MidRec}
    (h : TrimFit J₀ J₁ κ x₀ R z) (t : Side) : Hangs (flankSet J₀ J₁ κ x₀ z t) := by
  have a := clump_union_closing h₀ (h.gates₀ t) (clump_trace (z.2.1 t)) Subset.rfl
  have b := clump_union_closing h₁ (h.gates₁ t) a subset_union_left
  exact ⟨b.compact, b.connected, b.locConn, h.wall t⟩

theorem exists_trimU_extended {J₀ J₁ : Junction} {κ : Shape} (h₀ : FlankBoxes J₀ κ)
    (h₁ : FlankBoxes J₁ κ) (hB : (J₀.box κ).F.box.valid) {x₀ : MidChord} {R : Curve}
    {z : MidRec} (h : TrimFit J₀ J₁ κ x₀ R z)
    (hu : pt (midBasePoint J₁ κ) ∉ trimK J₀ J₁ κ x₀ R z) :
    ∃ f : SphereMap, Extended f half (trimU J₀ J₁ κ x₀ R z) := by
  let T : Option Side → Set Sph := fun o =>
    o.elim (dilation (Real.exp (midT J₀ J₁ κ z)) '' midBase (J₀.box κ).F.box R z.2.2)
      fun t => dilation (Real.exp (midS J₁ κ z)) '' flankSet J₀ J₁ κ x₀ z t
  have hT : ∀ o, Hangs (T o) := by
    rintro (_ | t)
    · exact (hangs_midBase hB h.first h.joinR h.joinx).dilate (Real.exp_pos _)
    · exact (hangs_flankSet h₀ h₁ h t).dilate (Real.exp_pos _)
  have e : trimK J₀ J₁ κ x₀ R z = halfᶜ ∪ ⋃ o, T o := by
    have e1 : closings J₀ J₁ κ x₀ z = ⋃ t, (closing J₀ κ (x₀.c t) x₀.D₀ z.1.1 t (z.2.1 t) ∪
        closing J₁ κ (x₀.c t) x₀.D₁ z.1.2 t (z.2.1 t)) := rfl
    have e2 : (⋃ o, T o) =
        (⋃ t, dilation (Real.exp (midS J₁ κ z)) '' (z.2.1 t).trace) ∪
          dilation (Real.exp (midT J₀ J₁ κ z)) '' midBase (J₀.box κ).F.box R z.2.2 ∪
          dilation (Real.exp (midS J₁ κ z)) '' closings J₀ J₁ κ x₀ z := by
      rw [iUnion_option, e1]
      simp only [T, Option.elim, flankSet, image_iUnion, image_union, iUnion_union_distrib]
      ac_rfl
    rw [e2]
    unfold trimK midK midCut
    simp only [union_assoc]
  rw [e] at hu
  have h' := exists_hanging_chart T hT hu
  rw [← e] at h'
  exact h'

/-- What the record has to satisfy for the chart to be normal. -/
structure TrimGeom (J₀ J₁ : Junction) (κ : Shape) (x₀ : MidChord) (R : Curve) (z : MidRec) :
    Prop where
  tip : LocalAt (trimU J₀ J₁ κ x₀ R z) (midTip J₀ J₁ κ z)
  first : LocalAt (trimU J₀ J₁ κ x₀ R z) (J₀.e.turn (pt 0))
  other : LocalAt (trimU J₀ J₁ κ x₀ R z) (J₁.e.turn (pt 0))
  chart : ∃ f : SphereMap, ∃ r : ℝ, 0 < r ∧ Extended f half (trimU J₀ J₁ κ x₀ R z) ∧
    f (pt 0) = midTip J₀ J₁ κ z ∧ f pole = J₁.e.turn (pt 0) ∧ f (pt r) = J₀.e.turn (pt 0)

theorem exists_trimNormal {J₀ J₁ : Junction} {κ : Shape} (h₀ : FlankBoxes J₀ κ)
    (h₁ : FlankBoxes J₁ κ) (hB : (J₀.box κ).F.box.valid) (x₀ : MidChord) (R : Curve) :
    ∃ Φ : MidRec → SphereMap, (Measurable fun x : MidRec × Sph => Φ x.1 x.2) ∧
      ∀ z, TrimGeom J₀ J₁ κ x₀ R z →
        Normal (trimU J₀ J₁ κ x₀ R z) (midTip J₀ J₁ κ z) (J₀.e.turn (pt 0)) (J₁.e.turn (pt 0))
          (Φ z) := by
  obtain ⟨Φ, hΦ, h⟩ := exists_trimChart h₀ h₁ hB x₀ R
  refine ⟨Φ, hΦ, fun z hz => h z ?_ fun f g hf hg => ?_⟩
  · obtain ⟨f, r, hr, hf, e0, hp, e1⟩ := hz.chart
    exact exists_normal hf e0 hp hr e1
  · exact normal_unique (trimU_subset J₀ J₁ κ x₀ R z) hf hg hz.tip hz.first hz.other

end IGBlueprint.Lib.N11_4
