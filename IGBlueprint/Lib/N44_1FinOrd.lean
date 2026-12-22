import IGBlueprint.Lib.N44_1FinDefs
import IGBlueprint.Lib.N10_3FinC2
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N9_8D

/-!
# Node 44.1: the side of the opening is a measurable event

`orderStep`. A point is in the side of the opening of two curves if and only if a compact connected set joins its image to `-1`
in the disc of radius two and misses the two prolonged curves (`mem_opening_iff`). For a fixed compact set this is an open condition
on the two curves (`ext_disjoint_iff`), and a union of open sets is open.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N44_1Fin

namespace OrdAux

open IGBlueprint

/-! ### The Cayley map on the closed half-plane -/

theorem closure_half_im {y : Sph} (hy : y ∈ closure half) : y = pole ∨ ∃ z : ℂ, 0 ≤ z.im ∧ y = pt z := by
  induction y using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe z =>
    refine Or.inr ⟨z, ?_, rfl⟩
    by_contra hz
    have hO : IsOpen (pt '' {w : ℂ | w.im < 0}) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
    obtain ⟨_, ⟨w, hw, rfl⟩, ⟨u, hu, e⟩⟩ := mem_closure_iff.1 hy _ hO ⟨z, not_le.1 hz, rfl⟩
    have : u = w := OnePoint.coe_injective e
    subst this
    exact lt_asymm (show u.im < 0 from hw) hu

theorem cayley_cont : ContinuousOn cayley (closure half) := by
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  rcases closure_half_im hy with rfl | ⟨z, hz, rfl⟩
  · refine OnePoint.continuousAt_infty'.2 ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    have h1 : Tendsto (fun z : ℂ => (z + Complex.I)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
      tendsto_inv₀_cobounded.comp (tendsto_add_const_cobounded _)
    have h2 : Tendsto (fun z : ℂ => 1 - 2 * Complex.I * (z + Complex.I)⁻¹) (Bornology.cobounded ℂ) (𝓝 1) := by
      simpa using (h1.const_mul (2 * Complex.I)).const_sub 1
    refine h2.congr' ?_
    filter_upwards [show ({-Complex.I} : Set ℂ)ᶜ ∈ Bornology.cobounded ℂ from
      Bornology.isBounded_def.1 Bornology.isBounded_singleton] with z hz
    have h3 : z + Complex.I ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_left h)
    show _ = (z - Complex.I) / (z + Complex.I)
    field_simp
    ring
  · refine OnePoint.continuousAt_coe.2 ?_
    have h3 : z + Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this
      linarith
    show ContinuousAt (fun z : ℂ => (z - Complex.I) / (z + Complex.I)) z
    exact (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const) h3

/-! ### The prolonged curve -/

theorem isClosed_ext {c : Curve} (hc : c.trace ⊆ closure half) : IsClosed (ext c) := by
  have h1 : IsCompact c.trace := (N9_8.isClosed_trace c).isCompact
  refine ((h1.image_of_continuousOn (cayley_cont.mono hc)).union (isCompact_Icc.image ?_)).isClosed
  fun_prop

/-- The points of the closed half-plane whose radial segment meets `L`. -/
def radial (L : Set ℂ) : Set Sph := {y ∈ closure half | ∃ r ∈ Icc (1 : ℝ) 2, (r : ℂ) * cayley y ∈ L}

theorem isClosed_radial {L : Set ℂ} (hL : IsClosed L) : IsClosed (radial L) := by
  have h1 : IsCompact (Icc (1 : ℝ) 2 ×ˢ closure half) := isCompact_Icc.prod isClosed_closure.isCompact
  have h2 : ContinuousOn (fun p : ℝ × Sph => (p.1 : ℂ) * cayley p.2) (Icc (1 : ℝ) 2 ×ˢ closure half) :=
    (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul (cayley_cont.comp continuousOn_snd fun p hp => hp.2)
  have h3 := (h1.of_isClosed_subset (h2.preimage_isClosed_of_isClosed h1.isClosed hL) inter_subset_left).image continuous_snd
  convert h3.isClosed using 1
  ext y
  constructor
  · rintro ⟨hy, r, hr, h⟩
    exact ⟨(r, y), ⟨⟨hr, hy⟩, h⟩, rfl⟩
  · rintro ⟨⟨r, y⟩, ⟨⟨hr, hy⟩, h⟩, rfl⟩
    exact ⟨hy, r, hr, h⟩

theorem ext_disjoint_iff {c : Curve} (hc : c.trace ⊆ closure half) (L : Set ℂ) :
    Disjoint (ext c) L ↔ Disjoint c.trace (closure half ∩ cayley ⁻¹' L) ∧ c.finish ∉ radial L := by
  have hf : c.finish ∈ closure half := hc ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  constructor
  · intro h
    refine ⟨disjoint_left.2 fun y hy h1 => disjoint_left.1 h (Or.inl ⟨y, hy, rfl⟩) h1.2, ?_⟩
    rintro ⟨-, r, hr, h1⟩
    exact disjoint_left.1 h (Or.inr ⟨r, hr, rfl⟩) h1
  · rintro ⟨h1, h2⟩
    refine disjoint_left.2 ?_
    rintro _ (⟨y, hy, rfl⟩ | ⟨r, hr, rfl⟩) h3
    · exact disjoint_left.1 h1 hy ⟨hc hy, h3⟩
    · exact h2 ⟨hf, r, hr, h3⟩

/-! ### The side of the opening -/

/-- The compact connected sets which join `-1` to `w` in the disc of radius two. -/
structure Joiner (w : ℂ) (L : Set ℂ) : Prop where
  comp : IsCompact L
  conn : IsPreconnected L
  sub : L ⊆ Metric.ball 0 2
  one : -1 ∈ L
  two : w ∈ L

theorem mem_early_iff {l r : Curve} (hl : l.trace ⊆ closure half) (hr : r.trace ⊆ closure half) {w : ℂ} :
    w ∈ early l r ↔ ∃ L, Joiner w L ∧ Disjoint (ext l) L ∧ Disjoint (ext r) L := by
  constructor
  · intro h
    have hE : IsOpen (Metric.ball (0 : ℂ) 2 \ (ext l ∪ ext r)) :=
      Metric.isOpen_ball.sdiff ((isClosed_ext hl).union (isClosed_ext hr))
    have h1 : (-1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 \ (ext l ∪ ext r) := by
      by_contra h0
      unfold early at h
      rw [connectedComponentIn_eq_empty h0] at h
      exact h
    have h2 : IsPathConnected (early l r) := hE.connectedComponentIn.isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 h1)
    obtain ⟨γ, hγ⟩ := h2.joinedIn (-1) (mem_connectedComponentIn h1) w h
    have h3 : range γ ⊆ Metric.ball (0 : ℂ) 2 \ (ext l ∪ ext r) := by
      rintro _ ⟨t, rfl⟩
      exact connectedComponentIn_subset _ _ (hγ t)
    refine ⟨range γ, ⟨isCompact_range γ.continuous, isPreconnected_range γ.continuous, h3.trans sdiff_subset,
      ⟨0, γ.source⟩, ⟨1, γ.target⟩⟩, ?_, ?_⟩
    · exact disjoint_right.2 fun x hx h4 => (h3 hx).2 (Or.inl h4)
    · exact disjoint_right.2 fun x hx h4 => (h3 hx).2 (Or.inr h4)
  · rintro ⟨L, hL, h1, h2⟩
    have h4 : L ⊆ Metric.ball (0 : ℂ) 2 \ (ext l ∪ ext r) := fun x hx =>
      ⟨hL.sub hx, fun h3 => h3.elim (fun h3 => disjoint_left.1 h1 h3 hx) fun h3 => disjoint_left.1 h2 h3 hx⟩
    exact hL.conn.subset_connectedComponentIn hL.one h4 hL.two

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The curves which miss a compact set after the prolongation. -/
def missing (L : Set ℂ) : Set Curve := {c | Disjoint c.trace (closure half ∩ cayley ⁻¹' L) ∧ c.finish ∉ radial L}

theorem isOpen_missing {L : Set ℂ} (hL : IsClosed L) : IsOpen (missing L) :=
  (N10_3Fin.isOpen_miss (cayley_cont.preimage_isClosed_of_isClosed isClosed_closure hL)).inter
    ((isClosed_radial hL).isOpen_compl.preimage N17_2Ends.continuous_finish)

end OrdAux

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

open OrdAux in
/-- **The side of the opening is a measurable event.** -/
theorem orderStep : OrderStep := by
  intro Ω _ P l r hl hr hlr v hv
  set U : Set (Curve × Curve) := ⋃ (L : Set ℂ) (_ : Joiner (cayley (pt v)) L), missing L ×ˢ missing L
  have hU : IsOpen U := isOpen_iUnion fun L => isOpen_iUnion fun hL =>
    (isOpen_missing hL.comp.isClosed).prod (isOpen_missing hL.comp.isClosed)
  refine ((hl.prodMk hr).nullMeasurableSet_preimage hU.measurableSet).congr ?_
  filter_upwards [hlr] with x ⟨h1, h2⟩
  refine propext ?_
  show (l x, r x) ∈ U ↔ pt v ∈ opening (l x) (r x)
  have e : pt v ∈ opening (l x) (r x) ↔ cayley (pt v) ∈ early (l x) (r x) := ⟨fun h => h.2, fun h => ⟨⟨v, hv, rfl⟩, h⟩⟩
  rw [e, mem_early_iff h1 h2]
  simp only [U, mem_iUnion, mem_prod, exists_prop]
  refine exists_congr fun L => and_congr_right fun _ => ?_
  rw [ext_disjoint_iff h1, ext_disjoint_iff h2]
  rfl

end IGBlueprint.Lib.N44_1Fin
