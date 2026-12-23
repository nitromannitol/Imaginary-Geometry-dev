import IGBlueprint.Lib.N50_2FinLkd
import IGBlueprint.Lib.N48_3FinCelLaw

/-!
# Node 50.2, `LenStep`: the lenses of the second label at the marks

`Ugm`: what holds for almost every field for the lenses of the mark `m` at all marks `q c`. The lens at `q c` exists if and only if `q c` is visited before
`m`, that is, after `m` for the exchanged colours. Its window is the window of the disk `lQ` of 48.3, and its field is read from the field of `lQ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin (wls len sec act Geo Sites)
open IGBlueprint.Lib.N36_2Fin (swp law_swp measurable_swp site)
open IGBlueprint.Lib.N36_2Fin.Fie (fit_len)
open IGBlueprint.Lib.N48_1Fin (diskAt_spec GeoAt)
open IGBlueprint.Lib.N48_2Fin (Env lE)
open IGBlueprint.Lib.N48_3Fin (lQ)

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- The lens of the mark `m` at the mark `q c`. -/
abbrev lp (K : ℝ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (m c : ℕ) (h : PlaneField) : Lens := lnA (dual K) (q m) (N34_5Fin.wal L R m h) (q c)

/-- The mark `q c` is in a lens of the mark `m`. -/
abbrev Atp (K : ℝ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (m c : ℕ) (h : PlaneField) : Prop := AtL (dual K) (q m) (N34_5Fin.wal L R m h) (q c)

/-- **The lenses of the mark `m`**, for one field. -/
structure Ugm (K : ℝ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m : ℕ) (h : PlaneField) : Prop where
  iff : ∀ c, Atp K q L R m c h ↔ swp (dual K) h ∈ act (dual K) (q c) q m
  comp : ∀ c, Atp K q L R m c h → IsComp (points ((ctr (dual K) h).openSide (q m) .left)) (points ((lp K q L R m c h).window (q m)))
  win : ∀ c, Atp K q L R m c h → (lp K q L R m c h).window (q m) = (lQ K q L R m c h).window (q m)
  low : ∀ c, Atp K q L R m c h → (lp K q L R m c h).lowerField (dual K) (q m) (sec (dual K) L m h) =
    signedIn (dual K) ((lQ K q L R m c h).unsigned (dual K) (q m) (sec (dual K) L m (swp (dual K) h)))
  val : ∀ c, Atp K q L R m c h → (lp K q L R m c h).valid ∧ InjOn (lp K q L R m c h).project H
  disj : Disjoint (points ((ctr (dual K) h).openSide (q m) .left)) (points ((ctr (dual K) h).openSide (q m) .right))
  upp : h ∈ act (dual K) (q m) q i → IsComp (points ((ctr (dual K) h).openSide (q i) .right)) (points ((lE K m q L R i h).window (q i)))
  nin : q i ∉ points ((ctr (dual K) h).openSide (q i) .right)
  first : h ∈ act (dual K) (q m) q i → Atp K q L R m i h

theorem comp_eq {V U U' : Set ℂ} (h : IsComp V U) (h' : IsComp V U') {p : ℂ} (hp : p ∈ U) (hp' : p ∈ U') : U = U' := by
  obtain ⟨x, -, rfl⟩ := h
  obtain ⟨y, -, rfl⟩ := h'
  rw [connectedComponentIn_eq hp, connectedComponentIn_eq hp']

/-- **The lenses of the mark `m`**, almost surely. -/
theorem ugm_ae (E : Env K G F q L R) (i m : ℕ) : ∀ᵐ h ∂plaw (sd (dual K)), Ugm K q L R i m h := by
  have B := E.base m
  have hms := (measurable_swp E.flow).aemeasurable (μ := plaw (sd (dual K)))
  have o1 := B.geo
  rw [← law_swp E.flow] at o1
  filter_upwards [N48_1Fin.past_ae E.h4 E.nar E.fill.cont ⟨(B.left m).2, (B.right m).2⟩, B.geo, ae_of_ae_map hms o1] with h P g g'
  have hop : points ((ctr (dual K) (swp (dual K) h)).openSide (q m) .right) = points ((ctr (dual K) h).openSide (q m) .left) :=
    congrArg points P.turn.opn
  have hS : ∀ c, Sites q (q c) := fun c => site B.sites c
  have hac : ∀ c, swp (dual K) h ∈ act (dual K) (q c) q m ↔ q c ∈ points ((ctr (dual K) h).openSide (q m) .left) := fun c =>
    (g'.prj_act (hS c) m).trans (by rw [hop])
  have hcomp : ∀ c, Atp K q L R m c h → IsComp (points ((ctr (dual K) h).openSide (q m) .left)) (points ((lp K q L R m c h).window (q m))) :=
    fun c hc => ((P.disks .left).2.2 _ hc.1).2.2.1
  have hmem : ∀ c, Atp K q L R m c h → q c ∈ points ((ctr (dual K) h).openSide (q m) .left) := fun c hc =>
    SphereTopology.isComp_subset (hcomp c hc) hc.2.2
  have hiff : ∀ c, Atp K q L R m c h ↔ swp (dual K) h ∈ act (dual K) (q c) q m := fun c =>
    ⟨fun hc => (hac c).2 (hmem c hc), fun hc => diskAt_spec (P.disks .left) ((hac c).1 hc)⟩
  refine ⟨hiff, hcomp, fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, g.prj_disj B.sites m, fun ha => ?_, fun hn => ?_, fun ha => ?_⟩
  · have h1 := (hiff c).1 hc
    have h2 := g'.prj_comp m (fit_len (hS c) g' h1).1
    rw [hop] at h2
    exact TopologicalSpace.Opens.ext (comp_eq (hcomp c hc) h2 hc.2.2 (N34_5Fin.mark_lens (hS c) g' h1).2)
  · have hg : GeoAt (dual K) (q m) (L m (swp (dual K) h)) (R m (swp (dual K) h)) (ctr (dual K) (swp (dual K) h)) := ⟨q, _, _, m, g', rfl, rfl, rfl⟩
    exact (P.disk E.nar hg (hmem c hc)).2.2.1
  · have hv := hc.1.1.1
    refine ⟨hv, fun x hx y hy e => ?_⟩
    obtain ⟨-, li⟩ := N34_5FinDsk.lift_conf hv
    have sub : points (lp K q L R m c h).dom ⊆ (incidentPair (dual K) (N34_5Fin.wal L R m h) .left).1.gapRegion (incidentPair (dual K) (N34_5Fin.wal L R m h) .left).2 := by
      obtain ⟨x, -, e⟩ := hc.1.1.2.1
      show points (lp K q L R m c h).dom ⊆ _
      rw [e]; exact connectedComponentIn_subset _ _
    have hm : ∀ x ∈ H, (lp K q L R m c h).liftMap x ∈ points (lp K q L R m c h).dom := fun x hx => N29_8Lens.dom_image hv ▸ mem_image_of_mem _ hx
    refine li hx hy ((P.disks .left).1.injOn (sub (hm x hx)) (sub (hm y hy)) ?_)
    exact congrArg (· + q m) (show Complex.exp ((lp K q L R m c h).liftMap x) = Complex.exp ((lp K q L R m c h).liftMap y) from e)
  · exact g.prj_comp i (fit_len B.sites g ha).1
  · exact lt_irrefl _ ((g.prj_act (hS i) i).2 hn)
  · refine diskAt_spec (P.disks .left) ?_
    rw [N48_2Fin.left_eq g B.sites m]
    rintro ⟨r, hr, e⟩
    obtain ⟨_, _, _, F, _, _⟩ := g.world
    have h2 := F.once _ (mem_range_self i) r e
    rw [h2] at hr
    exact absurd (show (ctr (dual K) h).through (q i) < (ctr (dual K) h).through (q m) from ha) (not_lt.2 hr)

end IGBlueprint.Lib.N50_2Fin
