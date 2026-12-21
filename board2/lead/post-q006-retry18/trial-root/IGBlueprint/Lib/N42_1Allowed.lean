import IGBlueprint.Lib.N42_1RayProfile
import IGBlueprint.Lib.N42_1HeightInvariant
import IGBlueprint.Lib.N5_3

/-! The original permission inequalities and the protected bank
inequalities control every cumulative of every current turned word.
The finitely many exceptional original and current vertices are
removed using the strict physical order of the surviving free ray. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N42_1Allowed

open N42_1RayProfile N42_1HeightInvariant N42_1ConnectorRead

theorem cum_gt_crit {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan}
    (hperm : b.permits k u) {c : Outward} {i : BoundaryTurn} (hi : i∈u)
    (hgeometry : N42_1RayProfile.Profile c.state.toCursor) (hheight : c.heights k b u)
    (hw : c.state.w.ordered) (s : Side) {r : ℝ} (hr : 0≤r) :
    crit k < (c.state.turn k i.θ).cum s r := by
  let w := c.state.turn k i.θ
  have hord : w.ordered := N42_1Angle.turn_ordered hw _
  by_contra! hbad
  let E : Set ℝ := {d | 0<d ∧ w.cum s d=w.cum s r ∧ s.sign*d∉w.marks}
  have habs {d : ℝ} (hd : 0<d) : |s.sign*d|=d := by
    rw [abs_mul,N5_2.ray_abs_sign,abs_of_pos hd,one_mul]
  have hray {d : ℝ} (hd : 0<d) : s.sign*d∈s.ray := by
    cases s <;> simp [Side.ray,Side.sign,hd]
  have hE : ∀ᶠ d in 𝓝[>] r,d∈E := by
    filter_upwards [self_mem_nhdsWithin,N5_3.eventually_cum w s r,
      N5_3.eventually_nmem ((N5_3.marks_finite w).image abs) r] with d hd hcum hm
    have hd0 : 0<d := hr.trans_lt hd
    refine ⟨hd0,hcum,?_⟩
    intro hh
    apply hm
    exact ⟨s.sign*d,hh,habs hd0⟩
  have hfree (d : ℝ) (hd : d∈E) :
      c.state.chart (realPt (s.sign*d))∉c.state.past.trace := by
    intro ht
    have hsite : s.sign*d∉w.sites s := by
      rintro ⟨m,hm⟩
      exact hd.2.2 (N61_1.entry_props hord hm).1
    have hbound := hheight.2 i hi s (s.sign*d) (hray hd.1) hsite ht
    change avoid k≤w.cum s |s.sign*d| at hbound
    rw [habs hd.1,hd.2.1] at hbound
    change w.cum s r≤crit k at hbad
    simp only [avoid,crit] at hbound hbad
    linarith
  let R (d : ℝ) := (value (c.state.chart (realPt (s.sign*d)))).re
  have hmark (d : ℝ) (hd : d∈E) : R d∈b.changes := by
    obtain ⟨y,hy,he,_⟩ := hgeometry.2.2.1 s (s.sign*d) (hray hd.1) (hfree d hd)
    have hRy : R d=y := by
      change (value (c.state.chart (realPt (s.sign*d)))).re=y
      rw [he]
      rfl
    rw [hRy]
    by_contra hJ
    have hxm : s.sign*d∉c.state.w.marks := by
      rw [←turn_marks_eq c.state k i.θ]
      exact hd.2.2
    have hOld := hheight.1 (s.sign*d) hxm y hJ he (he ▸ hfree d hd)
    have hv : w.heights k (s.sign*d)=b.value y+i.θ*chi k := by
      change (c.state.turn k i.θ).heights k (s.sign*d)=_
      rw [turn_heights hk.1]
      linarith
    have hread : b.reading k i.θ s y=w.cum s d := by
      unfold Steps.reading
      rw [←hv,heights_side hord k (hray hd.1) hd.2.2,habs hd.1]
      have hlam := (InteractingSLE.Sec4.sleLambda_pos hk.1).ne'
      cases s <;> simp only [Side.sign] <;> field_simp <;> ring
    have hp := hperm i hi s y hy hJ
    rw [hread,hd.2.1] at hp
    simp only [crit,avoid] at hbad hp
    linarith
  have hR : InjOn R E := by
    intro a ha d hd he
    rcases lt_trichotomy a d with h|h|h
    · have hlt := (hgeometry.2.2.2 s (s.sign*a) (s.sign*d)
        (hray ha.1) (hray hd.1) (by rwa [habs ha.1,habs hd.1]) (hfree a ha)).2
      change |R a| < |R d| at hlt
      rw [he] at hlt
      exact (lt_irrefl _ hlt).elim
    · exact h
    · have hlt := (hgeometry.2.2.2 s (s.sign*d) (s.sign*a)
        (hray hd.1) (hray ha.1) (by rwa [habs ha.1,habs hd.1]) (hfree d hd)).2
      change |R d| < |R a| at hlt
      rw [he] at hlt
      exact (lt_irrefl _ hlt).elim
  have hfin : E.Finite :=
    ((b.changes.finite_toSet).subset (show R '' E ⊆ (b.changes : Set ℝ) from
      fun _ ⟨d,hd,rfl⟩=>hmark d hd)).of_finite_image hR
  obtain ⟨d,hd,hn⟩ := (hE.and (N5_3.eventually_nmem hfin r)).exists
  exact hn hd

end IGBlueprint.Lib.N42_1Allowed

#print axioms IGBlueprint.Lib.N42_1Allowed.cum_gt_crit
