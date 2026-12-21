import IGBlueprint.Lib.N42_1RayProfile
import IGBlueprint.Lib.N42_1ConnectorRead
import IGBlueprint.Lib.N42_1HeightInvariant
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N4_5

/-! Recomputing a step word at a connector discards redundant zero-jump
labels. Prove the boundary invariant off the finite list of old labels,
then extend it at each new unmarked point using local boundary heights
and the actual outward order of the free physical ray. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Set Filter Topology Metric Complex
open scoped Classical Real

namespace IGBlueprint.Lib.N42_1GenericHeights

open N42_1ConnectorRead N42_1RayProfile N42_1HeightInvariant N42_1Angle N42_1TurnField InteractingSLE

def HeightsOff (c : Outward) (k : ℝ) (b : Steps) (u : BoundaryPlan) (B : Set ℝ) : Prop :=
  (∀ x∉c.state.w.marks, x∉B → ∀ y∉b.changes,
    c.state.chart (realPt x)=realPt y → realPt y∉c.state.past.trace →
    c.state.w.heights k x-c.state.last*chi k=b.value y) ∧
  ∀ i∈u,∀ s : Side,∀ x∈s.ray,x∉(c.state.turn k i.θ).sites s → x∉B →
    c.state.chart (realPt x)∈c.state.past.trace → avoid k≤(c.state.turn k i.θ).cum s |x|

/-- On either ray an arbitrary neighborhood contains both a farther
and a closer point avoiding any finite exceptional set. -/
theorem near_ray_avoid {s : Side} {x : ℝ} (hx : x∈s.ray) {B : Set ℝ} (hB : B.Finite)
    {p : ℝ → Prop} (hp : ∀ᶠ z in 𝓝 x,p z) :
    (∃ z∈s.ray,z∉B ∧ p z ∧ |x| < |z|) ∧
    (∃ z∈s.ray,z∉B ∧ p z ∧ |z| < |x|) := by
  have hsg : s.sign*|x|=x := by cases s <;> simp [Side.ray,Side.sign] at hx <;>
    simp [Side.sign,abs_of_pos,abs_of_neg,hx]
  have hx0 : 0 < |x| := abs_pos.2 (fun h=>by simp [h,Side.ray] at hx)
  have hnear : ∀ᶠ z in 𝓝 x,z∉B\{x} := (hB.diff.isClosed.isOpen_compl.mem_nhds (by simp))
  have hcont : Tendsto (fun r : ℝ=>s.sign*r) (𝓝 |x|) (𝓝 x) := by
    simpa only [hsg] using (show Tendsto (fun r : ℝ=>s.sign*r) (𝓝 |x|) (𝓝 (s.sign*|x|)) from
      (continuous_const.mul continuous_id).tendsto _)
  have hev : ∀ᶠ r in 𝓝 |x|, (s.sign*r)∉B\{x} ∧ p (s.sign*r) := hcont.eventually (hnear.and hp)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.1 hev
  let e := min (δ/2) (|x|/2)
  have he : 0<e := lt_min (by positivity) (by positivity)
  have heδ : e<δ := (min_le_left _ _).trans_lt (by linarith)
  have hex : e < |x| := (min_le_right _ _).trans_lt (by linarith)
  have hP (r : ℝ) (hr : 0<r) (hne : r ≠ |x|) (hb : dist r |x|<δ) :
      s.sign*r∈s.ray ∧ s.sign*r∉B ∧ p (s.sign*r) ∧ |s.sign*r|=r := by
    obtain ⟨h1,h2⟩ := hball (mem_ball.2 hb)
    have hray : s.sign*r∈s.ray := by cases s <;> simp [Side.ray,Side.sign,hr]
    have hAbs : |s.sign*r|=r := by rw [abs_mul,N5_2.ray_abs_sign,abs_of_pos hr,one_mul]
    refine ⟨hray,fun h=>h1 ⟨h,?_⟩,h2,hAbs⟩
    intro hz
    apply hne
    rw [←hAbs,hz]
  have hOuter := hP (|x|+e) (by linarith) (by linarith) (by
    rw [Real.dist_eq,show |x|+e-|x|=e by ring,abs_of_pos he]; exact heδ)
  have hInner := hP (|x|-e) (by linarith) (by linarith) (by
    rw [Real.dist_eq,show |x|-e-|x|= -e by ring,abs_neg,abs_of_pos he]; exact heδ)
  refine ⟨⟨_,hOuter.1,hOuter.2.1,hOuter.2.2.1,?_⟩,⟨_,hInner.1,hInner.2.1,hInner.2.2.1,?_⟩⟩
  · rw [hOuter.2.2.2];linarith
  · rw [hInner.2.2.2];linarith

/-- Extend the generic boundary invariant at every unmarked point of
the actual newly rooted word. On the free side perturb outward, and
on a previously explored bank perturb inward. -/
theorem heights_of_generic {c : Outward} {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid)
    {u : BoundaryPlan} {B : Set ℝ} (hB : B.Finite) (hc : N42_1RayProfile.Profile c.state.toCursor)
    (hchart : ContinuousOn c.state.chart (closure half)) (hw : c.state.w.ordered)
    (h : HeightsOff c k b u B) : c.heights k b u := by
  have hC : Continuous (fun x : ℝ=>c.state.chart (realPt x)) := hchart.comp_continuous N61_1.continuous_realPt (fun x=>N4_5ZE.realPt_mem_cl x)
  refine ⟨?_,?_⟩
  · intro x hx y hy hxy hfree
    have hx0 : x≠0 := fun hz=>hx (by rw [hz];exact mem_insert _ _)
    obtain ⟨s,hs⟩ := exists_side_ray hx0
    let R (z : ℝ) := (value (c.state.chart (realPt z))).re
    have hRx : R x=y := by
      change (value (c.state.chart (realPt x))).re=y
      rw [hxy]
      rfl
    have hRc : ContinuousAt R x := by
      apply Complex.continuous_re.continuousAt.comp
      exact (N4_5.continuousAt_value (by rw [hxy];exact OnePoint.coe_ne_infty _)).comp hC.continuousAt
    have hx' : x∉N7_1H.marksF c.state.w := by change x∉(N7_1H.marksF c.state.w:Set ℝ); rwa [N7_1H.coe_marksF]
    have hW := N7_1H.stepsOf_valid k c.state.w x hx'
    have hM : ∀ᶠ z in 𝓝 x,z∉c.state.w.marks := (N7_1H.finite_marks _).isClosed.isOpen_compl.mem_nhds hx
    have hY : ∀ᶠ z in 𝓝 x,b.value (R z)=b.value y ∧ R z∉b.changes := by
      have hT : Tendsto R (𝓝 x) (𝓝 y) := by rw [←hRx]; exact hRc.tendsto
      exact hT.eventually ((hb y hy).and (b.changes.finite_toSet.isClosed.isOpen_compl.mem_nhds hy))
    have hAll := hW.and (hM.and hY)
    obtain ⟨z,hzs,hzB,⟨hzW,hzm,hzY,hzJ⟩,hOut⟩ := (near_ray_avoid hs hB hAll).1
    have hzfree := (hc.2.2.2 s x z hs hzs hOut (hxy.symm ▸ hfree)).1
    obtain ⟨v,hv,hzv,_⟩ := hc.2.2.1 s z hzs hzfree
    have hvR : R z=v := by
      change (value (c.state.chart (realPt z))).re=v
      rw [hzv]
      rfl
    rw [hvR] at hzY hzJ
    have he := h.1 z hzm hzB v hzJ hzv (hzv ▸ hzfree)
    change c.state.w.heights k z=c.state.w.heights k x at hzW
    rw [hzW,hzY] at he
    exact he
  · intro j hj s x hs hx hPast
    let w := c.state.turn k j.θ
    have hord : w.ordered := N42_1Angle.turn_ordered hw _
    have hxm : x∉w.marks := fun h=>hx (mem_sites_of_mem_marks hord hs h)
    have hxm' : x∉N7_1H.marksF w := by change x∉(N7_1H.marksF w:Set ℝ); rwa [N7_1H.coe_marksF]
    have hW := N7_1H.stepsOf_valid k w x hxm'
    have hM : ∀ᶠ z in 𝓝 x,z∉w.marks := (N7_1H.finite_marks _).isClosed.isOpen_compl.mem_nhds hxm
    obtain ⟨z,hzs,hzB,⟨hzW,hzm⟩,hIn⟩ := (near_ray_avoid hs hB (hW.and hM)).2
    have hzPast : c.state.chart (realPt z)∈c.state.past.trace := by
      by_contra hfree
      exact (hc.2.2.2 s z x hzs hs hIn hfree).1 hPast
    have hzsite : z∉w.sites s := by
      rintro ⟨v,hv⟩
      exact hzm (N61_1.entry_props hord hv).1
    have he := h.2 j hj s z hzs hzsite hzB hzPast
    change w.heights k z=w.heights k x at hzW
    rw [heights_side hord k hzs hzm,heights_side hord k hs hxm] at hzW
    have hne : s.sign*lam k≠0 := mul_ne_zero (by cases s <;> simp [Side.sign])
      (InteractingSLE.Sec4.sleLambda_pos hk.1).ne'
    have hcum := add_left_cancel (mul_left_cancel₀ hne hzW)
    change avoid k≤w.cum s |z| at he
    rwa [hcum] at he

/-- The actual boundary reading alternatives at all points outside a
finite exceptional list of old labels. -/
def ReadingsOff (k : ℝ) (c d : SwitchState) (θ : ℝ) (B : Set ℝ) : Prop :=
  ∀ s x, x ∈ s.ray → x ∉ d.w.marks → x∉B →
    (d.chart (realPt x) ∈ d.past.trace ∧ 0≤d.w.cum s |x|) ∨
    ∃ y, y∈s.ray ∧ y∉c.w.marks ∧ d.chart (realPt x)=c.chart (realPt y) ∧
      d.w.cum s |x|=(c.turn k θ).cum s |y| ∧
      (d.chart (realPt x) ∈ d.past.trace → c.chart (realPt y) ∈ c.past.trace)

/-- A finite update with the actual boundary readings preserves both
clauses of the frozen height invariant, for every later instruction. -/
theorem generic_heights_after {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan}
    {c d : Outward} {i : BoundaryTurn} (hi : i ∈ u) (hu : u.valid)
    (hc : c.heights k b u) (hw : c.state.w.ordered) (hdw : d.state.w.ordered)
    (hl : d.state.last=i.θ) (hp : c.state.past.trace ⊆ d.state.past.trace)
    {B : Set ℝ} (hR : ReadingsOff k c.state d.state i.θ B) : HeightsOff d k b u B := by
  obtain ⟨hOld,hProtected⟩ := hc
  have hturn : (c.state.turn k i.θ).ordered := turn_ordered hw ((i.θ-c.state.last)*chi k/lam k)
  refine ⟨?_,?_⟩
  · intro x hx hxB y hy hxy hnot
    have hx0 : x≠0 := fun h => hx (by rw [h]; exact mem_insert _ _)
    obtain ⟨s,hs⟩ := exists_side_ray hx0
    rcases hR s x hs hx hxB with ⟨htr,_⟩|⟨z,hz,hzm,hchart,hcum,hprior⟩
    · exact False.elim (hnot (hxy ▸ htr))
    · have hz' : z ∉ (c.state.turn k i.θ).marks := by rwa [turn_marks_eq]
      have hsame : d.state.w.heights k x=(c.state.turn k i.θ).heights k z := by
        rw [heights_side hdw k hs hx,heights_side hturn k hz hz',hcum]
      have hxy' : c.state.chart (realPt z)=realPt y := hchart.symm.trans hxy
      have hOld' := hOld z hzm y hy hxy' (fun ht=>hnot (hp ht))
      rw [hsame,turn_heights hk.1,hl]
      linarith
  · intro j hj s x hs hx hxB htrace
    have hordered : (d.state.turn k j.θ).ordered := turn_ordered hdw _
    have hx' : x ∉ d.state.w.marks := by
      rw [←turn_marks_eq d.state k j.θ]
      exact fun h => hx (mem_sites_of_mem_marks hordered hs h)
    rcases hR s x hs hx' hxB with ⟨_,hnew⟩|⟨z,hz,hzm,hchart,hcum,hprior⟩
    · have hangle := hu.2.2 j hj i hi
      have hangle' : |j.θ-d.state.last|≤π := by simpa [hl] using hangle
      exact protected_after_turn hk hangle' d.state.w s (abs_nonneg _) hnew
    · have htr := hprior htrace
      have hzsite : z ∉ (c.state.turn k j.θ).sites s := by
        intro h
        apply hzm
        rw [←turn_marks_eq c.state k j.θ]
        obtain ⟨m,hm⟩ := h
        have hh : ∃ i : Fin ((c.state.turn k j.θ).atSide s).length,
            ((c.state.turn k j.θ).atSide s).get i = (z,m) := List.mem_iff_get.1 hm
        obtain ⟨i,hi⟩ := hh
        unfold Word.marks InteractingSLE.forceJumpSet
        cases s with
        | left => exact Or.inr (Or.inl ⟨i,congrArg Prod.fst hi⟩)
        | right => exact Or.inr (Or.inr ⟨i,congrArg Prod.fst hi⟩)
      rw [turn_cum_eq hl (abs_nonneg _) (abs_nonneg _) hcum]
      exact hProtected j hj s z hz hzsite htr


end IGBlueprint.Lib.N42_1GenericHeights

#print axioms IGBlueprint.Lib.N42_1GenericHeights.near_ray_avoid
#print axioms IGBlueprint.Lib.N42_1GenericHeights.heights_of_generic

#print axioms IGBlueprint.Lib.N42_1GenericHeights.generic_heights_after
