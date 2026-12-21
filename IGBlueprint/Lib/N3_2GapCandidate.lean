import IGBlueprint.Lib.N3_2MarkedPocketMean
import IGBlueprint.Lib.N5_3ExteriorLift
import IGBlueprint.Lib.N5_3GapFieldLaw
import IGBlueprint.Lib.N6_3Match
import IGBlueprint.Lib.N4_1AmbientInitialMeanDilation
import IGBlueprint.Lib.N5_3GapLiftMatch

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE QuantumZipper
open IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N5_3

/-- Every nonzero open base point of a pocket of an adjacent-word
holder is away from its mean's boundary jumps. -/
theorem adjacent_pocket_changes {c : Curve} {p : Pocket} (hp : p.ofChord c) (l r : ℝ) :
    p.changes (Word.adjacent l r)={0} := by
  ext x
  simp only [Pocket.changes,mem_insert_iff,mem_singleton_iff,mem_setOf_eq,N6_3Nest.adj_marks]
  refine ⟨?_,Or.inl⟩
  rintro (h|⟨hx,h0⟩)
  · exact h
  · have h : p.atReal x∈p.side.ray := (N4_5ZE.base_pt hp hx).2
    rw [h0] at h
    exact False.elim (by cases p.side <;> simp [Side.ray,Side.sign] at h)

/-- The actual pocket heights of an adjacent word are the two constant
ray values of the corresponding one-sided holder word. -/
theorem adjacent_pocket_pointMean_eq {k l r : ℝ} {c : Curve} {p : Pocket}
    (hp : p.ofChord c) {m : ℂ→ℝ} (hm : PointMean k (Word.adjacent l r) p m) :
    ∀ z∈QuantumZipper.H,m (localCoord p.chart z)=
      (p.side.select (gapWord .left l) (gapWord .right r)).mean k z+chi k*p.arg z := by
  let w := p.side.select (gapWord .left l) (gapWord .right r)
  obtain ⟨u,hu,he⟩ := hm
  have hmarks : w.marks={0} := by cases hp' : p.side <;> simp [w,hp',gapWord,Side.select,N6_3Nest.adj_marks]
  have hx (x : ℝ) (hx : x∉({0}:Set ℝ)) : p.pocketHeights (Word.adjacent l r) k x=w.heights k x := by
    have hx' : x≠0 := fun h=>hx (mem_singleton_iff.2 h)
    unfold Pocket.pocketHeights
    by_cases h : x∈p.side.ray
    · rw [if_pos h]
      have hbase : p.atReal x∈p.side.ray := (N4_5ZE.base_pt hp h).2
      cases hs : p.side
      · have hxneg : x<0 := by simpa [hs,Side.ray,Side.sign] using h
        have hyneg : p.atReal x<0 := by simpa [hs,Side.ray,Side.sign] using hbase
        simp [w,hs,Side.select,gapWord,N6_3Nest.adj_heights,hxneg,hyneg]
      · have hxpos : 0<x := by simpa [hs,Side.ray,Side.sign] using h
        have hypos : 0<p.atReal x := by simpa [hs,Side.ray,Side.sign] using hbase
        simp [w,hs,Side.select,gapWord,N6_3Nest.adj_heights,not_lt.2 hxpos.le,not_lt.2 hypos.le]
    · rw [if_neg h]
      cases hs : p.side
      · have hxpos : 0<x := lt_of_le_of_ne (by simpa [hs,Side.ray,Side.sign] using h) hx'.symm
        simp [w,hs,Side.select,gapWord,N6_3Nest.adj_heights,not_lt.2 hxpos.le,Side.sign,lam,InteractingSLE.sleLambda] <;> ring
      · have hxneg : x<0 := lt_of_le_of_ne (by simpa [hs,Side.ray,Side.sign] using h) hx'
        simp [w,hs,Side.select,gapWord,N6_3Nest.adj_heights,hxneg,Side.sign,lam,InteractingSLE.sleLambda] <;> ring
  have hU := N4_1.mean_spec' k w
  rw [adjacent_pocket_changes hp] at hu
  rw [hmarks] at hU
  have hu' : IsBoundedHarmonicExtension (w.heights k) ({0}:Set ℝ) u :=
    ⟨hu.1,hu.2.1,fun x hx'=>hx x hx' ▸ hu.2.2 _ hx'⟩
  have heq := PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension (finite_singleton 0) hu' hU
  intro z hz
  rw [he z hz,heq hz]

/-- On a normalized bank of a nested actual pocket, the single-holder
mean and the candidate composite mean have the same limit once their
boundary constants have been matched. The winding correction cancels
with its genuine base calibration. -/
theorem nested_mean_base_limit {k : ℝ} {w : Word} {p q : Pocket} {c y : Curve}
    (hp : p.ofChord c) (hq : q.ofChord (p.branch y)) (hb : (p.branch y).Simple ∧ halfChord (p.branch y))
    {m : ℂ→ℝ} (hm : PointMean k w p m)
    {a : ℝ} {u : ℂ→ℝ} {D : ℝ→ℝ} {J : Set ℝ}
    (hu : IsBoundedHarmonicExtension D J u) {x : ℝ} (hx : x∈q.side.ray)
    (hxJ : x∉J) (hxP : q.atReal x∉p.changes w)
    (he : p.pocketHeights w k (q.atReal x)+a=D x) :
    Tendsto (fun z=>m (nestedCoord p q z)+a-(u z+chi k*nestedArg p q z))
      (𝓝[QuantumZipper.H] (x:ℂ)) (𝓝 0) := by
  obtain ⟨v,hv,hM⟩ := hm
  have hqcl := (pocket_coord_closed hb hq).1
  have hxcl : (x:ℂ)∈closure IGBlueprint.H := by change _∈closure {z : ℂ | 0<z.im}; rw [Complex.closure_setOfPred_lt_im]; simp
  have hxreal : localCoord q.chart (x:ℂ)=(q.atReal x:ℂ) := by
    change value (q.chart (realPt x))=_
    rw [(N4_5ZE.base_pt hq hx).1]
    rfl
  have hqt : Tendsto (localCoord q.chart) (𝓝[QuantumZipper.H] (x:ℂ)) (𝓝[QuantumZipper.H] (q.atReal x:ℂ)) := by
    rw [←hxreal]
    exact ((hqcl _ hxcl).mono subset_closure).tendsto_nhdsWithin (pocket_facts hq).2.1
  have hvlim := (hv.2.2 _ hxP).comp hqt
  have hulim := hu.2.2 x hxJ
  have harg := hq.2.2.2.2.2.2.2.2.2.2 x hx
  have hlim := ((hvlim.add_const a).sub hulim).sub (harg.const_mul (chi k))
  have ht0 : p.pocketHeights w k (q.atReal x)+a-D x-chi k*0=0 := by rw [he]; ring
  rw [ht0] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun z hz=>?_ )
  simp only [nestedCoord,Function.comp_apply,nestedArg]
  rw [hM _ ((pocket_facts hq).2.1 hz)]
  ring

/-- The explicit normalized gap mean is invariant under positive
dilation, since all its force coordinates are zero. -/
theorem gap_mean_dilation {k b a : ℝ} (ha : 0<a) (s : Side) {z : ℂ} (hz : z∈QuantumZipper.H) :
    (gapWord s b).mean k ((a:ℂ)*z)=(gapWord s b).mean k z := by
  have he := N4_1.ambient_word_mean_dilation (inv_pos.2 ha) k (gapWord s b) hz
  have hw : N61_1.wdil a (gapWord s b)=gapWord s b := by cases s <;> simp [N61_1.wdil,gapWord,Side.select,Word.adjacent]
  rw [inv_inv,hw] at he
  have hscale : z/((a⁻¹:ℝ):ℂ)=(a:ℂ)*z := by rw [Complex.ofReal_inv,div_inv_eq_mul,mul_comm]
  simpa only [hscale] using he

/-- The two candidate gap means, as functions of their respective
normalized chart coordinates, agree after the actual positive dilation.
This identifies the same physical candidate on both incident banks. -/
theorem matched_gap_candidate_mean {k b : ℝ}
    {c y : Curve} (hc : c.Simple ∧ halfChord c) (hy : y.Simple ∧ halfChord y)
    (hm : SideThin .right c) (hn : SideThin .left y)
    (hcy : Pasted c y .right) (hyc : Pasted y c .left)
    {p q r v : Pocket} (hp : p.ofChord c) (hs : p.side=.right)
    (hq : q.ofChord (p.branch y)) (hg : q.side=p.side.opp)
    (hr : r.ofChord y) (hrs : r.side=.left)
    (hv : v.ofChord (r.branch c)) (hvg : v.side=r.side.opp)
    (he : p.chart '' onSphere q.dom=r.chart '' onSphere v.dom) :
    ∃ a : ℝ,0<a ∧ EqOn (nestedCoord p q) (fun z=>nestedCoord r v ((a:ℂ)*z)) QuantumZipper.H ∧
      EqOn (fun z=>(gapWord .right b).mean k z+chi k*nestedArg p q z)
        (fun z=>(gapWord .right b).mean k ((a:ℂ)*z)+chi k*nestedArg r v ((a:ℂ)*z)) QuantumZipper.H := by
  obtain ⟨a,ha,hcoord,harg⟩ := matched_gap_lift hc hy hm hn hcy hyc hp hs hq hg hr hrs hv hvg he
  exact ⟨a,ha,hcoord,fun z hz=>by simp only [harg hz,gap_mean_dilation ha .right hz]⟩

/-- The actual single-holder mean on either gap bank has the correct
boundary limit of the common candidate gap mean, in the original
physical height convention. -/
theorem actual_gap_candidate_side_limits {k a b : ℝ} {c y : Curve}
    (hpaste : Pasted c y .right) (hrev : Pasted y c .left)
    {p q r v : Pocket} (hp : p.ofChord c) (hs : p.side=.right)
    (hq : q.ofChord (p.branch y)) (hg : q.side=p.side.opp)
    (hr : r.ofChord y) (hrs : r.side=.left)
    (hv : v.ofChord (r.branch c)) (hvg : v.side=r.side.opp)
    {m₁ m₂ : ℂ→ℝ}
    (hm₁ : PointMean k (Word.adjacent a (b+2)) p m₁)
    (hm₂ : PointMean k (Word.adjacent (a+b+2) 0) r m₂) :
    (∀ x∈q.side.ray,Tendsto (fun z=>m₁ (nestedCoord p q z)-
      ((gapWord .right b).mean k z+chi k*nestedArg p q z)) (𝓝[QuantumZipper.H] (x:ℂ)) (𝓝 0)) ∧
    (∀ x∈v.side.ray,Tendsto (fun z=>m₂ (nestedCoord r v z)+(b+2)*lam k-
      ((gapWord .right b).mean k z+chi k*nestedArg r v z)) (𝓝[QuantumZipper.H] (x:ℂ)) (𝓝 0)) := by
  obtain ⟨hqs,hq0,hq1,hqt,-⟩ := N6_6Branch.branch_geometry hp hpaste.2.1 (hpaste.2.2.2.1 p hp hs)
  obtain ⟨hvs,hv0,hv1,hvt,-⟩ := N6_6Branch.branch_geometry hr hrev.2.1 (hrev.2.2.2.1 r hr hrs)
  refine ⟨?_,?_⟩
  · intro x hx
    have hxneg : x<0 := by simpa [hg,hs,Side.opp,Side.ray,Side.sign] using hx
    have hx' : q.atReal x∈Side.left.ray := by simpa [hg,hs,Side.opp,N4_5ZE.hR,Pocket.atReal] using (N4_5ZE.base_pt hq hx).2
    have hyneg : q.atReal x<0 := by simpa [Side.ray,Side.sign] using hx'
    have hneq : q.atReal x∉(p.changes (Word.adjacent a (b+2))) := by
      rw [adjacent_pocket_changes hp]
      exact fun h=>hyneg.ne (mem_singleton_iff.1 h)
    have hEq : p.pocketHeights (Word.adjacent a (b+2)) k (q.atReal x)+0=(gapWord .right b).heights k x := by
      unfold Pocket.pocketHeights
      rw [if_neg (by simpa [hs,Side.ray,Side.sign] using not_lt.2 hyneg.le)]
      simp [hs,Side.sign,gapWord,Side.select,N6_3Nest.adj_heights,hxneg,lam,InteractingSLE.sleLambda] <;> ring
    have hU := N4_1.mean_spec' k (gapWord .right b)
    have hxJ : x∉(gapWord .right b).marks := by simp [gapWord,Side.select,N6_3Nest.adj_marks,hxneg.ne]
    simpa only [add_zero] using nested_mean_base_limit hp hq ⟨hqs,hq0,hq1,hqt⟩ hm₁ hU hx hxJ hneq hEq
  · intro x hx
    have hxpos : 0<x := by simpa [hvg,hrs,Side.opp,Side.ray,Side.sign] using hx
    have hx' : v.atReal x∈Side.right.ray := by simpa [hvg,hrs,Side.opp,N4_5ZE.hR,Pocket.atReal] using (N4_5ZE.base_pt hv hx).2
    have hypos : 0<v.atReal x := by simpa [Side.ray,Side.sign] using hx'
    have hneq : v.atReal x∉(r.changes (Word.adjacent (a+b+2) 0)) := by
      rw [adjacent_pocket_changes hr]
      exact fun h=>hypos.ne' (mem_singleton_iff.1 h)
    have hEq : r.pocketHeights (Word.adjacent (a+b+2) 0) k (v.atReal x)+(b+2)*lam k=(gapWord .right b).heights k x := by
      unfold Pocket.pocketHeights
      rw [if_neg (by simpa [hrs,Side.ray,Side.sign] using not_lt.2 hypos.le)]
      simp [hrs,Side.sign,gapWord,Side.select,N6_3Nest.adj_heights,not_lt.2 hxpos.le,lam,InteractingSLE.sleLambda] <;> ring
    have hU := N4_1.mean_spec' k (gapWord .right b)
    have hxJ : x∉(gapWord .right b).marks := by simp [gapWord,Side.select,N6_3Nest.adj_marks,hxpos.ne']
    exact nested_mean_base_limit hr hv ⟨hvs,hv0,hv1,hvt⟩ hm₂ hU hx hxJ hneq hEq

end IGBlueprint.Lib.N3_2
