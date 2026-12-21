import IGBlueprint.CommonGate
import IGBlueprint.Lib.N5_3LiftBase
import IGBlueprint.Lib.N4_5X

/-! The actual divided-difference phase comparison is a comparison of
real lifts on the connected ordered time triangle. One calibrated
height there determines the carried real height at every ordered pair. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N27_5SecantCalibration

theorem convex_secantDomain {J : Set ℝ} (hJ : Convex ℝ J) : Convex ℝ (secantDomain J) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hJ hx.1 hy.1 ha hb hab,hJ hx.2.1 hy.2.1 ha hb hab,?_⟩
  change a*x.1+b*y.1<a*x.2+b*y.2
  have hxp := sub_pos.2 hx.2.2
  have hyp := sub_pos.2 hy.2.2
  have hpos : 0<a*(x.2-x.1)+b*(y.2-y.1) := by
    rcases ha.eq_or_lt with he|hp
    · have hb' : 0<b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hxp.le) (mul_pos hb' hyp)
    · exact add_pos_of_pos_of_nonneg (mul_pos hp hxp) (mul_nonneg hb hyp.le)
  linarith

/-- Two lifts of the same nonzero function differ by one constant on
a connected domain. The anchor can be any pair in the domain. -/
theorem arg_lift_increment {E : Type*} [TopologicalSpace E] {D : Set E}
    (hD : IsPreconnected D) {f : E→ℂ} {u v : E→ℝ}
    (hu : ContinuousOn u D) (hv : ContinuousOn v D)
    (hU : ∀ z∈D,ArgOf (u z) (f z)) (hV : ∀ z∈D,ArgOf (v z) (f z))
    {p : E} (hp : p∈D) :
    ∀ z∈D,u z-v z=u p-v p := by
  let c := u p-v p
  have hc : Circle.exp c=1 := by
    dsimp [c]
    rw [Circle.exp_sub,N4_2.exp_eq_unit (hU p hp),N4_2.exp_eq_unit (hV p hp),div_self']
  have harg (z : E) (hz : z∈D) : ArgOf (v z+c) (f z) := by
    apply N5_3LiftBase.argOf_of_exp_eq_unit (hV z hz).1
    rw [Circle.exp_add,hc,mul_one,N4_2.exp_eq_unit (hV z hz)]
  have hanchor : u p=v p+c := by dsimp [c];ring
  have he := N5_3LiftBase.arg_lifts_eqOn hD hu (hv.add continuousOn_const)
    hU harg hp hanchor
  intro z hz
  have hh := he hz
  dsimp [c] at hh
  linarith

/-- The exact same real secant relation extends from one calibrated
pair to all ordered pairs of a carried fresh interval. -/
theorem carried_height_of_anchor {O : Window} {C : GateChart} (hC : C.good O)
    (k : ℝ) {a b : Passage} {J : Set ℝ} (hJ : Convex ℝ J)
    (ha : liftedSecants J a.pos a.arg) (hb : liftedSecants b.I b.pos b.arg)
    (hbpos : ContinuousOn b.pos b.I) (τ : ℝ→ℝ)
    (hτc : ContinuousOn τ J) (hτm : StrictMonoOn τ J) (hτB : MapsTo τ J b.I)
    (hpos : ∀ t∈J,b.pos (τ t)∈points C.cap ∧ C.map (b.pos (τ t))=a.pos t)
    {x₀ y₀ : ℝ} (hx₀ : x₀∈J) (hy₀ : y₀∈J) (hxy₀ : x₀<y₀)
    (hanchor : a.offset+chi k*a.arg x₀ y₀=
      b.offset+chi k*(b.arg (τ x₀) (τ y₀)+C.turn (b.pos (τ x₀)) (b.pos (τ y₀)))) :
    ∀ x∈J,∀ y∈J,x<y→a.offset+chi k*a.arg x y=
      b.offset+chi k*(b.arg (τ x) (τ y)+C.turn (b.pos (τ x)) (b.pos (τ y))) := by
  let D := secantDomain J
  let v (p : ℝ×ℝ) := b.arg (τ p.1) (τ p.2)
  let U (p : ℝ×ℝ) := (b.pos (τ p.1),b.pos (τ p.2))
  let L (p : ℝ×ℝ) := C.turn (U p).1 (U p).2
  have hD : IsPreconnected D := (convex_secantDomain hJ).isPreconnected
  have hτ₂ : ContinuousOn (fun p : ℝ×ℝ=>(τ p.1,τ p.2)) D :=
    (hτc.comp continuous_fst.continuousOn (fun p hp=>hp.1)).prodMk
      (hτc.comp continuous_snd.continuousOn (fun p hp=>hp.2.1))
  have hmap : MapsTo (fun p : ℝ×ℝ=>(τ p.1,τ p.2)) D (secantDomain b.I) :=
    fun p hp=>⟨hτB hp.1,hτB hp.2.1,hτm hp.1 hp.2.1 hp.2.2⟩
  have hvc : ContinuousOn v D := hb.1.comp hτ₂ hmap
  have hposc := hbpos.comp hτc hτB
  have hUc : ContinuousOn U D :=
    (hposc.comp continuous_fst.continuousOn (fun p hp=>hp.1)).prodMk
      (hposc.comp continuous_snd.continuousOn (fun p hp=>hp.2.1))
  have hPL : PairLift (points C.cap) C.map C.turn := hC.2.2.2.2.2.2.1
  have hUne (p : ℝ×ℝ) (hp : p∈D) : (U p).1≠(U p).2 :=
    fun he=>(hb.2 _ (hmap hp)).1 (sub_eq_zero.2 he.symm)
  have hUMap : MapsTo U D {z | z.1∈points C.cap ∧ z.2∈points C.cap ∧ z.1≠z.2} :=
    fun p hp=>⟨(hpos _ hp.1).1,(hpos _ hp.2.1).1,hUne p hp⟩
  have hLc : ContinuousOn L D := hPL.1.comp hUc hUMap
  have harg (p : ℝ×ℝ) (hp : p∈D) :
      ArgOf (v p+L p) (a.pos p.2-a.pos p.1) := by
    have hv := hb.2 _ (hmap hp)
    have hL := (hPL.2 _ (hUMap hp).1 _ (hUMap hp).2.1 (hUne p hp)).1
    have hh := N4_5X.argOf_mul hv hL
    change ArgOf (v p+L p) ((b.pos (τ p.2)-b.pos (τ p.1))*
      ((C.map (b.pos (τ p.2))-C.map (b.pos (τ p.1)))/(b.pos (τ p.2)-b.pos (τ p.1)))) at hh
    rw [mul_comm (b.pos (τ p.2)-b.pos (τ p.1)),div_mul_cancel₀ _ hv.1] at hh
    simpa only [(hpos _ hp.1).2,(hpos _ hp.2.1).2] using hh
  have hp₀ : (x₀,y₀)∈D := ⟨hx₀,hy₀,hxy₀⟩
  have hi := arg_lift_increment hD ha.1 (hvc.add hLc) ha.2 harg hp₀
  intro x hx y hy hxy
  have he := hi (x,y) ⟨hx,hy,hxy⟩
  change a.arg x y-(b.arg (τ x) (τ y)+C.turn (b.pos (τ x)) (b.pos (τ y)))=
    a.arg x₀ y₀-(b.arg (τ x₀) (τ y₀)+C.turn (b.pos (τ x₀)) (b.pos (τ y₀))) at he
  have h := congrArg (fun r : ℝ=>chi k*r) he
  linarith

/-- The ordinary graph and the original passage therefore satisfy the
literal carrying predicate at the marked visit once a single real
height comparison in a fresh neighborhood has been calibrated. -/
theorem carries_of_calibrated_pair {O : Window} {C : GateChart} (hC : C.good O)
    (k : ℝ) {a b : Passage} {s u : ℝ} (hgate : b.gateArc u)
    {J : Set ℝ} (hJ : Convex ℝ J) (hJs : J∈𝓝 s) (hJa : J⊆a.I)
    (ha : liftedSecants J a.pos a.arg) (hb : liftedSecants b.I b.pos b.arg)
    (hbpos : ContinuousOn b.pos b.I) (τ : ℝ→ℝ) (hτs : τ s=u)
    (hτc : ContinuousOn τ J) (hτm : StrictMonoOn τ J) (hτB : MapsTo τ J b.I)
    (hpos : ∀ t∈J,b.pos (τ t)∈points C.cap ∧ C.map (b.pos (τ t))=a.pos t)
    {x₀ y₀ : ℝ} (hx₀ : x₀∈J) (hy₀ : y₀∈J) (hxy₀ : x₀<y₀)
    (hanchor : a.offset+chi k*a.arg x₀ y₀=
      b.offset+chi k*(b.arg (τ x₀) (τ y₀)+C.turn (b.pos (τ x₀)) (b.pos (τ y₀)))) :
    C.carries k a s b u :=
  ⟨hgate,J,hJs,hJa,τ,hτs,hτB,hτm,hτc,hpos,
    carried_height_of_anchor hC k hJ ha hb hbpos τ hτc hτm hτB hpos hx₀ hy₀ hxy₀ hanchor⟩

end IGBlueprint.Lib.N27_5SecantCalibration

#print axioms IGBlueprint.Lib.N27_5SecantCalibration.arg_lift_increment
#print axioms IGBlueprint.Lib.N27_5SecantCalibration.carried_height_of_anchor
#print axioms IGBlueprint.Lib.N27_5SecantCalibration.carries_of_calibrated_pair
