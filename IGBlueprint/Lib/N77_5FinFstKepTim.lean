import IGBlueprint.Lib.N77_5FinFstKepRay
import IGBlueprint.Lib.N77_5RayOuter
import IGBlueprint.Lib.N77_1FinMixCod
import IGBlueprint.Lib.N77_2FinNeg
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N6_3OpeningSegment

/-!
# Node 77.5, `KeepStep`: the outer time and the number of turns, read on the lift

`Rd.outer`: the outer time is the time of the tip of the lift. `Rd.turns`: the number of turns between two times is read on the heights of the
lift. `once`: a point of the middle line which is not over the outer line is visited once. `cuts_left`, `cuts_neg`: the lines have rays.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinFst
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N77_1Fin

theorem core_swap {f g : ℝ → ℂ} (h : Core f g) : Core g (deck 1 ∘ f) :=
  ⟨h.lg,proper_deck h.lf 1,h.hi,below_trans h.lf h.lg h.lo 1,h.n2,fun s t hst h' => h.n1 s t hst ((sub_trans 1).1 h')⟩

theorem cuts_left {f g : ℝ → ℂ} (h : Core f g) : Cuts f :=
  (cuts_of_ordered (ordered_of_core (pass_lifts h.lf) (pass_lifts h.lg) h)).1

theorem cuts_neg {f g : ℝ → ℂ} (h : Core f g) : Cuts (ngl g) := cuts_left (core_swap h).neg

/-- **A point of the middle line which is not over the outer line is visited once.** -/
theorem once {f g : ℝ → ℂ} (h : Core f g) {t t' : ℝ} (ho : ∀ r, Complex.exp (g t) ≠ Complex.exp (f r))
    (he : Complex.exp (g t') = Complex.exp (g t)) : t' = t := by
  have key : ∀ x, Complex.exp (g x) = Complex.exp (g t) → g x ∈ Gap f (deck 1 ∘ f) := by
    intro x hx
    have a1 : g x ∈ (range f)ᶜ := by rintro ⟨r,hr⟩; exact ho r (by rw [←hx,hr])
    have a2 : g x ∈ (range (deck 1 ∘ f))ᶜ := by
      rintro ⟨r,hr⟩
      exact ho r (by rw [←hx,←hr]; exact N29_5Fin.exp_deck 1 (f r))
    have b1 := (sides_closure h.lf h.lg h.lo).2 (mem_range_self x)
    have b2 := (sides_closure h.lg (proper_deck h.lf 1) h.hi).1 (mem_range_self x)
    obtain ⟨c1,c2,c3,c4,-⟩ := h.lf.sides
    obtain ⟨d1,d2,d3,d4,-⟩ := (proper_deck h.lf 1).sides
    rw [←c4] at a1
    rw [←d4] at a2
    refine ⟨a1.resolve_right fun h2 => ?_,a2.resolve_left fun h2 => ?_⟩
    · obtain ⟨y,hy,hy'⟩ := _root_.mem_closure_iff.1 b1 _ c2 h2
      exact Set.disjoint_left.1 c3 hy' hy
    · obtain ⟨y,hy,hy'⟩ := _root_.mem_closure_iff.1 b2 _ d1 h2
      exact Set.disjoint_left.1 d3 hy hy'
  exact h.lg.inj ((bijOn_gap h.lf (h.lo.trans h.hi)).injOn (key t' he) (key t rfl) he)

theorem invert_exp (z : ℂ) : invert (pt (Complex.exp z)) = pt (Complex.exp (-z)) := by
  rw [SphereTopology.invert_pt_of_ne (Complex.exp_ne_zero _),Complex.exp_neg]

theorem trace_inv (C : Curve) : (invertedReverse C).trace = invert '' C.trace := by
  unfold invertedReverse
  rw [_root_.IGBlueprint.Lib.N30_2Trace.trace_map _ SphereTopology.continuous_invert,N14_1.trace_rev_eq]

theorem start_inv (C : Curve) : (invertedReverse C).start = invert C.finish := by
  unfold invertedReverse
  rw [N6_3OpeningSegment.map_start SphereTopology.continuous_invert,N31_6.start_rev]

namespace Rd
variable {A A' : Curve} {f f' : ℝ → ℂ} {c d : ℝ ≃o ℝ} {κ κ' δ : ℝ → ℝ}

theorem proper (R : Rd A f c κ) : A ∈ properCurves := by
  refine ⟨R.run0,R.run1,Set.disjoint_left.2 ?_⟩
  rintro _ ⟨x,hx,rfl⟩ h
  obtain ⟨s,rfl⟩ := R.kap.onto x hx
  rw [R.run] at h
  rcases h with h | h
  · exact Complex.exp_ne_zero _ (OnePoint.coe_injective h)
  · exact OnePoint.coe_ne_infty _ h

/-- **The outer time is the time of the tip.** -/
theorem outer (R : Rd A f c κ) (N : Rd (invertedReverse A) (ngl f) d δ) {t : ℝ}
    (h : ∀ x, Complex.exp (f x) = Complex.exp (f (-(d t))) → x = -(d t)) : outerTime A t = κ (c.symm (-(d t))) := by
  have e : invert (pt ((coordinateRay (invertedReverse A)).η t)) = pt (Complex.exp (f (c (c.symm (-(d t)))))) := by
    rw [N.eta,invert_exp,c.apply_symm_apply]
    simp only [ngl,neg_neg]
  unfold outerTime Curve.firstTime
  have h1 := R.single (s := c.symm (-(d t))) (by rw [c.apply_symm_apply]; exact h)
  have h2 : {x ∈ unitInterval | A.run x ∈ ({pt (Complex.exp (f (c (c.symm (-(d t))))))} : Set Sph)} = {κ (c.symm (-(d t)))} := h1
  rw [e,h2,csInf_pair]
  exact inf_eq_right.2 (R.kap.mem _).2.le

/-- The height of the lift is an argument on the curve. -/
theorem height (R : Rd A f c κ) (hf : Continuous f) : ∃ θ : ℝ → ℝ, A.argLift θ ∧ ∀ s, θ (κ s) = (f (c s)).im := by
  let g : ℝ → Ioo (0 : ℝ) 1 := fun s => ⟨κ s,R.kap.mem s⟩
  have hg : StrictMono g := fun _ _ h => R.kap.mono h
  have hs : Function.Surjective g := fun x => (R.kap.onto x x.2).imp fun s hs => Subtype.ext hs
  let G : ℝ ≃o Ioo (0 : ℝ) 1 := hg.orderIsoOfSurjective g hs
  have hG : ∀ s, G.symm ⟨κ s,R.kap.mem s⟩ = s := fun s => G.symm_apply_apply s
  let θ : ℝ → ℝ := fun x => if h : x ∈ Ioo (0 : ℝ) 1 then (f (c (G.symm ⟨x,h⟩))).im else 0
  have hθ : ∀ s, θ (κ s) = (f (c s)).im := fun s => by
    simp only [θ,dite_eq_left (R.kap.mem s),hG]
  refine ⟨θ,⟨?_,fun x hx => ?_⟩,hθ⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (Complex.continuous_im.comp (hf.comp (c.continuous.comp G.symm.continuous))).congr fun x => ?_
    show (f (c (G.symm x))).im = θ x
    simp only [θ,dite_eq_left x.2]
  · obtain ⟨s,rfl⟩ := R.kap.onto x hx
    rw [hθ,R.run]
    refine ⟨OnePoint.coe_ne_infty _,fun h => Complex.exp_ne_zero _ (OnePoint.coe_injective h),?_⟩
    show cis _ = Complex.exp _/‖Complex.exp _‖
    rw [Complex.norm_exp,cis,eq_div_iff (by exact_mod_cast (Real.exp_pos _).ne'),mul_comm,Complex.ofReal_exp,←Complex.exp_add,
      Complex.re_add_im]

/-- **The number of turns between two times.** -/
theorem turns (R : Rd A f c κ) (hf : Continuous f) (s r : ℝ) : middleTurns A (κ s) (κ r) =
    ⌊((f (c r)).im-(f (c s)).im-(Complex.exp (f (c r))).arg+(Complex.exp (f (c s))).arg)/fullTurn⌋ := by
  obtain ⟨θ,h1,h2⟩ := R.height hf
  rw [←N77_5RayMeas.turnsMap_eq R.proper (R.kap.mem s) (R.kap.mem r)]
  unfold N77_5RayMeas.turnsMap
  rw [N77_5RayMeas.wind_eq h1 (R.kap.mem s) (R.kap.mem r),h2,h2,R.run,R.run]
  rfl

end Rd

end IGBlueprint.Lib.N77_5FinFst
