import IGBlueprint.Lib.N43_3FinDefs
import IGBlueprint.Lib.N9_4FinMob
import IGBlueprint.Lib.N59_2FinStem
import IGBlueprint.Lib.N9_4FinCnjA
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N31_6

/-!
# Node 43.3, the slit chart: curves

Real segments as curves (`line_facts`), a map of a segment onto a simple arc (`line_map_eq`), and the arc of an
`Arc a` moved so that it starts at `0` (`stem_of_arc`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib

theorem line_eq (x y : ℝ) : ∃ p : RawCurve, linePiece x y = Curve.ofRaw p ∧ ∀ u : unitInterval, p u = realPt (x + u * (y - x)) :=
  ⟨⟨fun t => realPt (x + t * (y - x)), OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))⟩,
    N17_2Chart.ofFun_eq fun _ => rfl, fun _ => rfl⟩

theorem realPt_injective : Function.Injective realPt := fun _ _ h => Complex.ofReal_injective (OnePoint.coe_injective h)

theorem continuous_realPt : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal

theorem line_facts {x y : ℝ} (h : x < y) : (linePiece x y).Simple ∧ (linePiece x y).start = realPt x ∧
    (linePiece x y).finish = realPt y ∧ (linePiece x y).trace = realPt '' Icc x y := by
  obtain ⟨p, hp, hpu⟩ := line_eq x y
  have hd : 0 < y - x := sub_pos.2 h
  rw [hp]
  refine ⟨N4_5B.simple_ofRaw fun u v e => ?_, ?_, ?_, ?_⟩
  · rw [hpu, hpu] at e
    have h1 := realPt_injective e
    exact Subtype.ext (mul_right_cancel₀ hd.ne' (by linarith))
  · rw [N4_3Rep.start_ofRaw, hpu]; simp
  · rw [N4_3Rep.finish_ofRaw, hpu]; simp
  · rw [N19_2.trace_ofRaw]
    ext q
    constructor
    · rintro ⟨u, rfl⟩
      rw [hpu]
      exact ⟨_, ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      refine ⟨⟨(r - x) / (y - x), div_nonneg (by linarith [hr.1]) hd.le, (div_le_one hd).2 (by linarith [hr.2])⟩, ?_⟩
      rw [hpu]
      congr 1
      field_simp
      ring

/-- **A segment mapped onto a simple arc.** -/
theorem line_map_eq {f : SphereMap} {c : Curve} (hc : c.Simple) {x y : ℝ} (h : x < y)
    (hf : ContinuousOn f (realPt '' Icc x y)) (hi : InjOn (fun r => f (realPt r)) (Icc x y))
    (h0 : f (realPt x) = c.start) (h1 : f (realPt y) = c.finish) (hm : ∀ r ∈ Icc x y, f (realPt r) ∈ c.trace) :
    (linePiece x y).map f = c := by
  obtain ⟨l1, l2, l3, l4⟩ := line_facts h
  have hK : IsCompact (realPt '' Icc x y) := isCompact_Icc.image continuous_realPt
  obtain ⟨m1, m2, m3⟩ := N59_2Fin.map_facts' hK l4.subset hf
  have hi' : InjOn f (realPt '' Icc x y) := by
    rintro _ ⟨r, hr, rfl⟩ _ ⟨r', hr', rfl⟩ e
    exact congrArg realPt (hi hr hr' e)
  refine N9_4Fin.simple_eq (N59_2Fin.simple_map' hK l1 l4.subset hf hi') hc ?_ (by rw [m1, l2, h0]) (by rw [m2, l3, h1])
  rw [m3, l4]
  refine Subset.antisymm (by rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact hm r hr) ?_
  -- the parameter of the image runs over the whole unit interval
  set ψ := Function.invFunOn c.run unitInterval with hψ
  have hψr : ∀ p ∈ c.trace, ψ p ∈ unitInterval ∧ c.run (ψ p) = p := fun p hp =>
    ⟨Function.invFunOn_mem hp, Function.invFunOn_eq hp⟩
  have hψl : ∀ t ∈ unitInterval, ψ (c.run t) = t := fun t ht => hc.leftInvOn_invFunOn ht
  have hψc : ContinuousOn ψ c.trace := by
    refine continuousOn_iff_isClosed.2 fun S hS => ⟨c.run '' (S ∩ Icc 0 1), ?_, ?_⟩
    · exact ((isCompact_Icc.inter_left hS).image (N17_2Window.continuous_run c)).isClosed
    · ext p
      constructor
      · rintro ⟨hp, hpc⟩
        exact ⟨⟨ψ p, ⟨hp, (hψr p hpc).1⟩, (hψr p hpc).2⟩, hpc⟩
      · rintro ⟨⟨t, ht, rfl⟩, hpc⟩
        exact ⟨by show ψ (c.run t) ∈ S; rw [hψl t ht.2]; exact ht.1, hpc⟩
  have hg : ContinuousOn (fun r => ψ (f (realPt r))) (Icc x y) :=
    hψc.comp (hf.comp continuous_realPt.continuousOn fun r hr => ⟨r, hr, rfl⟩) hm
  have e0 : ψ (f (realPt x)) = 0 := by rw [h0]; exact hψl 0 ⟨le_rfl, zero_le_one⟩
  have e1 : ψ (f (realPt y)) = 1 := by rw [h1]; exact hψl 1 ⟨zero_le_one, le_rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc h.le hg (show t ∈ Icc _ _ by simp only [e0, e1]; exact ht)
  refine ⟨_, ⟨r, hr, rfl⟩, ?_⟩
  rw [← (hψr _ (hm r hr)).2]
  exact congrArg c.run e

/-! ### The arc -/

theorem continuous_translate (x : ℂ) : Continuous (translate x) :=
  N59_2Fin.continuous_atInfinity (by fun_prop) (Homeomorph.addRight x).isClosedEmbedding.tendsto_cocompact

theorem translate_injective (x : ℂ) : Function.Injective (translate x) := by
  refine Function.LeftInverse.injective (g := translate (-x)) fun p => ?_
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (z + x + -x) = pt z; congr 1; ring

variable {a : ArmInput}

theorem Arc.cases (h : Arc a) {p : Sph} (hp : p ∈ a.first.trace) : p = realPt a.x ∨ p ∈ half := by
  obtain ⟨t, ht, rfl⟩ := hp
  rcases ht.1.eq_or_lt with h0 | h0
  · right; rw [← h0, show a.first.run 0 = _ from h.start]; exact ⟨_, h.seed, rfl⟩
  rcases ht.2.eq_or_lt with h1 | h1
  · left; rw [h1]; exact h.finish
  · exact .inr (h.inside ⟨t, ⟨h0, h1⟩, rfl⟩)

/-- The reversed arc, moved to `0`. -/
def back (a : ArmInput) : Curve := a.first.rev.map (translate (-(a.x : ℂ)))

theorem back_facts (h : Arc a) : N59_2Fin.Stem (back a) ∧ (back a).finish = pt (a.z - a.x) ∧
    ∀ w : ℂ, w ∈ (back a).finiteTrace ↔ w + a.x ∈ a.first.finiteTrace := by
  obtain ⟨m1, m2, m3⟩ := N59_2Fin.map_facts' (c := a.first.rev) isCompact_univ (subset_univ _)
    (continuous_translate (-(a.x : ℂ))).continuousOn
  have hs : (back a).Simple := N59_2Fin.simple_map' isCompact_univ (N14_1.simple_rev h.simple) (subset_univ _)
    (continuous_translate _).continuousOn (translate_injective _).injOn
  have hf : (back a).finish = pt (a.z - a.x) := by
    show (Curve.map _ _).finish = _
    rw [m2, N31_6.finish_rev, h.start]
    show pt (a.z + -(a.x : ℂ)) = _
    rw [sub_eq_add_neg]
  have ht : (back a).trace = translate (-(a.x : ℂ)) '' a.first.trace := by
    show (Curve.map _ _).trace = _
    rw [m3, N14_1.trace_rev_eq]
  refine ⟨⟨hs, ?_, ?_, ?_⟩, hf, fun w => ?_⟩
  · show (Curve.map _ _).start = _
    rw [m1, N31_6.start_rev, h.finish]
    show pt ((a.x : ℂ) + -(a.x : ℂ)) = _
    rw [add_neg_cancel]
  · rw [ht]
    rintro _ ⟨p, hp, rfl⟩
    rcases h.cases hp with rfl | ⟨z, hz, rfl⟩
    · left; show pt ((a.x : ℂ) + -(a.x : ℂ)) = _; rw [add_neg_cancel]
    · right; exact ⟨z + -(a.x : ℂ), by show 0 < (z + -(a.x : ℂ)).im; simpa using (show 0 < z.im from hz), rfl⟩
  · rw [hf]; exact ⟨_, by show 0 < (a.z - a.x).im; simpa using (show 0 < a.z.im from h.seed), rfl⟩
  · show pt w ∈ (back a).trace ↔ pt (w + a.x) ∈ a.first.trace
    rw [ht]
    constructor
    · rintro ⟨p, hp, e⟩
      have : p = translate (a.x : ℂ) (pt w) := translate_injective (-(a.x : ℂ)) (by
        rw [e]; show pt w = pt (w + a.x + -(a.x : ℂ)); congr 1; ring)
      rw [this] at hp; exact hp
    · intro hp
      exact ⟨_, hp, by show pt (w + a.x + -(a.x : ℂ)) = pt w; congr 1; ring⟩

end IGBlueprint.Lib.N43_3Fin
