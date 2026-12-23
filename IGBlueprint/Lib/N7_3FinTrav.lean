import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N14_1Between

/-!
# Node 7.3: charts of the domains that remain along a walk

`Trav s f P`: the injective chart `f` of the domain that remains after the walk `P`. The closed
side opposite to `s` goes to the opposite ray and the walk, and the closed side `s` goes to real
points. `Trav.ext` appends a simple walk in the chart, and `Trav.comp` composes charts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint

/-- The real points off the open side `s`. -/
def shut (s : Side) : Set Sph := realPt '' {x : ℝ | s.sign * x ≤ 0}

theorem sign_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]

theorem sign_opp (s : Side) : s.opp.sign = -s.sign := by cases s <;> norm_num [Side.sign, Side.opp]

theorem realPt_zero : realPt 0 = pt 0 := by
  show pt ((0 : ℝ) : ℂ) = pt 0
  rw [Complex.ofReal_zero]

theorem realPt_inj {x y : ℝ} (h : realPt x = realPt y) : x = y :=
  Complex.ofReal_injective (OnePoint.coe_injective h)

theorem mem_opp {s : Side} {x : ℝ} : realPt x ∈ s.opp.physicalRay ↔ s.sign * x < 0 := by
  constructor
  · rintro ⟨y, hy, e⟩
    rw [← realPt_inj e]
    have h : 0 < s.opp.sign * y := hy
    rw [sign_opp] at h
    linarith
  · intro h
    refine ⟨x, ?_, rfl⟩
    show 0 < s.opp.sign * x
    rw [sign_opp]
    linarith

theorem shut_eq (s : Side) : shut s = insert (pt 0) s.opp.physicalRay := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (show s.sign * x ≤ 0 from hx).eq_or_lt with h | h
    · have : x = 0 := by
        rcases mul_eq_zero.1 h with h | h
        · exact absurd h (by cases s <;> norm_num [Side.sign])
        · exact h
      subst this
      exact Or.inl realPt_zero
    · exact Or.inr (mem_opp.2 h)
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact ⟨0, by simp, realPt_zero⟩
    · exact ⟨x, (mem_opp.1 ⟨x, hx, rfl⟩).le, rfl⟩

theorem closed_cases {p : Sph} (hp : p ∈ closure half) :
    p ∈ half ∨ p = pole ∨ ∃ x : ℝ, p = realPt x := by
  by_cases h : p ∈ half
  · exact Or.inl h
  by_cases h' : p = pole
  · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr (N4_5B.frontier_real ⟨hp, h⟩ h'))

theorem realPt_not_half (x : ℝ) : realPt x ∉ half := (N4_5B.realPt_mem_frontier x).2

theorem realPt_mem (x : ℝ) : realPt x ∈ closure half := (N4_5B.realPt_mem_frontier x).1

theorem shut_sub (s : Side) : shut s ⊆ closure half := by
  rintro _ ⟨x, -, rfl⟩
  exact realPt_mem x

/-- A curve from the origin in the closed half-plane off the open side opposite to `s`. -/
structure Walk (s : Side) (P : Curve) : Prop where
  start : P.start = pt 0
  sub : P.trace ⊆ closure half
  off : Disjoint P.trace s.opp.physicalRay

theorem start_mem (c : Curve) : c.start ∈ c.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩

theorem finish_mem (c : Curve) : c.finish ∈ c.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

theorem Walk.shut_inter {s : Side} {c : Curve} (h : Walk s c) {p : Sph} (hp : p ∈ c.trace)
    (hs : p ∈ shut s) : p = pt 0 := by
  rw [shut_eq] at hs
  rcases hs with hs | hs
  · exact hs
  · exact (disjoint_left.1 h.off hp hs).elim

/-- An injective chart of a part of the half-plane that keeps the pole. -/
structure Emb (f : SphereMap) : Prop where
  cont : ContinuousOn f (closure half)
  inj : InjOn f (closure half)
  inf : f pole = pole
  up : MapsTo f half half
  diff : DifferentiableOn ℂ (localCoord f) H

theorem Emb.maps {f : SphereMap} (h : Emb f) : MapsTo f (closure half) (closure half) := by
  intro p hp
  exact closure_mono h.up.image_subset (h.cont.image_closure ⟨p, hp, rfl⟩)

theorem Emb.pt_eq {f : SphereMap} (h : Emb f) {z : ℂ} (hz : z ∈ H) :
    f (pt z) = pt (localCoord f z) := by
  refine (N17_2Chart.pt_value fun e => ?_).symm
  have h1 := h.up (show pt z ∈ half from ⟨z, hz, rfl⟩)
  rw [e] at h1
  obtain ⟨w, -, hw⟩ := h1
  exact OnePoint.coe_ne_infty w hw

theorem Emb.mapsH {f : SphereMap} (h : Emb f) : MapsTo (localCoord f) H H := by
  intro z hz
  have h1 := h.up (show pt z ∈ half from ⟨z, hz, rfl⟩)
  rw [h.pt_eq hz] at h1
  exact N17_2Chart.mem_half.1 h1

theorem Emb.injH {f : SphereMap} (h : Emb f) : InjOn (localCoord f) H := by
  intro z hz w hw e
  have h1 : f (pt z) = f (pt w) := by rw [h.pt_eq hz, h.pt_eq hw, e]
  exact OnePoint.coe_injective (h.inj (subset_closure ⟨z, hz, rfl⟩)
    (subset_closure ⟨w, hw, rfl⟩) h1)

theorem Emb.comp {f g : SphereMap} (hf : Emb f) (hg : Emb g) : Emb (f ∘ g) where
  cont := hf.cont.comp hg.cont hg.maps
  inj := hf.inj.comp hg.inj hg.maps
  inf := by rw [Function.comp_apply, hg.inf, hf.inf]
  up := hf.up.comp hg.up
  diff := by
    refine (hf.diff.comp hg.diff hg.mapsH).congr fun z hz => ?_
    show value (f (g (pt z))) = value (f (pt (localCoord g z)))
    rw [hg.pt_eq hz]

theorem Emb.id : Emb id where
  cont := continuousOn_id
  inj := injOn_id _
  inf := rfl
  up := mapsTo_id _
  diff := differentiableOn_id

theorem Emb.aff {a : ℝ} (ha : 0 < a) (b : ℝ) : Emb (N17_2Chart.aff a b) where
  cont := (N17_2Chart.continuous_aff ha b).continuousOn
  inj := by
    have h0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have h1 : Function.Injective fun z : ℂ => (a : ℂ) * z + b := fun z w h =>
      mul_left_cancel₀ h0 (add_right_cancel h)
    exact (Option.map_injective h1).injOn
  inf := rfl
  up := N17_2Chart.mapsTo_aff_half ha b
  diff := ((differentiable_id.const_mul (a : ℂ)).add_const (b : ℂ)).differentiableOn

/-- `f` opens the domain that remains after the walk `P`. -/
structure Trav (s : Side) (f : SphereMap) (P : Curve) : Prop where
  walk : Walk s P
  simple : P.Simple ∨ P = .const (pt 0)
  emb : Emb f
  real : ∃ g : ℝ → ℝ, (∀ x, 0 ≤ s.sign * x → f (realPt x) = realPt (g x)) ∧
    StrictMonoOn g {x | 0 ≤ s.sign * x}
  left : f '' shut s = s.opp.physicalRay ∪ P.trace
  tip : P.finish = f (pt 0)

theorem map_facts {c : Curve} {f : SphereMap} (hc : c.trace ⊆ closure half)
    (hf : ContinuousOn f (closure half)) :
    (c.map f).start = f c.start ∧ (c.map f).finish = f c.finish ∧
      (c.map f).trace = f '' c.trace := by
  refine ⟨?_, ?_, N19_2.trace_map_eq hc hf⟩
  · rw [N17_2Chart.map_eq isClosed_closure.isCompact hc hf, N4_3Rep.start_ofRaw,
      N17_2Chart.comp_apply, ← N17_2Chart.run_coe]
    rfl
  · rw [N17_2Chart.map_eq isClosed_closure.isCompact hc hf, N4_3Rep.finish_ofRaw,
      N17_2Chart.comp_apply, ← N17_2Chart.run_coe]
    rfl

theorem simple_map {c : Curve} {f : SphereMap} (hs : c.Simple) (hc : c.trace ⊆ closure half)
    (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) : (c.map f).Simple := by
  rw [N17_2Chart.map_eq isClosed_closure.isCompact hc hf]
  refine N4_5B.simple_ofRaw fun u v huv => ?_
  rw [N17_2Chart.comp_apply, N17_2Chart.comp_apply] at huv
  have h := hi (hc (N17_2Chart.rep_mem_trace c u)) (hc (N17_2Chart.rep_mem_trace c v)) huv
  rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at h
  exact Subtype.ext (hs u.2 v.2 h)

namespace Trav

variable {s : Side} {f ζ : SphereMap} {P c : Curve}

theorem tip_mem (h : Trav s f P) : f (pt 0) ∈ P.trace := h.tip ▸ finish_mem P

/-- A point of the walk under the chart comes from the closed opposite side. -/
theorem of_trace (h : Trav s f P) {p : Sph} (hp : p ∈ closure half) (hm : f p ∈ P.trace) :
    p ∈ shut s := by
  have h1 : f p ∈ f '' shut s := by rw [h.left]; exact Or.inr hm
  obtain ⟨q, hq, e⟩ := h1
  rwa [← h.emb.inj (shut_sub s hq) hp e]

theorem of_opp (h : Trav s f P) {p : Sph} (hp : p ∈ closure half)
    (hm : f p ∈ s.opp.physicalRay) : p ∈ s.opp.physicalRay := by
  have h1 : f p ∈ f '' shut s := by rw [h.left]; exact Or.inl hm
  obtain ⟨q, hq, e⟩ := h1
  have h2 := h.emb.inj (shut_sub s hq) hp e
  rw [h2, shut_eq] at hq
  rcases hq with rfl | hq
  · exact (disjoint_left.1 h.walk.off h.tip_mem hm).elim
  · exact hq

/-- **Appending a simple walk in the chart.** -/
theorem ext (h : Trav s f P) (hw : Walk s c) (hs : c.Simple) :
    (P.join (c.map f)).Simple ∧ Walk s (P.join (c.map f)) ∧
      (P.join (c.map f)).finish = f c.finish ∧
      (P.join (c.map f)).trace = P.trace ∪ f '' c.trace := by
  obtain ⟨h0, h1, ht⟩ := map_facts hw.sub h.emb.cont
  have hab : P.finish = (c.map f).start := by rw [h0, hw.start, h.tip]
  have htr := trace_join hab
  rw [ht] at htr
  have hsm := simple_map hs hw.sub h.emb.cont h.emb.inj
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, htr⟩
  · rcases h.simple with hP | hP
    · refine simple_join hab hP hsm fun p hp hq => ?_
      rw [ht] at hq
      obtain ⟨q, hq, rfl⟩ := hq
      rw [h0, hw.start, hw.shut_inter hq (h.of_trace (hw.sub hq) hp)]
    · have h2 : (c.map f).start = pt 0 := by
        rw [← hab, hP]
        have h3 := finish_mem (Curve.const (pt 0))
        rwa [DefectA06.trace_const] at h3
      have h3 := const_join hsm
      rw [h2, ← hP] at h3
      rwa [h3]
  · rw [N31_6.start_join hab, h.walk.start]
  · rw [htr]
    refine union_subset h.walk.sub ?_
    rintro _ ⟨q, hq, rfl⟩
    exact h.emb.maps (hw.sub hq)
  · rw [htr, disjoint_union_left]
    refine ⟨h.walk.off, disjoint_left.2 ?_⟩
    rintro _ ⟨q, hq, rfl⟩ hm
    exact disjoint_left.1 hw.off hq (h.of_opp (hw.sub hq) hm)
  · rw [N31_6.finish_join hab, h1]

/-- **Charts along a walk compose.** -/
theorem comp (h : Trav s f P) (hz : Trav s ζ c) (hs : c.Simple) :
    Trav s (f ∘ ζ) (P.join (c.map f)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h.ext hz.walk hs
  refine ⟨h2, Or.inl h1, h.emb.comp hz.emb, ?_, ?_, ?_⟩
  · obtain ⟨g, hg, hm⟩ := h.real
    obtain ⟨g', hg', hm'⟩ := hz.real
    have h0 : 0 ≤ s.sign * g' 0 := by
      by_contra hn
      have h5 := hz.tip_mem
      rw [← realPt_zero, hg' 0 (by simp)] at h5
      exact disjoint_left.1 hz.walk.off h5 (mem_opp.2 (not_le.1 hn))
    have hp : ∀ x, 0 ≤ s.sign * x → 0 ≤ s.sign * g' x := by
      intro x hx
      cases s
      · simp only [Side.sign, neg_mul, one_mul, neg_nonneg] at hx h0 ⊢
        exact (hm'.monotoneOn (by simpa [Side.sign] using hx) (by simp) hx).trans h0
      · simp only [Side.sign, one_mul] at hx h0 ⊢
        exact h0.trans (hm'.monotoneOn (by simp) (by simpa [Side.sign] using hx) hx)
    refine ⟨g ∘ g', fun x hx => ?_, fun x hx y hy hxy => hm (hp x hx) (hp y hy) (hm' hx hy hxy)⟩
    rw [Function.comp_apply, hg' x hx, hg _ (hp x hx)]
    rfl
  · have h5 : f '' s.opp.physicalRay ∪ {f (pt 0)} = s.opp.physicalRay ∪ P.trace := by
      rw [← h.left, shut_eq, image_insert_eq, insert_eq, union_comm]
    rw [image_comp, hz.left, image_union, h4]
    have h6 : f (pt 0) ∈ f '' c.trace := ⟨_, start_mem c, by rw [hz.walk.start]⟩
    rw [← union_assoc, ← h5, union_assoc, union_eq_self_of_subset_left (singleton_subset_iff.2 h6)]
  · rw [h3, hz.tip]
    rfl

end Trav

end IGBlueprint.Lib.N7_3Fin
