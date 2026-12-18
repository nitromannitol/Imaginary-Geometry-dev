import IGBlueprint.Lib.N3_2Star

/-! A continuous simple arc inside a simple trace is determined by its
endpoints. In particular no parameter comparison after inversion is needed. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace IGBlueprint.Lib.N3_2
open IGBlueprint
local notation "I" => unitInterval

theorem arc_range {f : I → I} (hc : Continuous f) (hi : Function.Injective f) :
    range f = uIcc (f 0) (f 1) := by
  refine Set.Subset.antisymm ?_ ((intermediate_value_uIcc hc.continuousOn).trans
    (image_subset_range _ _))
  rintro _ ⟨x,rfl⟩
  rcases le_total (f 0) (f 1) with h | h
  · have hm := (hc.strictMono_of_inj_boundedOrder h hi).monotone
    rw [uIcc_of_le h]
    exact ⟨hm bot_le,hm le_top⟩
  · have hm := (hc.strictAnti_of_inj_boundedOrder h hi).antitone
    rw [uIcc_of_ge h]
    exact ⟨hm le_top,hm bot_le⟩

theorem subarc_range {p l : RawCurve} (hp : Function.Injective p) (hl : Function.Injective l)
    (ha : range p ⊆ range l) :
    ∃ f : I → I, (∀ t, l (f t) = p t) ∧ range p = l '' uIcc (f 0) (f 1) := by
  choose f hf using fun t => ha (mem_range_self t)
  have he : l ∘ f = p := funext hf
  have hc : Continuous f := by
    rw [(l.continuous.isClosedEmbedding hl).isEmbedding.continuous_iff,he]
    exact p.continuous
  have hi : Function.Injective f := fun u v e => hp (by rw [← hf,← hf,e])
  refine ⟨f,hf,?_⟩
  rw [← arc_range hc hi,← range_comp,he]

theorem subarc_unique {p q l : RawCurve} (hp : Function.Injective p)
    (hq : Function.Injective q) (hl : Function.Injective l)
    (ha : range p ⊆ range l) (hb : range q ⊆ range l)
    (h₀ : p 0 = q 0) (h₁ : p 1 = q 1) : range p = range q := by
  obtain ⟨f,hf,he⟩ := subarc_range hp hl ha
  obtain ⟨g,hg,he'⟩ := subarc_range hq hl hb
  rw [he,he',show f 0 = g 0 from hl (by rw [hf,hg,h₀]),
    show f 1 = g 1 from hl (by rw [hf,hg,h₁])]

structure Inside (l : Curve) (f : SphereMap) (y : Curve) : Prop where
  simple : y.Simple
  chord : halfChord y
  image : f '' y.trace ⊆ l.trace

variable {l y z : Curve} {f : SphereMap}

theorem Inside.path (h : Inside l f y) (hf : ContinuousOn f (closure half))
    (hi : InjOn f (closure half)) :
    ∃ p : RawCurve, Function.Injective p ∧ range p = f '' y.trace ∧
      p 0 = f (pt 0) ∧ p 1 = f pole := by
  have hy (t : I) := h.chord.2.2 (N17_2Chart.rep_mem_trace y t)
  refine ⟨N17_2Chart.comp f y.rep hf hy,fun u v e =>
    N7_1C.injective_rep h.simple (hi (hy u) (hy v) e),?_,?_,?_⟩
  · change range (f ∘ y.rep) = _
    rw [range_comp,← N7_1C.trace_eq_range]
  · exact congrArg f ((N7_1C.rep_zero _).trans h.chord.1)
  · exact congrArg f ((N7_1C.rep_one _).trans h.chord.2.1)

theorem Inside.unique (h : Inside l f y) (k : Inside l f z) (hl : l.Simple)
    (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) : y = z := by
  obtain ⟨p,hp,ep,p₀,p₁⟩ := h.path hf hi
  obtain ⟨q,hq,eq,q₀,q₁⟩ := k.path hf hi
  have he := subarc_unique hp hq (N7_1C.injective_rep hl)
    (by rw [ep,← N7_1C.trace_eq_range];exact h.image)
    (by rw [eq,← N7_1C.trace_eq_range];exact k.image) (p₀.trans q₀.symm) (p₁.trans q₁.symm)
  rw [ep,eq] at he
  have ht := (hi.image_eq_image_iff h.chord.2.2 k.chord.2.2).mp he
  have e := N7_1C.ofRaw_eq_of_range (N7_1C.injective_rep h.simple)
    (N7_1C.injective_rep k.simple) (by rw [← N7_1C.trace_eq_range,← N7_1C.trace_eq_range,ht])
    (by rw [N7_1C.rep_zero,N7_1C.rep_zero];exact h.chord.1.trans k.chord.1.symm)
    (by rw [N7_1C.rep_one,N7_1C.rep_one];exact h.chord.2.1.trans k.chord.2.1.symm)
  rwa [N17_2Chart.ofRaw_rep,N17_2Chart.ofRaw_rep] at e

end IGBlueprint.Lib.N3_2
