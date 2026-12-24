import IGBlueprint.Lib.N11_4TchCpt

/-! # Node 11.4, the measurable choice (2): a curve seen through the inverse of a chart which depends on a parameter

`InverseOn χ U` is one fixed point `off` outside the image, so the image of a curve which leaves the image of the chart can still be a curve, or it is
one fixed curve `bad`.  Both cases are measurable events. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4Tch

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped unitInterval
open IGBlueprint IGBlueprint.Lib

local instance : BorelSpace Sph := ⟨rfl⟩
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

/-- The value of an inverse outside the image. -/
def off : Sph := Classical.epsilon fun _ : Sph => False

/-- The curve of a function which is not a path. -/
def bad : Curve := Curve.ofRaw (Classical.epsilon fun _ : RawCurve => False)

theorem inv_off {f : Sph → Sph} {U : Set Sph} {y : Sph} (h : y ∉ f '' U) : InverseOn f U y = off := by
  have e : (fun x => x ∈ U ∧ f x = y) = fun _ => False := funext fun x => eq_false fun hx => h ⟨x, hx⟩
  unfold InverseOn off
  rw [e]

theorem inv_on {f : Sph → Sph} {U : Set Sph} (hi : InjOn f U) {x : Sph} (hx : x ∈ U) : InverseOn f U (f x) = x := by
  have h := Classical.epsilon_spec (p := fun y => y ∈ U ∧ f y = f x) ⟨x, hx, rfl⟩
  exact hi h.1 hx h.2

theorem ofFun_bad {f : ℝ → Sph} (h : ¬ ContinuousOn f unitInterval) : Curve.ofFun f = bad := by
  have e : (fun p : RawCurve => ∀ u : I, p u = f u) = fun _ => False := funext fun p => eq_false fun hp => h (by
    rw [continuousOn_iff_continuous_domRestrict]
    exact p.continuous.congr hp)
  unfold Curve.ofFun bad
  rw [e]

local instance : CompactSpace (closure half : Set Sph) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

variable {α : Type} [MeasurableSpace α] {χ : α → Sph → Sph} {b : α → Curve}

/-- The image of the chart is measurable. -/
theorem meas_image (hχ : Measurable fun p : α × Sph => χ p.1 p.2) (hc : ∀ a, ContinuousOn (χ a) (closure half)) {C : Set Sph} (hC : IsClosed C) :
    MeasurableSet {p : α × Sph | p.2 ∈ χ p.1 '' (C ∩ closure half)} := by
  have : CompactSpace (C ∩ closure half : Set Sph) := isCompact_iff_compactSpace.1 (hC.inter isClosed_closure).isCompact
  have h := meas_meet (α := α × Sph) (L := Unit) (K := (C ∩ closure half : Set Sph)) (q := fun p _ => p.2) (g := fun p k => χ p.1 k) (h := fun _ _ => 0)
    (fun _ => measurable_snd) (fun _ => continuous_const) (fun k => hχ.comp (measurable_fst.prodMk measurable_const))
    (fun p => (hc p.1).comp_continuous continuous_subtype_val fun k => k.2.2) (fun _ _ => le_rfl) (fun _ => measurable_const) fun _ => continuous_const
  convert h using 1
  ext p
  constructor
  · rintro ⟨k, hk, e⟩
    exact ⟨(), ⟨k, hk⟩, e, rfl⟩
  · rintro ⟨-, k, e, -⟩
    exact ⟨k, k.2, e⟩

/-- The inverse is measurable in the parameter and the point. -/
theorem meas_inv (hχ : Measurable fun p : α × Sph => χ p.1 p.2) (hc : ∀ a, ContinuousOn (χ a) (closure half))
    (hi : ∀ a, InjOn (χ a) (closure half)) : Measurable fun p : α × Sph => InverseOn (χ p.1) (closure half) p.2 := by
  refine measurable_of_isClosed fun C hC => ?_
  have h1 := meas_image hχ hc hC
  have h2 := meas_image hχ hc (isClosed_univ (X := Sph))
  have key : (fun p : α × Sph => InverseOn (χ p.1) (closure half) p.2) ⁻¹' C = {p : α × Sph | p.2 ∈ χ p.1 '' (C ∩ closure half)} ∪
      ({p : α × Sph | p.2 ∈ χ p.1 '' (univ ∩ closure half)}ᶜ ∩ {_p | off ∈ C}) := by
    ext p
    by_cases hp : p.2 ∈ χ p.1 '' (univ ∩ closure half)
    · obtain ⟨x, ⟨-, hx⟩, e⟩ := hp
      have e1 : InverseOn (χ p.1) (closure half) p.2 = x := by rw [← e]; exact inv_on (hi p.1) hx
      constructor
      · intro h
        exact Or.inl ⟨x, ⟨by rw [← e1]; exact h, hx⟩, e⟩
      · rintro (⟨y, ⟨hy, hy'⟩, e'⟩ | ⟨h, -⟩)
        · show InverseOn (χ p.1) (closure half) p.2 ∈ C
          rw [e1, hi p.1 hx hy' (e.trans e'.symm)]
          exact hy
        · exact absurd ⟨x, ⟨trivial, hx⟩, e⟩ h
    · have e1 : InverseOn (χ p.1) (closure half) p.2 = off := inv_off (by rwa [univ_inter] at hp)
      constructor
      · intro h
        exact Or.inr ⟨hp, by rw [← e1]; exact h⟩
      · rintro (⟨y, ⟨-, hy⟩, e⟩ | ⟨-, h⟩)
        · exact absurd ⟨y, ⟨trivial, hy⟩, e⟩ hp
        · show InverseOn (χ p.1) (closure half) p.2 ∈ C
          rw [e1]
          exact h
  rw [key]
  exact h1.union (h2.compl.inter (.const _))

/-! ## When the image of a curve is a curve -/

/-- The image under the inverse is continuous exactly if the curve, near the places where it is outside of the image, is near the image of `off`. -/
theorem cont_iff {f : Sph → Sph} (hc : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) (c : Curve) :
    ContinuousOn (InverseOn f (closure half) ∘ c.run) unitInterval ↔ ∀ n : ℕ, ∃ m : ℕ, ∀ j : ℕ,
      c.rep (denseSeq I j) ∉ f '' closure half → ¬ ∃ t : I, dist t (denseSeq I j) ≤ 1 / ((m : ℝ) + 1) ∧
        c.rep t ∈ f '' ({p | 1 / ((n : ℝ) + 1) ≤ dist p off} ∩ closure half) := by
  set F : I → Sph := fun t => InverseOn f (closure half) (c.rep t) with hF
  have e0 : ContinuousOn (InverseOn f (closure half) ∘ c.run) unitInterval ↔ Continuous F := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (unitInterval.domRestrict (InverseOn f (closure half) ∘ c.run)) = F := funext fun t => by
      show InverseOn f (closure half) (c.run t) = _
      rw [N17_2Chart.run_coe]
    rw [this]
  rw [e0]
  have hcl : IsClosed (f '' closure half) := (isClosed_closure.isCompact.image_of_continuousOn hc).isClosed
  have hinv : ContinuousOn (InverseOn f (closure half)) (f '' closure half) := N14_1.continuousOn_inverseOn N6_4Fin.cpt_half hc hi
  constructor
  · intro h n
    have hu := CompactSpace.uniformContinuous_of_continuous h
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨m, fun j hj => ?_⟩
    rintro ⟨t, ht, p, ⟨hp, hp'⟩, e⟩
    have h1 := hδ' (ht.trans_lt hm)
    have h2 : F t = p := by show InverseOn f (closure half) (c.rep t) = p; rw [← e]; exact inv_on hi hp'
    have h3 : F (denseSeq I j) = off := inv_off hj
    rw [h2, h3] at h1
    exact absurd h1 (not_lt.2 hp)
  · intro h
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : c.rep t ∈ f '' closure half
    · have h1 : Tendsto F (𝓝[c.rep ⁻¹' (f '' closure half)] t) (𝓝 (F t)) :=
        (hinv _ ht).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨c.rep.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin⟩)
      by_cases h2 : F t = off
      · have h3 : Tendsto F (𝓝[(c.rep ⁻¹' (f '' closure half))ᶜ] t) (𝓝 (F t)) := by
          rw [h2]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact (inv_off hs).symm
        have := h1.sup h3
        rwa [← nhdsWithin_union, union_compl_self, nhdsWithin_univ] at this
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 h2)
        obtain ⟨m, hm⟩ := h n
        have h3 : ∀ s ∈ Metric.ball t (1 / ((m : ℝ) + 1)), c.rep s ∈ f '' closure half := by
          intro s hs
          by_contra hs'
          obtain ⟨_, ⟨h4, h5⟩, j, rfl⟩ := (denseRange_denseSeq I).inter_open_nonempty _
            ((Metric.isOpen_ball (x := t) (ε := 1 / ((m : ℝ) + 1))).inter (hcl.isOpen_compl.preimage c.rep.continuous)) ⟨s, hs, hs'⟩
          refine hm j h5 ⟨t, by rw [dist_comm]; exact (Metric.mem_ball.1 h4).le, ?_⟩
          obtain ⟨p, hp, e⟩ := ht
          have e2 : F t = p := by show InverseOn f (closure half) (c.rep t) = p; rw [← e]; exact inv_on hi hp
          exact ⟨p, ⟨by rw [← e2]; exact hn.le, hp⟩, e⟩
        have h4 : 𝓝[c.rep ⁻¹' (f '' closure half)] t = 𝓝 t := nhdsWithin_eq_nhds.2
          (mem_of_superset (Metric.ball_mem_nhds t (by positivity)) h3)
        rwa [h4] at h1
    · have h1 : F =ᶠ[𝓝 t] fun _ => off := by
        filter_upwards [(hcl.isOpen_compl.preimage c.rep.continuous).mem_nhds ht] with s hs
        exact inv_off hs
      exact h1.continuousAt

/-- That the image under the inverse is a curve is a measurable event. -/
theorem meas_cont (hχ : Measurable fun p : α × Sph => χ p.1 p.2) (hc : ∀ a, ContinuousOn (χ a) (closure half))
    (hi : ∀ a, InjOn (χ a) (closure half)) (hb : Measurable b) :
    MeasurableSet {a | ContinuousOn (InverseOn (χ a) (closure half) ∘ (b a).run) unitInterval} := by
  simp only [fun a => cont_iff (hc a) (hi a) (b a), ofPred_forall, ofPred_exists]
  have hrep : ∀ t : I, Measurable fun a => (b a).rep t := fun t =>
    (ContinuousMap.measurable_eval t).comp (CurveRepMeasurable.measurable_rep.comp hb)
  refine .iInter fun n => .iUnion fun m => .iInter fun j => ?_
  have h1 : MeasurableSet {a | (b a).rep (denseSeq I j) ∈ χ a '' closure half} := by
    have h := (meas_image hχ hc (isClosed_univ (X := Sph))).preimage (measurable_id.prodMk (hrep (denseSeq I j)))
    simp only [univ_inter] at h
    exact h
  have h2 : MeasurableSet {a | ∃ t : I, dist t (denseSeq I j) ≤ 1 / ((m : ℝ) + 1) ∧
      (b a).rep t ∈ χ a '' ({p | 1 / ((n : ℝ) + 1) ≤ dist p off} ∩ closure half)} := by
    have hC : IsClosed {p : Sph | 1 / ((n : ℝ) + 1) ≤ dist p off} := isClosed_le continuous_const (continuous_id.dist continuous_const)
    have i1 : CompactSpace ({p : Sph | 1 / ((n : ℝ) + 1) ≤ dist p off} ∩ closure half : Set Sph) :=
      isCompact_iff_compactSpace.1 (hC.inter isClosed_closure).isCompact
    have i2 : CompactSpace ({t : I | dist t (denseSeq I j) ≤ 1 / ((m : ℝ) + 1)} : Set I) :=
      isCompact_iff_compactSpace.1 (isClosed_le (continuous_id.dist continuous_const) continuous_const).isCompact
    have h := meas_meet (L := ({t : I | dist t (denseSeq I j) ≤ 1 / ((m : ℝ) + 1)} : Set I))
      (K := ({p : Sph | 1 / ((n : ℝ) + 1) ≤ dist p off} ∩ closure half : Set Sph)) (q := fun a t => (b a).rep t) (g := fun a k => χ a k)
      (h := fun _ _ => 0) (fun t => hrep t) (fun a => (b a).rep.continuous.comp continuous_subtype_val)
      (fun k => hχ.comp (measurable_id.prodMk measurable_const)) (fun a => (hc a).comp_continuous continuous_subtype_val fun k => k.2.2)
      (fun _ _ => le_rfl) (fun _ => measurable_const) fun _ => continuous_const
    convert h using 1
    ext a
    constructor
    · rintro ⟨t, ht, k, hk, e⟩
      exact ⟨⟨t, ht⟩, ⟨k, hk⟩, e, rfl⟩
    · rintro ⟨t, k, e, -⟩
      exact ⟨t, t.2, k, k.2, e⟩
  have e : {a | (b a).rep (denseSeq I j) ∉ χ a '' closure half → ¬ ∃ t : I, dist t (denseSeq I j) ≤ 1 / ((m : ℝ) + 1) ∧
      (b a).rep t ∈ χ a '' ({p | 1 / ((n : ℝ) + 1) ≤ dist p off} ∩ closure half)} =
      {a | (b a).rep (denseSeq I j) ∈ χ a '' closure half} ∪ {a | ∃ t : I, dist t (denseSeq I j) ≤ 1 / ((m : ℝ) + 1) ∧
      (b a).rep t ∈ χ a '' ({p | 1 / ((n : ℝ) + 1) ≤ dist p off} ∩ closure half)}ᶜ := by
    ext a
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
    tauto
  rw [e]
  exact h1.union h2.compl

/-- **A measurable curve, read through the inverse of a chart.** -/
theorem meas_lift (hχ : Measurable fun p : α × Sph => χ p.1 p.2) (hc : ∀ a, ContinuousOn (χ a) (closure half))
    (hi : ∀ a, InjOn (χ a) (closure half)) (hb : Measurable b) : Measurable fun a => (b a).map (InverseOn (χ a) (closure half)) := by
  have hS := meas_cont hχ hc hi hb
  refine measurable_of_restrict_of_restrict_compl hS ?_ ?_
  · exact meas_ofFun (α := {a | ContinuousOn (InverseOn (χ a) (closure half) ∘ (b a).run) unitInterval})
      (f := fun a => InverseOn (χ a) (closure half) ∘ (b a).run)
      (fun u => (meas_inv hχ hc hi).comp (measurable_subtype_coe.prodMk ((meas_run hb u).comp measurable_subtype_coe))) fun a => a.2
  · have e : ({a | ContinuousOn (InverseOn (χ a) (closure half) ∘ (b a).run) unitInterval}ᶜ).domRestrict
        (fun a => (b a).map (InverseOn (χ a) (closure half))) = fun _ => bad := funext fun a => ofFun_bad a.2
    rw [e]
    exact measurable_const

/-- The image under the inverse is a curve of the closed half plane, or one of two fixed curves. -/
theorem lift_cases {f : Sph → Sph} (hi : InjOn f (closure half)) (c : Curve) :
    (c.map (InverseOn f (closure half))).trace ⊆ closure half ∨ c.map (InverseOn f (closure half)) = bad ∨
      c.map (InverseOn f (closure half)) = Curve.const off := by
  by_cases h : ContinuousOn (InverseOn f (closure half) ∘ c.run) unitInterval
  swap
  · exact Or.inr (Or.inl (ofFun_bad h))
  have hv : ∀ t, (InverseOn f (closure half) ∘ c.run) t ∈ closure half ∨ (InverseOn f (closure half) ∘ c.run) t = off := by
    intro t
    by_cases ht : c.run t ∈ f '' closure half
    · obtain ⟨p, hp, e⟩ := ht
      refine Or.inl ?_
      show InverseOn f (closure half) (c.run t) ∈ _
      rw [← e, inv_on hi hp]
      exact hp
    · exact Or.inr (inv_off ht)
  have htr : (c.map (InverseOn f (closure half))).trace = (InverseOn f (closure half) ∘ c.run) '' unitInterval := N30_2Trace.trace_ofFun h
  by_cases ho : off ∈ closure half
  · left
    rw [htr]
    rintro _ ⟨t, -, rfl⟩
    exact (hv t).elim id fun h => h ▸ ho
  have hpre : IsPreconnected ((InverseOn f (closure half) ∘ c.run) '' unitInterval) := isPreconnected_Icc.image _ h
  by_cases h1 : ((InverseOn f (closure half) ∘ c.run) '' unitInterval ∩ closure half).Nonempty
  · left
    rw [htr]
    by_contra h2
    obtain ⟨_, ⟨t, ht, rfl⟩, h3⟩ := not_subset.1 h2
    obtain ⟨p, -, h4, h5⟩ := isPreconnected_closed_iff.1 hpre _ {off} isClosed_closure isClosed_singleton
      (by rintro _ ⟨t, -, rfl⟩; exact hv t) h1 ⟨_, ⟨t, ht, rfl⟩, (hv t).resolve_left h3⟩
    exact ho (h5 ▸ h4)
  · right; right
    exact N17_2Chart.ofFun_congr fun u => (hv u).resolve_left fun h2 => h1 ⟨_, ⟨u, u.2, rfl⟩, h2⟩

end IGBlueprint.Lib.N11_4Tch
