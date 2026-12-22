import IGBlueprint.Lib.N15_8FinMarkov
import IGBlueprint.Lib.N8_3FinGlue
import IGBlueprint.Lib.N5_1Full

/-!
# Node 15.8: the first joint law

`Par k ρ`: the ranges of the weights. For independent `x` of law `(ρ; -k/2)` and `(r,l)` of the law
`stripArms`, and for independent `y` of the word `near k ρ` and `v` of the word `far k ρ`, the triples
`(second (x,r), x, outread (x,l))` and `(y, back (y,v), pread (y, rest v))` have one law (`gl_law`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N15_4Fin
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

/-- The ranges of the weights, and node 15.6. -/
structure Par (k ρ : ℝ) : Prop where
  flow : flowing k
  two : 2 < k
  low : -2 < ρ
  neg : ρ ≤ 0
  neg' : k - 4 - ρ ≤ 0
  land : ∀ᵐ c ∂chordal k (outgoing k), landed c

/-! ### General statements on laws -/

section General

variable {Ω X Y Z V : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] [MeasurableSpace V]

/-- **A disintegration whose conditional laws are images of one law.** -/
theorem given_image {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (h : Given P F G K) {Λ : Measure V} [IsProbabilityMeasure Λ] {φ : Y → Z} (hφ : Measurable φ)
    {H : X × V → Z} (hH : Measurable H)
    (hK : ∀ᵐ x ∂P.map F, (K x).map φ = Λ.map fun v => H (x, v)) :
    P.map (fun ω => (F ω, φ (G ω))) = ((P.map F).prod Λ).map fun z => (z.1, H z) := by
  obtain ⟨hF, hG, hm, hp, hr⟩ := h
  have hm1 : AEMeasurable (fun ω => (F ω, φ (G ω))) P := hF.prodMk (hφ.comp_aemeasurable hG)
  have hm2 : Measurable fun z : X × V => (z.1, H z) := measurable_fst.prodMk hH
  have p1 : IsFiniteMeasure (P.map fun ω => (F ω, φ (G ω))) := inferInstance
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.map_apply_of_aemeasurable hm1 (hs.prod ht), Measure.map_apply hm2 (hs.prod ht),
    Measure.prod_apply (hm2 (hs.prod ht))]
  have e1 : (fun ω => (F ω, φ (G ω))) ⁻¹' s ×ˢ t = {ω | F ω ∈ s ∧ G ω ∈ φ ⁻¹' t} := by
    ext ω; rfl
  rw [e1, hr s _ hs (hφ ht)]
  have e2 : ∀ x, Λ (Prod.mk x ⁻¹' ((fun z : X × V => (z.1, H z)) ⁻¹' s ×ˢ t)) =
      s.indicator (fun x => Λ ((fun v => H (x, v)) ⁻¹' t)) x := by
    intro x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      congr 1
      ext v; simp [hx]
    · rw [indicator_of_notMem hx]
      convert measure_empty (μ := Λ)
      ext v; simp [hx]
  simp_rw [e2]
  have hmt : Measurable fun x => Λ ((fun v => H (x, v)) ⁻¹' t) :=
    measurable_measure_prodMk_left (hH ht)
  rw [lintegral_indicator hs, ← lintegral_indicator hs,
    lintegral_map' ((hmt.indicator hs).aemeasurable) hF]
  have e3 : ∀ ω, s.indicator (fun x => Λ ((fun v => H (x, v)) ⁻¹' t)) (F ω) =
      (F ⁻¹' s).indicator (fun ω => Λ ((fun v => H (F ω, v)) ⁻¹' t)) ω := fun ω => rfl
  simp_rw [e3]
  have hms : NullMeasurableSet (F ⁻¹' s) P := hF.nullMeasurable hs
  rw [lintegral_indicator₀ hms]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_of_ae_map hF hK] with ω hω
  rw [← Measure.map_apply hφ ht, hω, Measure.map_apply
    (show Measurable fun v => H (F ω, v) from hH.comp measurable_prodMk_left) ht]

/-- Images of products agree if the sections agree. -/
theorem prod_section {μ : Measure X} {ν : Measure Y} {ν' : Measure V} [SFinite μ] [SFinite ν]
    [SFinite ν'] {F : X × Y → Z} {F' : X × V → Z} (hF : Measurable F) (hF' : Measurable F')
    (h : ∀ᵐ x ∂μ, ν.map (fun y => F (x, y)) = ν'.map fun v => F' (x, v)) :
    (μ.prod ν).map F = (μ.prod ν').map F' := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hF hA, Measure.map_apply hF' hA, Measure.prod_apply (hF hA),
    Measure.prod_apply (hF' hA)]
  refine lintegral_congr_ae (h.mono fun x hx => ?_)
  have h1 := congrArg (fun m => m A) hx
  rw [Measure.map_apply (show Measurable fun y => F (x, y) from hF.comp measurable_prodMk_left) hA,
    Measure.map_apply (show Measurable fun v => F' (x, v) from hF'.comp measurable_prodMk_left) hA]
    at h1
  exact h1

end General

/-! ### The arm is determined by the two lines -/

theorem Joined.unique {x y : Curve} {σ τ σ' τ' : ℝ} (h : Joined x y σ τ) (h' : Joined x y σ' τ')
    (hx : x.Simple) (hy : y.Simple) : σ = σ' ∧ τ = τ' := by
  have key : ∀ {x y : Curve} {σ τ σ' τ' : ℝ}, Joined x y σ τ → Joined x y σ' τ' → x.Simple → σ = σ' := by
    intro x y σ τ σ' τ' h h' hx
    have m : ∀ {σ τ}, Joined x y σ τ → x.run σ ∈ y.trace := fun h => by
      rw [h.meet]; exact ⟨_, ⟨h.t.1.le, h.t.2.le⟩, rfl⟩
    rcases le_total σ σ' with hh | hh
    · exact h'.cross hx ⟨h.s.1.le, hh⟩ (m h)
    · exact (h.cross hx ⟨h'.s.1.le, hh⟩ (m h')).symm
  exact ⟨key h h' hx, key h.symm h'.symm hy⟩

theorem First.inj {x y r r' : Curve} {p : Pocket} (h : Out x p) (hy : Good y) (hr : Lands r)
    (hr' : Lands r') (h1 : First x r y) (h2 : First x r' y) : r = r' := by
  obtain ⟨σ, τ, j1, e1⟩ := h1
  obtain ⟨σ', τ', j2, e2⟩ := h2
  obtain ⟨rfl, rfl⟩ := j1.unique j2 h.good.1 (simple_up hy.1 hy.2.2.2)
  refine ext_trace hr.simple hr'.simple (hr.start.trans hr'.start.symm) ?_
  have h3 := congrArg Curve.trace (e1.trans e2.symm)
  rw [N6_4Fin.trace_map_on isClosed_closure.isCompact hr.sub h.cont,
    N6_4Fin.trace_map_on isClosed_closure.isCompact hr'.sub h.cont] at h3
  exact (h.inj.image_eq_image_iff hr.sub hr'.sub).1 h3

variable {k ρ : ℝ}

/-- A pair of lines with its arm. -/
def Pair (g : Curve × Curve → Curve) (x y : Curve) : Prop :=
  Good x ∧ realPt 1 ∉ x.trace ∧ landed (g (x, y)) ∧ First x (g (x, y)) y

theorem near_prob (H : Par k ρ) : IsProbabilityMeasure (chordal k (near k ρ)) :=
  StageLaw.isProbabilityMeasure_chordal H.flow.1 (three_ordered _ _ _)
theorem far_prob (H : Par k ρ) : IsProbabilityMeasure (chordal k (far k ρ)) :=
  StageLaw.isProbabilityMeasure_chordal H.flow.1 (three_ordered _ _ _)
theorem adj_prob (H : Par k ρ) : IsProbabilityMeasure (adjLaw k ρ (-k/2)) :=
  StageLaw.isProbabilityMeasure_chordal H.flow.1 (ordered_adj _ _)
theorem out_prob (H : Par k ρ) : IsProbabilityMeasure (chordal k (outgoing k)) :=
  StageLaw.isProbabilityMeasure_chordal H.flow.1 out_ordered

/-- **The arm is a Borel function of the two lines.** -/
theorem arm_factor (H : Par k ρ) : ∃ g : Curve × Curve → Curve, Measurable g ∧
    ∀ᵐ z ∂(adjLaw k ρ (-k/2)).prod (chordal k (outgoing k)), z.2 = g (z.1, second z) ∧
      Pair g z.1 (second z) := by
  have := adj_prob H
  have := out_prob H
  have hx := Measure.quasiMeasurePreserving_fst (μ := adjLaw k ρ (-k/2))
    (ν := chordal k (outgoing k)) |>.ae (good_first H.flow H.low)
  have hr := Measure.quasiMeasurePreserving_snd (μ := adjLaw k ρ (-k/2))
    (ν := chordal k (outgoing k)) |>.ae H.land
  have hall : ∀ᵐ z ∂(adjLaw k ρ (-k/2)).prod (chordal k (outgoing k)),
      Good z.1 ∧ realPt 1 ∉ z.1.trace ∧ landed z.2 ∧ First z.1 z.2 (second z) ∧ Good (second z) := by
    filter_upwards [hx, hr] with z h1 h2
    obtain ⟨h3, h4⟩ := first_second (exists_out h1.1 h1.2) (lands_of h2)
    exact ⟨h1.1, h1.2, h2, h3, h4⟩
  let ψ : Curve × Curve → Curve := fun q => Classical.epsilon fun r => Lands r ∧ First q.1 r q.2
  obtain ⟨g, hg, -, hge⟩ := AeFactor.ae_factor (P := (adjLaw k ρ (-k/2)).prod (chordal k (outgoing k)))
    (π := fun z => (z.1, second z)) (measurable_fst.prodMk measurable_second) (φ := Prod.snd)
    measurable_snd (ψ := ψ) (hall.mono fun z ⟨h1, h2, h3, h4, h5⟩ => by
      have h6 := Classical.epsilon_spec (p := fun r => Lands r ∧ First z.1 r (second z))
        ⟨z.2, lands_of h3, h4⟩
      exact h4.inj (exists_out h1 h2) h5 (lands_of h3) h6.1 h6.2)
  refine ⟨g, hg, ?_⟩
  filter_upwards [hall, hge] with z h h5
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  have h5' : z.2 = g (z.1, second z) := h5
  exact ⟨h5', h1, h2, h5' ▸ h3, h5' ▸ h4⟩

/-- The second line misses `[-1,0)`. -/
theorem near_off_floor (H : Par k ρ) :
    ∀ᵐ y ∂chordal k (near k ρ), ∀ t ∈ Ico (-1 : ℝ) 0, realPt t ∉ y.trace := by
  have hl := near_legal H.flow H.low
  have hJ : OpenReading (near k ρ) .left (Ioo (-1) 0) (avoid k) := by
    refine ⟨isOpen_Ioo, isConnected_Ioo (by norm_num), fun x hx => ?_, fun x hx => ?_⟩
    · show 0 < (-1 : ℝ) * x
      linarith [hx.2]
    · have h1 : |x| < 1 := abs_lt.2 ⟨hx.1, by linarith [hx.2]⟩
      rw [near_eq, three_cum_left _ _ _ (abs_nonneg x), ite_eq_left h1]
  filter_upwards [N5_1Full.n5_1_full k _ .left _ _ ⟨H.flow.1, H.flow.2.le⟩
    (N5_2.ready_of_legal hl) hJ le_rfl, good_near H.flow H.low] with y h1 h2 t ht hty
  rcases ht.1.lt_or_eq with h | h
  · exact Set.disjoint_left.1 h1 (show t ∈ y.realTrace from hty) ⟨h, ht.2⟩
  · exact h2.2 (h ▸ hty)

end IGBlueprint.Lib.N15_8Fin
