import IGBlueprint.Lib.N29_7FinRec
import IGBlueprint.Lib.N26_1FinPast

/-!
# Node 29.9: the line of a ray determines the ray

`line_eq`: two fine rays whose logarithmic lines have the same range have the same line with the same clock.
`ray_eq`: then the canonical rays and the numbers of turns are the same.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_9Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N28_4Fin

theorem line_embedding {f : ℝ → ℂ} (h : ProperLine f) : IsClosedEmbedding f := by
  have h1 : Tendsto f (cocompact ℝ) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded, cocompact_eq_atBot_atTop]
    exact h.tendsto_norm_atBot.sup h.tendsto_norm_atTop
  exact .of_continuous_injective_isClosedMap h.cont h.inj (isProperMap_iff_tendsto_cocompact.2 ⟨h.cont, h1⟩).isClosedMap

/-- Two lines with the same range have the same direction. -/
theorem exists_clock {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hr : range f = range g) :
    ∃ ψ : ℝ → ℝ, StrictMono ψ ∧ Function.Surjective ψ ∧ ∀ t, f t = g (ψ t) := by
  have h1 : ∀ t, ∃ u, g u = f t := fun t => by
    have : f t ∈ range g := hr ▸ mem_range_self t
    exact this
  choose ψ hψ using h1
  have hc : Continuous ψ := by
    rw [(line_embedding hg).isInducing.continuous_iff]
    exact hf.cont.congr fun t => (hψ t).symm
  have hi : Function.Injective ψ := fun s t hst => hf.inj (by rw [← hψ s, ← hψ t, hst])
  have hs : Function.Surjective ψ := fun u => by
    have : g u ∈ range f := hr ▸ mem_range_self u
    obtain ⟨t, ht⟩ := this
    exact ⟨t, hg.inj ((hψ t).trans ht)⟩
  refine ⟨ψ, (hc.strictMono_of_inj hi).resolve_right fun ha => ?_, hs, fun t => (hψ t).symm⟩
  have ht : Tendsto ψ atTop atBot := tendsto_atTop_atBot_of_antitone ha.antitone fun b => by
    obtain ⟨t, ht⟩ := hs b; exact ⟨t, ht.le⟩
  have h2 : Tendsto (Complex.re ∘ f) atTop atBot := (hg.lo.comp ht).congr fun t => congrArg Complex.re (hψ t)
  exact h2.not_tendsto disjoint_atBot_atTop hf.hi

variable {e e' : PlaneRay}

theorem eta_eq (h : Fine e) (t : ℝ) : Complex.exp (e.tipLog t) = e.η t := N29_1.exp_tipLog (h.log.tip t) (h.log.ne t)

/-- **The range of the line determines the line and its clock.** -/
theorem line_eq (h : Fine e) (h' : Fine e') (hr : range e.tipLog = range e'.tipLog) : e.tipLog = e'.tipLog := by
  obtain ⟨ψ, hm, hs, hψ⟩ := exists_clock h.line h'.line hr
  have hη : ∀ t, e.η t = e'.η (ψ t) := fun t => by rw [← eta_eq h, ← eta_eq h', hψ]
  have htr : ∀ t, e.trace t = e'.trace (ψ t) := fun t => by
    unfold PlaneRay.trace
    congr 1
    have h1 : ψ '' Iic t = Iic (ψ t) := by
      ext u
      refine ⟨?_, fun hu => ?_⟩
      · rintro ⟨s, hs, rfl⟩; exact hm.monotone hs
      · obtain ⟨s, rfl⟩ := hs u; exact ⟨s, hm.le_iff_le.1 hu, rfl⟩
    rw [← h1, image_image]
    exact image_congr fun s _ => hη s
  have hid : ∀ t, ψ t = t := fun t =>
    (N26_1Fin.time_of_trace (h.gen t) (h'.gen (ψ t)) le_rfl le_rfl (htr t)).symm
  exact funext fun t => by rw [hψ, hid]

theorem deck_inj {i j : ℤ} {z : ℂ} (h : deck i z = deck j z) : i = j := by
  have hP : fullTurn ≠ 0 := by unfold fullTurn; positivity
  simp only [deck, add_right_inj] at h
  have h1 : ((i : ℂ) - j) * (fullTurn * Complex.I) = 0 := by linear_combination h
  have h2 : (i : ℂ) - j = 0 := (mul_eq_zero.1 h1).resolve_right
    (mul_ne_zero (Complex.ofReal_ne_zero.2 hP) Complex.I_ne_zero)
  exact_mod_cast sub_eq_zero.1 h2

/-- **The range of the line determines the canonical ray and the number of turns.** -/
theorem ray_eq (hn : Nice e) (hn' : Nice e') (h : Fine e) (h' : Fine e') {i j : ℤ}
    (hr : range (e.addIndex i).tipLog = range (e'.addIndex j).tipLog) : e = e' ∧ i = j := by
  have h1 := line_eq (h.addIndex i) (h'.addIndex j) hr
  have hη : e.η = e'.η := funext fun t => by
    have h2 := congrArg Complex.exp (congrFun h1 t)
    rwa [eta_eq (h.addIndex i), eta_eq (h'.addIndex j)] at h2
  have hp : ∀ t, e.prefixTo t = e'.prefixTo t := fun t => by unfold PlaneRay.prefixTo; rw [hη]
  have hx : ∀ V, e.exitTime V = e'.exitTime V := fun V => by unfold PlaneRay.exitTime; rw [hη]
  obtain rfl := eq_of_exitPath hn hn' fun n => by
    show e.prefixTo _ = e'.prefixTo _
    rw [hx, hp]
  refine ⟨rfl, ?_⟩
  have h3 := congrFun h1 0
  rw [N29_1.tipLog_addIndex, N29_1.tipLog_addIndex] at h3
  exact deck_inj h3

end IGBlueprint.Lib.N29_9Fin
