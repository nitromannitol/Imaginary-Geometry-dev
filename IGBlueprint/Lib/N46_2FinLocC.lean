import IGBlueprint.RegularPair
import IGBlueprint.Lib.N29_12FinArc
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N46_2FinLocB

/-!
# Node 46.2: the samples of a path depend on its initial arcs only

`size_lt`: the size of the lifted initial arc grows strictly. `lifted_of_front`: equal initial arcs lift to equal arcs.
`sample_eq`: two paths of the same trace from the same point have the same samples.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N4_3Rep
open IGBlueprint.Lib
open IGBlueprint.Lib.N27_3Fin (arcRaw)

/-- A continuous path which is a local arc at every positive time. -/
def Arcy (a : OffRay) : Prop := Continuous a.u ∧ ∀ q > 0, LocArc a.pos q

theorem arcy_of_cont {p : Seed} {u₀ : ℂ} {v : ℝ} {U : Window} {h : Fld U} {a : OffRay}
    (ha : a.continuation p u₀ v h) : Arcy a := ⟨ha.1.1, fun q hq => locArc_of (ha.1.2.2.2.1 q hq)⟩

theorem lifted_eq (a : OffRay) (t : ℝ) : a.liftedPart t = arc a.u 0 t :=
  N17_2Chart.ofFun_congr fun q => by simp

theorem clock_ofRaw (p : RawCurve) : Curve.clock (Curve.ofRaw p).rep 1 = Curve.clock p 1 := by
  have hm : matchCost p (Curve.ofRaw p).rep = 0 :=
    CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact (N17_2Chart.ofRaw_rep (Curve.ofRaw p)).symm)
  obtain ⟨s, -, h1, h2⟩ := CurveRepMeasurable.exists_match_point hm 1
  rw [h2 rfl] at h1
  exact (CurveRepMeasurable.clock_eq_of_tv h1).symm

/-- Precomposition with a monotone map does not increase the variation. -/
theorem tv_comp_le {p q : RawCurve} {m : unitInterval → unitInterval} (hm : Monotone m) (h0 : m 0 = 0)
    (h : ∀ t, p t = q (m t)) {δ : ℝ} (hδ : 0 < δ) :
    Curve.truncatedVariation p 1 δ ≤ Curve.truncatedVariation q (m 1) δ := by
  rw [tv_eq, tv_eq]
  refine csSup_le (tvSet_nonempty p 1 δ) ?_
  rintro _ ⟨n, u, hu, h1, hn, rfl⟩
  refine le_csSup (tvSet_bdd q (m 1) hδ) ⟨n, fun i => m (u i), hm.comp hu, ?_, ?_, ?_⟩
  · dsimp only; rw [h1, h0]
  · dsimp only; rw [hn]
  · simp only [h]

theorem clock_comp_le {p q : RawCurve} {m : unitInterval → unitInterval} (hm : Monotone m) (h0 : m 0 = 0)
    (h : ∀ t, p t = q (m t)) : Curve.clock p 1 ≤ Curve.clock q (m 1) := by
  rw [N4_3Rep.clock_eq, N4_3Rep.clock_eq]
  exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (ratio_le (tv_nonneg p 1 (dn_pos n))
    (tv_comp_le hm h0 h (dn_pos n))) (dn_pos n).le) (summable_term _ _) (summable_term _ _)

theorem size_eq {a : OffRay} (ha : Continuous a.u) {t : ℝ} (ht : 0 ≤ t) :
    a.size t = Curve.clock (arcRaw a.u 0 t ht ha.continuousOn) 1 := by
  unfold OffRay.size
  rw [lifted_eq, arc_eq ht ha.continuousOn, clock_ofRaw]

theorem size_lt {a : OffRay} (ha : Arcy a) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) : a.size s < a.size t := by
  have ht : 0 < t := hs.trans_lt hst
  rw [size_eq ha.1 hs, size_eq ha.1 ht.le]
  have hc : s / t ∈ unitInterval := ⟨by positivity, (div_le_one ht).2 hst.le⟩
  let m : unitInterval → unitInterval := fun x => ⟨s / t, hc⟩ * x
  have hm1 : m 1 = ⟨s / t, hc⟩ := mul_one _
  have hval : ∀ (r : ℝ) (hr : 0 ≤ r) (x : unitInterval),
      arcRaw a.u 0 r hr ha.1.continuousOn x = pt (a.u (r * x)) := fun r hr x => by
    show pt (a.u (0 + (r - 0) * x)) = _
    rw [zero_add, sub_zero]
  have h1 := clock_comp_le (p := arcRaw a.u 0 s hs ha.1.continuousOn)
    (q := arcRaw a.u 0 t ht.le ha.1.continuousOn) (m := m)
    (fun x y hxy => mul_le_mul_right hxy _) (mul_zero _) (fun x => by
      rw [hval, hval]
      show _ = pt (a.u (t * (s / t * x)))
      congr 2; field_simp)
  rw [hm1] at h1
  refine lt_of_le_of_ne (h1.trans (clock_mono _ hc.2)) fun he => ?_
  -- otherwise the longer arc would rest between the two times
  have h2 : ∀ b : unitInterval, ⟨s / t, hc⟩ ≤ b → arcRaw a.u 0 t ht.le ha.1.continuousOn b =
      arcRaw a.u 0 t ht.le ha.1.continuousOn 1 := fun b hb => by
    refine eq_of_clock_eq _ (show b ≤ 1 from b.2.2) (le_antisymm (clock_mono _ b.2.2) ?_)
    rw [← he]; exact h1.trans (clock_mono _ hb)
  obtain ⟨d, hd, -, hi⟩ := ha.2 t ht
  set q := max s (t - d) with hq
  have hqt : q < t := max_lt hst (by linarith)
  have hq0 : 0 ≤ q := hs.trans (le_max_left _ _)
  have hqm : q / t ∈ unitInterval := ⟨by positivity, (div_le_one ht).2 hqt.le⟩
  have h3 := h2 ⟨q / t, hqm⟩ (Subtype.coe_le_coe.1 (div_le_div_of_nonneg_right (le_max_left _ _) ht.le))
  rw [hval, hval] at h3
  have h4 : a.u q = a.u t := by
    have := OnePoint.coe_injective h3
    simpa [mul_div_cancel₀ _ ht.ne'] using this
  have h5 := hi ⟨le_max_right s (t - d), by linarith⟩ ⟨by linarith, by linarith⟩
    (show a.pos q = a.pos t from congrArg Complex.exp h4)
  exact hqt.ne h5

/-- **The samples.** -/
theorem sample_iff {a : OffRay} (ha : Arcy a) {q : ℚ} {c : Curve} :
    a.sample q = some c ↔ ∃ t ≥ 0, a.size t = q ∧ a.liftedPart t = c := by
  have key : ∀ t ≥ 0, a.size t = q → sInf {t | 0 ≤ t ∧ a.size t = q} = t := fun t ht h => by
    have : {t | 0 ≤ t ∧ a.size t = q} = {t} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨ht, h⟩, fun s hs => ?_⟩
      rcases lt_trichotomy s t with h1 | h1 | h1
      · exact absurd (hs.2.trans h.symm) (size_lt ha hs.1 h1).ne
      · exact h1
      · exact absurd (h.trans hs.2.symm) (size_lt ha ht h1).ne
    rw [this, csInf_singleton]
  unfold OffRay.sample
  constructor
  · intro h
    split_ifs at h with h1
    obtain ⟨t, ht, h2⟩ := h1
    exact ⟨t, ht, h2, by rw [← key t ht h2]; exact Option.some.inj h⟩
  · rintro ⟨t, ht, h1, rfl⟩
    rw [ite_eq_left ⟨t, ht, h1⟩, key t ht h1]

/-- Equal initial arcs lift to equal arcs. -/
theorem lifted_of_front {a b : OffRay} (ha : Arcy a) (hb : Arcy b) (h0 : a.u 0 = b.u 0) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (h : a.front s = b.front t) : a.liftedPart s = b.liftedPart t := by
  have ha' : Continuous a.pos := Complex.continuous_exp.comp ha.1
  have hb' : Continuous b.pos := Complex.continuous_exp.comp hb.1
  obtain ⟨σ, h1, h2, hσ⟩ := fol_of_arcs hs ht ha'.continuousOn (fun q hq => ha.2 q hq.1) hb'.continuousOn
    (fun q hq => hb.2 q hq.1) (h : arc a.pos 0 s = arc b.pos 0 t)
  -- the two logarithms agree
  have h3 : ∀ q ∈ Icc 0 s, b.u (σ q) = a.u q := by
    have hd : ContinuousOn (fun q => (b.u (σ q) - a.u q).im) (Icc 0 s) :=
      Complex.continuous_im.comp_continuousOn ((hb.1.comp_continuousOn hσ.cont).sub ha.1.continuousOn)
    have hx : ∀ q ∈ Icc 0 s, ∃ n : ℤ, b.u (σ q) = a.u q + n * (2 * π * Complex.I) := fun q hq =>
      Complex.exp_eq_exp_iff_exists_int.1 (hσ.pos q hq)
    intro q hq
    have h4 := N29_1.connected_turn_constant isPreconnected_Icc hd (fun z hz => by
      obtain ⟨n, hn⟩ := hx z hz
      exact ⟨n, by rw [hn]; simp [fullTurn]⟩) (⟨le_rfl, hs.le⟩ : (0 : ℝ) ∈ Icc 0 s) hq
    rw [h1, h0, sub_self, Complex.zero_im] at h4
    obtain ⟨n, hn⟩ := hx q hq
    refine sub_eq_zero.1 (Complex.ext ?_ h4.symm)
    rw [hn]; simp
  rw [lifted_eq, lifted_eq]
  have := arc_of_fol (α := a.u) (β := b.u) hs ha.1.continuousOn hb.1.continuousOn ⟨hσ.cont, hσ.mono, h3⟩
  rwa [h1, h2] at this

theorem lifted_of_same {a b : OffRay} (ha : Arcy a) (hb : Arcy b) (h0 : a.u 0 = b.u 0) (h : a.same b) {s : ℝ}
    (hs : 0 ≤ s) : ∃ t ≥ 0, b.liftedPart t = a.liftedPart s := by
  rcases hs.lt_or_eq with hs | rfl
  swap
  · refine ⟨0, le_rfl, ?_⟩
    rw [lifted_eq, lifted_eq]
    refine N17_2Chart.ofFun_congr fun q => ?_
    rw [sub_zero, zero_mul, zero_add, h0]
  obtain ⟨t, ht, h1⟩ : a.front s ∈ b.front '' Ici 0 := h ▸ ⟨s, hs.le, rfl⟩
  rcases (show (0 : ℝ) ≤ t from ht).lt_or_eq with ht | rfl
  · exact ⟨t, ht.le, (lifted_of_front ha hb h0 hs ht h1.symm).symm⟩
  -- a positive arc is not a point
  exfalso
  have ha' : Continuous a.pos := Complex.continuous_exp.comp ha.1
  have hb' : Continuous b.pos := Complex.continuous_exp.comp hb.1
  have e : arc a.pos 0 s = arc b.pos 0 0 := h1.symm
  have ht1 : (arc a.pos 0 s).trace = (arc b.pos 0 0).trace := by rw [e]
  rw [arc_eq hs.le ha'.continuousOn, arc_eq le_rfl hb'.continuousOn, N15_3G1Cut.trace_ofRaw,
    N15_3G1Cut.trace_ofRaw] at ht1
  have hval : ∀ x ∈ Icc 0 s, a.pos x = b.pos 0 := fun x hx => by
    have h2 : pt (a.pos x) ∈ range (arcRaw a.pos 0 s hs.le ha'.continuousOn) :=
      ⟨⟨x / s, by have := hx.1; positivity, (div_le_one hs).2 hx.2⟩, by
        show pt (a.pos (0 + (s - 0) * (x / s))) = _
        rw [zero_add, sub_zero, mul_div_cancel₀ _ hs.ne']⟩
    rw [ht1] at h2
    obtain ⟨y, hy⟩ := h2
    have h3 : pt (b.pos (0 + (0 - 0) * y)) = pt (a.pos x) := hy
    rw [sub_zero, zero_mul, zero_add] at h3
    exact (OnePoint.coe_injective h3).symm
  obtain ⟨d, hd, -, hi⟩ := ha.2 s hs
  have h4 := hi (x₁ := max 0 (s - d)) (x₂ := s) ⟨le_max_right _ _, by linarith [max_le hs.le (by linarith : s - d ≤ s)]⟩
    ⟨by linarith, by linarith⟩
    ((hval _ ⟨le_max_left _ _, max_le hs.le (by linarith)⟩).trans (hval s ⟨hs.le, le_rfl⟩).symm)
  exact absurd h4 (max_lt hs (by linarith)).ne

/-- **Paths with the same trace have the same samples.** -/
theorem sample_eq {a b : OffRay} (ha : Arcy a) (hb : Arcy b) (h0 : a.u 0 = b.u 0) (h : a.same b) :
    a.sample = b.sample := by
  have key : ∀ {a b : OffRay}, Arcy a → Arcy b → a.u 0 = b.u 0 → a.same b → ∀ q c, a.sample q = some c →
      b.sample q = some c := fun {a b} ha hb h0 h q c hc => by
    obtain ⟨t, ht, h1, h2⟩ := (sample_iff ha).1 hc
    obtain ⟨s, hs, h3⟩ := lifted_of_same ha hb h0 h ht
    refine (sample_iff hb).2 ⟨s, hs, ?_, h3.trans h2⟩
    rw [← h1]; unfold OffRay.size; rw [h3]
  funext q
  rcases hq : b.sample q with _ | c
  · rcases hq' : a.sample q with _ | c
    · rfl
    · rw [key ha hb h0 h q c hq'] at hq; cases hq
  · exact key hb ha h0.symm h.symm q c hq

end IGBlueprint.Lib.N46_2Fin
