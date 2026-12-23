import IGBlueprint.Lib.N46_2FinLocC
import IGBlueprint.Lib.N46_2FinLocE
import IGBlueprint.Lib.N29_12FinFollow
import IGBlueprint.Lib.N6_4FinJoin

/-!
# Node 46.2: the marks of a path do not see the field off the path

`arc_prefix`: of two initial arcs the shorter is a prefix. `mark_add`: the mark of a path for `g + ψ` is the mark of any
path of the same trace for `g`, if the support of `ψ` misses the trace.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N29_12Fin

theorem Arcy.locArc {a : OffRay} (ha : Arcy a) {q : ℝ} (hq : 0 < q) : LocArc a.u q :=
  locArc_log (Eventually.of_forall fun r => ha.1.continuousAt) (ha.2 q hq)

theorem LocArc.scale {α : ℝ → ℂ} {t q : ℝ} (ht : 0 < t) (h : LocArc α (t * q)) :
    LocArc (fun x => α (t * x)) q := by
  obtain ⟨d, hd, hc, hi⟩ := h
  have hm : MapsTo (fun x => t * x) (Icc (q - d / t) (q + d / t)) (Icc (t * q - d) (t * q + d)) := fun x hx => by
    have h1 := mul_le_mul_of_nonneg_left hx.1 ht.le
    have h2 := mul_le_mul_of_nonneg_left hx.2 ht.le
    rw [mul_sub, mul_div_cancel₀ _ ht.ne'] at h1
    rw [mul_add, mul_div_cancel₀ _ ht.ne'] at h2
    exact ⟨h1, h2⟩
  exact ⟨d / t, div_pos hd ht, hc.comp (continuous_const.mul continuous_id).continuousOn hm,
    fun x hx y hy he => mul_left_cancel₀ ht.ne' (hi (hm hx) (hm hy) he)⟩

/-- The shorter arc is a prefix. -/
theorem arc_prefix {a : OffRay} (ha : Arcy a) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (hst : s ≤ t) :
    ∃ τ ∈ unitInterval, (a.liftedPart t).part 0 τ = a.liftedPart s := by
  let β : ℝ → ℂ := fun x => a.u (t * x)
  have hβ : Continuous β := ha.1.comp (continuous_const.mul continuous_id)
  obtain ⟨E, hE⟩ := part_arc hβ.continuousOn fun q hq => LocArc.scale ht (ha.locArc (mul_pos ht hq.1))
  have hc : s / t ∈ unitInterval := ⟨by positivity, (div_le_one ht).2 hst⟩
  have h1 := hE 0 ⟨s / t, hc⟩ hc.1
  have e0 : ((E 0 : unitInterval) : ℝ) = 0 := by rw [N1_2.orderIso_zero]; rfl
  have e1 : arc β 0 1 = a.liftedPart t := N17_2Chart.ofFun_congr fun q => by simp [β]
  have e2 : arc β 0 (s / t) = a.liftedPart s := N17_2Chart.ofFun_congr fun q => by
    show pt (a.u (t * (0 + (s / t - 0) * q))) = _
    congr 2; field_simp; ring
  refine ⟨E ⟨s / t, hc⟩, (E _).2, ?_⟩
  rw [e0, e1] at h1
  exact h1.trans e2

theorem trace_lifted {a : OffRay} (ha : Continuous a.u) {t : ℝ} (ht : 0 ≤ t) :
    (a.liftedPart t).trace = pt '' (a.u '' Icc 0 t) := by
  rw [lifted_eq, arc_eq ht ha.continuousOn, N15_3G1Cut.trace_ofRaw]
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨_, ⟨0 + (t - 0) * q, ⟨by have := q.2.1; rw [sub_zero, zero_add]; positivity, ?_⟩, rfl⟩, rfl⟩
    rw [sub_zero, zero_add]; exact mul_le_of_le_one_right ht q.2.2
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rcases ht.lt_or_eq with h | rfl
    · refine ⟨⟨q / t, by have := hq.1; positivity, (div_le_one h).2 hq.2⟩, ?_⟩
      show pt (a.u (0 + (t - 0) * (q / t))) = _
      rw [sub_zero, zero_add, mul_div_cancel₀ _ h.ne']
    · refine ⟨0, ?_⟩
      show pt (a.u (0 + (0 - 0) * _)) = _
      rw [sub_zero, zero_mul, zero_add, le_antisymm hq.2 hq.1]

/-- The piece of the path between two samples lies on the path. -/
theorem after_trace {a : OffRay} (ha : Arcy a) {u v : ℚ} (huv : u < v) {c d : Curve} (hc : a.sample u = some c)
    (hd : a.sample v = some d) : Complex.exp '' (d.after c).finiteTrace ⊆ range a.pos := by
  obtain ⟨s, hs, h1, rfl⟩ := (sample_iff ha).1 hc
  obtain ⟨t, ht, h2, rfl⟩ := (sample_iff ha).1 hd
  have hst : s < t := by
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h | h
    · have := size_lt ha ht h
      rw [h1, h2] at this
      exact absurd huv (by exact_mod_cast not_lt.2 this.le)
    · rw [h, h1] at h2
      exact huv.ne (by exact_mod_cast h2)
  obtain ⟨τ, hτ, hp⟩ := arc_prefix ha hs (hs.trans_lt hst) hst.le
  obtain ⟨τ', hτ', -, h3⟩ := Classical.epsilon_spec (p := fun c => ∃ q ∈ unitInterval,
    (a.liftedPart t).part 0 q = a.liftedPart s ∧ (a.liftedPart t).part q 1 = c) ⟨_, τ, hτ, hp, rfl⟩
  have h4 : ((a.liftedPart t).after (a.liftedPart s)).trace ⊆ (a.liftedPart t).trace := by
    show (Classical.epsilon _ : Curve).trace ⊆ _
    rw [← h3]
    exact N6_4Fin.trace_part_sub hτ'.1 hτ'.2 le_rfl
  rintro _ ⟨z, hz, rfl⟩
  have h5 := h4 hz
  rw [trace_lifted ha.1 ht] at h5
  obtain ⟨_, ⟨q, -, rfl⟩, h6⟩ := h5
  exact ⟨q, congrArg Complex.exp (OnePoint.coe_injective h6)⟩

/-- **The mark is local.** -/
theorem mark_add {a b : OffRay} (ha : Arcy a) (hb : Arcy b) (h0 : a.u 0 = b.u 0) (h : a.same b) (p : Seed)
    (g : PlaneField) (ψ : PlaneTest) (hd : Disjoint (range a.pos) (tsupport ψ)) :
    b.mark p (g + regular ⊤ ψ) = a.mark p g := by
  have hs := sample_eq ha hb h0 h
  unfold OffRay.mark
  rw [← hs]
  refine Prod.ext rfl ?_
  funext u v x r
  dsimp only
  split_ifs with huv
  · rcases hu : a.sample u with _ | c
    · rfl
    rcases hv : a.sample v with _ | d
    · rfl
    exact bank_add p g ψ (hd.mono_left (after_trace ha huv hu hv))
  · rfl

end IGBlueprint.Lib.N46_2Fin
