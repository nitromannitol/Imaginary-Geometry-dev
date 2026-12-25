import MoT.S04L4A
import MoT.S09B1C
import MoT.S04L3B

/-!
# L4, part B: the radial path; level invariance

`radF v d` is the law of the radial path of the first-hit chart on `C(ℝ,ℝ)`, `radZ v d` that of the last-zero chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04L4

open Anc

variable {v d : ℝ}

/-- `D`: the law of `√v B + d t`; `C`: the law of `R^{v,d}`. -/
abbrev Dl (v d : ℝ) : Measure HalfPath := Lev.driftLaw v d 0
abbrev Cl (v d : ℝ) : Measure HalfPath := Lev.condPosLaw v d

/-- The law of the radial path in the first-hit chart, and in the last-zero chart. -/
def radF (v d : ℝ) : Measure C(ℝ, ℝ) := ((Dl v d).prod (Cl v d)).map two
def radZ (v d : ℝ) : Measure C(ℝ, ℝ) := ((Cl v d).prod (Dl v d)).map two

instance (v d : ℝ) : IsProbabilityMeasure (radF v d) := by unfold radF; infer_instance
instance (v d : ℝ) : IsProbabilityMeasure (radZ v d) := by unfold radZ; infer_instance

theorem measurable_two : Measurable two := continuous_two.measurable

/-- The two half-paths of the sample. -/
def hp (v d : ℝ) (b : TwoSided) : HalfPath × HalfPath := (S04L1.lin v d 0 b.1, S04B1.rPath v d b.2.1)

theorem mp_hp (v d : ℝ) : MeasurePreserving (hp v d) twoSided ((Dl v d).prod (Cl v d)) := by
  have h1 : MeasurePreserving (S04L1.lin v d 0) wiener (Dl v d) :=
    ⟨S04L1.measurable_lin_right v d 0, by rw [S04L1.wiener_eq]; exact (S04L1.driftLaw_eq v d 0).symm⟩
  have h2 : MeasurePreserving (S04B1.rPath v d) (Measure.pi fun _ : Fin 3 => wiener) (Cl v d) :=
    ⟨S04B1.measurable_rPath v d, S04B1.map_rPath v d⟩
  have h3 : MeasurePreserving (fun q : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) => q.1)
      ((Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener)) (Measure.pi fun _ : Fin 3 => wiener) :=
    measurePreserving_fst
  exact h1.prod (h2.comp h3)

theorem ae_Gd (hv : 0 < v) (hd : 0 ≤ d) : ∀ᵐ q ∂(Dl v d).prod (Cl v d), Gd q.1 q.2 := by
  have h1 : ∀ᵐ p ∂(Dl v d), (p : HalfPath) 0 = 0 ∧ ∀ n : ℕ, ∃ t, p t = (n : ℝ) + 1 := by
    have hm := S04L1.measurable_lin_right v d 0
    have h : ∀ᵐ w ∂wiener, (S04L1.lin v d 0 w) 0 = 0 ∧ ∀ n : ℕ, ∃ t, S04L1.lin v d 0 w t = (n : ℝ) + 1 := by
      filter_upwards [ae_all_iff.2 fun n : ℕ => S09B1.ae_hit hv hd (b := (n : ℝ) + 1) (by positivity),
        isWiener_wiener.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw h0
      exact ⟨by show 0 + √v * w 0 + d * ((0 : ℝ≥0) : ℝ) = 0; rw [h0]; simp, hw⟩
    have hS : MeasurableSet ({p : HalfPath | p 0 = 0} ∩ ⋂ n : ℕ, {p : HalfPath | p (QuantumZipper.Williams.hitLevel p ((n : ℝ) + 1)) = (n : ℝ) + 1}) := by
      refine (S04L1.measurable_eval 0 (measurableSet_singleton 0)).inter ?_
      exact MeasurableSet.iInter fun n : ℕ => (measurable_eval_path.comp
        (measurable_id.prodMk (S09B1.measurable_hitLevel ((n : ℝ) + 1)))) (measurableSet_singleton ((n : ℝ) + 1))
    have h' : ∀ᵐ p ∂(Dl v d), p ∈ {p : HalfPath | p 0 = 0} ∩ ⋂ n : ℕ, {p : HalfPath | p (QuantumZipper.Williams.hitLevel p ((n : ℝ) + 1)) = (n : ℝ) + 1} := by
      rw [show Dl v d = wiener.map (S04L1.lin v d 0) by rw [S04L1.wiener_eq]; exact S04L1.driftLaw_eq v d 0]
      refine (ae_map_iff hm.aemeasurable hS).2 (h.mono fun w hw => ⟨hw.1, mem_iInter.2 fun n => ?_⟩)
      exact QuantumZipper.Williams.hitLevel_mem (S04L1.lin v d 0 w).continuous (hw.2 n)
    exact h'.mono fun p hp => ⟨hp.1, fun n => ⟨_, mem_iInter.1 hp.2 n⟩⟩
  have h2 : ∀ᵐ r ∂(Cl v d), ((r : HalfPath) 0 = 0 ∧ ∀ u : ℝ≥0, 0 < u → 0 < r u) ∧ Tendsto (fun u => r u) atTop atTop := by
    have := S04L1.ae_tendsto_atTop hv hd le_rfl
    rw [S04L1.condPosFrom_zero hv.le] at this
    exact (S04L2.ae_condPosLaw hv hd).and this
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1, Measure.quasiMeasurePreserving_snd.ae h2] with q hp hr
  refine ⟨hp.1, hr.1.1, hr.1.2, hr.2, fun a ha => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge a
  obtain ⟨t, ht⟩ := hp.2 n
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ t) q.1.continuous.continuousOn
    (show a ∈ Icc (q.1 0) (q.1 t) from ⟨by rw [hp.1]; exact ha, by rw [ht]; linarith⟩)
  exact ⟨s, hs⟩

/-! ## A negative level -/

/-- The path after the first hit of `-b`: up to the time `T` the left half `w` read backwards, then `p`. -/
def fwd (b : ℝ) (q : HalfPath × (ℝ≥0 × HalfPath)) : HalfPath := ⟨fun u => b - q.2.2 u + q.1 (u - q.2.1), by fun_prop⟩

theorem continuous_fwd (b : ℝ) : Continuous (fwd b) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun p : (HalfPath × (ℝ≥0 × HalfPath)) × ℝ≥0 => b - p.1.2.2 p.2 + p.1.1 (p.2 - p.1.2.1)
  fun_prop

/-- The recentered path in its two halves. -/
theorem rec_neg {b : ℝ} (hb : 0 < b) {p r : HalfPath} (h : Gd p r) :
    rec (-b) (two (p, r)) = two (fwd b (p, (S04L2.splitP b r).1), (S04L2.splitP b r).2) := by
  have hT : tau (-b) (two (p, r)) = -(Lev.lastVisit r b : ℝ) := by
    unfold tau; rw [ite_eq_left (neg_lt_zero.2 hb), halves_two h.p0 h.r0, neg_neg]
  have hne : {t | r t = b}.Nonempty := by
    obtain ⟨t, -, ht⟩ := h.good.visit (s := 0) (a := b) (by rw [h.r0]; exact hb.le)
    exact ⟨t, ht⟩
  have hL := h.good.apply_lastVisit hne
  set T := Lev.lastVisit r b with hTdef
  have hF0 : fwd b (p, (S04L2.splitP b r).1) 0 = 0 := by
    show b - r (T - 0) + p (0 - T) = 0
    rw [tsub_zero, hL, tsub_eq_zero_of_le zero_le, h.p0]; ring
  have hR0 : (S04L2.splitP b r).2 0 = 0 := by
    show r (T + 0) - b = 0
    rw [add_zero, hL, sub_self]
  refine ext_two (fun u => ?_) fun u => ?_
  · rw [two_coe hR0]
    show two (p, r) (tau (-b) (two (p, r)) + u) - -b = b - r (T - u) + p (u - T)
    rw [hT]
    rcases le_total u T with hu | hu
    · rw [show -(T : ℝ) + u = -((T - u : ℝ≥0) : ℝ) by rw [NNReal.coe_sub hu]; ring, two_neg_coe h.p0, tsub_eq_zero_of_le hu, h.p0]
      ring
    · rw [show -(T : ℝ) + u = ((u - T : ℝ≥0) : ℝ) by rw [NNReal.coe_sub hu]; ring, two_coe h.r0, tsub_eq_zero_of_le hu, h.r0]
      ring
  · rw [two_neg_coe hF0]
    show two (p, r) (tau (-b) (two (p, r)) + -(u : ℝ)) - -b = -(r (T + u) - b)
    rw [hT, show -(T : ℝ) + -(u : ℝ) = -((T + u : ℝ≥0) : ℝ) by push_cast; ring, two_neg_coe h.p0]
    ring

theorem mp_split (hv : 0 < v) (hd : 0 ≤ d) {b : ℝ} (hb : 0 < b) :
    MeasurePreserving (S04L2.splitP b) (Cl v d) ((Lev.stoppedLaw v d b).prod (Cl v d)) :=
  ⟨S04L2.measurable_splitP b, by rw [S04L2.splitP_eq]; exact (S04L2.last_passage hv hd hb).2⟩

instance prob_stopped (v d b : ℝ) : IsProbabilityMeasure (Lev.stoppedLaw v d b) := by
  rw [Lev.stoppedLaw, ← S04L2.stopP_eq]
  have := S04L2.measurable_stopP
  infer_instance

/-- The path after the first hit of `-b` has the law `D`. -/
theorem mp_fwd (hv : 0 < v) (hd : 0 ≤ d) {b : ℝ} (hb : 0 < b) :
    MeasurePreserving (fwd b) ((Dl v d).prod (Lev.stoppedLaw v d b)) (Dl v d) := by
  have h1 : MeasurePreserving (fun q : HalfPath × HalfPath => (q.1, (S04L2.splitP b q.2).1)) ((Dl v d).prod (Cl v d))
      ((Dl v d).prod (Lev.stoppedLaw v d b)) := (MeasurePreserving.id _).prod (measurePreserving_fst.comp (mp_split hv hd hb))
  refine ⟨(continuous_fwd b).measurable, ?_⟩
  rw [← (h1.comp (mp_hp v d)).map_eq, Measure.map_map (continuous_fwd b).measurable (h1.comp (mp_hp v d)).measurable]
  have h2 := S09B1.map_shifted hv hd hb
  rw [S04L1.wiener_eq, ← S04L1.driftLaw_eq] at h2
  refine (Measure.map_congr (ae_of_all _ fun β => ?_)).trans h2
  ext u
  show b - condPos v d β.2.1 (Lev.lastVisit (condPos v d β.2.1) b - u) +
      (0 + √v * β.1 (u - Lev.lastVisit (condPos v d β.2.1) b) + d * ((u - Lev.lastVisit (condPos v d β.2.1) b : ℝ≥0) : ℝ)) =
    b + (√v * β.1 (u - S04B1.hitT v d (b - 0) β) + d * (u - S04B1.hitT v d (b - 0) β : ℝ≥0)) -
      condPos v d β.2.1 (S04B1.hitT v d (b - 0) β - u)
  rw [sub_zero]
  show b - condPos v d β.2.1 (S04B1.hitT v d b β - u) + (0 + √v * β.1 (u - S04B1.hitT v d b β) + d * ((u - S04B1.hitT v d b β : ℝ≥0) : ℝ)) = _
  ring

theorem mp_two (μ ν : Measure HalfPath) : MeasurePreserving two (μ.prod ν) ((μ.prod ν).map two) := ⟨measurable_two, rfl⟩

theorem mp_rec_neg (hv : 0 < v) (hd : 0 ≤ d) {b : ℝ} (hb : 0 < b) : MeasurePreserving (rec (-b)) (radF v d) (radF v d) := by
  refine ⟨measurable_rec _, ?_⟩
  have h1 := (MeasurePreserving.id (Dl v d)).prod (mp_split hv hd hb)
  have h2 := (measurePreserving_prodAssoc (Dl v d) (Lev.stoppedLaw v d b) (Cl v d)).symm
  have h3 := (mp_fwd hv hd hb).prod (MeasurePreserving.id (Cl v d))
  have h4 := (mp_two _ _).comp (h3.comp (h2.comp h1))
  conv_lhs => rw [radF, Measure.map_map (measurable_rec _) measurable_two]
  refine (Measure.map_congr ?_).trans h4.map_eq
  filter_upwards [ae_Gd hv hd] with q hq
  exact rec_neg hb hq

/-! ## Every level -/

/-- Almost every path of the first-hit chart is good. -/
theorem ae_radF (hv : 0 < v) (hd : 0 ≤ d) : ∀ᵐ f ∂radF v d, f = two (halves f) ∧ Gd (halves f).1 (halves f).2 := by
  obtain ⟨E, hE, mE, hEG⟩ := (ae_Gd hv hd).exists_measurable_mem
  have hS : MeasurableSet {f : C(ℝ, ℝ) | f = two (halves f) ∧ halves f ∈ E} :=
    (measurableSet_eq_fun measurable_id (measurable_two.comp measurable_halves)).inter (measurable_halves mE)
  have h : ∀ᵐ f ∂(radF v d), f ∈ {f : C(ℝ, ℝ) | f = two (halves f) ∧ halves f ∈ E} := by
    refine (ae_map_iff measurable_two.aemeasurable hS).2 ?_
    filter_upwards [hE] with q hq
    have h := hEG q hq
    have e : halves (two q) = q := halves_two h.p0 h.r0
    exact ⟨by rw [e], by rw [e]; exact hq⟩
  exact h.mono fun f hf => ⟨hf.1, hEG _ hf.2⟩

/-- **Level invariance of the radial path.** -/
theorem mp_rec (hv : 0 < v) (hd : 0 ≤ d) (a : ℝ) : MeasurePreserving (rec a) (radF v d) (radF v d) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simpa using mp_rec_neg hv hd (neg_pos.2 ha)
  · refine ⟨measurable_rec _, ?_⟩
    conv_rhs => rw [← Measure.map_id (μ := radF v d)]
    refine Measure.map_congr ?_
    filter_upwards [ae_radF hv hd] with f ⟨e, hf⟩
    have h0 := hf.tau_zero
    rw [Prod.mk.eta, ← e] at h0
    ext x
    show f (tau 0 f + x) - 0 = f x
    rw [h0, zero_add, sub_zero]
  · refine ⟨measurable_rec _, ?_⟩
    have h1 := mp_rec_neg hv hd ha
    conv_lhs => rw [← h1.map_eq, Measure.map_map (measurable_rec _) (measurable_rec _)]
    conv_rhs => rw [← Measure.map_id (μ := radF v d)]
    refine Measure.map_congr ?_
    filter_upwards [ae_radF hv hd, h1.quasiMeasurePreserving.ae (ae_radF hv hd)] with f ⟨e, hf⟩ ⟨e', hf'⟩
    have := rec_rec (a := a) hf hf' (by rw [Prod.mk.eta, Prod.mk.eta, ← e, ← e'])
    rw [Prod.mk.eta, ← e] at this
    exact this

end MoT.S04L4
