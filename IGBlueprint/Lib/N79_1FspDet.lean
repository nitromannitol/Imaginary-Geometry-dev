import IGBlueprint.Lib.N79_1FspFam
import IGBlueprint.Lib.N49_1FinDrv
import IGBlueprint.Lib.N79_1FoeTop
import IGBlueprint.Lib.N79_1FsvClk
import IGBlueprint.Lib.N79_1FsvIni

/-!
# Node 79.1, `PlaneStep`: the past of the path is read from the two lines

`clock_eq`: two points of the probability space with the same stub and the same second line up to the clock of the first one have the same clock.
`cod_det`: then the paths agree up to `t`. Reason: the clock and the hull give the domains of the path; the Schwarz lemma gives their times, the domains give the driver.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fsp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob IGBlueprint.Lib.N79_1Fsv IGBlueprint.Lib.N24_2Fin

/-- A smaller domain belongs to a later time (Schwarz). -/
theorem time_le {W W' : Angle} (hW : Continuous W) (hW' : Continuous W') {s t : ℝ≥0} (h : radialDomain W s ⊆ radialDomain W' t) : t ≤ s := by
  have c := contW₀ hW s
  have c' := contW₀ hW' t
  have h0 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have d1 : DifferentiableOn ℂ (radialInv W s) D := radialInv_differentiableOn c
  have m1 : MapsTo (radialInv W s) D (radialDomain W' t) := fun z hz => h ((RadGen.bijOn_radialInv c).mapsTo hz)
  have hc := N21_1Pair.radialMap_conformal c'
  have d2 : DifferentiableOn ℂ (radialMap W' t ∘ radialInv W s) (ball 0 1) := hc.1.comp d1 m1
  have e0 : (radialMap W' t ∘ radialInv W s) 0 = 0 := by
    show radialMap W' t (radialInv W s 0) = 0
    rw [radialInv_zero c, RadGen.radialMap_zero c']
  have m2 : MapsTo (radialMap W' t ∘ radialInv W s) (ball 0 1) (closedBall ((radialMap W' t ∘ radialInv W s) 0) 1) := fun z hz => by
    rw [e0]; exact ball_subset_closedBall (radialMap_mem (m1 hz))
  have key := Complex.norm_deriv_le_one_of_mapsTo_ball d2 m2 one_pos
  have g1 : HasDerivAt (radialInv W s) (Real.exp (-(s : ℝ)) : ℂ) 0 := by
    rw [← N20_1.deriv_radialInv_zero c]
    exact ((d1 0 h0).differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have g2 : HasDerivAt (radialMap W' t) (Real.exp t : ℂ) (radialInv W s 0) := by
    rw [radialInv_zero c]; exact RadGen.hasDerivAt_radialMap_zero c'
  rw [(g2.comp (0 : ℂ) g1).deriv, ← Complex.ofReal_mul, Complex.norm_real, ← Real.exp_add, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.exp_le_one_iff] at key
  exact_mod_cast (by linarith : (t : ℝ) ≤ s)

variable {p : PairParameters} {v : ℝ}

/-- The path `r` with the clock `T` at the point `k`. -/
structure Loc (v : ℝ) (k : Smp p) (r : Radial) (T : ℝ≥0 → ℝ) : Prop where
  clock : Clock p v k r T
  inj : InjOn (chart p v k) (D \ {0})
  cont : Continuous r.W
  hull : ∀ t : ℝ≥0, 0 < t → chart p v k '' (r.dom t \ {0}) = pt ⁻¹' unboundedComp ((one p k).trace 1 ∪ (two p k).trace (T t))

/-- The same stub, and the same second line up to `a`. -/
structure Same (v : ℝ) (k k' : Smp p) (a : ℝ) : Prop where
  chart : chart p v k = chart p v k'
  stub : (one p k).trace 1 = (one p k').trace 1
  line : ∀ s ≤ a, (two p k).η s = (two p k').η s

theorem Same.symm {k k' : Smp p} {a : ℝ} (h : Same v k k' a) : Same v k' k a := ⟨h.chart.symm, h.stub.symm, fun s hs => (h.line s hs).symm⟩

theorem Same.mono {k k' : Smp p} {a b : ℝ} (h : Same v k k' a) (hb : b ≤ a) : Same v k k' b := ⟨h.chart, h.stub, fun s hs => h.line s (hs.trans hb)⟩

theorem Same.trace {k k' : Smp p} {a : ℝ} (h : Same v k k' a) : (two p k).trace a = (two p k').trace a := by
  have e : (two p k).η '' Iic a = (two p k').η '' Iic a := image_congr fun s hs => h.line s hs
  unfold PlaneRay.trace
  rw [e]

theorem trace_mono {e : PlaneRay} {a b : ℝ} (h : a ≤ b) : e.trace a ⊆ e.trace b := insert_subset_insert (image_mono (Iic_subset_Iic.2 h))

variable {k k' : Smp p} {r r' : Radial} {T T' : ℝ≥0 → ℝ}

/-- A larger outer domain is a larger domain in the disc. -/
theorem dom_sub (h : Loc v k r T) (h' : Loc v k' r' T') (he : chart p v k = chart p v k') {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t)
    (hK : (one p k).trace 1 ∪ (two p k).trace (T t) ⊆ (one p k').trace 1 ∪ (two p k').trace (T' s)) : r'.dom s ⊆ r.dom t := by
  intro z hz
  by_cases h0 : z = 0
  · rw [h0]; exact RadGen.zero_mem_radialDomain (contW₀ h.cont t)
  have h1 : chart p v k z ∈ chart p v k '' (r.dom t \ {0}) := by
    rw [h.hull t ht]
    refine N21_3.unboundedComp_anti hK ?_
    have : chart p v k' z ∈ chart p v k' '' (r'.dom s \ {0}) := ⟨z, ⟨hz, h0⟩, rfl⟩
    rw [h'.hull s hs, ← he] at this
    exact this
  obtain ⟨y, hy, hyz⟩ := h1
  have := h.inj ⟨N36_3.radialDomain_subset_D _ _ hy.1, hy.2⟩ ⟨N36_3.radialDomain_subset_D _ _ hz, h0⟩ hyz
  exact this ▸ hy.1

theorem clock_ge (h : Loc v k r T) (h' : Loc v k' r' T') {t : ℝ≥0} (ht : 0 < t) (hS : Same v k k' (T t)) : T' t ≤ T t := by
  by_contra hlt
  rw [not_le] at hlt
  have hc : ContinuousAt T' t := h'.clock.1.continuousAt (Ioi_mem_nhds ht)
  have e1 : ∀ᶠ s in 𝓝[<] t, T t < T' s := (hc.eventually (lt_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds
  have e2 : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo 0 t := Ioo_mem_nhdsLT ht
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  obtain ⟨s, hs1, hs2⟩ := (e1.and e2).exists
  have hsub := dom_sub h h' hS.chart hs2.1 ht (by
    rw [hS.stub, hS.trace]; exact union_subset_union_right _ (trace_mono hs1.le))
  exact absurd (time_le h'.cont h.cont hsub) (not_le.2 hs2.2)

theorem clock_eq (h : Loc v k r T) (h' : Loc v k' r' T') {t : ℝ≥0} (ht : 0 < t) (hS : Same v k k' (T t)) : T' t = T t :=
  le_antisymm (clock_ge h h' ht hS) (clock_ge h' h ht (hS.mono (clock_ge h h' ht hS)).symm)

theorem clock_mono (h : Loc v k r T) {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) : T s ≤ T t :=
  h.clock.2.1.monotoneOn hs (hs.trans_le hst) hst

theorem dom_eq (h : Loc v k r T) (h' : Loc v k' r' T') {t : ℝ≥0} (hS : Same v k k' (T t)) {s : ℝ≥0} (hst : s ≤ t) :
    radialDomain r.W s = radialDomain r'.W s := by
  rcases (zero_le : 0 ≤ s).eq_or_lt with h0 | hs
  · rw [← h0, N36_3.radialDomain_zero, N36_3.radialDomain_zero]
  have hS' := hS.mono (clock_mono h hs hst)
  have e := clock_eq h h' hs hS'
  have eK : (one p k).trace 1 ∪ (two p k).trace (T s) = (one p k').trace 1 ∪ (two p k').trace (T' s) := by rw [hS.stub, hS'.trace, e]
  exact Subset.antisymm (dom_sub h' h hS.chart.symm hs hs eK.symm.subset) (dom_sub h h' hS.chart hs hs eK.subset)

/-- The marks of a marked path are determined by its driver. -/
theorem marks_eq {a : CircleWord} (hr : Marked r a) (hr' : Marked r' a) {t : ℝ≥0} (hW : ∀ s ≤ t, r.W s = r'.W s) (i : ℕ) {s : ℝ≥0} (hs : s ≤ t) :
    r.V i s = r'.V i s := by
  by_cases hi : a.data.length ≤ i
  · rw [hr.1.2.2.1 i hi, hr'.1.2.2.1 i hi]
  let j : a.Idx := ⟨i, not_le.1 hi⟩
  have fl : ∀ {x : Radial}, Marked x a → N79_1Fom.Flow x.W (fun u => x.V i u + a.offset j) (a.v j + a.offset j) t := fun {x} hx => by
    refine ⟨(hx.1.2.1 i).add continuous_const, fun u _ => ?_⟩
    obtain ⟨ho, -, hc⟩ := hx.2.2.2 u
    have h1 := ho.2 (j.cast (N36_3.atCut_length x a u).symm)
    rw [N36_3.atCut_gap] at h1
    refine ⟨h1, (hc j).1, ?_⟩
    have h2 := (hc j).2
    show x.V i u + a.offset j = a.v j + a.offset j + cotInt (x.gap a j) u
    have h3 : x.V i u = a.v j + cotInt (x.gap a j) u := h2
    rw [h3]; ring
  exact add_right_cancel (N79_1Foe.flow_uniq hr.1.1 (fl hr) (N79_1Foe.flow_congr (fun u hu => (hW u hu).symm) (fl hr')) s hs)

/-- **The past of the path is determined.** -/
theorem cod_det {a : CircleWord} (h : Loc v k r T) (h' : Loc v k' r' T') (hr : Marked r a) (hr' : Marked r' a) {t : ℝ≥0}
    (hS : Same v k k' (T t)) : cod t r = cod t r' := by
  have hW : ∀ s ≤ t, r.W s = r'.W s := fun s hs =>
    N49_1Fin.drv_eq h.cont h'.cont (hr.2.2.1.trans hr'.2.2.1.symm) (T := t) (fun u hu => dom_eq h h' hS hu) hs
  rw [cod_eq ⟨hr.1.1, hr.1.2.1⟩ hr.2.1, cod_eq ⟨hr'.1.1, hr'.1.2.1⟩ hr'.2.1]
  have : stp t r = stp t r' := by
    unfold stp
    congr 1
    · exact funext fun s => hW _ (min_le_left _ _)
    · exact funext fun i => funext fun s => marks_eq hr hr' hW i (min_le_left _ _)
  rw [this]

end IGBlueprint.Lib.N79_1Fsp
