import IGBlueprint.Lib.N26_1FinCut
import IGBlueprint.Lib.N26_1FinIndex
import IGBlueprint.Lib.N24_5K
import IGBlueprint.Lib.N24_5I
import IGBlueprint.Lib.N30_1RayPrefix

/-!
# Node 26.1: the stopped trace determines the past of the ray up to turns

Let two rays be generated and passive up to `T` and `T'`. If the stopped traces are the same curve,
then `T = T'`, and up to `T` the second ray is the first one with some number of turns added to its
driver (`past_unique`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N30_1PrefixParts

attribute [local instance] sphMetric sph_secondCountable

variable {e e' : PlaneRay} {T T' s : ℝ}

/-! ## The raw prefix -/

/-- the raw stopped trace -/
def raw (h : e.geometricTo T) : RawCurve := prefixRaw e.η 0 T h.2.2.1 h.1

theorem prefix_eq_raw (h : e.geometricTo T) : e.prefixTo T = Curve.ofRaw (raw h) := by
  apply N17_2Chart.ofFun_eq
  intro u
  change pt (prefixParam e.η 0 T u) = _
  unfold prefixParam
  by_cases h : (u : ℝ) ≤ 0
  · simp [h]
  · simp [h]

theorem raw_pos (h : e.geometricTo T) {u : unitInterval} (hu : 0 < (u : ℝ)) :
    raw h u = pt (e.η (T + Real.log u)) := by
  change pt (prefixParam e.η 0 T u) = _
  unfold prefixParam
  rw [ite_eq_right (not_le.2 hu)]

theorem raw_zero (h : e.geometricTo T) {u : unitInterval} (hu : (u : ℝ) ≤ 0) :
    raw h u = pt 0 := by
  change pt (prefixParam e.η 0 T u) = _
  unfold prefixParam
  rw [ite_eq_left hu]

theorem image_raw (h : e.geometricTo T) {v : unitInterval} (hv : 0 < (v : ℝ)) :
    raw h '' Iic v = pt '' e.trace (T + Real.log v) := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases hx0 : (x : ℝ) ≤ 0
    · exact ⟨0, mem_insert _ _, (raw_zero h hx0).symm⟩
    · rw [not_le] at hx0
      refine ⟨_, mem_insert_of_mem _ ⟨T + Real.log x, ?_, rfl⟩, (raw_pos h hx0).symm⟩
      have : Real.log x ≤ Real.log v := Real.log_le_log hx0 hx
      show T + Real.log x ≤ T + Real.log v
      linarith
  · rintro ⟨z, hz, rfl⟩
    rcases hz with rfl | ⟨r, hr, rfl⟩
    · exact ⟨0, (show (0 : unitInterval) ≤ v from v.2.1), raw_zero h le_rfl⟩
    · have hr : r ≤ T + Real.log v := hr
      have h1 : Real.exp (r - T) ≤ v := by
        rw [← Real.exp_log hv]; exact Real.exp_le_exp.2 (by linarith)
      refine ⟨⟨Real.exp (r - T), (Real.exp_pos _).le, h1.trans v.2.2⟩, h1, ?_⟩
      rw [raw_pos h (Real.exp_pos _), Real.log_exp]
      congr 2; ring

theorem inv_spec' (h : e.geometricTo T) (hs : s ≤ T) :
    reciprocalDisk (e.trace s) s (e.inv s) := (h.2.2.2 s hs).2.1.1

/-- The trace determines its capacity time. -/
theorem time_of_trace (h : e.geometricTo T) (h' : e'.geometricTo T') {s' : ℝ} (hs : s ≤ T)
    (hs' : s' ≤ T') (ht : e.trace s = e'.trace s') : s = s' := by
  have h1 := inv_spec' h hs
  have h2 := inv_spec' h' hs'
  rw [← ht] at h2
  have hK := N24_5Ray.zero_mem_trace e s
  have a1 := N24_5Ray.exp_le_of_reciprocalDisk hK h1 h2
  have a2 := N24_5Ray.exp_le_of_reciprocalDisk hK h2 h1
  have := Real.exp_injective (le_antisymm a1 a2)
  linarith

theorem match_time (h : e.geometricTo T) (h' : e'.geometricTo T')
    (hp : e.prefixTo T = e'.prefixTo T') (hs : s ≤ T) : s ≤ T' ∧ e.η s = e'.η s := by
  have hm : matchCost (raw h) (raw h') = 0 := N24_5.matchCost_zero_of_eq (by
    rw [← prefix_eq_raw, ← prefix_eq_raw, hp])
  have hu1 : Real.exp (s - T) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  obtain ⟨v, hv, himg⟩ := N24_5.exists_match hm ⟨Real.exp (s - T), (Real.exp_pos _).le, hu1⟩
  have hts : T + Real.log (Real.exp (s - T)) = s := by rw [Real.log_exp]; ring
  rw [raw_pos h (Real.exp_pos _)] at hv
  rw [image_raw h (Real.exp_pos _)] at himg
  simp only [hts] at hv himg
  have hv0 : 0 < (v : ℝ) := by
    refine lt_of_le_of_ne v.2.1 fun h0 => ?_
    have h1 : e.trace s ⊆ {0} := fun z hz => by
      have : pt z ∈ raw h' '' Iic v := by rw [← himg]; exact ⟨z, hz, rfl⟩
      obtain ⟨x, hx, hxz⟩ := this
      rw [raw_zero h' (by rw [h0]; exact hx)] at hxz
      exact (OnePoint.coe_injective hxz).symm
    have h2 : ∀ r ≤ s, e.trace r = {0} := fun r hr => by
      refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 (mem_insert _ _))
      rcases hz with rfl | ⟨x, hx, rfl⟩
      · rfl
      · exact h1 (mem_insert_of_mem _ ⟨x, le_trans hx hr, rfl⟩)
    have h3 := time_of_trace h h (s := s) (s' := s - 1) hs (by linarith)
      ((h2 s le_rfl).trans (h2 (s - 1) (by linarith)).symm)
    linarith
  rw [raw_pos h' hv0] at hv
  rw [image_raw h' hv0] at himg
  have hle : T' + Real.log v ≤ T' := by linarith [Real.log_nonpos v.2.1 v.2.2]
  have hss := time_of_trace h h' hs hle (OnePoint.coe_injective.image_injective himg)
  rw [← hss] at hv hle
  exact ⟨hle, (OnePoint.coe_injective hv).symm⟩

/-! ## The angles -/

section Angle

variable (h : e.geometricTo T) (h' : e'.geometricTo T) (hη : EqOn e.η e'.η (Iic T))
include h h' hη

omit h h' in
theorem inv_congr' (hs : s ≤ T) : e.inv s = e'.inv s := by
  unfold PlaneRay.inv PlaneRay.trace
  rw [(hη.mono (Iic_subset_Iic.2 hs)).image_eq]

theorem radialInv_eq' {t : ℝ≥0} (ht : s + t ≤ T) {z : ℂ} (hz : z ∈ D) :
    radialInv (e.inward s).W t z = radialInv (e'.inward s).W t z := by
  have hs : s ≤ T := (le_add_of_nonneg_right t.2).trans ht
  have S1 := (h.2.2.2 s hs).2.2.2 t ht
  have S2 := (h'.2.2.2 s hs).2.2.2 t ht
  have h1 := S1.2.2 z (subset_closure hz)
  have h2 := S2.2.2 z (subset_closure hz)
  rw [inv_congr' hη hs, inv_congr' hη ht] at h1
  have hinj : InjOn (e'.inv s) disc := (inv_spec' h' hs).1.1.2.2.1.injOn
  have hm1 : radialInv (e.inward s).W t z ∈ D :=
    N24_5.mem_D_of_radialDomain (S1.1.2.2.1.mapsTo hz)
  have hm2 : radialInv (e'.inward s).W t z ∈ D :=
    N24_5.mem_D_of_radialDomain (S2.1.2.2.1.mapsTo hz)
  have := hinj (mem_image_of_mem pt hm1) (mem_image_of_mem pt hm2) (h1.symm.trans h2)
  exact OnePoint.coe_injective this

omit h h' hη in
/-- Two radial chains with the same maps up to a positive time have the same driver at `0`. -/
theorem cis_eq_local {W W' : Angle} {t₀ : ℝ≥0} (h0 : 0 < t₀) (hW : ∀ t ≤ t₀, diskGenerated W t)
    (hW' : ∀ t ≤ t₀, diskGenerated W' t)
    (h : ∀ t ≤ t₀, EqOn (radialInv W t) (radialInv W' t) D) : cis (-W 0) = cis (-W' 0) := by
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ radialDomain W t₀, z ≠ 0 := by
    have hinj := (hW t₀ le_rfl).2.2.1.injOn
    have h0 : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
    have h2 : (1/2 : ℂ) ∈ D := by
      show (1/2 : ℂ) ∈ Metric.ball (0 : ℂ) 1
      rw [Metric.mem_ball, dist_zero_right]; norm_num
    by_cases hc : radialInv W t₀ 0 = 0
    · refine ⟨radialInv W t₀ (1/2), (hW t₀ le_rfl).2.2.1.mapsTo h2, fun h' => ?_⟩
      have := hinj h2 h0 (h'.trans hc.symm)
      norm_num at this
    · exact ⟨radialInv W t₀ 0, (hW t₀ le_rfl).2.2.1.mapsTo h0, hc⟩
  obtain ⟨y, hy⟩ := hz
  have hz' := (N24_5.radialMap_eq_of_inv (hW t₀ le_rfl) (hW' t₀ le_rfl) (h t₀ le_rfl) ⟨y, hy⟩).1
  obtain ⟨y', hy'⟩ := hz'
  have hyy : EqOn y y' (Icc 0 (t₀ : ℝ)) := by
    intro u hu
    set t : ℝ≥0 := ⟨u, hu.1⟩
    have ht : t ≤ t₀ := by show u ≤ (t₀ : ℝ); exact hu.2
    have h1 := N21_3.radialMap_eq_of_le hy ht
    have h2 := N21_3.radialMap_eq_of_le hy' ht
    have hd := (N24_5.radialMap_eq_of_inv (hW t ht) (hW' t ht) (h t ht)
      ⟨y, N21_3.diskSol_restrict hy ht⟩).2
    rw [h1, h2] at hd
    exact hd
  have hmem : (0 : ℝ) ∈ Icc 0 (t₀ : ℝ) := ⟨le_rfl, t₀.2⟩
  have d1 := hy.2.2 0 hmem
  have d2 := (hy'.2.2 0 hmem).congr hyy (hyy hmem)
  have huniq : UniqueDiffWithinAt ℝ (Icc 0 (t₀ : ℝ)) 0 :=
    uniqueDiffOn_Icc (show (0 : ℝ) < (t₀ : ℝ) from h0) 0 hmem
  have heq := huniq.eq_deriv _ d1 d2
  rw [← hyy hmem, hy.1, Real.toNNReal_zero] at heq
  have hq := mul_left_cancel₀ hz0 heq
  have hzD : ‖z‖ < 1 := by
    have : z ∈ Metric.ball (0 : ℂ) 1 := N24_5.mem_D_of_radialDomain (W := W) (t := t₀) ⟨y, hy⟩
    rwa [Metric.mem_ball, dist_zero_right] at this
  have hc1 : ‖z * cis (-W 0)‖ < 1 := by rw [norm_mul, N22_1Fin.norm_cis, mul_one]; exact hzD
  have hc2 : ‖z * cis (-W' 0)‖ < 1 := by rw [norm_mul, N22_1Fin.norm_cis, mul_one]; exact hzD
  exact mul_left_cancel₀ hz0
    (N24_5.radQ_inj (N24_5.ne_one_of_mem_D hc1) (N24_5.ne_one_of_mem_D hc2) hq)

theorem cis_U_lt (hs : s < T) : cis (e.U s) = cis (e'.U s) := by
  set t₀ : ℝ≥0 := ⟨T - s, by linarith⟩ with ht₀
  have hle : ∀ t ≤ t₀, s + (t : ℝ) ≤ T := fun t ht => by
    have : (t : ℝ) ≤ T - s := ht
    linarith
  have := cis_eq_local (W := (e.inward s).W) (W' := (e'.inward s).W) (t₀ := t₀)
    (show (0 : ℝ) < T - s by linarith)
    (fun t ht => ((h.2.2.2 s hs.le).2.2.2 t (hle t ht)).1)
    (fun t ht => ((h'.2.2.2 s hs.le).2.2.2 t (hle t ht)).1)
    (fun t ht z hz => radialInv_eq' h h' hη (hle t ht) hz)
  rwa [N24_5.inward_W_zero, N24_5.inward_W_zero, N24_5.cis_neg_w, N24_5.cis_neg_w] at this

theorem cis_U_le (hU : Continuous e.U) (hU' : Continuous e'.U) (hs : s ≤ T) :
    cis (e.U s) = cis (e'.U s) := by
  have hcl : IsClosed {t | cis (e.U t) = cis (e'.U t)} :=
    isClosed_eq (continuous_cis.comp hU) (continuous_cis.comp hU')
  have : closure (Iio T) ⊆ {t | cis (e.U t) = cis (e'.U t)} :=
    closure_minimal (fun t ht => cis_U_lt h h' hη ht) hcl
  rw [closure_Iio] at this
  exact this hs

/-- The drivers differ by a fixed number of turns. -/
theorem exists_turns (hU : Continuous e.U) (hU' : Continuous e'.U) :
    ∃ n : ℤ, ∀ s ≤ T, e'.U s = e.U s + n * fullTurn := by
  have hc := fun s (hs : s ≤ T) => cis_U_le h h' hη hU hU' hs
  have h1 : cis (e'.U T - e.U T) = 1 := by
    have : cis (e'.U T) = cis (e'.U T - e.U T) * cis (e.U T) := by
      rw [← N24_5.cis_add]; congr 1; ring
    rw [hc T le_rfl] at this
    exact mul_right_cancel₀ (N24_5.cis_ne_zero _) (this.symm.trans (one_mul _).symm)
  obtain ⟨n, hn⟩ := N24_5.eq_of_cis_eq_one h1
  refine ⟨n, fun s hs => ?_⟩
  have h2 := N24_5.eq_of_cis_comp (f := fun x => e'.U (min (x + T) T))
    (g := fun x => e.U (min (x + T) T) + n * fullTurn)
    (hU'.comp (by fun_prop)) ((hU.comp (by fun_prop)).add continuous_const)
    (fun x => by rw [cis_add_turns]; exact (hc _ (min_le_right _ _)).symm)
    (by simp only [zero_add, min_self]; unfold fullTurn; linarith)
  have h3 := congrFun h2 (s - T)
  simpa [hs] using h3

end Angle

/-! ## The separator -/

theorem oldPoint_shift {c t x y : ℝ} (hst : s ≤ t) (h : ∀ u ∈ Icc s t, e'.U u = e.U u + c) :
    e'.oldPoint s t x y ↔ e.oldPoint s t x y := by
  constructor
  · rintro ⟨g, g1, g2, g3⟩
    refine ⟨fun u => g u + c, ?_, ?_, fun u hu => ?_⟩
    · rw [← g1, h s ⟨le_rfl, hst⟩]; ring
    · rw [← g2, h t ⟨hst, le_rfl⟩]; ring
    · have := g3 u hu
      rw [h u hu, show g u + (e.U u + c) = g u + c + e.U u by ring] at this
      exact ⟨this.1, this.2.add_const _⟩
  · rintro ⟨g, g1, g2, g3⟩
    refine ⟨fun u => g u - c, ?_, ?_, fun u hu => ?_⟩
    · rw [← g1, h s ⟨le_rfl, hst⟩]; ring
    · rw [← g2, h t ⟨hst, le_rfl⟩]; ring
    · have := g3 u hu
      rw [show g u + e.U u = g u - c + (e.U u + c) by ring, ← h u hu] at this
      exact ⟨this.1, this.2.sub_const _⟩

/-- **The stopped trace determines the past up to turns.** -/
theorem past_unique (hg : e ∈ Good) (hg' : e' ∈ Good) (h : e.geometricTo T)
    (h' : e'.geometricTo T') (hp : e.passiveTo T) (hp' : e'.passiveTo T')
    (hz : e.prefixTo T = e'.prefixTo T') :
    T = T' ∧ ∃ n : ℤ, SamePast (e.addIndex n) e' T := by
  obtain rfl : T = T' :=
    le_antisymm (match_time h h' hz le_rfl).1 (match_time h' h hz.symm le_rfl).1
  have hη : EqOn e.η e'.η (Iic T) := fun s hs => (match_time h h' hz hs).2
  obtain ⟨n, hn⟩ := exists_turns h h' hη hg.1 hg'.1
  refine ⟨rfl, n, fun s hs => (hn s hs).symm, fun s hs => ?_, hη⟩
  have hold : ∀ s t x y, s ≤ t → t ≤ T →
      ((withX e e'.X).oldPoint s t x y ↔ e'.oldPoint s t x y) := fun s t x y hst ht =>
    (oldPoint_shift (e := withX e e'.X) (e' := e') hst fun u hu => hn u (hu.2.trans ht)).symm
  have hq : (withX e e'.X).passiveTo T := by
    refine ⟨fun s t hst ht x y hxy => hp'.1 s t hst ht x y ((hold s t x y hst.le ht).1 hxy),
      fun s t hst ht => ?_⟩
    have hS : {y | ∃ x, (withX e e'.X).oldPoint s t x y} = {y | ∃ x, e'.oldPoint s t x y} := by
      ext y; exact exists_congr fun x => hold s t x y hst.le ht
    intro S hne
    have h1 := hp'.2 s t hst ht (by rwa [← hS])
    exact ⟨by rw [show S = _ from hS]; exact h1.1,
      fun y hy => h1.2 y ((hold s t _ y hst.le ht).1 hy)⟩
  exact passive_unique hg.1 (fun t ht => (h.2.2.2 t ht).1) (fun t ht => (h'.2.2.2 t ht).1) hp hq hs

theorem index_congr {t : ℝ} (h : e.U t = e'.U t) : e.index t = e'.index t := by
  unfold PlaneRay.index; rw [h]

theorem finiteTrace_prefix (h : e.geometricTo T) : (e.prefixTo T).finiteTrace = e.trace T := by
  unfold Curve.finiteTrace
  have h1 : (e.prefixTo T).trace = pt '' e.trace T := by
    rw [prefix_eq_raw h, N15_3G1Cut.trace_ofRaw]
    have h2 := image_raw h (v := 1) (by norm_num)
    have h3 : (Iic (1 : unitInterval)) = univ := eq_univ_of_forall fun x => x.2.2
    rw [h3, image_univ] at h2
    simpa using h2
  rw [h1]
  exact OnePoint.coe_injective.preimage_image _

end IGBlueprint.Lib.N26_1Fin
