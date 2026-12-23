import IGBlueprint.Lib.N32_2FinAreaScale
import IGBlueprint.Lib.N32_2FinExt
import IGBlueprint.Lib.N50_2FinYSim

/-!
# Node 50.2, step `LowStep`: the contour of two worlds which are similar

`lt_sim`: a similarity `z ↦ a z + b` which carries the rays along carries the order along. `ctr_sim`: it carries the contour along, up to an affine clock.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LowY
open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin IGBlueprint.Lib.N32_2Fin
open IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {k k' : ℝ} {e e' g g' : ℂ → PlaneRay} {S S' : Set ℂ} {u v a b δ : ℂ} {d : ℝ}

/-- The lifts of a turned and dilated ray. -/
theorem line_sim {E G : PlaneRay} (hδ : Complex.exp δ = a) (hE : Nice E) (hG : Nice G) (h : ∀ t, a * G.η t = E.η (t + d)) :
    ∃ n : ℤ, ∀ (m : ℤ) (z : ℂ), (z + δ ∈ upSet (line E (m + n)) ↔ z ∈ upSet (line G m)) ∧
      (z + δ ∈ downSet (line E (m + n)) ↔ z ∈ downSet (line G m)) := by
  obtain ⟨n, hn⟩ := lifts_differ (f := fun t : ℝ => line G 0 t + δ) (g := fun t : ℝ => line E 0 (t + d))
    ((properLine hG 0).cont.add continuous_const) ((properLine hE 0).cont.comp (continuous_id.add continuous_const))
    (fun t => by
      have h1 : Complex.exp (line G 0 t) + 0 = G.η t + 0 := exp_line hG 0 t
      have h2 : Complex.exp (line E 0 (t + d)) + 0 = E.η (t + d) + 0 := exp_line hE 0 (t + d)
      rw [add_zero, add_zero] at h1 h2
      rw [Complex.exp_add, hδ, h1, h2, ← h t, mul_comm]) 0
  refine ⟨n, fun m z => N29_1.sides_translate (properLine hG m) (properLine hE (m + n)) ?_ z⟩
  have h4 : ∀ t, line E (m + n) (t + d) = line G m t + δ := fun t => by
    have h5 := hn t
    have h6 := line_turn E 0 (m + n) (t + d)
    have h7 := line_turn G 0 m t
    rw [zero_add] at h6 h7
    have h8 : turn (m + n) = turn m + turn n := by unfold turn; push_cast; ring
    rw [h6, h7, h8, add_right_comm, h5]; ring
  ext w
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨t - d, rfl⟩, by have := h4 (t - d); rw [sub_add_cancel] at this; exact this.symm⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t + d, h4 t⟩

/-- **A similarity carries the order along.** -/
theorem lt_sim (ha : a ≠ 0) (W : World k e e' S) (W' : World k' g g' S') (hS : ∀ u ∈ S', a * u + b ∈ S)
    (hu : u ∈ S') (hv : v ∈ S') (h : ∀ t, a * (g v).η t = (e (a * v + b)).η (t + d))
    (h' : ∀ t, a * (g' v).η t = (e' (a * v + b)).η (t + d)) : Lt g u v ↔ Lt e (a * u + b) (a * v + b) := by
  by_cases huv : u = v
  · subst huv; exact ⟨fun h => absurd rfl h.1, fun h => absurd rfl h.1⟩
  have hne : a * u + b ≠ a * v + b := fun h => huv (mul_left_cancel₀ ha (add_right_cancel h))
  refine and_congr (iff_of_true huv hne) ?_
  have hδ : Complex.exp (Complex.log a) = a := Complex.exp_log ha
  set δ := Complex.log a
  obtain ⟨m₀, hd⟩ := W'.alt v hv
  obtain ⟨n, hn⟩ := line_sim hδ (W.nL _ (hS v hv)) (W'.nL v hv) h
  obtain ⟨n', hn'⟩ := line_sim hδ (W.nR _ (hS v hv)) (W'.nR v hv) h'
  have hD : Alt (e (a * v + b)) (e' (a * v + b)) (m₀ + n - n') := fun m => by
    have e1 : m + (m₀ + n - n') = m - n' + m₀ + n := by ring
    have e2 : m + 1 = m - n' + 1 + n' := by ring
    obtain ⟨h1, h2⟩ := hd (m - n')
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · have h3 := (hn' (m - n') (z - δ)).2
      rw [sub_add_cancel, sub_add_cancel] at h3
      have h4 := (hn (m - n' + m₀) (z - δ)).2.2 (h1 (h3.1 hz))
      rwa [sub_add_cancel, ← e1] at h4
    · have h3 := (hn (m - n' + m₀) (z - δ)).2
      rw [sub_add_cancel, ← e1] at h3
      have h4 := (hn' (m - n' + 1) (z - δ)).2.2 (h2 (h3.1 hz))
      rwa [sub_add_cancel, ← e2] at h4
  rw [idx_shift_iff W (hS v hv) 0 n, (region W (hS u hu) (hS v hv) hne hD n).1, (region W' hu hv huv hd 0).1,
    show n + 1 - (m₀ + n - n') = 0 + 1 - m₀ + n' by ring]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, h3⟩
    refine ⟨x + δ, ⟨?_, (hn' _ x).2.2 h2⟩, ?_⟩
    · have := (hn 0 x).1.2 h1; rwa [zero_add] at this
    · rw [← h3, Complex.exp_add, hδ]; ring
  · rintro ⟨x, ⟨h1, h2⟩, h3⟩
    have e3 : x = x - δ + δ := (sub_add_cancel _ _).symm
    refine ⟨x - δ, ⟨(hn 0 _).1.1 ?_, (hn' _ _).2.1 ?_⟩, ?_⟩
    · rwa [zero_add, ← e3]
    · rwa [← e3]
    · refine mul_left_cancel₀ ha (add_right_cancel (b := b) ?_)
      rw [← h3, mul_add, add_assoc, Complex.exp_sub, hδ]
      field_simp

theorem vol_mul (a : ℂ) (B : Set ℂ) : volume ((fun z : ℂ => a * z) '' B) = ENNReal.ofReal (‖a‖ ^ 2) * volume B := by
  by_cases ha : a = 0
  · subst ha
    have h1 : (fun z : ℂ => (0 : ℂ) * z) '' B ⊆ {0} := by rintro _ ⟨z, -, rfl⟩; simp
    rw [measure_mono_null h1 (measure_singleton _)]; simp
  have hd : 0 < ‖a‖ := norm_pos_iff.2 ha
  have e1 : (fun z : ℂ => a * z) '' B = (fun z : ℂ => (‖a‖ : ℝ) • z) '' (tn a.arg '' B) := by
    rw [image_image]
    refine image_congr fun z _ => ?_
    rw [tn_apply, Complex.real_smul, ← mul_assoc, show (‖a‖ : ℂ) * cis a.arg = a from Complex.norm_mul_exp_arg_mul_I a]
  have e2 : volume (tn a.arg '' B) = volume B := by
    have h1 : MeasurePreserving (tn a.arg).symm (volume : Measure ℂ) volume := (tn a.arg).symm.measurePreserving
    have h2 := h1.measure_preimage_emb (tn a.arg).symm.toHomeomorph.measurableEmbedding B
    rw [← h2]
    congr 1
    exact (tn a.arg).toEquiv.image_eq_preimage_symm B
  rw [e1, image_smul, Measure.addHaar_smul, Complex.finrank_real_complex, e2, abs_of_nonneg (by positivity)]

/-- **A similarity carries the contour along.** -/
theorem ctr_sim (ha : a ≠ 0) (W : World k e e' S) (W' : World k' g g' S') {c c' : Contour} {T T' : ℂ → ℝ} (F : Full e e' S c T) (F' : Full g g' S' c' T')
    {z : ℕ → ℂ} (hz : Function.Injective z) (hr : range z = S') (hS : (fun x => a * x + b) '' S' = S)
    (h : ∀ v ∈ S', ∀ t, a * (g v).η t = (e (a * v + b)).η (t + d)) (h' : ∀ v ∈ S', ∀ t, a * (g' v).η t = (e' (a * v + b)).η (t + d)) :
    ∃ τ : ℝ, ∀ t, a * c'.η t + b = c.η (‖a‖ ^ 2 * t + τ) := by
  have hm : ∀ i, z i ∈ S' := fun i => hr ▸ mem_range_self i
  have hmS : ∀ x ∈ S', a * x + b ∈ S := fun x hx => hS ▸ mem_image_of_mem _ hx
  have hp : 0 < ‖a‖ ^ 2 := by have := norm_pos_iff.2 ha; positivity
  have ord : ∀ {c : Contour} {T : ℂ → ℝ} {S : Set ℂ} {e e' : ℂ → PlaneRay} (_ : Full e e' S c T) {z : ℕ → ℂ} (_ : Function.Injective z) (_ : range z = S),
      c.ordered z fun i j => Lt e (z i) (z j) := fun {c T S e e'} F {z} hz hr => by
    have hm : ∀ i, z i ∈ S := fun i => hr ▸ mem_range_self i
    refine ⟨F.thru.cont, fun i => T (z i), ?_, fun i j hij => hz ?_, fun i j => F.thru.lt _ (hm i) _ (hm j), fun i => F.thru.val _ (hm i)⟩
    · have : range (fun i => T (z i)) = T '' S := by rw [← hr, ← range_comp]; rfl
      show Dense _
      rw [this]; exact F.thru.dense
    · rw [← F.thru.val _ (hm i), ← F.thru.val _ (hm j)]; exact congrArg c.η hij
  have o' := ord F' hz hr
  have U := extStep c' z _ F'.area.2.2 o'
  -- the contour of the first world in the coordinates of the second one
  let c₁ : Contour := ⟨fun t => a⁻¹ * (c.η (‖a‖ ^ 2 * t) - b)⟩
  have h1 : c₁.ordered z fun i j => Lt g (z i) (z j) := by
    refine ⟨continuous_const.mul ((F.thru.cont.comp (continuous_const.mul continuous_id)).sub continuous_const), fun i => (‖a‖ ^ 2)⁻¹ * T (a * z i + b), ?_, ?_, ?_, ?_⟩
    · have h2 : range (fun i => (‖a‖ ^ 2)⁻¹ * T (a * z i + b)) = (Homeomorph.mulLeft₀ (‖a‖ ^ 2)⁻¹ (inv_ne_zero hp.ne')) '' (T '' S) := by
        rw [← hS, ← hr, ← range_comp, ← range_comp, ← range_comp]; rfl
      show Dense _
      rw [h2]
      exact (Homeomorph.mulLeft₀ (‖a‖ ^ 2)⁻¹ (inv_ne_zero hp.ne')).surjective.denseRange.dense_image (Homeomorph.mulLeft₀ (‖a‖ ^ 2)⁻¹ (inv_ne_zero hp.ne')).continuous F.thru.dense
    · intro i j hij
      have h3 : T (a * z i + b) = T (a * z j + b) := mul_left_cancel₀ (inv_ne_zero hp.ne') hij
      have h4 : a * z i + b = a * z j + b := by rw [← F.thru.val _ (hmS _ (hm i)), ← F.thru.val _ (hmS _ (hm j)), h3]
      exact hz (mul_left_cancel₀ ha (add_right_cancel h4))
    · intro i j
      show Lt g (z i) (z j) ↔ (‖a‖ ^ 2)⁻¹ * T (a * z i + b) < (‖a‖ ^ 2)⁻¹ * T (a * z j + b)
      rw [lt_sim ha W W' hmS (hm i) (hm j) (h _ (hm j)) (h' _ (hm j)), F.thru.lt _ (hmS _ (hm i)) _ (hmS _ (hm j))]
      exact (mul_lt_mul_iff_of_pos_left (inv_pos.2 hp)).symm
    · intro i
      show a⁻¹ * (c.η (‖a‖ ^ 2 * ((‖a‖ ^ 2)⁻¹ * T (a * z i + b))) - b) = z i
      rw [mul_inv_cancel_left₀ hp.ne', F.thru.val _ (hmS _ (hm i)), add_sub_cancel_right, inv_mul_cancel_left₀ ha]
  have h2 : c₁.areaTime := fun s t hst => by
    have e1 : c₁.interval s t = (fun x : ℂ => a⁻¹ * x) '' ((fun x : ℂ => x + -b) '' c.interval (‖a‖ ^ 2 * s) (‖a‖ ^ 2 * t)) := by
      ext x
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨_, ⟨_, ⟨‖a‖ ^ 2 * r, ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩
        have e4 : ‖a‖ ^ 2 * ((‖a‖ ^ 2)⁻¹ * r) = r := mul_inv_cancel_left₀ hp.ne' r
        refine ⟨(‖a‖ ^ 2)⁻¹ * r, ⟨?_, ?_⟩, ?_⟩
        · refine le_of_mul_le_mul_left ?_ hp; rw [e4]; exact hr.1
        · refine le_of_mul_le_mul_left ?_ hp; rw [e4]; exact hr.2
        · show a⁻¹ * (c.η (‖a‖ ^ 2 * ((‖a‖ ^ 2)⁻¹ * r)) - b) = _
          rw [e4]; rfl
    have e2 : volume ((fun x : ℂ => x + -b) '' c.interval (‖a‖ ^ 2 * s) (‖a‖ ^ 2 * t)) = volume (c.interval (‖a‖ ^ 2 * s) (‖a‖ ^ 2 * t)) := by
      rw [image_add_right]; exact measure_preimage_add_right _ _ _
    rw [e1, vol_mul, e2, F.area.2.2 _ _ (by nlinarith), ← ENNReal.ofReal_mul (by positivity), norm_inv]
    congr 1
    have := hp.ne'
    field_simp
  obtain ⟨τ, hτ⟩ := (U.2.2 c₁ h1).2 h2
  refine ⟨-(‖a‖ ^ 2 * τ), fun t => ?_⟩
  have h3 : a⁻¹ * (c.η (‖a‖ ^ 2 * (t - τ)) - b) = c'.η t := by
    have := hτ (t - τ); rw [sub_add_cancel] at this; exact this
  rw [← h3, mul_inv_cancel_left₀ ha, sub_add_cancel]
  congr 1; ring

end IGBlueprint.Lib.N50_2Fin.LowY
