import IGBlueprint.Lib.N63_1FinShr

/-!
# Node 63.1: the map of the common disk to the outer coordinate

`com_spec`: the map `common d` is the outer coordinate of the chart `outD d`. `com_inc`: it is injective in the open half-plane. `com_off`: on the
fresh shores it is not in the open half-plane. `shr_of`: it has the properties `Shr`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_inj realPt_not_half closed_cases)
open IGBlueprint.Lib.N50_2Fin (Site)
open IGBlueprint.Host (driver toV)
open IGBlueprint.Host (cut)

variable {d : Host} {s : Side} {Φ : SphereMap}

/-- **A map which is off the open half-plane on the fresh shores is real there.** -/
theorem shr_of_off {e : Side → ℝ} (he : Dep e) (h : Inc Φ) (h0 : Φ pole = pole) (off : ∀ s, ∀ p ∈ fr e s, Φ p ∉ half)
    (nz : ∀ s, ∀ p ∈ fr e s, Φ p ≠ pt 0) : Shr Φ e := by
  refine ⟨h, h0, fun s p hp => ?_, nz⟩
  obtain ⟨x, rfl⟩ : ∃ x, realPt x = p := by
    by_cases hs : ft e s = pole
    · unfold fr at hp
      rw [ite_eq_left hs] at hp
      exact absurd hp (notMem_empty _)
    · rw [fr_eq he hs] at hp
      exact ⟨_, hp.choose_spec.2⟩
  obtain ⟨hs, hx⟩ := (fr_iff he).1 hp
  -- the map followed by the exchange of the two ends
  have hΨ : Inc (exchange ∘ Φ) := by
    refine ⟨N17_2Rev.continuous_exchange.comp_continuousOn h.cont, fun q hq => exch_up (h.up hq), fun q hq q' hq' e1 => ?_, ?_⟩
    · refine h.inj hq hq' ?_
      have := congrArg exchange e1
      simpa only [Function.comp_apply, exch_exch] using this
    · have h1 : ∀ z ∈ H, localCoord Φ z ≠ 0 ∧ localCoord (exchange ∘ Φ) z = -(localCoord Φ z)⁻¹ := fun z hz => by
        obtain ⟨w, hw, e1⟩ := h.up (show pt z ∈ half from ⟨z, hz, rfl⟩)
        have hw0 : w ≠ 0 := N43_5Fin.ne_zero_of_H hw
        have e2 : localCoord Φ z = w := by show value (Φ (pt z)) = w; rw [← e1]; rfl
        refine ⟨e2 ▸ hw0, ?_⟩
        show value (exchange (Φ (pt z))) = _
        rw [e2, ← e1, N6_3.exchange_pt hw0]; rfl
      exact ((h.diff.inv fun z hz => (h1 z hz).1).neg).congr fun z hz => (h1 z hz).2
  have hreal : ∀ y ∈ {y : ℝ | s.sign * pos e s < s.sign * y}, (exchange ∘ Φ) (realPt y) ∈ range realPt := fun y hy => by
    have hyf := (fr_iff he).2 ⟨hs, hy⟩
    show exchange (Φ (realPt y)) ∈ _
    rcases closed_cases (h.maps (realPt_mem y)) with h1 | h1 | ⟨v, h1⟩
    · exact absurd h1 (off s _ hyf)
    · rw [h1]; exact ⟨0, by rw [N7_3Fin.realPt_zero]; exact N17_2Ends.exchange_pole.symm⟩
    · have hv : v ≠ 0 := fun h2 => nz s _ hyf (by rw [h1, h2]; exact N7_3Fin.realPt_zero)
      rw [h1, N9_4Fin.exch_real hv]; exact ⟨_, rfl⟩
  have hm := hΨ.mono (set_open _) (set_ord (s := s) _) hreal
  have hval : ∀ y ∈ {y : ℝ | s.sign * pos e s < s.sign * y}, (exchange ∘ Φ) (realPt y) = realPt (cor (exchange ∘ Φ) y) := fun y hy => by
    obtain ⟨v, hv⟩ := hreal y hy
    unfold cor
    rw [← hv]; rfl
  rcases closed_cases (h.maps (realPt_mem x)) with h1 | h1 | ⟨v, h1⟩
  · exact absurd h1 (off s _ hp)
  · exfalso
    have hss : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
    have hcx : cor (exchange ∘ Φ) x = 0 := by
      show (value (exchange (Φ (realPt x)))).re = 0
      rw [h1, N17_2Ends.exchange_pole]; rfl
    -- beyond this point the map is bounded away from the origin
    have hmem : ∀ t : ℝ, s.sign * x ≤ t → s.sign * t ∈ {y : ℝ | s.sign * pos e s < s.sign * y} := fun t ht => by
      show _ < s.sign * (s.sign * t)
      rw [← mul_assoc, hss, one_mul]; exact hx.trans_le ht
    have hinc : ∀ a b, s.sign * x ≤ a → a < b → s.sign * cor (exchange ∘ Φ) (s.sign * a) < s.sign * cor (exchange ∘ Φ) (s.sign * b) := by
      intro a b ha hab
      have m1 := hmem a ha
      have m2 := hmem b (ha.trans hab.le)
      cases s
      · have h2 := hm m2 m1 (by show (-1:ℝ) * b < (-1) * a; linarith)
        have h2' : cor (exchange ∘ Φ) ((-1) * b) < cor (exchange ∘ Φ) ((-1) * a) := h2
        show (-1 : ℝ) * cor (exchange ∘ Φ) ((-1) * a) < (-1) * cor (exchange ∘ Φ) ((-1) * b)
        linarith
      · have h2 := hm m1 m2 (by show (1:ℝ) * a < 1 * b; linarith)
        have h2' : cor (exchange ∘ Φ) (1 * a) < cor (exchange ∘ Φ) (1 * b) := h2
        show (1 : ℝ) * cor (exchange ∘ Φ) (1 * a) < 1 * cor (exchange ∘ Φ) (1 * b)
        linarith
    have h2 : Tendsto (fun t : ℝ => cor (exchange ∘ Φ) (s.sign * t)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun t : ℝ => realPt (s.sign * t)) atTop (𝓝[closure half] pole) :=
        tendsto_nhdsWithin_iff.2 ⟨N12_1Fin.real_far s, Eventually.of_forall fun t => realPt_mem _⟩
      have h4 := (hΨ.cont _ N17_2Chart.pole_mem).tendsto.comp h3
      have h5 : (exchange ∘ Φ) pole = pt 0 := by show exchange (Φ pole) = _; rw [h0, N17_2Ends.exchange_pole]
      rw [h5] at h4
      have h6 := (N4_5.continuousAt_value (OnePoint.coe_ne_infty (0 : ℂ))).tendsto.comp h4
      exact (Complex.continuous_re.tendsto _).comp h6
    set c := s.sign * cor (exchange ∘ Φ) (s.sign * (s.sign * x + 1)) with hc
    have hc0 : 0 < c := by
      have h3 := hinc (s.sign * x) (s.sign * x + 1) le_rfl (by linarith)
      rwa [← mul_assoc, hss, one_mul, hcx, mul_zero] at h3
    have h3 : Tendsto (fun t : ℝ => s.sign * cor (exchange ∘ Φ) (s.sign * t)) atTop (𝓝 (s.sign * 0)) := h2.const_mul _
    rw [mul_zero] at h3
    obtain ⟨t, ht1, ht2⟩ := ((h3.eventually (gt_mem_nhds hc0)).and (eventually_gt_atTop (s.sign * x + 1))).exists
    exact absurd (hinc _ t (by linarith) ht2) (not_lt.2 ht1.le)
  · exact ⟨v, h1.symm⟩

end IGBlueprint.Lib.N63_1Fin
