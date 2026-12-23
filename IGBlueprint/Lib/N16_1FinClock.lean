import IGBlueprint.Lib.N16_1FinFront
import IGBlueprint.Lib.N4_6TailPrefix
import InteractingSLE.Spec.Supplement.GW1DetUnique
import InteractingSLE.Spec.Supplement.BR4aPathSample

/-!
# Node 16.1: the path of the retargeted driver

`retarget_path`: if the tips of a driver are, through a clock, the recentred tips of another one up to its
visit of `v`, then its path is the image of the initial part of the other path under `z ↦ z/(1+vz)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N16_1Fin

open IGBlueprint InteractingSLE

local notation "I" => unitInterval

/-- The map `z ↦ z/(1+vz)` of the sphere. -/
def mob (v : ℝ) : SphereMap := fun z => exchange (translate (-(v : ℂ)) (exchange z))

theorem continuous_mob (v : ℝ) : Continuous (mob v) :=
  N17_2Rev.continuous_exchange.comp ((N5_2.continuous_translate _).comp N17_2Rev.continuous_exchange)

theorem Nice.raw_tau {a : Stage} (h : Nice a) (t : ℝ≥0) :
    PathMeasurable.raw a (N15_1.tauI t) = pt (a.η t) := by
  rw [PathMeasurable.raw_apply, ite_eq_left (PathMeasurable.good_of_generated h.1)]
  have hr : (N15_1.tauI t : ℝ) / (1 - N15_1.tauI t) = t := by
    have h1 : 0 < 1 + (t : ℝ) := by linarith [t.2]
    show (t : ℝ) / (1 + t) / (1 - t / (1 + t)) = t
    field_simp; ring
  simp only [Stage.fromTime, N15_1.tau_lt_one, ite_true, hr, Real.toNNReal_coe]

theorem Nice.raw_one {a : Stage} (h : Nice a) : PathMeasurable.raw a 1 = pole := by
  rw [PathMeasurable.raw_apply, ite_eq_left (PathMeasurable.good_of_generated h.1)]
  simp [Stage.fromTime, Stage.endPoint, h.2.1]

theorem Nice.raw_zero {a : Stage} (h : Nice a) : PathMeasurable.raw a 0 = pt 0 := by
  have h1 := h.raw_tau 0
  have h0 : N15_1.tauI 0 = 0 := Subtype.ext (by simp [N15_1.tauI])
  rwa [h0, h.trace.1] at h1

theorem Nice.path_eq {a : Stage} (h : Nice a) : a.path = Curve.ofRaw (PathMeasurable.raw a) :=
  PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h.1)

theorem Nice.clock_pos {a : Stage} (h : Nice a) : 0 < Curve.clock (PathMeasurable.raw a) 1 :=
  N15_1.clock_pos_of (by rw [h.raw_zero, h.raw_one]; exact OnePoint.coe_ne_infty 0)

theorem tauI_cases (u : I) : u = 1 ∨ ∃ t, u = N15_1.tauI t := by
  rcases u.2.2.lt_or_eq with h | h
  · obtain ⟨t, ht⟩ := N15_1.tau_surj u.2.1 h
    exact Or.inr ⟨t, Subtype.ext ht.symm⟩
  · exact Or.inl (Subtype.ext h)

/-- The initial part up to the first time of a point. -/
theorem Nice.through_eq {a : Stage} (h : Nice a) {t₀ : ℝ≥0} (hne : ∀ t < t₀, a.η t ≠ a.η t₀) :
    a.path.through {pt (a.η t₀)} =
      Curve.ofRaw (N6_1C.cut.curry (PathMeasurable.raw a, N15_1.tauI t₀)) := by
  rw [N4_6TailPrefix.raw_cut_eq_part h.clock_pos]
  unfold Curve.through
  rw [h.path_eq, N15_1.firstTime_ofRaw h.clock_pos (h.raw_tau t₀)]
  intro u hu
  rcases tauI_cases u with rfl | ⟨t, rfl⟩
  · exact unitInterval.le_one'
  · rw [h.raw_tau] at hu
    refine N15_1.tau_strictMono.monotone (not_lt.1 fun hlt => hne t hlt (OnePoint.coe_injective hu))

/-- **The path of the retargeted driver.** -/
theorem retarget_path {a s : Stage} (ha : Nice a) (hs : Nice s) {v : ℝ} (hv : v ≠ 0) {ℓ : ℝ≥0 → ℝ≥0}
    (hm : StrictMono ℓ)
    (hr : range ℓ = {t : ℝ≥0 | (t : ℝ≥0∞) < firstTipTime infinitySourceChart a.W {(v : ℂ)}})
    (htip : ∀ (r : ℝ≥0) (z : ℂ), ((Chart.id.recenter v).trans infinitySourceChart).tipAt s.W r z ↔
      infinitySourceChart.tipAt a.W (ℓ r) z)
    (hvis : (v : ℂ) ∈ infinitySourceChart.tipSet a.W ⊤) :
    s.path = (a.path.through {realPt (-v⁻¹)}).map (mob v) := by
  obtain ⟨T₀, hT, hγT, hT0, hbef⟩ := Theorem14.BR4aPath.exists_firstTipTime_eq ha.trace ha.2.2.1 ha.2.2.2 hv hvis
  have hγT' : a.η T₀ = ((-v⁻¹ : ℝ) : ℂ) := hγT
  have hbef' : ∀ t < T₀, a.η t ≠ a.η T₀ := fun t ht => by rw [hγT]; exact hbef t ht
  have hr' : range ℓ = Iio T₀ := by rw [hr, hT]; ext t; simp
  have e : realPt (-v⁻¹) = pt (a.η T₀) := by rw [hγT']; rfl
  rw [e, ha.through_eq hbef', hs.path_eq,
    N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) (continuous_mob v).continuousOn]
  set α := N15_1.tauI T₀ with hα
  have hα0 : 0 < (α : ℝ) := by
    show 0 < (T₀ : ℝ) / (1 + T₀)
    have : (0 : ℝ) < T₀ := hT0
    positivity
  have hℓ : ∀ t, ℓ t < T₀ := fun t => by
    have : ℓ t ∈ range ℓ := ⟨t, rfl⟩
    rwa [hr'] at this
  -- the pointwise identity
  have hpt : ∀ r, pt (s.η r) = mob v (pt (a.η (ℓ r))) := by
    intro r
    have h1 : ∀ z : ℂ, (s.η r ≠ 0 ∧ z - v = -(s.η r)⁻¹) ↔ (a.η (ℓ r) ≠ 0 ∧ z = -(a.η (ℓ r))⁻¹) := by
      intro z
      rw [← Theorem14.GW4Leaf.tipAt_infinitySourceChart_iff ha.trace ha.2.2.1 ha.2.2.2, ← htip r z,
        Theorem14.GW1Det.tipAt_recenter_infinity_iff,
        Theorem14.GW4Leaf.tipAt_infinitySourceChart_iff hs.trace hs.2.2.1 hs.2.2.2]
    unfold mob
    by_cases h0 : a.η (ℓ r) = 0
    · have h2 : s.η r = 0 := by
        by_contra hne
        exact ((h1 (-(s.η r)⁻¹ + v)).1 ⟨hne, by ring⟩).1 h0
      rw [h0, h2, N6_3.exchange_zero]
      show pt 0 = exchange pole
      rw [N6_3.exchange_pole]
    · obtain ⟨h2, h3⟩ := (h1 _).2 ⟨h0, rfl⟩
      rw [N6_3.exchange_pt h0]
      show _ = exchange (pt (-(a.η (ℓ r))⁻¹ + -(v : ℂ)))
      rw [← sub_eq_add_neg, h3, N6_3.exchange_pt (neg_ne_zero.2 (inv_ne_zero h2)), inv_neg, inv_inv, neg_neg]
  -- the change of clock
  have hmem : ∀ r, (N15_1.tauI (ℓ r) : ℝ) / α ∈ I := fun r => by
    refine ⟨div_nonneg (N15_1.tauI _).2.1 hα0.le, (div_le_one hα0).2 ?_⟩
    exact Subtype.coe_le_coe.2 (N15_1.tau_strictMono.monotone (hℓ r).le)
  let ψ : I → I := fun u => if h : (u : ℝ) < 1 then ⟨_, hmem (((u : ℝ) / (1 - u)).toNNReal)⟩ else 1
  have hψ1 : ψ 1 = 1 := by simp [ψ]
  have hψt : ∀ t, ψ (N15_1.tauI t) = ⟨_, hmem t⟩ := by
    intro t
    have hr : (N15_1.tauI t : ℝ) / (1 - N15_1.tauI t) = t := by
      have h1 : 0 < 1 + (t : ℝ) := by linarith [t.2]
      show (t : ℝ) / (1 + t) / (1 - t / (1 + t)) = t
      field_simp; ring
    simp only [ψ, N15_1.tau_lt_one, dite_true, hr, Real.toNNReal_coe]
  have hψm : Monotone ψ := by
    intro u w huw
    rcases tauI_cases w with rfl | ⟨t', rfl⟩
    · rw [hψ1]; exact unitInterval.le_one'
    rcases tauI_cases u with rfl | ⟨t, rfl⟩
    · exact absurd (Subtype.coe_le_coe.2 huw) (not_le.2 (N15_1.tau_lt_one t'))
    · rw [hψt, hψt]
      refine Subtype.coe_le_coe.1 (div_le_div_of_nonneg_right ?_ hα0.le)
      exact Subtype.coe_le_coe.2 (N15_1.tau_strictMono.monotone
        (hm.monotone (N15_1.tau_strictMono.le_iff_le.1 huw)))
  have hψs : Function.Surjective ψ := by
    intro w
    rcases w.2.2.lt_or_eq with hw | hw
    · have h1 : (w : ℝ) * α < α := by nlinarith
      obtain ⟨t, ht⟩ := N15_1.tau_surj (mul_nonneg w.2.1 α.2.1) (h1.trans_le α.2.2)
      have h2 : t < T₀ := by
        rw [← N15_1.tau_strictMono.lt_iff_lt]
        exact Subtype.coe_lt_coe.1 (by rw [ht]; exact h1)
      obtain ⟨r, rfl⟩ : t ∈ range ℓ := by rw [hr']; exact h2
      refine ⟨N15_1.tauI r, ?_⟩
      rw [hψt]
      exact Subtype.ext (show (N15_1.tauI (ℓ r) : ℝ) / α = w by rw [ht]; field_simp)
    · exact ⟨1, by rw [hψ1]; exact Subtype.ext hw.symm⟩
  have hψ0 : ψ 0 = 0 := by
    obtain ⟨u, hu⟩ := hψs 0
    exact le_antisymm ((hψm (show (0 : I) ≤ u from u.2.1)).trans_eq hu) (ψ 0).2.1
  refine N6_3.ofRaw_comp_mono (hψm.continuous_of_surjective hψs) hψm hψ0 hψ1 fun u => ?_
  rw [N17_2Chart.comp_apply]
  show _ = mob v (PathMeasurable.raw a (N6_1C.tmul α (ψ u)))
  rcases tauI_cases u with rfl | ⟨r, rfl⟩
  · have h1 : N6_1C.tmul α 1 = α := Subtype.ext (by simp [N6_1C.tmul])
    rw [hψ1, h1, hα, ha.raw_tau, hs.raw_one, hγT']
    unfold mob
    have h2 : (((-v⁻¹ : ℝ)) : ℂ) ≠ 0 := by
      exact_mod_cast neg_ne_zero.2 (inv_ne_zero hv)
    rw [N6_3.exchange_pt h2]
    show _ = exchange (pt (_ + -(v : ℂ)))
    have h3 : -(((-v⁻¹ : ℝ) : ℂ))⁻¹ + -(v : ℂ) = 0 := by
      push_cast; rw [inv_neg, inv_inv]; ring
    rw [h3, N6_3.exchange_zero]
  · have h1 : N6_1C.tmul α (ψ (N15_1.tauI r)) = N15_1.tauI (ℓ r) := by
      rw [hψt]
      exact Subtype.ext (by show (α : ℝ) * (_ / α) = _; field_simp)
    rw [h1, ha.raw_tau, hs.raw_tau, hpt]

end IGBlueprint.Lib.N16_1Fin
