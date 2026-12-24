import IGBlueprint.Lib.N78_LshFinLft
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N22_1CurveParts

/-!
# `LiftShift` of 78.1: two lifts of one curve have a common clock

`Banks.no_const`: the image of a simple lift is constant on no interval. `common`: two paths with the same curve, both constant on no
interval, are the same path up to a change of clock. `inner`: the values of the first path inside are values of the second one inside.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_LshFin

/-- Constant on no interval. -/
def Moves {E : Type} (F : ℝ → E) : Prop := ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → ¬ ∀ r ∈ Icc s t, F r = F s

section
variable {E : Type} {g : ℂ → E} {S : ℝ → E} {μ : ℝ → ℝ} {T d f M : ℝ}

theorem Banks.no_const (H : Banks g S μ T d f M) {u : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 1)) (hi : InjOn u (Icc 0 1))
    (hr : ∀ t ∈ Ico (0:ℝ) 1, (u t).re ∈ Ico 0 M) : Moves (fun t => g (u t)) := by
  intro s t hs hst ht hc
  obtain ⟨t', h1, h2⟩ := exists_between hst
  have sub : Icc s t' ⊆ Icc (0:ℝ) 1 := fun r hr => ⟨hs.trans hr.1, hr.2.trans (h2.le.trans ht)⟩
  have hR : ∀ r ∈ Icc s t', (u r).re ∈ Ico 0 M := fun r hr' => hr r ⟨hs.trans hr'.1, hr'.2.trans_lt (h2.trans_le ht)⟩
  have hC : ∀ r ∈ Icc s t', ∀ r' ∈ Icc s t', g (u r) = g (u r') := fun r hr r' hr' =>
    (hc r ⟨hr.1, hr.2.trans h2.le⟩).trans (hc r' ⟨hr'.1, hr'.2.trans h2.le⟩).symm
  have ms : s ∈ Icc s t' := ⟨le_rfl, h1.le⟩
  have mt : t' ∈ Icc s t' := ⟨h1.le, le_rfl⟩
  have him : ContinuousOn (fun r => (u r).im) (Icc s t') := Complex.continuous_im.comp_continuousOn (hu.mono sub)
  have ho : ((fun r => (u r).im) '' Icc s t').OrdConnected := (isPreconnected_Icc.image _ him).ordConnected
  by_cases hin : ∃ r ∈ Icc s t', 0 < (u r).re
  · obtain ⟨r, hrm, hp⟩ := hin
    have key : ∀ r' ∈ Icc s t', ∃ n : ℤ, u r' = u r + (n * T : ℝ) * Complex.I := fun r' hr' =>
      H.inside _ _ hp (hR r hrm).2 (hR r' hr').1 (hR r' hr').2 (hC r hrm r' hr')
    -- the image is countable and has more than one point
    have cnt : (Icc s t').Countable := by
      refine MapsTo.countable_of_injOn (f := u) (t := range fun n : ℤ => u r + (n * T : ℝ) * Complex.I) (fun r' hr' => ?_) (hi.mono sub)
        (countable_range _)
      obtain ⟨n, hn⟩ := key r' hr'
      exact ⟨n, hn.symm⟩
    exact Cardinal.Real.Icc_countable_iff.not.2 (not_le.2 h1) cnt
  · push Not at hin
    have h0 : ∀ r ∈ Icc s t', u r = ((u r).im : ℂ) * Complex.I := fun r hr' => by
      apply Complex.ext <;> simp [le_antisymm (hin r hr') (hR r hr').1]
    have harc : ∀ a ∈ Icc s t', ∀ b ∈ Icc s t', (u a).im < (u b).im → False := fun a ha b hb hab => by
      refine H.arc _ _ hab fun w hw => ?_
      obtain ⟨r, hr', rfl⟩ := ho.out ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hw
      rw [← h0 r hr', ← h0 a ha]
      exact hC r hr' a ha
    rcases lt_trichotomy (u s).im (u t').im with h | h | h
    · exact harc s ms t' mt h
    · exact h1.ne (hi (sub ms) (sub mt) (by rw [h0 s ms, h0 t' mt, h]))
    · exact harc t' mt s ms h
end

variable {F G : ℝ → Sph}

theorem clock_strict (hF : ContinuousOn F (Icc 0 1)) (hm : Moves F) : ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc 0 1) ∧
    MapsTo φ (Icc 0 1) (Icc 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ (∀ t ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) 1, φ s = t) ∧
    ∀ s ∈ Icc (0:ℝ) 1, (Curve.ofFun F).run (φ s) = F s := by
  obtain ⟨φ, h1, -, h3, h4, h5, h6, h7⟩ := N11_1FinFin.clock_exists (F := F) hF
  refine ⟨φ, fun s hs t ht hst => lt_of_le_of_ne (h1 hs ht hst.le) fun e => ?_, h3, h4, h5, h6, h7⟩
  refine hm s t hs.1 hst ht.2 fun r hr => ?_
  have hrI : r ∈ Icc (0:ℝ) 1 := ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
  have : φ r = φ s := le_antisymm (e ▸ h1 hrI ht hr.2) (h1 hs hrI hr.1)
  rw [← h7 r hrI, ← h7 s hs, this]

/-- The values inside are values inside. -/
theorem inner (hF : ContinuousOn F (Icc 0 1)) (hG : ContinuousOn G (Icc 0 1)) (hm : Moves F) (e : Curve.ofFun F = Curve.ofFun G) :
    ∀ t ∈ Ioo (0:ℝ) 1, ∃ s ∈ Ioo (0:ℝ) 1, F t = G s := by
  obtain ⟨φ, h1, h2, h3, h4, -, h6⟩ := clock_strict hF hm
  obtain ⟨ψ, -, -, k3, k4, k5, k6, k7⟩ := N11_1FinFin.clock_exists (F := G) hG
  intro t ht
  have hI := Ioo_subset_Icc_self ht
  obtain ⟨s, hs, hst⟩ := k6 _ (h2 hI)
  have a : 0 < φ t := h3 ▸ h1 ⟨le_rfl, zero_le_one⟩ hI ht.1
  have b : φ t < 1 := h4 ▸ h1 hI ⟨zero_le_one, le_rfl⟩ ht.2
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun h => ?_, lt_of_le_of_ne hs.2 fun h => ?_⟩, ?_⟩
  · rw [← h, k4] at hst; exact a.ne hst
  · rw [h, k5] at hst; exact b.ne' hst
  · rw [← h6 t hI, ← k7 s hs, hst, e]

/-- A change of clock between two paths with the same curve. -/
theorem common (hF : ContinuousOn F (Icc 0 1)) (hG : ContinuousOn G (Icc 0 1)) (hm : Moves F) (hm' : Moves G)
    (e : Curve.ofFun F = Curve.ofFun G) :
    ∃ θ : ℝ → ℝ, StrictMonoOn θ (Icc 0 1) ∧ ContinuousOn θ (Icc 0 1) ∧ MapsTo θ (Icc 0 1) (Icc 0 1) ∧ θ 0 = 0 ∧ θ 1 = 1 ∧
      ∀ t ∈ Icc (0:ℝ) 1, F t = G (θ t) := by
  obtain ⟨φ, h1, h2, h3, h4, h5, h6⟩ := clock_strict hF hm
  obtain ⟨ψ, k1, k2, k3, k4, k5, k6⟩ := clock_strict hG hm'
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  choose! θ hθ hθe using fun t (ht : t ∈ Icc (0:ℝ) 1) => k5 _ (h2 ht)
  have sm : StrictMonoOn θ (Icc 0 1) := fun s hs t ht hst =>
    (k1.lt_iff_lt (hθ s hs) (hθ t ht)).1 (by rw [hθe s hs, hθe t ht]; exact h1 hs ht hst)
  have sj : SurjOn θ (Icc 0 1) (Icc 0 1) := fun r hr => by
    obtain ⟨t, ht, h⟩ := h5 _ (k2 hr)
    exact ⟨t, ht, k1.injOn (hθ t ht) hr (by rw [hθe t ht, h])⟩
  refine ⟨θ, sm, ?_, hθ, k1.injOn (hθ 0 m0) m0 (by rw [hθe 0 m0, h3, k3]), k1.injOn (hθ 1 m1) m1 (by rw [hθe 1 m1, h4, k4]),
    fun t ht => by rw [← h6 t ht, ← k6 _ (hθ t ht), hθe t ht, e]⟩
  let Θ : Icc (0:ℝ) 1 → Icc (0:ℝ) 1 := fun t => ⟨θ t, hθ t t.2⟩
  have hΘ : Continuous Θ := by
    refine Monotone.continuous_of_surjective (fun s t hst => sm.monotoneOn s.2 t.2 hst) fun r => ?_
    obtain ⟨t, ht, h⟩ := sj r.2
    exact ⟨⟨t, ht⟩, Subtype.ext h⟩
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hΘ)

/-- **Two lifts of one curve.** -/
theorem Banks.pair {g : ℂ → Sph} {S : ℝ → Sph} {μ : ℝ → ℝ} {T d f M : ℝ} (H : Banks g S μ T d f M) {u v : ℝ → ℂ}
    (hu : ContinuousOn u (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1)) (hi : InjOn u (Icc 0 1)) (hi' : InjOn v (Icc 0 1))
    (hr : ∀ t ∈ Ico (0:ℝ) 1, (u t).re ∈ Ico 0 M) (hr' : ∀ t ∈ Ico (0:ℝ) 1, (v t).re ∈ Ico 0 M)
    (cu : ContinuousOn (fun t => g (u t)) (Icc 0 1)) (cv : ContinuousOn (fun t => g (v t)) (Icc 0 1))
    (cG : ContinuousOn G (Icc 0 1)) (eu : Curve.ofFun (fun t => g (u t)) = Curve.ofFun G) (ev : Curve.ofFun (fun t => g (v t)) = Curve.ofFun G)
    (h0 : ∀ s ∈ Ioo (0:ℝ) 1, G s ≠ S 0) (h1 : ∀ t ∈ Ioo (0:ℝ) 1, ∀ m : ℤ, u t ≠ (d + m * T : ℝ) * Complex.I) (hend : 0 < (u 1).re) {k : ℤ}
    (hst : v 0 = u 0 + (k * T : ℝ) * Complex.I) :
    ∃ θ : ℝ → ℝ, MonotoneOn θ (Icc 0 1) ∧ ContinuousOn θ (Icc 0 1) ∧ MapsTo θ (Icc 0 1) (Icc 0 1) ∧ θ 0 = 0 ∧ θ 1 = 1 ∧
      ∀ t ∈ Icc (0:ℝ) 1, v (θ t) = u t + (k * T : ℝ) * Complex.I := by
  have mu := H.no_const hu hi hr
  obtain ⟨θ, a1, a2, a3, a4, a5, a6⟩ := common cu cv mu (H.no_const hv hi' hr') (eu.trans ev.symm)
  have inn := inner cu cG mu eu
  refine ⟨θ, a1.monotoneOn, a2, a3, a4, a5, ?_⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine H.lifts (b := u) (b' := fun t => v (θ t)) hu (hv.comp a2 a3) hi (hi'.comp a1.injOn a3) hr (fun t ht => ?_)
    (fun t ht => a6 t (Ico_subset_Icc_self ht)) (fun t ht => ?_) h1 hend (by show v (θ 0) = _; rw [a4, hst])
  · exact hr' _ ⟨(a3 (Ico_subset_Icc_self ht)).1, a5 ▸ a1 (Ico_subset_Icc_self ht) m1 ht.2⟩
  · obtain ⟨s, hs, h⟩ := inn t ht
    rw [h]; exact h0 s hs

end IGBlueprint.Lib.N78_LshFin
