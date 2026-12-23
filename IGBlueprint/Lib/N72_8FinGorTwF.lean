import IGBlueprint.Lib.N72_8FinGorDefs
import IGBlueprint.Lib.N59_1FinLeg
import IGBlueprint.Lib.N59_1FinHul
import IGBlueprint.Lib.N42_1FinOrder

/-!
# Node 72.8, `TwinStep`: a restart of one walk

`side_of`: a walk `A` with a `Look` restarts at the time `u` close to `o` as the piece `[0, s₁]` of the path `c` of a sample. Then `c` has a clock `ω` with the times of `A`, from
`u` until some time after `o`; and the part of `c` until the time `τ` of `o` is in a full compact set close to the tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Tip seen Param leg leg_fill fix_pole zone)
open IGBlueprint.Lib.N62_8Fin (Sample)
open QuantumZipper (Hbar)

/-- The stem is the point `0`. -/
theorem stem_zero {ζ : ℂ} (h : pt ζ ∈ stem0.trace) : ζ = 0 := by
  obtain ⟨s, hs, h2⟩ := h
  rw [N42_1Fin.const_run _ s hs] at h2
  exact OnePoint.coe_injective h2.symm

/-- **The clock of a simple initial part.** -/
theorem part_clock {c : Curve} {s₁ : ℝ} (hs : s₁ ∈ Ioc (0 : ℝ) 1) (hd : (c.part 0 s₁).Simple) : ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 s₁) ∧ StrictMonoOn φ (Icc 0 s₁) ∧ φ 0 = 0 ∧
    φ s₁ = 1 ∧ ∀ s ∈ Icc 0 s₁, (c.part 0 s₁).run (φ s) = c.run s := by
  set γ : ℝ → Sph := fun s => c.run (0 + (s₁ - 0) * s) with hγ
  have hγc : ContinuousOn γ unitInterval := ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  have e : c.part 0 s₁ = Curve.ofFun γ := rfl
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have r0 : (c.part 0 s₁).run 0 = c.run 0 := N47_3Fin.run_part_zero c 0 s₁
  have r1 : (c.part 0 s₁).run 1 = c.run s₁ := N47_3Fin.run_part_one c 0 s₁
  have hne : c.run 0 ≠ c.run s₁ := fun h => zero_ne_one (hd i0 i1 (r0.trans (h.trans r1.symm)))
  obtain ⟨φ, hφ⟩ := N43_4Fin.exists_clock hγc ⟨0, i0, 1, i1, by simpa [hγ] using hne⟩
  rw [← e] at hφ
  have run : ∀ s ∈ Icc 0 s₁, (c.part 0 s₁).run (φ (s / s₁)) = c.run s := fun s h => by
    rw [hφ.run _ ⟨div_nonneg h.1 hs.1.le, (div_le_one hs.1).2 h.2⟩]
    show c.run (0 + (s₁ - 0) * (s / s₁)) = _
    rw [zero_add, sub_zero, mul_div_cancel₀ _ hs.1.ne']
  have mon : ∀ s s', s ≤ s' → φ (s / s₁) ≤ φ (s' / s₁) := fun s s' h => hφ.mono (div_le_div_of_nonneg_right h hs.1.le)
  refine ⟨fun s => φ (s / s₁), (hφ.cont.comp (by fun_prop)).continuousOn, fun s h s' h' hss => lt_of_le_of_ne (mon s s' hss.le) fun he => hne ?_,
    by show φ (0 / s₁) = 0; rw [zero_div, hφ.zero], by show φ (s₁ / s₁) = 1; rw [div_self hs.1.ne', hφ.one], run⟩
  have h1 : ∀ x ∈ Icc s s', c.run x = c.run s := fun x hx => by
    have hx' : x ∈ Icc 0 s₁ := ⟨h.1.trans hx.1, hx.2.trans h'.2⟩
    rw [← run x hx', ← run s h, le_antisymm ((mon x s' hx.2).trans he.symm.le) (mon s x hx.1)]
  exact (N47_2Fin.no_rest c ⟨h.1, h.2.trans hs.2⟩ ⟨h'.1, h'.2.trans hs.2⟩ hss h1 s₁ ⟨hs.1.le, hs.2⟩).symm

variable {C : Set Sample} {k θ : ℝ} {ht : ℝ → ℝ} {W : Window} {g : Fld W} {X : Curve} {σ : Side} {t z : ℝ}
  {A : Curve} {b : Steps} {G : HField} {φ : ℂ → ℂ} {a : ℂ → ℝ} {o y ρ ε : ℝ} {κ : ℝ → ℝ}

/-- **A restart of one walk.** -/
theorem side_of (L : Look C k θ ht g X σ t z A b G φ a o y ρ ε κ) {u q s₁ w₀ : ℝ} {f : ℂ → ℂ} {ϑ : ℂ → ℝ} {c : Curve} {F : SphereMap} (hu : u ∈ Icc (o - ε) o) (hq : q ∈ Ioc o 1)
    (tA : Tip 0 σ (seen stem0 A u) w₀ f ϑ) (sA : c.start = pt 0) (trA : c.trace ⊆ closure half) (FA : ∀ z ∈ Hbar, F (pt z) = pt (f z)) (cA : ContinuousOn F (closure half))
    (iA : InjOn F c.trace) (hs₁ : s₁ ∈ Ioc (0 : ℝ) 1) (pA : (c.part 0 s₁).map F = A.part u q) :
    ∃ (ω : ℝ → ℝ) (τ B : ℝ), 0 ≤ τ ∧ τ < B ∧ B ≤ 1 ∧ ContinuousOn ω (Icc 0 B) ∧ StrictMonoOn ω (Icc 0 B) ∧ ω 0 = u ∧ ω τ = o ∧ (∀ s ∈ Icc 0 B, ω s ∈ Icc u (o + ε)) ∧
      A.run u = pt w₀ ∧ (∀ s ∈ Icc 0 B, ∃ ζ ∈ Hbar, c.run s = pt ζ ∧ f ζ ∈ ball (y : ℂ) ρ ∧ pt (f ζ) = A.run (ω s)) ∧
      ∀ r', (∀ s ∈ Icc u o, ∃ ζ ∈ ball (y : ℂ) r', A.run s = pt ζ) → (∀ v : ℝ, (v : ℂ) ∈ ball (y : ℂ) r' → 0 < σ.sign * v) →
        ∃ K : Set ℂ, IsCompact K ∧ IsPreconnected K ∧ (0 : ℂ) ∈ K ∧ IsPreconnected Kᶜ ∧ MapsTo conj K K ∧ (∀ s ∈ Icc 0 τ, ∀ ζ, c.run s = pt ζ → ζ ∈ K) ∧
          K ⊆ zone f y r' ∧ ∀ v : ℝ, (v : ℂ) ∈ K → v = 0 ∨ v ∈ σ.ray := by
  have ht0 : 0 < o - ε := (L.time ⟨le_rfl, by linarith [L.tpos]⟩).1
  have hu0 : 0 ≤ u := ht0.le.trans hu.1
  have hin : ∀ s ∈ Icc (o - ε) (o + ε), ∃ ζ ∈ ball (y : ℂ) ρ, A.run s = pt ζ := fun s hs => by
    obtain ⟨w, hw, h1, -⟩ := L.run s hs
    exact ⟨w, hw, h1⟩
  have hsub : (c.part 0 s₁).trace ⊆ c.trace := by
    rw [N15_1.trace_part c le_rfl hs₁.1.le hs₁.2]
    exact image_mono (Icc_subset_Icc le_rfl hs₁.2)
  have sd : (c.part 0 s₁).start = pt 0 := (N47_3Fin.run_part_zero c 0 s₁).trans sA
  obtain ⟨φ₁, τ₁, S₁, -, P₁, hτ₁, hφ₁, hx₁, L₁⟩ := leg L.simple hu0 hu.2 hq.1 hq.2 (fun s hs => hin s ⟨hu.1.trans hs.1, by linarith [hs.2, L.tpos]⟩) tA sd (hsub.trans trA) FA cA
    (iA.mono hsub) pA
  obtain ⟨χ, c1, c2, c3, c4, c5⟩ := part_clock hs₁ S₁
  have s0 : (0 : ℝ) ∈ Icc 0 s₁ := ⟨le_rfl, hs₁.1.le⟩
  have s1 : s₁ ∈ Icc 0 s₁ := ⟨hs₁.1.le, le_rfl⟩
  have χs : ∀ p ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc 0 s₁, χ s = p := fun p hp => intermediate_value_Icc hs₁.1.le c1 (by rwa [c3, c4])
  have χm : MapsTo χ (Icc 0 s₁) (Icc 0 1) := fun s hs => ⟨by rw [← c3]; exact c2.monotoneOn s0 hs hs.1, by rw [← c4]; exact c2.monotoneOn hs s1 hs.2⟩
  obtain ⟨τ, hτ, eτ⟩ := χs τ₁ ⟨hτ₁.1, hτ₁.2.le⟩
  have hp : o < min q (o + ε) := lt_min hq.1 (by linarith [L.tpos])
  obtain ⟨xB, hxB, exB⟩ := P₁.surj (t := min q (o + ε)) ⟨hu.2.trans hp.le, min_le_left _ _⟩
  obtain ⟨B, hB, eB⟩ := χs xB hxB
  have hτB : τ < B := (c2.lt_iff_lt hτ hB).1 (by
    rw [eτ, eB]; exact (P₁.mono.lt_iff_lt ⟨hτ₁.1, hτ₁.2.le⟩ hxB).1 (by rw [hφ₁, exB]; exact hp))
  have sB : Icc 0 B ⊆ Icc 0 s₁ := Icc_subset_Icc le_rfl hB.2
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ωm : ∀ s ∈ Icc 0 B, φ₁ (χ s) ∈ Icc u (o + ε) := fun s hs => by
    constructor
    · rw [← P₁.zero]; exact P₁.mono.monotoneOn i0 (χm (sB hs)) (χm (sB hs)).1
    · refine le_trans ?_ (min_le_right q (o + ε))
      rw [← exB, ← eB]
      exact P₁.mono.monotoneOn (χm (sB hs)) (χm hB) (c2.monotoneOn (sB hs) hB hs.2)
  refine ⟨fun s => φ₁ (χ s), τ, B, hτ.1, hτB, hB.2.trans hs₁.2, P₁.cont.comp (c1.mono sB) fun s hs => χm (sB hs),
    fun s hs s' hs' h => P₁.mono (χm (sB hs)) (χm (sB hs')) (c2 (sB hs) (sB hs') h), by show φ₁ (χ 0) = u; rw [c3, P₁.zero], by show φ₁ (χ τ) = o; rw [eτ, hφ₁],
    ωm, hx₁, fun s hs => ?_, fun r' hr' hside => ?_⟩
  · obtain ⟨w, hw, h1⟩ := hin _ ⟨hu.1.trans (ωm s hs).1, (ωm s hs).2⟩
    have h2 : A.run (φ₁ (χ s)) = F (c.run s) := by rw [← c5 s (sB hs)]; exact P₁.run _ (χm (sB hs))
    have h3 : c.run s ≠ pole := fun h => by
      rw [h, fix_pole tA.plate FA cA, h1] at h2
      exact OnePoint.coe_ne_infty _ h2
    obtain ⟨ζ, hζ⟩ := OnePoint.ne_infty_iff_exists.1 h3
    have hζ' : c.run s = pt ζ := hζ.symm
    have hζH : ζ ∈ Hbar := N1_1.mem_closure_half (hζ' ▸ trA ⟨s, ⟨hs.1, hs.2.trans (hB.2.trans hs₁.2)⟩, rfl⟩)
    have h4 : pt (f ζ) = A.run (φ₁ (χ s)) := by rw [h2, hζ', FA ζ hζH]
    refine ⟨ζ, hζH, hζ', ?_, h4⟩
    have : f ζ = w := OnePoint.coe_injective (h4.trans h1)
    rwa [this]
  · obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, k8⟩ := leg_fill (S := stem0) (r := 0) (t := o) (y := y) (ρ := r') L.simple hu0 hq.2 tA sd P₁ hτ₁
      (fun s hs => by
        obtain ⟨h1, ζ, h2, h3, h4, h5⟩ := L₁ s hs
        obtain ⟨w, hw, h6⟩ := hr' _ h1
        refine ⟨h1, ζ, h2, h3, ?_, h5⟩
        have : f ζ = w := OnePoint.coe_injective (h5.trans h6)
        rwa [this])
      (fun ζ hζ h => by
        have h2 := hside 0 (by rw [Complex.ofReal_zero, ← stem_zero h]; exact hζ)
        rw [mul_zero] at h2; exact lt_irrefl _ h2)
      fun v hv => by rw [sub_zero]; exact hside v hv
    refine ⟨K, k1, k2, k3, k4, k5, fun s hs ζ hζ => ?_, k7, k8⟩
    have hs' : s ∈ Icc 0 s₁ := ⟨hs.1, hs.2.trans hτ.2⟩
    refine k6 (χ s) ⟨(χm hs').1, ?_⟩ ζ (by rw [c5 s hs']; exact hζ)
    rw [← eτ]; exact c2.monotoneOn hs' hτ hs.2

end IGBlueprint.Lib.N72_8Fin
