import IGBlueprint.Lib.N14_1FinTrcFwdUpc
import IGBlueprint.Lib.N14_1FinTrcCor

/-!
# The two corridors with their test functions

* `lft_off`: a corridor through the line `re = t` of the box of the model has a positive distance from the regions of the left test on the other side.
* `cdrL`, `cdrR`: the corridors for the left and for the right chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTrcRom IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N14_1FinTrcInn
open IGBlueprint.Lib.N9_3Fin (ext)

attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {a θ σ t ℓ ε : ℝ} {Γ : Curve} {G : EndBox} {β : ℝ → ℂ}

/-- The two parts of the model in its box. -/
theorem axis_box (hf : Fits a θ G Γ) (hs : Γ.Simple) : (∀ z ∈ EndBox.frame, G.F z ∈ (G.toV Γ).trace → z.re ≤ 0) ∧
    (∀ z ∈ EndBox.frame, G.F z ∈ (G.fromW Γ).trace → 2 ≤ z.re) ∧ (G.toV Γ).trace ⊆ Γ.trace ∧ (G.fromW Γ).trace ⊆ Γ.trace := by
  obtain ⟨u, v, q, hu, huv, hv, hm, hqc, qu, qv, hq, ho⟩ := axis_coord hf hs
  have key : ∀ r ∈ I, ∀ z ∈ EndBox.frame, Γ.run r = G.F z → r ∈ Icc u v ∧ q r = z.re := fun r hr z hz e => by
    have h1 : r ∈ Icc u v := by
      by_contra hn
      exact ho r hr hn ⟨z, hz, e.symm⟩
    refine ⟨h1, ?_⟩
    have := hf.valid.2.1 (ofReal_frame (hq r h1).1) hz ((hq r h1).2.symm.trans e)
    simpa using congrArg Complex.re this
  obtain ⟨c0, c2, hc, h02, -⟩ := N14_1FinTrcCor.model_cross hf hs
  have j0 : c0 ∈ I := ⟨hc.S0, hc.ST.trans hc.T1⟩
  have j2 : c2 ∈ I := ⟨hc.S0.trans hc.ST, hc.T1⟩
  obtain ⟨z0, hz0, e0⟩ := hc.v
  obtain ⟨z2, hz2, e2⟩ := hc.w
  obtain ⟨k0, f0⟩ := key c0 j0 z0 hz0.1 e0.symm
  obtain ⟨k2, f2⟩ := key c2 j2 z2 hz2.1 e2.symm
  rw [show z0.re = 0 from hz0.2] at f0
  rw [show z2.re = 2 from hz2.2] at f2
  obtain ⟨-, -, tv, tw, -⟩ := hc.pieces hf.valid (run_cont Γ) le_rfl hc.S0 hc.T1 le_rfl
  rw [← seg_run] at tv tw
  have t1 : (G.toV Γ).trace = Γ.run '' Icc 0 c0 := by rw [tv, seg_trace (run_cont Γ) i0 j0, uIcc_of_le j0.1]
  have t2 : (G.fromW Γ).trace = Γ.run '' Icc c2 1 := by rw [tw, seg_trace (run_cont Γ) j2 i1, uIcc_of_le j2.2]
  refine ⟨fun z hz h => ?_, fun z hz h => ?_, ?_, ?_⟩
  · rw [t1] at h
    obtain ⟨r, hr, e⟩ := h
    obtain ⟨j, f⟩ := key r ⟨hr.1, hr.2.trans j0.2⟩ z hz e
    rw [← f, ← f0]; exact hm.monotoneOn j k0 hr.2
  · rw [t2] at h
    obtain ⟨r, hr, e⟩ := h
    obtain ⟨j, f⟩ := key r ⟨j2.1.trans hr.1, hr.2⟩ z hz e
    rw [← f, ← f2]; exact hm.monotoneOn k2 j hr.1
  · rw [t1]; exact image_mono (Icc_subset_Icc_right j0.2)
  · rw [t2]; exact image_mono (Icc_subset_Icc_left j2.1)

/-- A point off the gate has a distance from the corridor. -/
theorem corr_far (h : Corr a θ G Γ ε t ℓ σ β) {s : ℝ} (hs : s ∈ I) {p : Sph} (hp : p ∈ Γ.trace ∪ boxCore G) (hg : p ∉ boxGate G t) :
    σ ≤ sdist p (logPoint (β s)) := by
  obtain ⟨s₁, s₂, -, -, -, -, h1⟩ := h.gate
  exact h1 s hs p hp (.inr hg)

theorem gate_not (hv : G.valid) {z : ℂ} (hz : z ∈ EndBox.frame) (h : 1 / 2 ≤ |z.re - t|) : G.F z ∉ boxGate G t := by
  rintro ⟨w, hw, e⟩
  rw [hv.2.1 hw.1 hz e] at hw
  linarith [hw.2]

/-- **The left test on the two sides of the corridor.** -/
theorem lft_off (hf : Fits a θ G Γ) (hs : Γ.Simple) (h : Corr a θ G Γ ε t ℓ σ β) (hσ : 0 < σ) {σ' : ℝ} (h1 : σ' ≤ σ / 2) :
    (15 / 16 ≤ t → t ≤ 3 / 2 → ∀ r ∈ I, logPoint (β r) ∉ lextS σ' a Γ G) ∧
    (t ≤ 9 / 8 → ∀ p ∈ (nbr σ' (G.fromW Γ) ∪ topZone G), ∀ r ∈ I, σ / 2 ≤ sdist p (logPoint (β r))) := by
  obtain ⟨b1, b2, b3, b4⟩ := axis_box hf hs
  constructor
  · intro ht ht' r hr hp
    rcases hp with (h2 | ⟨q, hq, h2⟩) | h2
    · have := (abs_lt.1 (h.lev r hr)).1
      have h3 := N10_9Fin.low_log.1 h2
      linarith
    · have h3 := corr_far h hr (p := q) (.inl (b3 hq)) (by
        rintro ⟨w, hw, e⟩
        have := b1 w hw.1 (e ▸ hq)
        have := (abs_lt.1 hw.2).1
        linarith)
      linarith
    · obtain ⟨z, hz, e⟩ := interior_subset h2
      have hc : G.F z ∈ boxCore G := ⟨z, ⟨hz.1, ⟨by linarith [hz.2.1], by linarith [hz.2.2.1]⟩, by linarith [hz.2.2.2]⟩, rfl⟩
      have h3 := corr_far h hr (.inr hc) (gate_not hf.valid hz.1 (by rw [le_abs']; left; linarith [hz.2.2.1]))
      rw [e, CurveBorel.sdist_self] at h3
      linarith
  · rintro ht p (⟨q, hq, h2⟩ | h2) r hr
    · have h3 := corr_far h hr (p := q) (.inl (b4 hq)) (by
        rintro ⟨w, hw, e⟩
        have := b2 w hw.1 (e ▸ hq)
        have := (abs_lt.1 hw.2).2
        linarith)
      have h4 := CurveBorel.sdist_triangle q p (logPoint (β r))
      linarith
    · obtain ⟨z, hz, rfl⟩ := interior_subset h2
      have hc : G.F z ∈ boxCore G := ⟨z, ⟨hz.1, ⟨by linarith [hz.2.1], by linarith [hz.2.2.1]⟩, by linarith [hz.2.2.2]⟩, rfl⟩
      have h3 := corr_far h hr (.inr hc) (gate_not hf.valid hz.1 (by rw [le_abs']; right; linarith [hz.2.1]))
      linarith

/-! ### The arcs and the functions -/

theorem corr_cont (h : Corr a θ G Γ ε t ℓ σ β) : ContinuousOn (fun r => logPoint (β r)) I :=
  OnePoint.continuous_coe.comp_continuousOn (Complex.continuous_exp.comp_continuousOn h.cont)

theorem corr_strip (h : Corr a θ G Γ ε t ℓ σ β) {r : ℝ} (hr : r ∈ I) : 0 ≤ (β r).im ∧ (β r).im ≤ π := by
  rcases hr.1.eq_or_lt with h1 | h1
  · rw [← h1, h.start]; exact ⟨Real.pi_pos.le, le_rfl⟩
  rcases hr.2.eq_or_lt with h2 | h2
  · rw [h2, h.stop]; exact ⟨le_rfl, Real.pi_pos.le⟩
  · exact ⟨(h.strip r ⟨h1, h2⟩).1.le, (h.strip r ⟨h1, h2⟩).2.le⟩

theorem corr_inj (h : Corr a θ G Γ ε t ℓ σ β) : InjOn (fun r => logPoint (β r)) I := fun _ hr _ hr' e =>
  h.inj hr hr' (N14_1FinTrcCor.exp_inj (corr_strip h hr).1 (corr_strip h hr).2 (corr_strip h hr').1 (corr_strip h hr').2 (OnePoint.coe_injective e))

/-- **The function `u`**: `1` on the arc, `0` off its neighbourhood. -/
theorem fun_u (h : Corr a θ G Γ ε t ℓ σ β) {δ : ℝ} (hδ : 0 < δ) : ∃ (u : ℂ → ℝ) (E : ℝ), Tfn u E ∧ (∀ r ∈ I, ext u (logPoint (β r)) = 1) ∧
    ∀ q, (∀ r ∈ I, δ ≤ sdist q (logPoint (β r))) → ext u q = 0 := by
  have hK : IsCompact ((fun r => Complex.exp (β r)) '' I) := isCompact_Icc.image_of_continuousOn (Complex.continuous_exp.comp_continuousOn h.cont)
  obtain ⟨u, E, hu, u1, u0, -⟩ := N14_1FinTrcCor.cutFn _ δ hK hδ
  exact ⟨u, E, hu, fun r hr => u1 _ ⟨r, hr, rfl⟩, fun q hq => u0 q (by rintro _ ⟨r, hr, rfl⟩; exact hq r hr)⟩

/-- A closed set off the arc. -/
theorem corr_gap (h : Corr a θ G Γ ε t ℓ σ β) {C : Set Sph} (hC : IsClosed C) (h1 : ∀ r ∈ I, logPoint (β r) ∉ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ C, ∀ r ∈ I, δ ≤ sdist p (logPoint (β r)) := by
  obtain ⟨δ, hδ, h2⟩ := N14_1FinTrcLfi.gap (isCompact_Icc.image_of_continuousOn (corr_cont h)) hC (disjoint_left.2 (by
    rintro _ ⟨r, hr, rfl⟩; exact h1 r hr))
  refine ⟨δ, hδ, fun p hp r hr => ?_⟩
  by_contra h3
  exact h2 _ ⟨r, hr, rfl⟩ p (by rw [CurveBorel.sdist_comm]; exact not_le.1 h3) hp

theorem wall_log {s : Side} {r : ℝ} (hr : r ∈ s.ray) : realPt r = logPoint ⟨Real.log |r|, bankCoord s⟩ := by
  have hr0 := ray_ne hr
  have e1 : Complex.exp ⟨Real.log |r|, bankCoord s⟩ = (r : ℂ) := by
    have h4 : (⟨Real.log |r|, bankCoord s⟩ : ℂ) = ((Real.log |r| : ℝ) : ℂ) + (bankCoord s : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [h4, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (abs_pos.2 hr0)]
    cases s
    · have h5 : r < 0 := by have : 0 < (-1 : ℝ) * r := hr; linarith
      rw [show bankCoord Side.left = π from rfl, Complex.exp_pi_mul_I, abs_of_neg h5]; push_cast; ring
    · have h5 : 0 < r := by have : 0 < (1 : ℝ) * r := hr; linarith
      rw [show bankCoord Side.right = 0 from rfl, abs_of_pos h5]; simp
  exact congrArg pt e1.symm

/-- **The function `v`**: `1` on the ray of the side `s` between the level of `b` and the level `c`, `0` on a closed set off this ray. -/
theorem fun_v {s : Side} {b c : ℝ} (hb : b ∈ s.ray) {C : Set Sph} (hC : IsClosed C) (h1 : ∀ r ∈ s.ray, |b| ≤ |r| → ¬ high c (realPt r) → realPt r ∉ C) :
    ∃ (v : ℂ → ℝ) (E : ℝ), Tfn v E ∧ (∀ r ∈ s.ray, |b| ≤ |r| → ¬ high c (realPt r) → ext v (realPt r) = 1) ∧ ∀ q ∈ C, ext v q = 0 := by
  set K := Complex.exp '' (Icc (Real.log |b|) c ×ℂ Icc (bankCoord s) (bankCoord s)) with hK
  have cK : IsCompact K := N14_1FinTrc.box_compact _ _ _ _
  have mem : ∀ {r : ℝ}, r ∈ s.ray → |b| ≤ |r| → ¬ high c (realPt r) → ∃ z ∈ K, realPt r = pt z := fun {r} hr h2 h3 => by
    rw [high_real (ray_ne hr)] at h3
    exact ⟨_, ⟨_, Complex.mem_reProdIm.2 ⟨⟨Real.log_le_log (abs_pos.2 (ray_ne hb)) h2, not_lt.1 h3⟩, ⟨le_rfl, le_rfl⟩⟩, rfl⟩, wall_log hr⟩
  have mem' : ∀ z ∈ K, ∃ r ∈ s.ray, |b| ≤ |r| ∧ ¬ high c (realPt r) ∧ pt z = realPt r := by
    rintro _ ⟨ζ, hζ, rfl⟩
    obtain ⟨i1, i2⟩ := Complex.mem_reProdIm.1 hζ
    obtain ⟨r, hr, e⟩ : logPoint ζ ∈ s.physicalRay := N9_3Fin.logPoint_bank (le_antisymm i2.2 i2.1)
    have hh : ∀ x, high x (realPt r) ↔ x < ζ.re := fun x => by rw [e]; exact N10_9Fin.high_log
    refine ⟨r, hr, ?_, by rw [hh]; exact not_lt.2 i1.2, e.symm⟩
    by_contra h4
    have h5 := Real.log_lt_log (abs_pos.2 (ray_ne hr)) (not_le.1 h4)
    exact lt_irrefl _ ((high_real (ray_ne hr)).1 ((hh _).2 (h5.trans_le i1.1)))
  obtain ⟨δ, hδ, h2⟩ := N14_1FinTrcLfi.gap (cK.image OnePoint.continuous_coe) hC (disjoint_left.2 (by
    rintro _ ⟨z, hz, rfl⟩ h3
    obtain ⟨r, hr, r1, r2, e⟩ := mem' z hz
    exact h1 r hr r1 r2 (e ▸ h3)))
  obtain ⟨v, E, hv, v1, v0, -⟩ := N14_1FinTrcCor.cutFn K δ cK hδ
  refine ⟨v, E, hv, fun r hr r1 r2 => ?_, fun q hq => v0 q fun z hz => ?_⟩
  · obtain ⟨z, hz, e⟩ := mem hr r1 r2
    rw [e]; exact v1 z hz
  · by_contra h3
    exact h2 _ ⟨z, hz, rfl⟩ q (by rw [CurveBorel.sdist_comm]; exact not_le.1 h3) hq

end IGBlueprint.Lib.N14_1FinTrcFwd
