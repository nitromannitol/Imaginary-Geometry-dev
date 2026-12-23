import IGBlueprint.Lib.N38_3FinGeo
import IGBlueprint.Lib.N38_3FinAlive
import IGBlueprint.Lib.N33_1FinICrv
import IGBlueprint.Lib.N38_1FinCo

/-!
# Node 38.3: the first visits of the circle in one window

`Win`: what `RadStep` and `ChordStep` give for one rational pole and one rational time `T`. Then the forced and the unforced
first visits up to `T` are the images of the visits of `(0, ∞)` and of `(-∞, 0)` in the chart (`Win.forced`, `Win.unforced`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.SW (IsWindow chordDriver mobInv cis_ne_zero)

/-- The gap to the force is closed. -/
def Shut (r : Radial) (t : ℝ≥0) : Prop := r.oneGap t = 0 ∨ r.oneGap t = fullTurn

/-- The first visits up to `T`. -/
def upTo (r : Radial) (forced : Bool) (T : ℝ) : Set ℂ :=
  {z ∈ circle | z ≠ cis (r.W 0) ∧ ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧ r.tip t = z ∧ (∀ s < t, r.tip s ≠ z) ∧
    (forced = true ↔ Shut r t)}

/-- One window. -/
structure Win (K ρ : ℝ) (r : Radial) (a T : ℝ) (θ A C c : ℝ → ℝ) (W₀ U₀ : ℝ≥0 → ℝ) : Prop where
  pos : 0 < T
  zero : θ 0 = a
  win : IsWindow r.W T θ A C c
  start : chordDriver A C θ r.W c T 0 = 0
  chord : Chord K ρ W₀ U₀
  drv : ∀ v : ℝ≥0, (v : ℝ) ≤ c T → W₀ v = -chordDriver A C θ r.W c T v
  gap : ∀ t : ℝ≥0, (t : ℝ) ≤ T → (U₀ (c t).toNNReal = 0 ↔ Shut r t)

theorem tip_zero {W : Angle} (hA : N23_1Fin.AllGen W) : radialTip W 0 = cis (W 0) := by
  rw [← N23_1.radialCoverTip_exp hA.cont (hA.gen0 0), N23_1.radialCoverTip_zero hA.cont (hA.gen0 0),
    N23_1Fin.cis_eq_exp, mul_comm]

variable {K ρ a T : ℝ} {r : Radial} {θ A C c : ℝ → ℝ} {W₀ U₀ : ℝ≥0 → ℝ}

namespace Win

theorem clock (h : Win K ρ r a T θ A C c W₀ U₀) : c 0 = 0 ∧ StrictMonoOn c (Icc 0 T) ∧ 0 < c T :=
  ⟨h.win.u_zero, h.win.strictMonoOn_u, by
    have := h.win.strictMonoOn_u ⟨le_rfl, h.pos.le⟩ ⟨h.pos.le, le_rfl⟩ h.pos
    rwa [h.win.u_zero] at this⟩

theorem clock_mem (h : Win K ρ r a T θ A C c W₀ U₀) {t : ℝ≥0} (ht : (t : ℝ) ≤ T) : 0 ≤ c t ∧ c t ≤ c T := by
  have h0 := h.clock.2.1.monotoneOn (⟨le_rfl, h.pos.le⟩ : (0 : ℝ) ∈ Icc 0 T) ⟨t.2, ht⟩ t.2
  have h1 := h.clock.2.1.monotoneOn (⟨t.2, ht⟩ : (t : ℝ) ∈ Icc 0 T) ⟨h.pos.le, le_rfl⟩ ht
  rw [h.clock.1] at h0
  exact ⟨h0, h1⟩

theorem clock_lt (h : Win K ρ r a T θ A C c W₀ U₀) {s t : ℝ≥0} (ht : (t : ℝ) ≤ T) (hs : (s : ℝ) ≤ T) :
    (c s).toNNReal < (c t).toNNReal ↔ s < t := by
  rw [Real.toNNReal_lt_toNNReal_iff_of_nonneg (h.clock_mem hs).1]
  exact (h.clock.2.1.lt_iff_lt (⟨s.2, hs⟩ : (s : ℝ) ∈ Icc 0 T) ⟨t.2, ht⟩).trans NNReal.coe_lt_coe

theorem clock_surj (h : Win K ρ r a T θ A C c W₀ U₀) {v : ℝ≥0} (hv : (v : ℝ) ≤ c T) :
    ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧ (c t).toNNReal = v := by
  have h1 : (v : ℝ) ∈ c '' Icc 0 T := by
    rw [RadialChordal.u_image h.win ⟨h.pos.le, le_rfl⟩]; exact ⟨v.2, hv⟩
  obtain ⟨t, ht, he⟩ := h1
  exact ⟨⟨t, ht.1⟩, ht.2, by show (c t).toNNReal = v; rw [he, Real.toNNReal_coe]⟩

/-- **The tip is the image of the reflected chordal trace.** -/
theorem tip_eq (h : Win K ρ r a T θ A C c W₀ U₀) {η : ℝ≥0 → ℂ} (hη : IsGeneratingTrace W₀ ⊤ η) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ T) : r.tip t = mobInv (A 0) (C 0) (cis a) (LP.reflectC (η (c t).toNNReal)) := by
  have h1 := LP.isGeneratingTrace_reflect hη
  obtain ⟨h2, h3⟩ := RadialChordal.window_trace h.win (Wc := -W₀) (fun v hv => by rw [Pi.neg_apply, h.drv v hv, neg_neg]) h1
  have := h.win.radialTip_eq h.start h2 h3 ht
  rw [h.zero] at this
  exact this

theorem A_pos (h : Win K ρ r a T θ A C c W₀ U₀) : 0 < A 0 := h.win.A_pos 0 ⟨le_rfl, h.pos.le⟩

/-- **The tip is on the circle exactly when the chordal trace is real.** -/
theorem tip_iff (h : Win K ρ r a T θ A C c W₀ U₀) (hW : W₀ 0 = 0) {η : ℝ≥0 → ℂ} (hη : IsGeneratingTrace W₀ ⊤ η)
    (hc : Continuous W₀) {t : ℝ≥0} (ht : (t : ℝ) ≤ T) (x : ℝ) :
    r.tip t = bmap (A 0) (C 0) a x ↔ η (c t).toNNReal = x := by
  have him : 0 ≤ (η (c t).toNNReal).im := Theorem14.SB.Lx.im_nonneg_of_isGeneratingTrace_top hη hc.continuousOn hW _
  rw [h.tip_eq hη ht]
  unfold bmap
  rw [(RadialChordal.injOn_mobInv h.A_pos (cis_ne_zero a)).eq_iff
    (show 0 ≤ (LP.reflectC (η (c t).toNNReal)).im by simpa [LP.reflectC] using him)
    (show 0 ≤ (((-x : ℝ) : ℂ)).im by simp),
    ← LP.reflectC_ofReal, LP.reflectC_injective.eq_iff]

theorem tip_real (h : Win K ρ r a T θ A C c W₀ U₀) (hW : W₀ 0 = 0) {η : ℝ≥0 → ℂ} (hη : IsGeneratingTrace W₀ ⊤ η)
    (hc : Continuous W₀) {t : ℝ≥0} (ht : (t : ℝ) ≤ T) (hz : r.tip t ∈ circle) : ∃ x : ℝ, η (c t).toNNReal = x := by
  have him : 0 ≤ (η (c t).toNNReal).im := Theorem14.SB.Lx.im_nonneg_of_isGeneratingTrace_top hη hc.continuousOn hW _
  rcases him.eq_or_lt with h0 | h0
  · exact ⟨(η (c t).toNNReal).re, Complex.ext (by simp) (by simpa using h0.symm)⟩
  · have h1 := SW.norm_mobInv_lt (C := C 0) h.A_pos (norm_cis a) (w := LP.reflectC (η (c t).toNNReal))
      (by simpa [LP.reflectC] using h0)
    rw [← h.tip_eq hη ht] at h1
    have h2 : ‖r.tip t‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    linarith

theorem drv_zero (h : Win K ρ r a T θ A C c W₀ U₀) : W₀ 0 = 0 := by
  have := h.drv 0 (by simpa using h.clock.2.2.le)
  rw [this, NNReal.coe_zero, h.start, neg_zero]

/-- **The first visits in the window.** -/
theorem image (h : Win K ρ r a T θ A C c W₀ U₀) (hz₀ : r.tip 0 = cis (r.W 0)) :
    ∃ η : ℝ≥0 → ℂ, IsGeneratingTrace W₀ ⊤ η ∧
      upTo r true T = bmap (A 0) (C 0) a '' (seen η (c T).toNNReal ∩ Ioi 0) ∧
      upTo r false T = bmap (A 0) (C 0) a '' (seen η (c T).toNNReal ∩ Iio 0) ∧
      (ρ < avoid K → (∀ T, dimH (seen η T ∩ Ioi 0) ≤ dd K ρ) ∧ ∀ T > 0, dd K ρ ≤ dimH (seen η T ∩ Ioi 0)) ∧
      (K < 8 → (∀ T, dimH (seen η T ∩ Iio 0) ≤ dd K 0) ∧ ∀ T > 0, dd K 0 ≤ dimH (seen η T ∩ Iio 0)) ∧
      (8 ≤ K → ∀ T > 0, ∃ a b : ℝ, a < b ∧ b < 0 ∧ Icc a b ⊆ seen η T ∧
        ∃ x ∈ Icc a b, ∃ s t : ℝ≥0, s < t ∧ t ≤ T ∧ η s = x ∧ η t = x) := by
  obtain ⟨η, hη, hc, hside, h1, h2, h3⟩ := h.chord
  have hW := h.drv_zero
  have hT0 : ((0 : ℝ≥0) : ℝ) ≤ T := by simpa using h.pos.le
  have hc0 : (c (0 : ℝ≥0)).toNNReal = 0 := by rw [NNReal.coe_zero, h.clock.1, Real.toNNReal_zero]
  have hstart : r.tip 0 = bmap (A 0) (C 0) a 0 := (h.tip_iff hW hη hc hT0 0).2 (by rw [hc0, hη.1]; simp)
  have hout : ∀ {t : ℝ≥0}, (t : ℝ) ≤ T → ∀ {z}, z ∈ circle → z ≠ cis (r.W 0) → r.tip t = z → (∀ s < t, r.tip s ≠ z) →
      ∃ x : ℝ, bmap (A 0) (C 0) a x = z ∧ x ∈ seen η (c T).toNNReal ∧ ((0 < x ∧ Shut r t) ∨ (x < 0 ∧ ¬ Shut r t)) := by
    intro t ht z hz hz0 htz hf
    have ht0 : 0 < t := pos_iff_ne_zero.2 fun h0 => hz0 (by
      rw [← htz, h0, hz₀])
    obtain ⟨x, hx⟩ := h.tip_real hW hη hc ht (by rw [htz]; exact hz)
    have hzx := (h.tip_iff hW hη hc ht x).2 hx
    have hv0 : 0 < (c t).toNNReal := by rw [← hc0]; exact (h.clock_lt ht hT0).2 ht0
    refine ⟨x, hzx.symm.trans htz, ⟨_, Real.toNNReal_le_toNNReal (h.clock_mem ht).2, hx⟩, ?_⟩
    have := hside _ hv0 x hx fun s hs he => by
      obtain ⟨t', ht', rfl⟩ := h.clock_surj (v := s) (by
        have h4 : (s : ℝ) < (c t).toNNReal := NNReal.coe_lt_coe.2 hs
        rw [Real.coe_toNNReal _ (h.clock_mem ht).1] at h4
        exact h4.le.trans (h.clock_mem ht).2)
      exact hf t' ((h.clock_lt ht ht').1 hs) (((h.tip_iff hW hη hc ht' x).2 he).trans (hzx.symm.trans htz))
    rwa [ne_eq, h.gap t ht] at this
  have hin : ∀ x ∈ seen η (c T).toNNReal, x ≠ 0 → bmap (A 0) (C 0) a x ∈ circle ∧ bmap (A 0) (C 0) a x ≠ cis (r.W 0) ∧
      ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧ r.tip t = bmap (A 0) (C 0) a x ∧ (∀ s < t, r.tip s ≠ bmap (A 0) (C 0) a x) := by
    rintro x ⟨v, hv, hx⟩ hx0
    obtain ⟨u, hu, hux, hf⟩ := exists_first hη hx
    have huT : (u : ℝ) ≤ c T := by
      have := NNReal.coe_le_coe.2 (hu.trans hv)
      rwa [Real.coe_toNNReal _ h.clock.2.2.le] at this
    obtain ⟨t, ht, rfl⟩ := h.clock_surj huT
    refine ⟨bmap_circle h.A_pos x, fun h4 => hx0 ?_, t, ht, (h.tip_iff hW hη hc ht x).2 hux, fun s hs he => ?_⟩
    · rw [← hz₀, hstart] at h4
      exact bmap_injective h.A_pos h4
    · have hsT : (s : ℝ) ≤ T := (NNReal.coe_le_coe.2 hs.le).trans ht
      exact hf _ ((h.clock_lt ht hsT).2 hs) ((h.tip_iff hW hη hc hsT x).1 he)
  refine ⟨η, hη, ?_, ?_, h1, h2, h3⟩
  · ext z
    constructor
    · rintro ⟨hz, hz0, t, ht, htz, hf, hg⟩
      obtain ⟨x, hxz, hx, h4⟩ := hout ht hz hz0 htz hf
      exact ⟨x, ⟨hx, (h4.resolve_right fun h5 => h5.2 (hg.1 rfl)).1⟩, hxz⟩
    · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
      obtain ⟨h4, h5, t, ht, htz, hf⟩ := hin x hx (ne_of_gt hx0)
      obtain ⟨y, hy, -, h6⟩ := hout ht h4 h5 htz hf
      obtain rfl := bmap_injective h.A_pos hy
      exact ⟨h4, h5, t, ht, htz, hf, fun _ => (h6.resolve_right fun h7 => lt_asymm hx0 h7.1).2, fun _ => rfl⟩
  · ext z
    constructor
    · rintro ⟨hz, hz0, t, ht, htz, hf, hg⟩
      obtain ⟨x, hxz, hx, h4⟩ := hout ht hz hz0 htz hf
      exact ⟨x, ⟨hx, (h4.resolve_left fun h5 => Bool.false_ne_true (hg.2 h5.2)).1⟩, hxz⟩
    · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
      obtain ⟨h4, h5, t, ht, htz, hf⟩ := hin x hx (ne_of_lt hx0)
      obtain ⟨y, hy, -, h6⟩ := hout ht h4 h5 htz hf
      obtain rfl := bmap_injective h.A_pos hy
      exact ⟨h4, h5, t, ht, htz, hf, fun h7 => absurd h7 Bool.false_ne_true,
        fun h7 => absurd h7 (h6.resolve_left fun h8 => lt_asymm hx0 h8.1).2⟩

end Win

end IGBlueprint.Lib.N38_3Fin
