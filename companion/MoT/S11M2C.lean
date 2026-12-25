import MoT.Sk11Def

/-!
# 11.M2, part C: from a dense set of pairs to all pairs (no probability)

`SlitGeom` gives the parametrizations of the two sides; the length has no atoms and is finite, so `x ↦ ν [x,0]` is continuous.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11M2

open Anc Sk11

section meas
variable {ν : Measure ℝ}

/-- The length of `[a,b]` is continuous in both ends. -/
theorem cont_len (h0 : ∀ x, ν {x} = 0) (hf : ∀ a b, ν (Icc a b) < ⊤) :
    Continuous (fun x => ν (Icc x 0)) ∧ Continuous fun x => ν (Icc 0 x) := by
  have : NullSingletonClass ν := ⟨h0⟩
  have hi : ∀ a b, IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) ν a b := fun a b => by
    rw [intervalIntegrable_iff]
    refine integrableOn_const ((measure_mono ?_).trans_lt (hf (min a b) (max a b))).ne
    exact Ioc_subset_Icc_self
  have hc : ∀ a, Continuous fun b => ∫ _ in a..b, (1 : ℝ) ∂ν := fun a => intervalIntegral.continuous_primitive hi a
  have key : ∀ a b, ν (Icc a b) = ENNReal.ofReal (∫ _ in a..b, (1 : ℝ) ∂ν) := fun a b => by
    rcases le_total a b with h | h
    · rw [intervalIntegral.integral_of_le h, setIntegral_const, smul_eq_mul, mul_one, Measure.real, measure_congr Ioc_ae_eq_Icc,
        ENNReal.ofReal_toReal (hf a b).ne]
    · rw [intervalIntegral.integral_of_ge h, setIntegral_const, smul_eq_mul, mul_one,
        ENNReal.ofReal_of_nonpos (neg_nonpos.2 measureReal_nonneg)]
      rcases h.eq_or_lt with rfl | h
      · rw [Icc_self]; exact h0 _
      · rw [Icc_eq_empty (not_le.2 h), measure_empty]
  constructor
  · simp_rw [key, intervalIntegral.integral_symm (0 : ℝ)]
    exact ENNReal.continuous_ofReal.comp (hc 0).neg
  · simp_rw [key]
    exact ENNReal.continuous_ofReal.comp (hc 0)

end meas

variable {a : Stage} {y : ℝ}

theorem inj_eta (h : SlitGeom a y) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (e : etaLine a s = etaLine a t) : s = t :=
  h.chord.2.2.1 hs ht e

theorem real_ne (h : SlitGeom a y) {t v : ℝ} (ht : 0 ≤ t) (hv : v ≠ 0) : etaLine a t ≠ (v : ℂ) := by
  intro e
  rcases ht.eq_or_lt with rfl | ht
  · rw [h.chord.1] at e; exact hv (by exact_mod_cast e.symm)
  · have h1 : 0 < (etaLine a t).im := h.chord.2.2.2.1 t ht
    rw [e] at h1; simp at h1

theorem mem_left : (-1 : ℝ) ∈ Icc (-1 : ℝ) 0 := by constructor <;> norm_num

/-- A point `x' ≥ 0` over a point of the slit lies in `[0,y]`. -/
theorem right_mem (h : SlitGeom a y) {x' t : ℝ} (hx : 0 ≤ x') (ht : 0 ≤ t) (e : bdry (slitMap a) x' = etaLine a t) :
    x' ∈ Icc 0 y := by
  refine ⟨hx, not_lt.1 fun hlt => ?_⟩
  obtain ⟨g, -, hg, hge⟩ := h.outerR
  have h1 : g x' ∈ Ioi (0 : ℝ) := hg ▸ mem_image_of_mem g hlt
  rw [hge x' hlt] at e
  exact real_ne h ht (ne_of_gt h1) e.symm

theorem left_root (h : SlitGeom a y) {x : ℝ} (hx : x ≤ 0) (e : bdry (slitMap a) x = 0) : x = -1 := by
  obtain ⟨τ, -, hτm, hτ1, -, hτ⟩ := h.left
  rcases lt_or_ge x (-1) with h1 | h1
  · obtain ⟨g, -, hg, hge⟩ := h.outerL
    have h2 : g x ∈ Iio (0 : ℝ) := hg ▸ mem_image_of_mem g h1
    rw [hge x h1] at e
    exact absurd (by exact_mod_cast e) (ne_of_lt h2)
  · have hx' : x ∈ Icc (-1 : ℝ) 0 := ⟨h1, hx⟩
    have h3 : 0 ≤ τ x := hτ1 ▸ hτm.monotoneOn mem_left hx' h1
    rw [hτ x hx', ← h.chord.1] at e
    exact hτm.injOn hx' mem_left ((inj_eta h h3 le_rfl e).trans hτ1.symm)

/-- **From a sequence of pairs to its limit.** -/
theorem pair_limit (h : SlitGeom a y) {ν : Measure ℝ} (h0 : ∀ x, ν {x} = 0) (hf : ∀ a b, ν (Icc a b) < ⊤) {x x' : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 0) (hx' : 0 ≤ x') (e : bdry (slitMap a) x = bdry (slitMap a) x') {u u' : ℕ → ℝ}
    (hu : ∀ n, u n ∈ Icc (-1 : ℝ) 0) (hu' : ∀ n, 0 ≤ u' n) (hb : ∀ n, bdry (slitMap a) (u n) = bdry (slitMap a) (u' n))
    (hν : ∀ n, ν (Icc (u n) 0) = ν (Icc 0 (u' n))) (hl : Tendsto u atTop (𝓝 x)) : ν (Icc x 0) = ν (Icc 0 x') := by
  obtain ⟨τ, hτc, hτm, hτ1, -, hτ⟩ := h.left
  obtain ⟨ρ, hρc, hρm, -, hρy, hρ⟩ := h.right
  have hy := h.y_pos
  have r1 : y ∈ Icc (0 : ℝ) y := ⟨hy.le, le_rfl⟩
  have pτ : ∀ v ∈ Icc (-1 : ℝ) 0, 0 ≤ τ v := fun v hv => hτ1 ▸ hτm.monotoneOn mem_left hv hv.1
  have pρ : ∀ v ∈ Icc (0 : ℝ) y, 0 ≤ ρ v := fun v hv => hρy ▸ hρm.antitoneOn hv r1 hv.2
  have key : ∀ v ∈ Icc (-1 : ℝ) 0, ∀ v', 0 ≤ v' → bdry (slitMap a) v = bdry (slitMap a) v' → v' ∈ Icc 0 y ∧ τ v = ρ v' := by
    intro v hv v' hv' he
    rw [hτ v hv] at he
    have hm := right_mem h hv' (pτ v hv) he.symm
    rw [hρ v' hm] at he
    exact ⟨hm, inj_eta h (pτ v hv) (pρ v' hm) he⟩
  obtain ⟨mx', ex⟩ := key x hx x' hx' e
  have hum : ∀ n, u' n ∈ Icc 0 y ∧ τ (u n) = ρ (u' n) := fun n => key _ (hu n) _ (hu' n) (hb n)
  have h1 : Tendsto (fun n => ρ (u' n)) atTop (𝓝 (ρ x')) := by
    rw [← ex]
    refine Tendsto.congr (fun n => (hum n).2) ?_
    exact (hτc x hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall hu⟩)
  have h2 : Tendsto u' atTop (𝓝 x') := by
    let R : Icc (0 : ℝ) y → ℝ := (Icc (0 : ℝ) y).domRestrict ρ
    have hR : Topology.IsClosedEmbedding R :=
      (continuousOn_iff_continuous_domRestrict.1 hρc).isClosedEmbedding (injOn_iff_injective.1 hρm.injOn)
    have h3 : Tendsto (fun n => (⟨u' n, (hum n).1⟩ : Icc (0 : ℝ) y)) atTop (𝓝 ⟨x', mx'⟩) :=
      hR.isInducing.tendsto_nhds_iff.2 h1
    exact (continuous_subtype_val.tendsto _).comp h3
  obtain ⟨c1, c2⟩ := cont_len h0 hf
  exact tendsto_nhds_unique ((c1.tendsto x).comp hl)
    (((c2.tendsto x').comp h2).congr fun n => (hν n).symm)

end MoT.S11M2
