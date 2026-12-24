import IGBlueprint.Lib.N79_1RulNulBnk
import IGBlueprint.Lib.N79_1RulHldEnd
import IGBlueprint.Lib.N26_2E

/-!
# `NullStep` (step 1b of node 79.1): uniqueness off the held line

`null_line`: the statement for one line which lands and lies below its next copy. All components of the strip without the lifts are treated in the
same way, also the pockets which are in no disk of `I.disks`. `nullStep_of`: **`NullStep` from `CopyStep`** (the held line does not cross its
next copy).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N79_1RulNul

open IGBlueprint N29_1 N29_5Fin N79_1RulHld N79_1Rul N79_1Rul.Law N79_1Rul.Rai N79_1Rul.Nea
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1PosSta (E cover map_facts)

variable {I : AnnularCut} {A : Curve} {e Y : ℝ}

/-- The growth in the form of 26.2. -/
theorem log_bound {u : ℂ → ℝ} (hS : Slow I A u) : N26_2.logBound (fun w => u (look I w)) (clear I A) (clear I A)ᶜ := by
  obtain ⟨C, hC⟩ := hS
  set L := |Real.log I.modulus| with hL
  have hL0 : 0 ≤ L := abs_nonneg _
  refine ⟨(|C| + 1) * (1 + L), by positivity, fun w hw => ?_⟩
  have hw' : w ∈ clear I A := hw.1
  set d := infDist w (clear I A)ᶜ with hd
  have hd0 : 0 ≤ d := infDist_nonneg
  have h1 : |Real.log d| ≤ L + max 0 (-Real.log d) := by
    rcases hd0.eq_or_lt with h | h
    · rw [← h, Real.log_zero, abs_zero, neg_zero, max_self, add_zero]; exact hL0
    refine abs_le'.2 ⟨?_, by linarith [le_max_right 0 (-Real.log d)]⟩
    have h2 : d ≤ I.modulus := by
      have h3 : vp 0 w.im ∈ (clear I A)ᶜ := fun h3 => by have := h3.1.1; simp at this
      refine (infDist_le_dist_of_mem h3).trans ?_
      have h4 : w - vp 0 w.im = (w.re : ℂ) := by apply Complex.ext <;> simp
      rw [dist_eq_norm, h4, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw'.1.1]
      exact hw'.1.2.le
    linarith [Real.log_le_log h h2, le_abs_self (Real.log I.modulus), le_max_left 0 (-Real.log d)]
  have hm : 0 ≤ max 0 (-Real.log d) := le_max_left _ _
  calc |u (look I w)| ≤ C * (1 + |Real.log d|) := hC w hw'
    _ ≤ (|C| + 1) * (1 + |Real.log d|) := by gcongr; linarith [le_abs_self C]
    _ ≤ (|C| + 1) * (1 + (L + max 0 (-Real.log d))) := by gcongr
    _ ≤ (|C| + 1) * ((1 + L) * (1 + max 0 (-Real.log d))) := by
        gcongr; nlinarith [mul_nonneg hL0 hm]
    _ = _ := by ring

/-- **Uniqueness for one line.** -/
theorem null_line (hI : I.marked) (P : Arm A e I.modulus Y) (h : Below (ext A) (deck 1 ∘ ext A)) {u : ℂ → ℝ}
    (hu : Harmonic (points (off I A)) u)
    (hB : ∀ (s : Side) (r : ℝ) (f : ℂ → ℂ), Bank I A s 0 1 r f → Tendsto (fun w => u (look I (f w))) (𝓝[H] (0 : ℂ)) (𝓝 0))
    (hE : ∀ w₀ : ℂ, (w₀.re = 0 ∨ w₀.re = I.modulus) → (∀ j : ℤ, pt (deck j w₀) ∉ A.trace) →
      Tendsto (fun w => u (look I w)) (𝓝[I.openStrip] w₀) (𝓝 0))
    (hS : Slow I A u) : ∀ z ∈ points (off I A), u z = 0 := by
  intro z hz
  obtain ⟨hSo, hSI, hSp⟩ := off_spec hI P
  obtain ⟨w₁, hw₁, rfl⟩ := hSI hz
  have hR := (hSp w₁ hw₁).1 hz
  -- a lift in the gap
  obtain ⟨w, hwG, hwe⟩ := (bijOn_gap P.proper h).surjOn (show Complex.exp w₁ ∈ Slit (ext A) from by
    rintro (h1 | ⟨_, ⟨t, rfl⟩, h1⟩)
    · exact Complex.exp_ne_zero _ h1
    · obtain ⟨n, hn⟩ := exp_eq_deck h1.symm
      exact hR.2 n ⟨t, hn.symm⟩)
  obtain ⟨k, rfl⟩ := exp_eq_deck hwe
  have hwc : deck k w₁ ∈ clear I A := ⟨I.deck_mem_openStrip k hw₁, by rw [look_dk]; exact hz⟩
  have C := comp_of hI P h hwc hwG
  have X := two_of P h
  set U := connectedComponentIn (clear I A) (deck k w₁) with hU
  have hUc : U ⊆ clear I A := connectedComponentIn_subset _ _
  obtain ⟨Γ, hΓ, hUΓ⟩ := C.jordan X
  obtain ⟨φ, hc, hi, hd, him, hreal⟩ := exists_chart hΓ
  rw [← hUΓ] at him
  have hm : MapsTo φ H (clear I A) := fun x hx => hUc (him ▸ ⟨x, hx, rfl⟩)
  have hHc : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  have rl : ∀ y : ℝ, (y : ℂ) ∈ closure H := fun y => by rw [hHc]; simp
  have hψ : Continuous fun y : ℝ => φ y := hc.comp_continuous Complex.continuous_ofReal rl
  have hcl : closure U = U ∪ Γ := by rw [hUΓ]; exact InteractingSLE.WangWu.closure_jordanIn hΓ
  obtain ⟨S, hSf, hpl⟩ := C.places X hψ (fun x y he => by exact_mod_cast hi (rl x) (rl y) he) (fun y => hcl ▸ Or.inr (hreal y))
    fun y hy => (hUΓ ▸ hy : φ y ∈ InteractingSLE.WangWu.jordanIn Γ).1 (hreal y)
  set v : ℂ → ℝ := fun x => u (look I (φ x)) with hv
  have hlog := log_bound hS
  have ho : ∀ r, IsOpen (halfDisk r) := fun r => QuantumZipper.isOpen_H.inter isOpen_ball
  have hvh : Harmonic H v := fun x hx => by
    have h1 : DifferentiableOn ℂ (fun x => look I (φ x)) H := (cover hI).diff.comp hd fun x hx => (hm hx).1
    exact N4_1.harmonicAt_comp (f := fun x => look I (φ x)) (hu _ (hm hx).2) (h1.analyticAt (QuantumZipper.isOpen_H.mem_nhds hx))
  have hdi : DifferentiableOn ℂ (fun x : ℂ => -x⁻¹) H := fun x hx => ((differentiableAt_inv (ne_zero hx)).neg).differentiableWithinAt
  have hv0 : EqOn v 0 H := by
    refine zero_of_growth hvh (fun r => ?_) (fun r => ?_) hSf fun x hx => ?_
    · exact N26_2.chartBound_of_logBound' (g := φ) hlog (hd.mono inter_subset_left) (hi.mono (inter_subset_left.trans subset_closure))
        fun x hx => ⟨hm hx.1, fun h => h (hm hx.1)⟩
    · refine N26_2.chartBound_of_logBound' (g := fun x => φ (-x⁻¹)) hlog ((hd.comp hdi fun x hx => inv_mem hx).mono inter_subset_left)
        (fun x hx y hy he => ?_) fun x hx => ⟨hm (inv_mem hx.1), fun h => h (hm (inv_mem hx.1))⟩
      have h1 := hi (subset_closure (inv_mem hx.1)) (subset_closure (inv_mem hy.1)) he
      exact inv_injective (neg_injective h1)
    · have bank : ∀ j : ℤ, (∀ᶠ y : ℝ in 𝓝 x, φ y ∈ (deck j ∘ ext A) '' Ioo 0 1) → Tendsto v (𝓝[H] (x : ℂ)) (𝓝 0) := fun j hj => by
        obtain ⟨s, r, hb⟩ := exists_bank P hc hi hd hm j hj
        have h1 := (hB s r _ hb).comp (by have := tendsto_translate (-x) x; rwa [add_neg_cancel, Complex.ofReal_zero] at this)
        refine h1.congr fun y => ?_
        show u (look I (deck (-j) (φ (y + ((-x : ℝ) : ℂ) + x)))) = u (look I (φ y))
        rw [look_dk]; congr 3; push_cast; ring
      rcases hpl x hx with ⟨h1, h2⟩ | h1 | h1
      · refine (hE _ h2 fun j hj => ?_).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · obtain ⟨t, ht⟩ := P.range_iff.2 (Or.inr (Or.inl hj))
          refine gap_free P.proper h h1 (-j) ⟨t, ?_⟩
          show deck (-j) (ext A t) = _
          rw [ht, deck_back]
        · exact (hc x (rl x)).mono_left (nhdsWithin_mono _ subset_closure)
        · filter_upwards [self_mem_nhdsWithin] with y hy using (hm hy).1
      · exact bank 0 (by rwa [deck_zero_comp])
      · exact bank 1 h1
  obtain ⟨x, hx, he⟩ : deck k w₁ ∈ φ '' H := him ▸ mem_connectedComponentIn hwc
  have h1 : u (look I (φ x)) = 0 := hv0 hx
  rw [he, look_dk] at h1
  exact h1

/-- **`NullStep` from `CopyStep`.** -/
theorem nullStep_of (hC : CopyStep) : NullStep := by
  intro p hp hL I hI hs hm second
  filter_upwards [held_graph hI (hL I hI hs) (receiveStep I hI _), hC p hp hL I hI hs hm second] with h h1 h2
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := h1
  intro A u hu hB hE hS
  exact null_line hI (arm_of hI.2.2.2.1 a1 a2 a3 a4 a5) ⟨h2.1, h2.2.1⟩ hu hB hE hS

end IGBlueprint.Lib.N79_1RulNul
