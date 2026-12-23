import IGBlueprint.Lib.N40_4FinPkt

/-!
# Node 40.4: two charts of a gap with the same walls differ by a dilation

`sign_mob`: a real Möbius map which keeps the sign of the real points is a dilation. `chart_dil`: the statement for two maps of
the half-plane onto the same region, whose right half lines are off a closed set which contains the images of the left half lines.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin
open QuantumZipper.CA (realMobius)

theorem sign_mob {a b c d : ℝ} (hdet : 0 < a * d - b * c)
    (h : ∀ x : ℝ, x ≠ 0 → c * x + d ≠ 0 → a * x + b ≠ 0 → 0 < x * ((a * x + b) / (c * x + d))) : b = 0 ∧ c = 0 ∧ 0 < a / d := by
  have hP : ∀ x : ℝ, 0 ≤ x * (a * x + b) * (c * x + d) := fun x => by
    by_cases h0 : x = 0
    · simp [h0]
    by_cases h1 : c * x + d = 0
    · simp [h1]
    by_cases h2 : a * x + b = 0
    · simp [h2]
    have h3 := h x h0 h1 h2
    have h4 : 0 < (c * x + d) ^ 2 := by positivity
    have h5 : x * (a * x + b) * (c * x + d) = x * ((a * x + b) / (c * x + d)) * (c * x + d) ^ 2 := by field_simp
    rw [h5]; positivity
  set s := a * d + b * c with hs
  have hb : ∀ x > 0, -(s * x) ≤ a * c * x ^ 2 + b * d ∧ a * c * x ^ 2 + b * d ≤ s * x := fun x hx => by
    have h1 := hP x
    have h2 := hP (-x)
    have e1 : x * (a * x + b) * (c * x + d) = x * (a * c * x ^ 2 + b * d + s * x) := by rw [hs]; ring
    have e2 : -x * (a * -x + b) * (c * -x + d) = x * (s * x - (a * c * x ^ 2 + b * d)) := by rw [hs]; ring
    rw [e1] at h1; rw [e2] at h2
    have h3 := nonneg_of_mul_nonneg_right h1 hx
    have h4 := nonneg_of_mul_nonneg_right h2 hx
    exact ⟨by linarith, by linarith⟩
  have hs0 : 0 ≤ s := by have := hb 1 one_pos; linarith [this.1, this.2]
  have hbd : b * d = 0 := by
    have t : ∀ f : ℝ → ℝ, Continuous f → Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := fun f hf => (hf.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1 : b * d ≤ 0 := by
      have := le_of_tendsto_of_tendsto (t (fun x => a * c * x ^ 2 + b * d) (by fun_prop)) (t (fun x => s * x) (by fun_prop))
        (by filter_upwards [self_mem_nhdsWithin] with x hx using (hb x hx).2)
      simpa using this
    have h2 : 0 ≤ b * d := by
      have := le_of_tendsto_of_tendsto (t (fun x => -(s * x)) (by fun_prop)) (t (fun x => a * c * x ^ 2 + b * d) (by fun_prop))
        (by filter_upwards [self_mem_nhdsWithin] with x hx using (hb x hx).1)
      simpa using this
    exact le_antisymm h1 h2
  have hac : a * c = 0 := by
    by_contra h0
    have h1 : 0 < |a * c| := abs_pos.2 h0
    have hx : 0 < (s + 1) / |a * c| := by positivity
    have h2 := hb _ hx
    rw [hbd, add_zero] at h2
    have h3 : |a * c * ((s + 1) / |a * c|) ^ 2| ≤ s * ((s + 1) / |a * c|) := abs_le.2 h2
    rw [abs_mul, abs_of_pos (pow_pos hx 2)] at h3
    have h4 : |a * c| * ((s + 1) / |a * c|) ^ 2 = (s + 1) * ((s + 1) / |a * c|) := by field_simp
    rw [h4] at h3
    linarith [mul_pos one_pos hx, le_of_mul_le_mul_right h3 hx]
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_mul, zero_sub] at hdet
    rw [zero_mul, zero_add] at hs
    linarith
  have hc : c = 0 := (mul_eq_zero.1 hac).resolve_left ha
  subst hc
  rw [mul_zero, sub_zero] at hdet
  have hd : d ≠ 0 := by rintro rfl; simp at hdet
  refine ⟨(mul_eq_zero.1 hbd).resolve_right hd, rfl, ?_⟩
  have : a / d = a * d / d ^ 2 := by field_simp
  rw [this]; positivity

/-- **Two charts of one region differ by a dilation**, if on the right half line both are off a set which contains the images of the
left half lines. -/
theorem chart_dil {F G : ℂ → ℂ} {V S : Set ℂ} (hFd : DifferentiableOn ℂ F H) (hFb : BijOn F H V) (hGd : DifferentiableOn ℂ G H)
    (hGb : BijOn G H V) (hFc : ContinuousOn F (closure H \ {0})) (hGc : ContinuousOn G (closure H \ {0}))
    (hFr : ∀ x : ℝ, 0 < x → F x ∉ S) (hFl : ∀ x : ℝ, x < 0 → F x ∈ S)
    (hGr : ∀ x : ℝ, 0 < x → G x ∉ S) (hGl : ∀ x : ℝ, x < 0 → G x ∈ S) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ closure H \ {0}, F z = G (r * z) := by
  obtain ⟨a, b, c, d, hdet, hM⟩ := N29_8Plane.exists_mob hFd hFb hGd hGb
  have hreal : ∀ x : ℝ, x ≠ 0 → c * x + d ≠ 0 → a * x + b ≠ 0 → F x = G (((a * x + b) / (c * x + d) : ℝ) : ℂ) := by
    intro x hx h1 h2
    have hy : (a * x + b) / (c * x + d) ≠ 0 := div_ne_zero h2 h1
    have t0 : Tendsto (fun ε : ℝ => (x : ℂ) + ε * Complex.I) (𝓝[>] 0) (𝓝[H] (x : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun ε : ℝ => (x : ℂ) + ε * Complex.I := by fun_prop
        have h3 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using h3
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        show 0 < ((x : ℂ) + ε * Complex.I).im
        simpa using hε
    have t1 : Tendsto F (𝓝[H] (x : ℂ)) (𝓝 (F x)) := (hFc _ (N48_1Fin.real_mem hx)).mono H_sub
    have t2 : Tendsto G (𝓝[H] (((a * x + b) / (c * x + d) : ℝ) : ℂ)) (𝓝 (G (((a * x + b) / (c * x + d) : ℝ) : ℂ))) :=
      (hGc _ (N48_1Fin.real_mem hy)).mono H_sub
    have t3 : Tendsto (realMobius a b c d) (𝓝[H] (x : ℂ)) (𝓝[H] (((a * x + b) / (c * x + d) : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using (hM z hz).1⟩
      have h3 : (c : ℂ) * x + d ≠ 0 := by exact_mod_cast h1
      have h4 : ContinuousAt (fun z : ℂ => ((a : ℂ) * z + b) / (c * z + d)) (x : ℂ) := by fun_prop (disch := exact h3)
      have h5 := h4.tendsto.mono_left (nhdsWithin_le_nhds (s := H))
      push_cast
      exact h5
    refine tendsto_nhds_unique (t1.comp t0) (((t2.comp t3).comp t0).congr' ?_)
    filter_upwards [t0.eventually self_mem_nhdsWithin] with ε hε
    exact (hM _ hε).2.symm
  obtain ⟨rfl, rfl, hr⟩ := sign_mob hdet fun x hx h1 h2 => by
    have h3 := hreal x hx h1 h2
    have hy : (a * x + b) / (c * x + d) ≠ 0 := div_ne_zero h2 h1
    rcases lt_or_gt_of_ne hx with h4 | h4 <;> rcases lt_or_gt_of_ne hy with h5 | h5
    · exact mul_pos_of_neg_of_neg h4 h5
    · exact absurd (h3 ▸ hFl x h4) (hGr _ h5)
    · exact absurd (h3 ▸ hGl _ h5 : F x ∈ S) (hFr x h4)
    · exact mul_pos h4 h5
  have hd : (d : ℂ) ≠ 0 := by
    have : d ≠ 0 := by rintro rfl; simp at hdet
    exact_mod_cast this
  have hH : EqOn F (fun z => G (((a / d : ℝ) : ℂ) * z)) H := fun z hz => by
    rw [(hM z hz).2]
    congr 1
    show ((a : ℂ) * z + (0 : ℝ)) / ((0 : ℝ) * z + d) = _
    push_cast
    rw [add_zero, zero_mul, zero_add]; ring
  have hr' : ((a / d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hm : MapsTo (fun z : ℂ => ((a / d : ℝ) : ℂ) * z) (closure H \ {0}) (closure H \ {0}) := fun z hz => by
    refine ⟨mem_clH.2 ?_, mul_ne_zero hr' hz.2⟩
    rw [Complex.im_ofReal_mul]; exact mul_nonneg hr.le (mem_clH.1 hz.1)
  exact ⟨a / d, hr, hH.of_subset_closure hFc (hGc.comp (by fun_prop) hm) H_sub fun z hz => hz.1⟩

end IGBlueprint.Lib.N40_4Fin
