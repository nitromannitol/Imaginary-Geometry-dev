import IGBlueprint.Lib.N79_1DkxTop

/-!
# Node 79.1, `ContactNext`: a line meets the inner edge in order

`order_up`: a proper line with a horizontal tail on the left, in the right half-plane, which comes twice to the imaginary axis above its tail comes the second time to a
higher point. `order_down`: the mirror image.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N79_1Dma

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Dkx
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N79_1RulOrd (Tail)

variable {f : ℝ → ℂ} {a : ℂ} {t' s : ℝ}

theorem order_up (hf : ProperLine f) (h : Tail f a) (h0 : 0 ≤ t') (hr : (f t').re = 0) (ha : a.im < (f t').im) (hs : t' < s) (hsr : (f s).re = 0)
    (hsa : a.im < (f s).im) : (f t').im < (f s).im := by
  by_contra hn
  have h1 : (f s).im ≠ (f t').im := fun e => hs.ne' (hf.inj (Complex.ext (hsr.trans hr.symm) e))
  have h2 : (f s).im < (f t').im := lt_of_le_of_ne (not_lt.1 hn) h1
  obtain ⟨M, hM, hloc⟩ := side_loc hf h h0 hr ha hs
  have hc : Tendsto (fun δ : ℝ => f s - (δ : ℂ)) (𝓝[>] 0) (𝓝 (f s)) := by
    have : Continuous fun δ : ℝ => f s - (δ : ℂ) := by fun_prop
    have h3 := this.tendsto 0
    simp only [Complex.ofReal_zero, sub_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, h4, h5⟩ := ((hc.eventually hM).and self_mem_nhdsWithin).exists
  have hδ : (0:ℝ) < δ := h5
  have hz : (f s - (δ : ℂ)).re < 0 := by simp [hsr, hδ]
  exact hloc _ h4 (h.above hf hz (by simpa using hsa)) ((hook_tail h h0 hr).below (hook_line hf h h0 hr) hz (by simpa using h2))

theorem order_down (hf : ProperLine f) (h : Tail f a) (h0 : 0 ≤ t') (hr : (f t').re = 0) (ha : (f t').im < a.im) (hs : t' < s) (hsr : (f s).re = 0)
    (hsa : (f s).im < a.im) : (f s).im < (f t').im := by
  have := order_up (N29_5.properLine_conj hf) (tail_conj h) h0 (by simpa using hr) (by simpa using ha) hs (by simpa using hsr) (by simpa using hsa)
  simpa using this

end IGBlueprint.Lib.N79_1Dma
