import IGBlueprint.Lib.CurvePartClock

/-! Two paths with the same class: a strictly increasing time change reads one
along the other, and the second has no repeated value over which the time
change could jump. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N29_6Fin
open IGBlueprint

variable {φ p : ℝ → Sph} {g : ℝ → ℝ}

/-- The time change with its end values. -/
def fill (g : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ 0 then 0 else if 1 ≤ x then 1 else g x

theorem fill_zero (g : ℝ → ℝ) : fill g 0 = 0 := by simp [fill]

theorem fill_one (g : ℝ → ℝ) : fill g 1 = 1 := by simp [fill]

theorem fill_mid (g : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : fill g x = g x := by
  simp [fill,not_le.2 hx.1,not_le.2 hx.2]

section
variable (hg : StrictMonoOn g (Ioo 0 1)) (hgI : ∀ x ∈ Ioo (0 : ℝ) 1, g x ∈ Icc (0 : ℝ) 1)
include hg hgI

theorem inner_mem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : g x ∈ Ioo (0 : ℝ) 1 := by
  have h1 : x/2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have h2 : (x+1)/2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  exact ⟨(hgI _ h1).1.trans_lt (hg h1 hx (by linarith [hx.1])),(hg hx h2 (by linarith [hx.2])).trans_le (hgI _ h2).2⟩

omit hg in
theorem fill_mem (x : ℝ) : fill g x ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt x 0 with h | h
  · simp [fill,h]
  · rcases le_or_gt 1 x with h' | h'
    · simp [fill,not_le.2 h,h']
    · rw [fill_mid g ⟨h,h'⟩]; exact hgI x ⟨h,h'⟩

theorem fill_mono : Monotone (fill g) := by
  intro x y hxy
  rcases le_or_gt x 0 with h | h
  · rw [show fill g x = 0 by simp [fill,h]]; exact (fill_mem hgI y).1
  · rcases le_or_gt 1 y with h' | h'
    · rw [show fill g y = 1 by simp [fill,not_le.2 (h.trans_le hxy),h']]; exact (fill_mem hgI x).2
    · rw [fill_mid g ⟨h,hxy.trans_lt h'⟩,fill_mid g ⟨h.trans_le hxy,h'⟩]
      exact hg.monotoneOn ⟨h,hxy.trans_lt h'⟩ ⟨h.trans_le hxy,h'⟩ hxy

end

/-- **Equality of classes.** -/
theorem curve_eq (hφ : ContinuousOn φ (Icc 0 1)) (hp : ContinuousOn p (Icc 0 1))
    (hg : StrictMonoOn g (Ioo 0 1)) (hgI : ∀ x ∈ Ioo (0 : ℝ) 1, g x ∈ Icc (0 : ℝ) 1)
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, φ x = p (g x)) (h1 : φ 1 = p 1)
    (hinf : ∀ ε > 0, ∃ x ∈ Ioo (0 : ℝ) 1, g x < ε)
    (hj : ∀ a b, 0 < a → a < b → b ≤ 1 → p a ≠ p b) : Curve.ofFun φ = Curve.ofFun p := by
  set G := fill g with hG
  have hm : Monotone G := fill_mono hg hgI
  have hGI : ∀ x, G x ∈ Icc (0 : ℝ) 1 := fill_mem hgI
  have hv (x₀ : ℝ) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (l : Filter ℝ) [l.NeBot] (hl : l ≤ 𝓝 x₀)
      (hli : ∀ᶠ x in l, x ∈ Ioo (0 : ℝ) 1) (a : ℝ) (ha : Tendsto G l (𝓝 a)) : φ x₀ = p a := by
    have haI : a ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto ha (Eventually.of_forall hGI)
    have h2 : Tendsto φ l (𝓝 (φ x₀)) := (hφ x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hl,hli.mono fun x hx => Ioo_subset_Icc_self hx⟩)
    have h3 : Tendsto (fun x => p (G x)) l (𝓝 (p a)) := (hp a haI).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨ha,Eventually.of_forall hGI⟩)
    refine tendsto_nhds_unique h2 (h3.congr' (hli.mono fun x hx => ?_))
    rw [hG,fill_mid g hx,h x hx]
  have hL (x₀ : ℝ) (h0 : 0 < x₀) (h1 : x₀ ≤ 1) : φ x₀ = p (Function.leftLim G x₀) :=
    hv x₀ ⟨h0.le,h1⟩ (𝓝[<] x₀) nhdsWithin_le_nhds (by
      filter_upwards [Ioo_mem_nhdsLT h0] with x hx using ⟨hx.1,hx.2.trans_le h1⟩) _ (hm.tendsto_leftLim x₀)
  have hR (x₀ : ℝ) (h0 : 0 ≤ x₀) (h1 : x₀ < 1) : φ x₀ = p (Function.rightLim G x₀) :=
    hv x₀ ⟨h0,h1.le⟩ (𝓝[>] x₀) nhdsWithin_le_nhds (by
      filter_upwards [Ioo_mem_nhdsGT h1] with x hx using ⟨h0.trans_lt hx.1,hx.2⟩) _ (hm.tendsto_rightLim x₀)
  have hpos (x₀ : ℝ) (h0 : 0 < x₀) (h1 : x₀ ≤ 1) : 0 < Function.leftLim G x₀ := by
    have hx : x₀/2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
    refine lt_of_lt_of_le ?_ (hm.le_leftLim (show x₀/2 < x₀ by linarith))
    rw [hG,fill_mid g hx]
    exact (inner_mem hg hgI hx).1
  have hr0 : Function.rightLim G 0 = 0 := by
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) ?_
    · obtain ⟨x,hx,hxε⟩ := hinf ε hε
      refine (hm.rightLim_le hx.1).trans_lt ?_
      rwa [hG,fill_mid g hx,zero_add]
    · have h2 : G 0 ≤ Function.rightLim G 0 := hm.le_rightLim le_rfl
      rwa [show G 0 = 0 from fill_zero g] at h2
  have hl1 : Function.leftLim G 1 = 1 := by
    have h2 : Function.leftLim G 1 ≤ 1 := by
      have := hm.leftLim_le (le_refl (1 : ℝ)); rwa [hG,fill_one] at this
    refine h2.eq_of_not_lt fun hlt => hj _ 1 (hpos 1 one_pos le_rfl) hlt le_rfl ?_
    rw [←hL 1 one_pos le_rfl,h1]
  have hc : ContinuousOn G (Icc 0 1) := by
    intro x hx
    rcases hx.1.eq_or_lt with h0 | h0
    · subst h0
      have ht := hm.tendsto_rightLim 0
      rw [hr0] at ht
      have h2 : ContinuousWithinAt G (Ioi 0) 0 := by rw [ContinuousWithinAt,hG,fill_zero]; exact ht
      exact (continuousWithinAt_Ioi_iff_Ici.1 h2).mono fun y hy => hy.1
    · rcases hx.2.eq_or_lt with h2 | h2
      · subst h2
        have ht := hm.tendsto_leftLim 1
        rw [hl1] at ht
        have h2 : ContinuousWithinAt G (Iio 1) 1 := by rw [ContinuousWithinAt,hG,fill_one]; exact ht
        exact (continuousWithinAt_Iio_iff_Iic.1 h2).mono fun y hy => hy.2
      · refine (hm.continuousAt_iff_leftLim_eq_rightLim.2 ?_).continuousWithinAt
        have hle : Function.leftLim G x ≤ Function.rightLim G x := (hm.leftLim_le le_rfl).trans (hm.le_rightLim le_rfl)
        have hle1 : Function.rightLim G x ≤ 1 := (hm.rightLim_le h2).trans (hGI 1).2
        refine hle.eq_of_not_lt fun hlt => hj _ _ (hpos x h0 h2.le) hlt hle1 ?_
        rw [←hL x h0 h2.le,←hR x h0.le h2]
  have he : Curve.ofFun φ = Curve.ofFun (p ∘ G) := by
    refine N5_2.ofFun_congr fun x hx => ?_
    rcases hx.1.eq_or_lt with h0 | h0
    · subst h0
      rw [hR 0 le_rfl one_pos,hr0,Function.comp_apply,hG,fill_zero]
    · rcases hx.2.eq_or_lt with h2 | h2
      · subst h2
        rw [Function.comp_apply,hG,fill_one,h1]
      · rw [Function.comp_apply,hG,fill_mid g ⟨h0,h2⟩,h x ⟨h0,h2⟩]
  rw [he]
  exact N5_2.ofFun_comp hp (fun u _ => hGI u) hc (hm.monotoneOn _) (fill_zero g) (fill_one g)

end IGBlueprint.Lib.N29_6Fin
