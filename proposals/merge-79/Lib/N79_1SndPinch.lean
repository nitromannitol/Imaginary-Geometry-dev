import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1SndCrossLanding
import IGBlueprint.Lib.N79_1SndLine2Root
import IGBlueprint.Lib.N79_1SndTailRoot
import IGBlueprint.Lib.N79_1SndRayBase

/-!
# Two heights of the inner edge of a strip read at one point

`pinch`: if `Φ` reads two heights `y < y'` of the inner edge at one point `a`, the image of the crosscut from `y i` to `y' i`
closes to a loop through `a`.  Its inside `U` is bounded, holds a boundary value of some height in between, holds no boundary
value of a height outside `[y, y']`, and swallows every connected set which meets it, misses the image and misses `a`.
-/

set_option autoImplicit false

noncomputable section
namespace IGBlueprint.Root79Tail

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2
open Set Filter Topology Complex Metric IGBlueprint.Lib.N79_1RingEdge
open scoped Real Classical

theorem pinch {mI mJ : ℝ} {Q P Φ : ℂ → ℂ} (h : Read mI mJ Q P Φ) {φ : ℝ → ℂ} {y y' : ℝ} (hlt : y < y') {a : ℂ}
    (hφ : ∀ s ∈ Icc y y', Tendsto Φ (𝓝[strip mJ] (s * I)) (𝓝 (φ s))) (hφi : ∀ s ∈ Icc y y', φ s ∉ Φ '' strip mJ)
    (ha : φ y = a) (ha' : φ y' = a) :
    ∃ U : Set ℂ, IsOpen U ∧ Bornology.IsBounded U ∧ a ∉ U ∧
      (∀ S : Set ℂ, IsPreconnected S → a ∉ S → Disjoint S (Φ '' strip mJ) → (S ∩ U).Nonempty → S ⊆ U) ∧
      (∃ s ∈ Ioo y y', φ s ∈ U) ∧
      (∀ s ∉ Icc y y', ∀ b, Tendsto Φ (𝓝[strip mJ] (s * I)) (𝓝 b) → b ∉ U) := by
  have hyI : y ∈ Icc y y' := ⟨le_rfl, hlt.le⟩
  have hy'I : y' ∈ Icc y y' := ⟨hlt.le, le_rfl⟩
  have hy : Tendsto Φ (𝓝[strip mJ] (y * I)) (𝓝 a) := ha ▸ hφ y hyI
  have hy' : Tendsto Φ (𝓝[strip mJ] (y' * I)) (𝓝 a) := ha' ▸ hφ y' hy'I
  have haΦ : a ∉ Φ '' strip mJ := ha ▸ hφi y hyI
  set ε : ℝ := mJ / 2 with hε
  have hε0 : 0 < ε := by have := h.posJ; positivity
  have hεm : ε < mJ := by have := h.posJ; rw [hε]; linarith
  set L : ℝ := y' - y with hL
  have hL0 : 0 < L := sub_pos.2 hlt
  set σ : ℝ → ℂ := fun t => ⟨ε * Real.sin (π * t), y + t * L⟩ with hσ
  have hσc : Continuous σ := by
    have e : σ = fun t => ((ε * Real.sin (π * t) : ℝ) : ℂ) + ((y + t * L : ℝ) : ℂ) * I := by
      funext t
      exact Complex.mk_eq_add_mul_I _ _
    rw [e]
    fun_prop
  have hsin : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < Real.sin (π * t) := fun t ht =>
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) (by nlinarith [Real.pi_pos, ht.2])
  have hσS : ∀ t ∈ Ioo (0 : ℝ) 1, σ t ∈ strip mJ := fun t ht =>
    ⟨mul_pos hε0 (hsin t ht), (mul_le_of_le_one_right hε0.le (Real.sin_le_one _)).trans_lt hεm⟩
  set u : ℝ → ℂ := fun t => if t ∈ Ioo (0 : ℝ) 1 then Φ (σ t) else a with hu
  have huin : ∀ t ∈ Ioo (0 : ℝ) 1, u t = Φ (σ t) := fun t ht => if_pos ht
  have huout : ∀ t ∉ Ioo (0 : ℝ) 1, u t = a := fun t ht => if_neg ht
  have hend : ∀ (t0 yv : ℝ), t0 ∉ Ioo (0 : ℝ) 1 → σ t0 = yv * I →
      Tendsto Φ (𝓝[strip mJ] (yv * I)) (𝓝 a) → ContinuousWithinAt u (Icc 0 1) t0 := by
    intro t0 yv ht0 hσ0 ht
    have h1 : Tendsto u (𝓝[Icc 0 1 ∩ Ioo 0 1] t0) (𝓝 a) := by
      have h2 : Tendsto σ (𝓝[Icc 0 1 ∩ Ioo 0 1] t0) (𝓝[strip mJ] (yv * I)) := by
        rw [← hσ0]
        exact tendsto_nhdsWithin_iff.2 ⟨(hσc.tendsto t0).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun t ht => hσS t ht.2⟩
      exact (ht.comp h2).congr' (eventually_nhdsWithin_of_forall fun t ht => (huin t ht.2).symm)
    have h3 : Tendsto u (𝓝[Icc 0 1 \ Ioo 0 1] t0) (𝓝 a) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (huout t ht.2).symm)
    rw [ContinuousWithinAt, huout t0 ht0, ← inter_union_sdiff (Icc (0 : ℝ) 1) (Ioo 0 1), nhdsWithin_union, tendsto_sup]
    exact ⟨h1, h3⟩
  have huc : ContinuousOn u (Icc 0 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0]
      refine hend 0 y (by simp) ?_ hy
      apply Complex.ext <;> simp [hσ]
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1]
      refine hend 1 y' (by simp) ?_ hy'
      apply Complex.ext <;> simp [hσ, hL]
    have htm : t ∈ Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
    have h2 : u =ᶠ[𝓝 t] fun s => Φ (σ s) := eventually_of_mem (isOpen_Ioo.mem_nhds htm) huin
    have h3 : ContinuousAt (fun s => Φ (σ s)) t :=
      (h.cont.continuousAt ((isOpen_strip mJ).mem_nhds (hσS t htm))).comp hσc.continuousAt
    exact (h3.congr h2.symm).continuousWithinAt
  have hinjσ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, Φ (σ s) = Φ (σ t) → s = t := by
    intro s hs t ht e
    have h1 := congrArg Complex.im (h.injOn (hσS s hs) (hσS t ht) e)
    simp only [hσ] at h1
    exact mul_right_cancel₀ hL0.ne' (add_left_cancel h1)
  have hui : InjOn u (Ico 0 1) := by
    intro s hs t ht e
    have key : ∀ x ∈ Ico (0 : ℝ) 1, x ∉ Ioo (0 : ℝ) 1 → x = 0 := fun x hx hn => by
      by_contra h0
      exact hn ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), hx.2⟩
    by_cases hsI : s ∈ Ioo (0 : ℝ) 1 <;> by_cases htI : t ∈ Ioo (0 : ℝ) 1
    · rw [huin s hsI, huin t htI] at e
      exact hinjσ s hsI t htI e
    · rw [huin s hsI, huout t htI] at e
      exact absurd ⟨_, hσS s hsI, e⟩ haΦ
    · rw [huout s hsI, huin t htI] at e
      exact absurd ⟨_, hσS t htI, e.symm⟩ haΦ
    · rw [key s hs hsI, key t ht htI]
  have hu01 : u 0 = u 1 := by
    rw [huout 0 (by simp), huout 1 (by simp)]
  set Γ := u '' Icc 0 1 with hΓ
  have hJ := IGBlueprint.Lib.N74_1Jordan.jordan_of_loop huc hui hu01
  obtain ⟨x1, hx1, x0, hx0, hb1, hb0, -, hcompl, hf1, -⟩ :=
    InteractingSLE.Foundations.Jordan.jordan_curve_components_complex hJ
  set C1 := connectedComponentIn Γᶜ x1 with hC1
  set C0 := connectedComponentIn Γᶜ x0 with hC0
  have haΓ : a ∈ Γ := ⟨0, ⟨le_rfl, zero_le_one⟩, huout 0 (by simp)⟩
  have hΓΦ : ∀ t ∈ Ioo (0 : ℝ) 1, Φ (σ t) ∈ Γ := fun t ht => ⟨t, Ioo_subset_Icc_self ht, huin t ht⟩
  have hΓc : ∀ z ∈ Γ, z = a ∨ ∃ t ∈ Ioo (0 : ℝ) 1, z = Φ (σ t) := by
    rintro z ⟨t, -, rfl⟩
    by_cases htI : t ∈ Ioo (0 : ℝ) 1
    · exact Or.inr ⟨t, htI, huin t htI⟩
    · exact Or.inl (huout t htI)
  have hC1o : IsOpen C1 := hJ.elim fun _ _ => by
    have hΓcl : IsClosed Γ := (isCompact_Icc.image_of_continuousOn huc).isClosed
    exact hΓcl.isOpen_compl.connectedComponentIn
  have hC1Γ : ∀ z ∈ C1, z ∉ Γ := fun z hz => connectedComponentIn_subset Γᶜ x1 hz
  have hin : ∀ S : Set ℂ, IsPreconnected S → S ⊆ Γᶜ → ∀ z ∈ S, z ∈ C1 → S ⊆ C1 := by
    intro S hS hSΓ z hzS hz
    rw [hC1, connectedComponentIn_eq hz]
    exact hS.subset_connectedComponentIn hzS hSΓ
  have hunb : ∀ S : Set ℂ, IsPreconnected S → S ⊆ Γᶜ → ¬ Bornology.IsBounded S → ∀ z ∈ S, z ∉ C1 := by
    intro S hS hSΓ hb z hzS hz
    exact hb (hb1.subset (hin S hS hSΓ z hzS hz))
  -- the two sides of the crosscut
  set D1 : Set ℂ := (fun x : ℝ × ℝ => (⟨x.1 * (ε * Real.sin (π * x.2)), y + x.2 * L⟩ : ℂ)) '' (Ioo 0 1 ×ˢ Ioo 0 1) with hD1
  set D2 : Set ℂ := {w | w ∈ strip mJ ∧ (w.im ∈ Ioo y y' → ε * Real.sin (π * ((w.im - y) / L)) < w.re)} with hD2
  have hD1c : IsPreconnected D1 := by
    refine (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
    have e : (fun x : ℝ × ℝ => (⟨x.1 * (ε * Real.sin (π * x.2)), y + x.2 * L⟩ : ℂ)) =
        fun x => ((x.1 * (ε * Real.sin (π * x.2)) : ℝ) : ℂ) + ((y + x.2 * L : ℝ) : ℂ) * I := by
      funext x
      exact Complex.mk_eq_add_mul_I _ _
    rw [e]
    fun_prop
  have hD1m : ∀ w, w ∈ D1 ↔ w.im ∈ Ioo y y' ∧ 0 < w.re ∧ w.re < ε * Real.sin (π * ((w.im - y) / L)) := by
    intro w
    constructor
    · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      have e : (y + t * L - y) / L = t := by field_simp; ring
      have hp := mul_pos hε0 (hsin t ht)
      dsimp only
      rw [e]
      refine ⟨⟨?_, ?_⟩, mul_pos hs.1 hp, ?_⟩
      · nlinarith [mul_pos ht.1 hL0]
      · have : t * L < 1 * L := mul_lt_mul_of_pos_right ht.2 hL0
        rw [hL] at this ⊢
        linarith
      · calc s * (ε * Real.sin (π * t)) < 1 * (ε * Real.sin (π * t)) := mul_lt_mul_of_pos_right hs.2 hp
          _ = _ := one_mul _
    · rintro ⟨him, hre, hlt'⟩
      set t := (w.im - y) / L with ht
      have htI : t ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨div_pos (by linarith [him.1]) hL0, (div_lt_one hL0).2 ?_⟩
        rw [hL]; linarith [him.2]
      have hp := mul_pos hε0 (hsin t htI)
      refine ⟨(w.re / (ε * Real.sin (π * t)), t), ⟨⟨div_pos hre hp, (div_lt_one hp).2 hlt'⟩, htI⟩, ?_⟩
      apply Complex.ext
      · show w.re / (ε * Real.sin (π * t)) * (ε * Real.sin (π * t)) = w.re
        rw [div_mul_cancel₀ _ hp.ne']
      · show y + t * L = w.im
        rw [ht, div_mul_cancel₀ _ hL0.ne']; ring
  have hD1S : D1 ⊆ strip mJ := by
    intro w hw
    obtain ⟨-, h1, h2⟩ := (hD1m w).1 hw
    exact ⟨h1, h2.trans ((mul_le_of_le_one_right hε0.le (Real.sin_le_one _)).trans_lt hεm)⟩
  have hsplit : ∀ w ∈ strip mJ, w ∈ D1 ∨ w ∈ D2 ∨ ∃ t ∈ Ioo (0 : ℝ) 1, w = σ t := by
    intro w hw
    by_cases h2 : w ∈ D2
    · exact Or.inr (Or.inl h2)
    have h3 : w.im ∈ Ioo y y' ∧ w.re ≤ ε * Real.sin (π * ((w.im - y) / L)) := by
      by_contra h3
      exact h2 ⟨hw, fun him => not_le.1 fun hle => h3 ⟨him, hle⟩⟩
    rcases h3.2.lt_or_eq with h4 | h4
    · exact Or.inl ((hD1m w).2 ⟨h3.1, hw.1, h4⟩)
    refine Or.inr (Or.inr ⟨(w.im - y) / L, ⟨div_pos (by linarith [h3.1.1]) hL0, (div_lt_one hL0).2 ?_⟩, ?_⟩)
    · rw [hL]; linarith [h3.1.2]
    apply Complex.ext
    · exact h4
    · show w.im = y + (w.im - y) / L * L
      rw [div_mul_cancel₀ _ hL0.ne']; ring
  have hout : ∀ w ∈ strip mJ, (∀ t ∈ Ioo (0 : ℝ) 1, w ≠ σ t) → Φ w ∉ Γ := by
    intro w hw hne' hz
    rcases hΓc _ hz with e | ⟨t, ht, e⟩
    · exact haΦ ⟨w, hw, e⟩
    · exact hne' t ht (h.injOn hw (hσS t ht) e)
  have hD1σ : ∀ w ∈ D1, ∀ t ∈ Ioo (0 : ℝ) 1, w ≠ σ t := by
    rintro w hw t ht rfl
    have h1 := ((hD1m _).1 hw).2.2
    have e : (y + t * L - y) / L = t := by field_simp; ring
    simp only [hσ, e] at h1
    exact lt_irrefl _ h1
  have hD2σ : ∀ w ∈ D2, ∀ t ∈ Ioo (0 : ℝ) 1, w ≠ σ t := by
    rintro w hw t ht rfl
    have e : (y + t * L - y) / L = t := by field_simp; ring
    have him : (σ t).im ∈ Ioo y y' := by
      refine ⟨by show y < y + t * L; nlinarith [mul_pos ht.1 hL0], ?_⟩
      show y + t * L < y'
      have : t * L < 1 * L := mul_lt_mul_of_pos_right ht.2 hL0
      rw [hL] at this ⊢
      linarith
    have h1 := hw.2 him
    simp only [hσ, e] at h1
    exact lt_irrefl _ h1
  -- the far side is unbounded
  set E : Set ℂ := {w | w.re ∈ Ioo ε mJ} with hE
  have hEc : IsPreconnected E := ((convex_Ioo ε mJ).linear_preimage reLm).isPreconnected
  have hED : E ⊆ D2 := by
    intro w hw
    exact ⟨⟨hε0.trans hw.1, hw.2⟩, fun _ => (mul_le_of_le_one_right hε0.le (Real.sin_le_one _)).trans_lt hw.1⟩
  set w0 : ℂ := (((ε + mJ) / 2 : ℝ) : ℂ) with hw0
  have hw0E : w0 ∈ E := by
    show w0.re ∈ Ioo ε mJ
    rw [hw0, ofReal_re]
    exact ⟨by linarith, by linarith⟩
  have hD2c : IsPreconnected D2 := by
    refine isPreconnected_of_forall w0 fun w hw => ?_
    set b : ℝ := max w.re ((ε + mJ) / 2) with hb
    set S : Set ℂ := (fun x : ℝ => (⟨x, w.im⟩ : ℂ)) '' Icc w.re b with hS
    have hbm : b < mJ := max_lt hw.1.2 (by linarith)
    have hSD : S ⊆ D2 := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨hw.1.1.trans_le hx.1, hx.2.trans_lt hbm⟩, fun him => (hw.2 him).trans_le hx.1⟩
    have hbE : (⟨b, w.im⟩ : ℂ) ∈ E :=
      ⟨lt_of_lt_of_le (by linarith : ε < (ε + mJ) / 2) (le_max_right _ _), hbm⟩
    have hSc : IsPreconnected S := by
      refine isPreconnected_Icc.image _ (Continuous.continuousOn ?_)
      have e : (fun x : ℝ => (⟨x, w.im⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (w.im : ℂ) * I := by
        funext x
        exact Complex.mk_eq_add_mul_I _ _
      rw [e]
      fun_prop
    refine ⟨E ∪ S, union_subset hED hSD, Or.inl hw0E, Or.inr ⟨w.re, ⟨le_rfl, le_max_left _ _⟩, rfl⟩, ?_⟩
    exact hEc.union _ hbE ⟨b, ⟨le_max_left _ _, le_rfl⟩, rfl⟩ hSc
  obtain ⟨k, hk, hs⟩ := h.shift
  have hΦD2 : ∀ w ∈ D2, Φ w ∉ C1 := by
    intro w hw
    refine hunb (Φ '' D2) (hD2c.image Φ (h.cont.mono fun z hz => hz.1)) ?_ ?_ _ (mem_image_of_mem Φ hw)
    · rintro _ ⟨z, hz, rfl⟩
      exact hout z hz.1 (hD2σ z hz)
    · intro hb
      obtain ⟨M, hM⟩ := hb.exists_norm_le
      have hw0S : w0 ∈ strip mJ := (hED hw0E).1
      obtain ⟨n, hn⟩ := exists_nat_gt (M + ‖Φ w0‖)
      have hm : w0 + (n : ℤ) * τ ∈ D2 := hED (show (w0 + (n : ℤ) * τ).re ∈ Ioo ε mJ by rw [add_int_re]; exact hw0E)
      have h1 := hM _ (mem_image_of_mem Φ hm)
      rw [hs w0 hw0S] at h1
      have h2 : ‖(((n : ℤ) : ℂ) * (k : ℂ) * τ)‖ ≤ M + ‖Φ w0‖ := by
        have := norm_sub_le (Φ w0 + ((n : ℤ) : ℂ) * (k : ℂ) * τ) (Φ w0)
        rw [add_sub_cancel_left] at this
        linarith
      have h3 : (n : ℝ) ≤ ‖(((n : ℤ) : ℂ) * (k : ℂ) * τ)‖ := by
        have h4 : (1 : ℝ) ≤ ‖(k : ℂ)‖ := by
          rw [Complex.norm_intCast]
          exact_mod_cast Int.one_le_abs hk
        have h5 : (1 : ℝ) ≤ ‖τ‖ := by
          have e : ‖τ‖ = 2 * π := by
            simp [τ, abs_of_pos Real.pi_pos]
          rw [e]; linarith [Real.pi_gt_three]
        rw [norm_mul, norm_mul, Int.cast_natCast, Complex.norm_natCast]
        calc (n : ℝ) = n * 1 * 1 := by ring
          _ ≤ n * ‖(k : ℂ)‖ * ‖τ‖ := by gcongr
      linarith
  have hΦD1 : Φ '' D1 ⊆ C1 := by
    have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h1 : Φ (σ (1 / 2)) ∈ closure C1 := by
      have : Φ (σ (1 / 2)) ∈ frontier C1 := by rw [hf1]; exact hΓΦ _ h12
      exact frontier_subset_closure this
    have h2 : Φ '' strip mJ ∈ 𝓝 (Φ (σ (1 / 2))) := by
      have hw := hσS _ h12
      have h3 : 𝓝 (Φ (σ (1 / 2))) ≤ map Φ (𝓝 (σ (1 / 2))) := by
        have han : AnalyticAt ℂ Φ (σ (1 / 2)) := h.differentiableOn.analyticOnNhd (isOpen_strip mJ) _ hw
        exact han.eventually_constant_or_nhds_le_map_nhds.resolve_left (h.not_const_near hw)
      exact h3 (image_mem_map ((isOpen_strip mJ).mem_nhds hw))
    obtain ⟨z, ⟨w, hw, e⟩, hz⟩ := mem_closure_iff_nhds.1 h1 _ h2
    have hw1 : w ∈ D1 := by
      rcases hsplit w hw with h4 | h4 | ⟨t, ht, rfl⟩
      · exact h4
      · exact absurd (e ▸ hz) (hΦD2 w h4)
      · exact absurd (e ▸ hΓΦ t ht) (hC1Γ z hz)
    refine hin _ (hD1c.image Φ (h.cont.mono hD1S)) ?_ _ (mem_image_of_mem Φ hw1) (e ▸ hz)
    rintro _ ⟨v, hv, rfl⟩
    exact hout v (hD1S hv) (hD1σ v hv)
  refine ⟨C1, hC1o, hb1, fun h => hC1Γ a h haΓ, ?_, ?_, ?_⟩
  · intro S hS haS hdis ⟨z, hzS, hz⟩
    refine hin S hS (fun w hw hwΓ => ?_) z hzS hz
    rcases hΓc w hwΓ with e | ⟨t, ht, e⟩
    · exact haS (e ▸ hw)
    · exact disjoint_left.1 hdis hw ⟨σ t, hσS t ht, e.symm⟩
  · set c : ℝ := y + L / 4 with hc
    set d : ℝ := y + L / 2 with hd
    have hcd : c < d := by rw [hc, hd]; linarith
    have hsub : Icc c d ⊆ Ioo y y' := by
      intro s hs
      have h1 := hs.1
      have h2 := hs.2
      rw [hc] at h1
      rw [hd] at h2
      exact ⟨by linarith, by rw [hL] at h2; linarith [hL0]⟩
    have hne := h.edge_not_const hcd (φ := φ) (fun s hs => hφ s (Ioo_subset_Icc_self (hsub hs))) (b := a)
    obtain ⟨s, hs, hsa⟩ : ∃ s ∈ Icc c d, φ s ≠ a := by
      by_contra hcon
      exact hne fun s hs => by_contra fun h' => hcon ⟨s, hs, h'⟩
    have hsI := hsub hs
    refine ⟨s, hsI, ?_⟩
    set t : ℝ := (s - y) / L with ht
    have htI : t ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨div_pos (by linarith [hsI.1]) hL0, (div_lt_one hL0).2 ?_⟩
      rw [hL]; linarith [hsI.2]
    have hp := mul_pos hε0 (hsin t htI)
    have hcl : ((s : ℂ) * I) ∈ closure D1 := by
      refine Metric.mem_closure_iff.2 fun r hr => ?_
      set x : ℝ := min (r / 2) (ε * Real.sin (π * t) / 2) with hx
      have hx0 : 0 < x := lt_min (by linarith) (by linarith)
      refine ⟨(x : ℂ) + (s : ℂ) * I, (hD1m _).2 ?_, ?_⟩
      · have e1 : ((x : ℂ) + (s : ℂ) * I).im = s := by simp
        have e2 : ((x : ℂ) + (s : ℂ) * I).re = x := by simp
        rw [e1, e2, ← ht]
        exact ⟨hsI, hx0, lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
      · rw [dist_comm, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_of_nonneg hx0.le]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    haveI : (𝓝[D1] ((s : ℂ) * I)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hq : φ s ∈ closure C1 := by
      refine mem_closure_of_tendsto ((hφ s (Ioo_subset_Icc_self hsI)).mono_left (nhdsWithin_mono _ hD1S)) ?_
      exact eventually_mem_nhdsWithin.mono fun w hw => hΦD1 (mem_image_of_mem Φ hw)
    rw [closure_eq_self_union_frontier, hf1] at hq
    rcases hq with hq | hq
    · exact hq
    rcases hΓc _ hq with e | ⟨u', hu', e⟩
    · exact absurd e hsa
    · exact absurd ⟨σ u', hσS u' hu', e.symm⟩ (hφi s (Ioo_subset_Icc_self hsI))
  · intro s hs b hb hbC
    have hev : ∀ᶠ w in 𝓝[strip mJ] ((s : ℂ) * I), Φ w ∈ C1 := hb (hC1o.mem_nhds hbC)
    have hoff : ∀ᶠ w in 𝓝 ((s : ℂ) * I), w.im ∉ Ioo y y' := by
      have h1 : Tendsto Complex.im (𝓝 ((s : ℂ) * I)) (𝓝 s) := by
        have := Complex.continuous_im.tendsto ((s : ℂ) * I)
        simpa using this
      have h2 : (Icc y y')ᶜ ∈ 𝓝 s := isClosed_Icc.isOpen_compl.mem_nhds hs
      exact (h1.eventually_mem h2).mono fun w hw hin' => hw (Ioo_subset_Icc_self hin')
    have hcl : ((s : ℂ) * I) ∈ closure (strip mJ) := by
      refine Metric.mem_closure_iff.2 fun r hr => ?_
      set x : ℝ := min (r / 2) (mJ / 2) with hx
      have hx0 : 0 < x := lt_min (by linarith) (by linarith [h.posJ])
      refine ⟨(x : ℂ) + (s : ℂ) * I, ?_, ?_⟩
      · show ((x : ℂ) + (s : ℂ) * I).re ∈ Ioo 0 mJ
        have e2 : ((x : ℂ) + (s : ℂ) * I).re = x := by simp
        rw [e2]
        exact ⟨hx0, lt_of_le_of_lt (min_le_right _ _) (by linarith [h.posJ])⟩
      · rw [dist_comm, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_of_nonneg hx0.le]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    haveI : (𝓝[strip mJ] ((s : ℂ) * I)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    obtain ⟨w, ⟨hwC, hwoff⟩, hwS⟩ :=
      ((hev.and (hoff.filter_mono nhdsWithin_le_nhds)).and eventually_mem_nhdsWithin).exists
    exact hΦD2 w ⟨hwS, fun him => absurd him hwoff⟩ hwC

/-- **The extended reading map is injective on one period of the inner edge**, and a point of the old inner edge which is not on the
new piece of the line is read at one height of the whole inner edge. -/
theorem base_inj {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (hg : Grown I J A T Φ) (hc : Closes I J Φ Φc) :
    (∀ (k : ℤ), InjOn (fun y : ℝ => Φc (y * Complex.I))
      (Icc (J.driver + k * (2 * π)) (J.driver + k * (2 * π) + 2 * π))) ∧
    ∀ y y' : ℝ, Φc (y * Complex.I) = Φc (y' * Complex.I) →
      (∀ (n : ℤ), ∀ u ∈ Icc (0 : ℝ) 1, value ((A.part 0 T).run u) + n * τ ≠ Φc (y * Complex.I)) → y = y' := by
  have hI := hg.markI
  have hJ := hg.markJ
  have hr := hg.reads
  have h := read_facts I J Φ hI hJ hg.outer hr.1 hr.2.1
  have sI := strip_facts I hI
  have sJ := strip_facts J hJ
  obtain ⟨αc, αi, -, h0, hre, h1, -, htr, -, -⟩ := line_facts I J A T hI hg.line hg.time hg.stub
  set α : ℝ → ℂ := fun u => value ((A.part 0 T).run u) with hα
  have mI : 0 < I.modulus := h.posI
  have mJ : 0 < J.modulus := h.posJ
  have zre : ∀ y : ℝ, ((y : ℂ) * Complex.I).re = 0 := fun y => by simp
  have zmem : ∀ y : ℝ, (y : ℂ) * Complex.I ∈ closedStrip J.modulus := fun y =>
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 J.modulus by rw [zre]; exact ⟨le_rfl, mJ.le⟩
  have nb : ∀ y : ℝ, (𝓝[strip J.modulus] ((y : ℂ) * Complex.I)).NeBot := by
    intro y
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun r hr => ?_)
    set x : ℝ := min (r / 2) (J.modulus / 2) with hx
    have hx0 : 0 < x := lt_min (by linarith) (by linarith)
    refine ⟨(x : ℂ) + (y : ℂ) * Complex.I, ?_, ?_⟩
    · show ((x : ℂ) + (y : ℂ) * Complex.I).re ∈ Ioo 0 J.modulus
      have e2 : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
      rw [e2]
      exact ⟨hx0, lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
    · rw [dist_comm, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have sub : strip J.modulus ⊆ closedStrip J.modulus := fun z hz => ⟨hz.1.le, hz.2.le⟩
  -- boundary values
  have lim : ∀ y : ℝ, Tendsto Φ (𝓝[strip J.modulus] ((y : ℂ) * Complex.I)) (𝓝 (Φc (y * Complex.I))) := by
    intro y
    exact ((hc.cont _ (zmem y)).mono_left (nhdsWithin_mono _ sub)).congr'
      (eventually_mem_nhdsWithin.mono fun z hz => hc.eq hz)
  -- one turn is one turn
  obtain ⟨k0, hk0, hs⟩ := h.shift
  have k1 : k0 = 1 := by
    obtain ⟨M, hM⟩ := hc.near
    by_contra hk
    have w0 : ((J.modulus / 2 : ℝ) : ℂ) ∈ strip J.modulus := by
      show ((J.modulus / 2 : ℝ) : ℂ).re ∈ Ioo 0 J.modulus
      rw [ofReal_re]; exact ⟨by linarith, by linarith⟩
    set w : ℂ := ((J.modulus / 2 : ℝ) : ℂ) with hw
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * M)
    have wn := add_int_mem w0 (n : ℤ)
    have a1 := hM w (sub w0)
    have a2 := hM _ (sub wn)
    rw [hc.eq w0] at a1
    rw [hc.eq wn, hs w w0, add_int_im] at a2
    have e : (Φ w + ((n : ℤ) : ℂ) * (k0 : ℂ) * τ).im = (Φ w).im + (n : ℝ) * (k0 : ℝ) * (2 * π) := by
      have : ((n : ℤ) : ℂ) * (k0 : ℂ) * τ = (((n : ℤ) * k0 : ℤ) : ℂ) * τ := by push_cast; ring
      rw [this, add_int_im]; push_cast; ring
    rw [e] at a2
    have hk' : (1 : ℝ) ≤ |(k0 : ℝ) - 1| := by
      have : (1 : ℤ) ≤ |k0 - 1| := Int.one_le_abs (sub_ne_zero.2 hk)
      exact_mod_cast this
    have d : |(n : ℝ) * ((k0 : ℝ) - 1) * (2 * π)| ≤ 2 * M := by
      have e2 : (n : ℝ) * ((k0 : ℝ) - 1) * (2 * π) =
          ((Φ w).im + (n : ℝ) * (k0 : ℝ) * (2 * π) - (w.im + ((n : ℤ) : ℝ) * (2 * π))) - ((Φ w).im - w.im) := by
        push_cast; ring
      rw [e2]
      refine (abs_sub _ _).trans ?_
      linarith
    rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at d
    have : (n : ℝ) ≤ (n : ℝ) * |(k0 : ℝ) - 1| * (2 * π) := by
      have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have : (n : ℝ) * 1 * 1 ≤ (n : ℝ) * |(k0 : ℝ) - 1| * (2 * π) := by
        gcongr
        linarith [Real.pi_gt_three]
      linarith
    linarith
  have per : ∀ (y : ℝ) (n : ℤ), Φc (((y + n * (2 * π) : ℝ) : ℂ) * Complex.I) = Φc (y * Complex.I) + n * τ := by
    intro y n
    have e : ((y + n * (2 * π) : ℝ) : ℂ) * Complex.I = (y : ℂ) * Complex.I + n * τ := by
      simp [τ]; ring
    have move : Tendsto (fun w : ℂ => w + n * τ) (𝓝[strip J.modulus] ((y : ℂ) * Complex.I))
        (𝓝[strip J.modulus] (((y + n * (2 * π) : ℝ) : ℂ) * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun w hw => add_int_mem hw n⟩
      rw [e]
      exact ((continuous_id.add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    have a1 := (lim (y + n * (2 * π))).comp move
    have a2 : Tendsto (Φ ∘ fun w : ℂ => w + n * τ) (𝓝[strip J.modulus] ((y : ℂ) * Complex.I))
        (𝓝 (Φc (y * Complex.I) + n * τ)) := by
      refine ((lim y).add_const (n * τ)).congr' (eventually_mem_nhdsWithin.mono fun w hw => ?_)
      show Φ w + n * τ = Φ (w + n * τ)
      rw [hs w hw, k1]; push_cast; ring
    haveI := nb y
    exact tendsto_nhds_unique a1 a2
  have tip : Φc (J.driver * Complex.I) = α 1 := by
    haveI := nb J.driver
    have : Tendsto Φ (𝓝[strip J.modulus] ((J.driver : ℂ) * Complex.I)) (𝓝 (value (A.part 0 T).finish)) := hr.2.2.2.1
    rw [tendsto_nhds_unique (lim J.driver) this, ← h1]
  -- the boundary values miss the image, and lie on the old inner edge or on the new piece
  have logv : ∀ y : ℝ, J.logPoint (y * Complex.I) ∈ J.stub.trace := fun y => sJ.edge _ (zre y)
  have notimg : ∀ y : ℝ, Φc (y * Complex.I) ∉ Φ '' strip J.modulus := by
    rintro y ⟨w, hw, e⟩
    have e2 : J.logPoint w = J.logPoint (y * Complex.I) := by
      rw [← (hr.2.1 w hw).2, e, hc.comm _ (zmem y)]
    have hmem := sJ.mem w hw
    exact hmem.2 fun h3 => connectedComponentIn_subset _ _ h3 (e2 ▸ logv y)
  have onbd : ∀ y : ℝ, (Φc (y * Complex.I)).re = 0 ∨
      ∃ u ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, Φc (y * Complex.I) = α u + n * τ := by
    intro y
    set z := Φc (y * Complex.I) with hz
    have zc := hc.maps _ (zmem y)
    rw [← hz] at zc
    have zm : z.re ≠ I.modulus := fun e => by
      have := (hc.edge _ (zmem y)).2 (by rw [← hz]; exact e)
      rw [zre] at this
      exact mJ.ne this
    have zlt : z.re < I.modulus := lt_of_le_of_ne zc.2 zm
    rcases zc.1.lt_or_eq with hpos | hzero
    swap
    · exact Or.inl hzero.symm
    have hzJ : I.logPoint z ∈ J.stub.trace := by rw [hz, hc.comm _ (zmem y)]; exact logv y
    have hznI : I.logPoint z ∉ I.stub.trace := fun h'' =>
      (sI.mem z ⟨hpos, zlt⟩).2 fun h3 => connectedComponentIn_subset _ _ h3 h''
    rw [htr] at hzJ
    rcases hzJ with h'' | ⟨u, hu, e2⟩
    · exact absurd h'' hznI
    have e3 : I.logPoint (α u) = I.logPoint z := e2
    rcases (hre u hu).1.lt_or_eq with hp | h00
    · obtain ⟨n, hn⟩ := (sI.inj (α u) ⟨hp, (hre u hu).2⟩ z ⟨hpos, zlt⟩).1 (congrArg value e3)
      exact Or.inr ⟨u, hu, n, hn⟩
    · exact absurd (e3 ▸ sI.edge _ h00.symm) hznI
  have off : ∀ (n : ℤ), ∀ v ∈ Icc (0 : ℝ) 1, α v + n * τ ∉ Φ '' strip J.modulus := by
    rintro n v hv ⟨w, hw, e⟩
    have hzw : J.logPoint w = I.logPoint (α v) := by
      rw [← (hr.2.1 w hw).2, e, sI.per]
    have hmem := sJ.mem w hw
    refine hmem.2 fun h3 => connectedComponentIn_subset _ _ h3 ?_
    rw [hzw, htr]
    exact Or.inr ⟨v, hv, rfl⟩
  -- the left half plane with one more set is not inside a bounded set
  set L : Set ℂ := {w | w.re < 0} with hL
  have Lc : IsPreconnected L := ((convex_Iio (0 : ℝ)).linear_preimage reLm).isPreconnected
  have Ldis : Disjoint L (Φ '' strip J.modulus) := by
    refine disjoint_left.2 ?_
    rintro z hz ⟨w, hw, rfl⟩
    exact lt_asymm (h.maps hw).1 hz
  have Lunb : ∀ S : Set ℂ, L ⊆ S → ¬ Bornology.IsBounded S := by
    intro S hS hb
    obtain ⟨M, hM⟩ := hb.exists_norm_le
    have h1 := hM _ (hS (show ((-(|M| + 1) : ℝ) : ℂ).re < 0 by rw [ofReal_re]; linarith [abs_nonneg M]))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)] at h1
    linarith [le_abs_self M]
  have Lplus : ∀ q : ℂ, q.re = 0 → IsPreconnected (L ∪ {q}) := by
    intro q hq
    refine Lc.subset_closure subset_union_left (union_subset subset_closure (singleton_subset_iff.2 ?_))
    rw [hL, Complex.closure_setOf_re_lt]
    exact hq.le
  have core : ∀ y y' : ℝ, y < y' → Φc (y * Complex.I) = Φc (y' * Complex.I) →
      ((∀ (n : ℤ), ∀ u ∈ Icc (0 : ℝ) 1, α u + n * τ ≠ Φc (y * Complex.I)) ∨
        ∀ n : ℤ, J.driver + n * (2 * π) ∉ Ioo y y') → False := by
    intro y y' hlt e hcase
    set a := Φc (y * Complex.I) with ha
    obtain ⟨U, -, Ub, haU, hS, ⟨s, -, hsU⟩, hfar⟩ :=
      pinch h hlt (φ := fun s => Φc (s * Complex.I)) (a := a) (fun s _ => lim s) (fun s _ => notimg s) rfl e.symm
    set q := Φc (s * Complex.I) with hq
    have are : 0 ≤ a.re := (hc.maps _ (zmem y)).1
    -- a preconnected set which holds the left half plane and `q`, and misses `a`
    have kill : ∀ S : Set ℂ, IsPreconnected S → L ⊆ S → q ∈ S → a ∉ S → Disjoint S (Φ '' strip J.modulus) → False :=
      fun S c l m na d => Lunb S l (Ub.subset (hS S c na d ⟨q, m, hsU⟩))
    have aL : a ∉ L := fun h' => absurd h' (not_lt.2 are)
    rcases onbd s with h00 | ⟨u, hu, n, hn⟩
    · refine kill (L ∪ {q}) (Lplus q h00) subset_union_left (Or.inr rfl) ?_ ?_
      · rintro (h' | h')
        · exact aL h'
        · exact haU ((mem_singleton_iff.1 h') ▸ hsU)
      · exact Ldis.union_left (disjoint_singleton_left.2 (notimg s))
    rw [← hq] at hn
    have piece : ∀ c d : ℝ, 0 ≤ c → d ≤ 1 → IsPreconnected ((fun v => α v + n * τ) '' Icc c d) :=
      fun c d hc0 hd => isPreconnected_Icc.image _ ((αc.mono (Icc_subset_Icc hc0 hd)).add continuousOn_const)
    have pdis : ∀ c d : ℝ, 0 ≤ c → d ≤ 1 → Disjoint ((fun v => α v + n * τ) '' Icc c d) (Φ '' strip J.modulus) := by
      intro c d hc0 hd
      refine disjoint_left.2 ?_
      rintro _ ⟨v, hv, rfl⟩
      exact off n v ⟨hc0.trans hv.1, hv.2.trans hd⟩
    by_cases hex : ∃ v ∈ Icc 0 u, α v + n * τ = a
    swap
    · have base : (α 0 + n * τ).re = 0 := by rw [add_int_re, show α 0 = I.driver * Complex.I from h0]; simp
      have c1 : IsPreconnected (L ∪ (fun v => α v + n * τ) '' Icc 0 u) := by
        have e1 : L ∪ (fun v => α v + n * τ) '' Icc 0 u =
            (L ∪ {α 0 + n * τ}) ∪ (fun v => α v + n * τ) '' Icc 0 u := by
          rw [union_assoc, union_eq_self_of_subset_left (singleton_subset_iff.2 _)]
          exact ⟨0, ⟨le_rfl, hu.1⟩, rfl⟩
        rw [e1]
        exact (Lplus _ base).union (α 0 + n * τ) (Or.inr rfl) ⟨0, ⟨le_rfl, hu.1⟩, rfl⟩ (piece 0 u le_rfl hu.2)
      refine kill _ c1 subset_union_left (Or.inr ⟨u, ⟨hu.1, le_rfl⟩, hn.symm⟩) ?_ (Ldis.union_left (pdis 0 u le_rfl hu.2))
      rintro (h' | h')
      · exact aL h'
      · exact hex h'
    · obtain ⟨v, hv, ev⟩ := hex
      have vI : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hu.2⟩
      have vu : v < u := lt_of_le_of_ne hv.2 fun hc' => haU (by rw [← ev, hc', ← hn]; exact hsU)
      have aS : a ∉ (fun v => α v + n * τ) '' Icc u 1 := by
        rintro ⟨x, hx, ex⟩
        have xI : x ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hx.1, hx.2⟩
        have := αi xI vI (add_right_cancel (ex.trans ev.symm))
        linarith [hx.1]
      have sub1 : (fun v => α v + n * τ) '' Icc u 1 ⊆ U :=
        hS _ (piece u 1 hu.1 le_rfl) aS (pdis u 1 hu.1 le_rfl) ⟨q, ⟨u, ⟨le_rfl, hu.2⟩, hn.symm⟩, hsU⟩
      have tipU : α 1 + n * τ ∈ U := sub1 ⟨1, ⟨hu.2, le_rfl⟩, rfl⟩
      have et : Φc (((J.driver + n * (2 * π) : ℝ) : ℂ) * Complex.I) = α 1 + n * τ := by rw [per, tip]
      set t : ℝ := J.driver + n * (2 * π) with ht
      rcases hcase with hpure | htips
      · exact hpure n v vI (ev.trans rfl)
      by_cases htI : t ∈ Icc y y'
      · have : t = y ∨ t = y' := by
          rcases htI.1.lt_or_eq with h1' | h1'
          · rcases htI.2.lt_or_eq with h2' | h2'
            · exact absurd ⟨h1', h2'⟩ (htips n)
            · exact Or.inr h2'
          · exact Or.inl h1'.symm
        have ea : α 1 + n * τ = a := by
          rcases this with h' | h'
          · rw [← et, h']
          · rw [← et, h', ← e]
        exact haU (ea ▸ tipU)
      · exact hfar t htI _ (et ▸ lim t) tipU
  refine ⟨fun k y hy y' hy' e => ?_, fun y y' e hpure => ?_⟩
  · have tips : ∀ y y' : ℝ, J.driver + k * (2 * π) ≤ y → y' ≤ J.driver + k * (2 * π) + 2 * π →
        ∀ n : ℤ, J.driver + n * (2 * π) ∉ Ioo y y' := by
      intro y y' h1' h2' n hn
      have hp : (0 : ℝ) < 2 * π := by positivity
      have a1 : (k : ℝ) * (2 * π) < n * (2 * π) := by linarith [hn.1]
      have a2 : (n : ℝ) * (2 * π) < (k + 1) * (2 * π) := by linarith [hn.2]
      have b1 : k < n := by exact_mod_cast lt_of_mul_lt_mul_right a1 hp.le
      have b2 : n < k + 1 := by exact_mod_cast lt_of_mul_lt_mul_right a2 hp.le
      omega
    rcases lt_trichotomy y y' with hlt | heq | hlt
    · exact (core y y' hlt e (Or.inr (tips y y' hy.1 hy'.2))).elim
    · exact heq
    · exact (core y' y hlt e.symm (Or.inr (tips y' y hy'.1 hy.2))).elim
  · rcases lt_trichotomy y y' with hlt | heq | hlt
    · exact (core y y' hlt e (Or.inl hpure)).elim
    · exact heq
    · exact (core y' y hlt e.symm (Or.inl (e ▸ hpure))).elim

end IGBlueprint.Root79Tail
