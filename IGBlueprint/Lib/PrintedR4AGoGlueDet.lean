import IGBlueprint.Lib.PrintedR4AGoFollowOn
import IGBlueprint.Lib.PrintedR4AGoGlueAfter

/-!
# The line goes on

A line with a lifetime which is locally a line of a countable family off the real axis, and which
has a limit at a finite lifetime, is continued: if the limit is off the real line and off the cone
point, along the line of the family which covers the last excursion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ v : ℝ} {w : ℂ} {U : Window}
  {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {h : Fld U}

theorem exists_continued (hv : φ * (sd p.q).σ = v) (hh : Gh hk hG F φ w h) {a : ℕ → OffRay}
    {u : ℕ → ℂ} (ha : ∀ i, (a i).continuation p (u i) v h) {z : ℂ}
    (hU : ∀ y : ℂ, y ∈ points U ↔ 0 < (y + z).im) {ζ : ℝ≥0∞} (hζ : 0 < ζ) {f : ℝ≥0 → ℂ}
    (hfc : ContinuousOn f {t : ℝ≥0 | (t : ℝ≥0∞) < ζ})
    (hf : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → f t ≠ 0 ∧ 0 ≤ (f t + z).im) {c₀ : ℂ} (hc₀ : exp c₀ = f 0)
    (germs : ∀ Λ : ℝ → ℂ, ContinuousOn Λ (before ζ) → (∀ m ∈ before ζ, exp (Λ m) = f m.toNNReal) →
      Λ 0 = c₀ → ∀ r : ℝ, 0 < r → r ∈ before ζ → 0 < (f r.toNNReal + z).im →
        ∃ i, ∃ q : ℝ, 0 < q ∧ Germ (fun m => exp (Λ m)) (a i).pos r q ∧ (a i).u q = Λ r)
    (hinf : ζ = ⊤ → Tendsto (fun t => ‖f t + z‖) atTop atTop)
    (hend : ∀ S : ℝ≥0, 0 < S → (S : ℝ≥0∞) = ζ →
      ∃ y : ℂ, Tendsto (fun t => f t + z) (𝓝[<] S) (𝓝 y))
    (hends : ∀ i, Tendsto (a i).pos atTop (𝓝 0) ∨
      (∃ y : ℝ, Tendsto (fun t => (a i).pos t + z) atTop (𝓝 (y : ℂ))) ∨
      Tendsto (fun t => ‖(a i).pos t‖) atTop atTop) :
    ∃ (g : ℝ≥0 → ℂ) (T : ℝ≥0∞), Continued a z ζ f g T := by
  have h0ζ : ((0 : ℝ≥0) : ℝ≥0∞) < ζ := by simpa using hζ
  have hfc' : ContinuousOn (fun m : ℝ => f m.toNNReal) (before ζ) :=
    hfc.comp continuous_real_toNNReal.continuousOn fun m hm => hm
  -- the line itself is kept when its end needs no continuation
  have keep : (ζ = ⊤ ∨ ∃ S : ℝ≥0, 0 < S ∧ (S : ℝ≥0∞) = ζ ∧ ∃ y : ℂ,
        Tendsto (fun t => f t + z) (𝓝[<] S) (𝓝 y) ∧ (y = z ∨ y.im = 0)) →
      ∃ (g : ℝ≥0 → ℂ) (T : ℝ≥0∞), Continued a z ζ f g T := by
    intro hcase
    obtain ⟨Λ, hΛc, hΛe, hΛ0⟩ := exists_lift_log hζ hfc'
      (fun m hm => (hf _ hm).1) (c := c₀) (by rw [Real.toNNReal_zero]; exact hc₀)
    refine ⟨f, ζ, le_rfl, fun _ _ => rfl, hfc, hf, fun S hS hSζ => ?_, fun htop => ?_,
      fun s t hs hst htζ him => ?_, fun t h1 h2 => absurd h1 (not_le.2 h2)⟩
    · rcases hcase with htop | ⟨S', -, hS', y, hy, hcase⟩
      · exact absurd (hSζ.trans htop) ENNReal.coe_ne_top
      · have e : S' = S := ENNReal.coe_inj.1 (hS'.trans hSζ.symm)
        subst e
        rcases hcase with rfl | h0
        · exact Or.inl hy
        · refine Or.inr ⟨y.re, ?_⟩
          have : (y.re : ℂ) = y := Complex.ext (by simp) (by simp [h0])
          rwa [this]
    · exact Or.inr (hinf htop)
    · exact cover_path (p := p) (hk := hk) (hG := hG) (F := F) (w := w) hv hh ha hΛc hΛe
        (germs Λ hΛc hΛe hΛ0) hs hst htζ him
  by_cases htop : ζ = ⊤
  · exact keep (Or.inl htop)
  obtain ⟨S, hSζ⟩ : ∃ S : ℝ≥0, (S : ℝ≥0∞) = ζ := WithTop.ne_top_iff_exists.1 htop
  have hS0 : 0 < S := by rw [← ENNReal.coe_pos, hSζ]; exact hζ
  obtain ⟨y, hy⟩ := hend S hS0 hSζ
  by_cases hcase : y = z ∨ y.im = 0
  · exact keep (Or.inr ⟨S, hS0, hSζ, y, hy, hcase⟩)
  obtain ⟨hyz, hy0⟩ := not_or.1 hcase
  have hne : (𝓝[<] S).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hS0⟩
  have hltζ : ∀ t : ℝ≥0, t < S → (t : ℝ≥0∞) < ζ := fun t ht => hSζ ▸ ENNReal.coe_lt_coe.2 ht
  have hyim : 0 < y.im := by
    refine lt_of_le_of_ne ?_ (Ne.symm hy0)
    refine ge_of_tendsto ((continuous_im.tendsto y).comp hy) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (hf t (hltζ t ht)).2
  -- the path up to the lifetime, constant afterwards
  set f₁ : ℝ≥0 → ℂ := Function.update f S (y - z) with hf₁
  have hf₁c : ContinuousOn f₁ (Iic S) := by
    intro t ht
    rcases eq_or_lt_of_le (show t ≤ S from ht) with rfl | hlt
    · rw [hf₁, continuousWithinAt_update_same, Iic_sdiff_right]
      have := hy.sub_const z
      simpa only [add_sub_cancel_right] using this
    · have e : f₁ =ᶠ[𝓝 t] f := by
        filter_upwards [Iio_mem_nhds hlt] with r hr
        exact Function.update_of_ne (ne_of_lt hr) _ _
      have hfat : ContinuousAt f t := hfc.continuousAt
        ((isOpen_Iio.preimage ENNReal.continuous_coe).mem_nhds (hltζ t hlt))
      exact (hfat.congr e.symm).continuousWithinAt
  set f' : ℝ → ℂ := fun m => f₁ (min m.toNNReal S) with hf'
  have hf'c : Continuous f' :=
    hf₁c.comp_continuous (continuous_real_toNNReal.min continuous_const)
      fun x => mem_Iic.2 (min_le_right x.toNNReal S)
  have hlow : ∀ m : ℝ, m.toNNReal < S → f' m = f m.toNNReal := fun m hm => by
    show f₁ (min m.toNNReal S) = _
    rw [min_eq_left hm.le]
    exact Function.update_of_ne hm.ne _ _
  have hhigh : ∀ m : ℝ, S ≤ m.toNNReal → f' m = y - z := fun m hm => by
    show f₁ (min m.toNNReal S) = _
    rw [min_eq_right hm]
    exact Function.update_self _ _ _
  have hyz0 : y - z ≠ 0 := sub_ne_zero.2 hyz
  have hf'0 : ∀ m, f' m ≠ 0 := fun m => by
    rcases lt_or_ge m.toNNReal S with hm | hm
    · rw [hlow m hm]; exact (hf _ (hltζ _ hm)).1
    · rw [hhigh m hm]; exact hyz0
  have h00 : f' 0 = f 0 := by
    rw [hlow 0 (by rwa [Real.toNNReal_zero]), Real.toNNReal_zero]
  have huniv : before ⊤ = univ := eq_univ_of_forall fun _ => ENNReal.coe_lt_top
  obtain ⟨Λ, hΛc, hΛe, hΛ0⟩ := exists_lift_log ENNReal.zero_lt_top hf'c.continuousOn
    (fun m _ => hf'0 m) (c := c₀) (by rw [h00]; exact hc₀)
  rw [huniv] at hΛc hΛe
  have hΛ : Continuous Λ := continuousOn_univ.1 hΛc
  have hbef : ∀ m ∈ before ζ, m.toNNReal < S := fun m hm =>
    ENNReal.coe_lt_coe.1 (show (m.toNNReal : ℝ≥0∞) < (S : ℝ≥0∞) by rw [hSζ]; exact hm)
  have hΛe' : ∀ m ∈ before ζ, exp (Λ m) = f m.toNNReal := fun m hm =>
    (hΛe m (mem_univ _)).trans (hlow m (hbef m hm))
  have germsΛ := germs Λ hΛ.continuousOn hΛe' hΛ0
  -- the last excursion
  obtain ⟨l, hl, hsub⟩ : ∃ l < S, Ioo l S ⊆ {t : ℝ≥0 | 0 < (f t + z).im} := by
    refine (mem_nhdsLT_iff_exists_Ioo_subset' hS0).1 ?_
    exact ((continuous_im.tendsto y).comp hy) (Ioi_mem_nhds hyim)
  obtain ⟨r0, hl0, h0S⟩ := exists_between hl
  set r₀ : ℝ := (r0 : ℝ) with hr₀
  set SR : ℝ := (S : ℝ) with hSR
  have hr₀0 : 0 < r₀ := by
    have : (0 : ℝ≥0) < r0 := lt_of_le_of_lt zero_le hl0
    exact_mod_cast this
  have hr₀S : r₀ < SR := by exact_mod_cast h0S
  have hr0n : r₀.toNNReal = r0 := Real.toNNReal_coe
  have htoS : ∀ m : ℝ, m < SR → m.toNNReal < S := fun m hm =>
    by
      simpa using (Real.toNNReal_lt_toNNReal_iff (NNReal.coe_pos.2 hS0)).2 hm
  have him : ∀ m : ℝ, r₀ ≤ m → 0 < (f' m + z).im := fun m hm => by
    rcases lt_or_ge m.toNNReal S with h1 | h1
    · rw [hlow m h1]
      refine hsub ⟨lt_of_lt_of_le hl0 ?_, h1⟩
      rw [← hr0n]; exact Real.toNNReal_le_toNNReal hm
    · rw [hhigh m h1, sub_add_cancel]; exact hyim
  have hmemΛ : ∀ m : ℝ, r₀ ≤ m → exp (Λ m) ∈ points U := fun m hm => by
    rw [hU, hΛe m (mem_univ _)]; exact him m hm
  have germ_at_time : ∀ r ∈ Ico r₀ SR, ∃ i, ∃ q : ℝ, 0 < q ∧
      Germ (fun m => exp (Λ m)) (a i).pos r q ∧ (a i).u q = Λ r := fun r hr => by
    have h1 : r.toNNReal < S := htoS r hr.2
    refine germsΛ r (hr₀0.trans_le hr.1) (hltζ _ h1) ?_
    rw [← hlow r h1]
    exact him r hr.1
  obtain ⟨i, q₀, hq₀, hgm, hlog⟩ := germ_at_time r₀ ⟨le_rfl, hr₀S⟩
  have hR := reg_of_cont (p := p) (hk := hk) (hG := hG) (F := F) (w := w) hv hh (ha i)
  obtain ⟨σ, hσc, hσm, hσ0, hσ⟩ := follow_on (p := p) hR hΛ hr₀S hq₀ hgm hlog
    (fun r hr => by
      obtain ⟨j, q, hq, hg, hl'⟩ := germ_at_time r ⟨hr.1.le, hr.2⟩
      exact ⟨(a j).u, q, (reg_of_cont (p := p) (hk := hk) (hG := hG) (F := F) (w := w) hv hh
        (ha j)).fl q hq, hg, hl'⟩)
    (fun r hr => hmemΛ r hr.1)
  have hσpos : ∀ r ∈ Icc r₀ SR, 0 < σ r := fun r hr =>
    hσ0.trans_le (hσm.monotoneOn ⟨le_rfl, hr₀S.le⟩ hr hr.1)
  exact glue_after (p := p) (hk := hk) (hG := hG) (F := F) (w := w) hv hh ha hU hζ hf hSζ hΛ
    (fun t ht => by
      rw [hΛe _ (mem_univ _), hlow _ (by rwa [Real.toNNReal_coe]), Real.toNNReal_coe])
    (fun m hm => by
      rw [hΛe m (mem_univ _), hΛe 0 (mem_univ _)]
      show f₁ (min m.toNNReal S) = f₁ (min (0 : ℝ).toNNReal S)
      rw [Real.toNNReal_of_nonpos hm, Real.toNNReal_zero])
    (fun r hr h1 h2 => germsΛ r hr (hltζ _ (htoS r h1)) h2) hr₀0 hr₀S hσc hσm hσ0 hσ (hends i)

end IGBlueprint.PrintedIV.R4A
