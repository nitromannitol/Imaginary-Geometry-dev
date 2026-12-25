import IGBlueprint.Lib.PrintedR4AGoLift

/-!
# The continuation after a finite lifetime

A line which reaches the limit of its path at a finite time of its own is glued to the path. If the
line goes to infinity the result lives for all time, and otherwise its own time is brought to a
finite lifetime, where it has a limit at the cone point or on the real line.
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

/-- **The continued line.** Positions are measured from the cone point `z`. -/
def Continued (a : ℕ → OffRay) (z : ℂ) (ζ : ℝ≥0∞) (f g : ℝ≥0 → ℂ) (T : ℝ≥0∞) : Prop :=
  ζ ≤ T ∧ (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → g t = f t) ∧
  ContinuousOn g {t : ℝ≥0 | (t : ℝ≥0∞) < T} ∧
  (∀ t : ℝ≥0, (t : ℝ≥0∞) < T → g t ≠ 0 ∧ 0 ≤ (g t + z).im) ∧
  (∀ S : ℝ≥0, 0 < S → (S : ℝ≥0∞) = T →
    Tendsto (fun t => g t + z) (𝓝[<] S) (𝓝 z) ∨
      ∃ y : ℝ, Tendsto (fun t => g t + z) (𝓝[<] S) (𝓝 (y : ℂ))) ∧
  (T = ⊤ → Tendsto (fun t => g t + z) atTop (𝓝 z) ∨ Tendsto (fun t => ‖g t + z‖) atTop atTop) ∧
  (∀ s t : ℝ, 0 < s → s < t → ENNReal.ofReal t < T →
    (∀ q ∈ Icc s t, 0 < (g q.toNNReal + z).im) →
    ∃ i s' t', 0 < s' ∧ s' < t' ∧ (a i).piece s' t' = arc (fun m => g m.toNNReal) s t) ∧
  ∀ t : ℝ≥0, ζ ≤ (t : ℝ≥0∞) → (t : ℝ≥0∞) < T → 0 < (g t + z).im

/-- **The path, then the line which has followed it.** `Λ` is the logarithm of the path, seen from
the cone point, and `σ` is the clock of the line on the last excursion. -/
theorem glue_after (hv : φ * (sd p.q).σ = v) (hh : Gh hk hG F φ w h) {a : ℕ → OffRay}
    {u : ℕ → ℂ} (ha : ∀ i, (a i).continuation p (u i) v h) {z : ℂ}
    (hU : ∀ y : ℂ, y ∈ points U ↔ 0 < (y + z).im) {ζ : ℝ≥0∞} (hζ : 0 < ζ) {f : ℝ≥0 → ℂ}
    (hf : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → f t ≠ 0 ∧ 0 ≤ (f t + z).im) {S : ℝ≥0}
    (hSζ : (S : ℝ≥0∞) = ζ) {Λ : ℝ → ℂ} (hΛ : Continuous Λ)
    (hΛf : ∀ t : ℝ≥0, t < S → exp (Λ t) = f t) (hΛneg : ∀ m ≤ (0 : ℝ), exp (Λ m) = exp (Λ 0))
    (germsΛ : ∀ r : ℝ, 0 < r → r < (S : ℝ) → 0 < (f r.toNNReal + z).im →
      ∃ i, ∃ q : ℝ, 0 < q ∧ Germ (fun m => exp (Λ m)) (a i).pos r q ∧ (a i).u q = Λ r)
    {i : ℕ} {r₀ : ℝ} (hr₀0 : 0 < r₀) (hr₀S : r₀ < (S : ℝ)) {σ : ℝ → ℝ}
    (hσc : ContinuousOn σ (Icc r₀ (S : ℝ))) (hσm : StrictMonoOn σ (Icc r₀ (S : ℝ)))
    (hσ0 : 0 < σ r₀) (hσ : ∀ r ∈ Icc r₀ (S : ℝ), (a i).u (σ r) = Λ r)
    (hends : Tendsto (a i).pos atTop (𝓝 0) ∨
      (∃ y : ℝ, Tendsto (fun t => (a i).pos t + z) atTop (𝓝 (y : ℂ))) ∨
      Tendsto (fun t => ‖(a i).pos t‖) atTop atTop) :
    ∃ (g : ℝ≥0 → ℂ) (T : ℝ≥0∞), Continued a z ζ f g T := by
  set SR : ℝ := (S : ℝ) with hSR
  have hS0 : 0 < S := by rw [← ENNReal.coe_pos, hSζ]; exact hζ
  have hltζ : ∀ t : ℝ≥0, t < S → (t : ℝ≥0∞) < ζ := fun t ht => hSζ ▸ ENNReal.coe_lt_coe.2 ht
  have htoS : ∀ m : ℝ, m < SR → m.toNNReal < S := fun m hm =>
    by
      simpa using (Real.toNNReal_lt_toNNReal_iff (NNReal.coe_pos.2 hS0)).2 hm
  have hσpos : ∀ r ∈ Icc r₀ SR, 0 < σ r := fun r hr =>
    hσ0.trans_le (hσm.monotoneOn ⟨le_rfl, hr₀S.le⟩ hr hr.1)
  have hR := reg_of_cont (p := p) (hk := hk) (hG := hG) (F := F) (w := w) hv hh (ha i)
  set q₁ : ℝ := σ SR with hq₁
  have hq₁0 : 0 < q₁ := hσpos SR ⟨hr₀S.le, le_rfl⟩
  have haq₁ : (a i).u q₁ = Λ SR := hσ SR ⟨hr₀S.le, le_rfl⟩
  have haU : ∀ q : ℝ, (a i).pos q ∈ points U := fun q => hR.mem q
  -- the continuation, on the clock `c`
  have glue : ∀ (T : ℝ≥0∞) (c : ℝ → ℝ) (K : Set ℝ), (∀ m ∈ before T, max m SR - SR ∈ K) →
      c 0 = 0 → ContinuousOn c K → StrictMonoOn c K → (ζ ≤ T) →
      (∀ S' : ℝ≥0, 0 < S' → (S' : ℝ≥0∞) = T → SR < S' ∧
        Tendsto (fun r => c (r - SR)) (𝓝[<] (S' : ℝ)) atTop ∧
        (Tendsto (a i).pos atTop (𝓝 0) ∨
          ∃ y' : ℝ, Tendsto (fun t => (a i).pos t + z) atTop (𝓝 (y' : ℂ)))) →
      (T = ⊤ → Tendsto (fun r => c (r - SR)) atTop atTop ∧
        Tendsto (fun t => ‖(a i).pos t‖) atTop atTop) →
      ∃ (g : ℝ≥0 → ℂ) (T : ℝ≥0∞), Continued a z ζ f g T := by
    intro T c K hTK hc0 hcc hcm hζT hfin htopT
    set Γ : ℝ → ℂ := fun r => Λ (min r SR) + ((a i).u (q₁ + c (max r SR - SR)) - (a i).u q₁)
      with hΓ
    have hΓlow : ∀ r ≤ SR, Γ r = Λ r := fun r hr => by
      show Λ (min r SR) + ((a i).u (q₁ + c (max r SR - SR)) - (a i).u q₁) = Λ r
      rw [min_eq_left hr, max_eq_right hr, sub_self, hc0, add_zero, sub_self, add_zero]
    have hΓhigh : ∀ r, SR ≤ r → Γ r = (a i).u (q₁ + c (r - SR)) := fun r hr => by
      show Λ (min r SR) + ((a i).u (q₁ + c (max r SR - SR)) - (a i).u q₁) = _
      rw [min_eq_right hr, max_eq_left hr, ← haq₁]; ring
    have hΓc : ContinuousOn Γ (before T) := by
      refine (hΛ.comp (continuous_id.min continuous_const)).continuousOn.add
        ((hR.cont.comp_continuousOn (continuousOn_const.add (hcc.comp
          (Continuous.continuousOn (by fun_prop)) fun r hr => hTK r hr))).sub
          continuousOn_const)
    set g : ℝ≥0 → ℂ := fun t => exp (Γ t) with hg
    have hgf : ∀ t : ℝ≥0, t < S → g t = f t := fun t ht => by
      have h1 : (t : ℝ) ≤ SR := by exact_mod_cast ht.le
      show exp (Γ t) = f t
      rw [hΓlow _ h1, hΛf t ht]
    have hghigh : ∀ t : ℝ≥0, S ≤ t → g t = (a i).pos (q₁ + c ((t : ℝ) - SR)) := fun t ht => by
      show exp (Γ t) = exp ((a i).u (q₁ + c ((t : ℝ) - SR)))
      rw [hΓhigh _ (show SR ≤ (t : ℝ) by exact_mod_cast ht)]
    have hgim : ∀ t : ℝ≥0, S ≤ t → 0 < (g t + z).im := fun t ht => by
      rw [hghigh t ht]; exact (hU _).1 (haU _)
    have hbefT : ∀ t : ℝ≥0, (t : ℝ≥0∞) < T → (t : ℝ) ∈ before T := fun t ht => by
      show ((t : ℝ).toNNReal : ℝ≥0∞) < T
      rwa [Real.toNNReal_coe]
    have hgexp : ∀ m ∈ before T, exp (Γ m) = g m.toNNReal := fun m hm => by
      rcases le_total 0 m with h0 | h0
      · show _ = exp (Γ (m.toNNReal : ℝ))
        rw [Real.coe_toNNReal _ h0]
      · show _ = exp (Γ (m.toNNReal : ℝ))
        rw [Real.toNNReal_of_nonpos h0, NNReal.coe_zero, hΓlow 0 (hr₀0.trans hr₀S).le,
          hΓlow m (h0.trans (hr₀0.trans hr₀S).le)]
        exact hΛneg m h0
    refine ⟨g, T, hζT, fun t ht => hgf t (ENNReal.coe_lt_coe.1 (hSζ ▸ ht)), ?_, fun t ht => ?_,
      fun S' hS' hS'T => ?_, fun htT => ?_, fun s t hs hst htT hsim => ?_,
      fun t h1 _ => hgim t (ENNReal.coe_le_coe.1 (hSζ ▸ h1))⟩
    · exact Complex.continuous_exp.comp_continuousOn
        (hΓc.comp NNReal.continuous_coe.continuousOn fun t ht => hbefT t ht)
    · refine ⟨Complex.exp_ne_zero _, ?_⟩
      rcases lt_or_ge t S with h1 | h1
      · rw [hgf t h1]; exact (hf t (hltζ t h1)).2
      · exact (hgim t h1).le
    · obtain ⟨hSE, hclock, hlim⟩ := hfin S' hS' hS'T
      have hSS' : S < S' := NNReal.coe_lt_coe.1 hSE
      have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) (𝓝[<] S') (𝓝[<] (S' : ℝ)) :=
        NNReal.continuous_coe.continuousWithinAt.tendsto_nhdsWithin
          fun t ht => NNReal.coe_lt_coe.2 ht
      have hq : Tendsto (fun t : ℝ≥0 => q₁ + c ((t : ℝ) - SR)) (𝓝[<] S') atTop :=
        tendsto_atTop_add_const_left _ _ (hclock.comp hcoe)
      have e : (fun t : ℝ≥0 => (a i).pos (q₁ + c ((t : ℝ) - SR)) + z)
          =ᶠ[𝓝[<] S'] fun t => g t + z := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hSS')] with t ht
        rw [hghigh t (le_of_lt ht)]
      rcases hlim with h0 | ⟨y', hy'⟩
      · have h1 := (h0.comp hq).add_const z
        rw [zero_add] at h1
        exact Or.inl (h1.congr' e)
      · exact Or.inr ⟨y', (hy'.comp hq).congr' e⟩
    · obtain ⟨hclock, hnorm⟩ := htopT htT
      have hq : Tendsto (fun t : ℝ≥0 => q₁ + c ((t : ℝ) - SR)) atTop atTop :=
        tendsto_atTop_add_const_left _ _ (hclock.comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
      refine Or.inr (tendsto_atTop_mono' atTop ?_
        (tendsto_atTop_add_const_right _ (-‖z‖) (hnorm.comp hq)))
      filter_upwards [eventually_ge_atTop S] with t ht
      rw [hghigh t ht]
      have := norm_sub_le ((a i).pos (q₁ + c ((t : ℝ) - SR)) + z) z
      rw [add_sub_cancel_right] at this
      show ‖(a i).pos (q₁ + c ((t : ℝ) - SR))‖ + -‖z‖ ≤ _
      linarith
    · refine cover_path (p := p) (hk := hk) (hG := hG) (F := F) (w := w) hv hh ha hΓc hgexp
        (fun r hr hrT hrim => ?_) hs hst htT hsim
      rcases lt_or_ge r SR with h1 | h1
      · have h2 : r.toNNReal < S := htoS r h1
        obtain ⟨j, q, hq, hg', hl'⟩ := germsΛ r hr h1 (by rwa [← hgf _ h2])
        refine ⟨j, q, hq, germ_congr hg' ?_, hl'.trans (hΓlow r h1.le).symm⟩
        filter_upwards [Iio_mem_nhds h1] with m hm
        show exp (Γ m) = exp (Λ m)
        rw [hΓlow m (le_of_lt hm)]
      · have hr0r : r₀ < r := hr₀S.trans_le h1
        obtain ⟨e, he, heT⟩ := Metric.isOpen_iff.1 (isOpen_before T) r hrT
        set τ : ℝ → ℝ := fun m => σ (min m SR) + c (max m SR - SR) with hτ
        have hτlow : ∀ m ≤ SR, τ m = σ m := fun m hm => by
          show σ (min m SR) + c (max m SR - SR) = σ m
          rw [min_eq_left hm, max_eq_right hm, sub_self, hc0, add_zero]
        have hτhigh : ∀ m, SR ≤ m → τ m = q₁ + c (m - SR) := fun m hm => by
          show σ (min m SR) + c (max m SR - SR) = _
          rw [min_eq_right hm, max_eq_left hm]
        have haτ : ∀ m, r₀ ≤ m → (a i).u (τ m) = Γ m := fun m hm => by
          rcases le_total m SR with h2 | h2
          · rw [hτlow m h2, hΓlow m h2, hσ m ⟨hm, h2⟩]
          · rw [hτhigh m h2, hΓhigh m h2]
        set d : ℝ := min (r - r₀) e / 2 with hd
        have hmd : 0 < min (r - r₀) e := lt_min (by linarith) he
        have hd0 : 0 < d := half_pos hmd
        have hd1 : d < r - r₀ := (half_lt_self hmd).trans_le (min_le_left _ _)
        have hd2 : d < e := (half_lt_self hmd).trans_le (min_le_right _ _)
        have hdT : r + d ∈ before T := heT (by
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd0]; exact hd2)
        have h0K : (0 : ℝ) ∈ K := by
          have h2 := hTK 0 (show (((0 : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < T by
            rw [Real.toNNReal_zero]; exact_mod_cast lt_of_lt_of_le hζ hζT)
          rwa [max_eq_right (hr₀0.trans hr₀S).le, sub_self] at h2
        have hmin : MapsTo (fun m => min m SR) (Icc (r - d) (r + d)) (Icc r₀ SR) :=
          fun m hm => ⟨le_min (by linarith [hm.1]) hr₀S.le, min_le_right _ _⟩
        have hmax : MapsTo (fun m => max m SR - SR) (Icc (r - d) (r + d)) K :=
          fun m hm => hTK m (isLowerSet_before T hm.2 hdT)
        have hτc : ContinuousOn τ (Icc (r - d) (r + d)) :=
          (hσc.comp (Continuous.continuousOn (by fun_prop)) hmin).add
            (hcc.comp (Continuous.continuousOn (by fun_prop)) hmax)
        have hτm : StrictMonoOn τ (Icc (r - d) (r + d)) := by
          intro m hm n hn hmn
          have h2 : σ (min m SR) ≤ σ (min n SR) :=
            hσm.monotoneOn (hmin hm) (hmin hn) (min_le_min_right _ hmn.le)
          have h3 : c (max m SR - SR) ≤ c (max n SR - SR) :=
            hcm.monotoneOn (hmax hm) (hmax hn) (by
              have := max_le_max_right SR hmn.le; linarith)
          rcases lt_or_ge m SR with h4 | h4
          · have h5 : min m SR < min n SR := by
              rw [min_eq_left h4.le]; exact lt_min hmn h4
            exact add_lt_add_of_lt_of_le (hσm (hmin hm) (hmin hn) h5) h3
          · have h5 : max m SR - SR < max n SR - SR := by
              rw [max_eq_left h4, max_eq_left (h4.trans hmn.le)]; linarith
            exact add_lt_add_of_le_of_lt h2 (hcm (hmax hm) (hmax hn) h5)
        have hτ0 : 0 < τ r := by
          rw [hτhigh r h1]
          have hrK : r - SR ∈ K := by
            have := hTK r hrT
            rwa [max_eq_left h1] at this
          have h2 : c 0 ≤ c (r - SR) := hcm.monotoneOn h0K hrK (by linarith)
          linarith
        refine ⟨i, τ r, hτ0, ⟨d, hd0, τ, rfl, hτc, hτm, fun m hm => ?_⟩, haτ r hr0r.le⟩
        show exp ((a i).u (τ m)) = exp (Γ m)
        rw [haτ m (by linarith [hm.1])]
  by_cases hnorm : Tendsto (fun t => ‖(a i).pos t‖) atTop atTop
  · exact glue ⊤ id univ (fun _ _ => mem_univ _) rfl continuousOn_id strictMonoOn_id le_top
      (fun S' _ h => absurd h ENNReal.coe_ne_top) fun _ => ⟨tendsto_id.comp
        (tendsto_atTop_add_const_right atTop (-SR) tendsto_id), hnorm⟩
  -- otherwise the continuation has a finite lifetime
  have hlim := hends.imp_right fun h => h.resolve_right hnorm
  have hlt1 : ∀ m ∈ before ((S + 1 : ℝ≥0) : ℝ≥0∞), m < SR + 1 := fun m hm => by
    have h1 : m.toNNReal < S + 1 := ENNReal.coe_lt_coe.1 hm
    have h2 := (Real.toNNReal_lt_toNNReal_iff
      (NNReal.coe_pos.2 (show (0 : ℝ≥0) < S + 1 by positivity))).1 (by simpa using h1)
    simpa [hSR] using h2
  refine glue ((S + 1 : ℝ≥0) : ℝ≥0∞) (fun x => x / (1 - x)) (Iio 1) (fun m hm => ?_)
    (by simp) ?_ ?_ (hSζ ▸ ENNReal.coe_le_coe.2 le_self_add) (fun S' _ hS' => ?_)
    fun h => absurd h ENNReal.coe_ne_top
  · have h1 : max m SR < SR + 1 := max_lt (hlt1 m hm) (lt_add_one _)
    show max m SR - SR < 1
    linarith
  · refine continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun x hx => ?_
    exact (sub_pos.2 hx).ne'
  · intro x hx y hy hxy
    have h1 : 0 < 1 - x := sub_pos.2 hx
    have h2 : 0 < 1 - y := sub_pos.2 hy
    show x / (1 - x) < y / (1 - y)
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith
  · have e : (S' : ℝ) = SR + 1 := by rw [ENNReal.coe_inj.1 hS', NNReal.coe_add, NNReal.coe_one]
    refine ⟨by rw [e]; exact lt_add_one _, ?_, hlim⟩
    rw [e]
    have h1 : Tendsto (fun r : ℝ => r - SR) (𝓝[<] (SR + 1)) (𝓝 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have := (continuous_id.sub continuous_const).tendsto (SR + 1) (f := fun r : ℝ => r - SR)
      simpa using this
    have h2 : Tendsto (fun r : ℝ => 1 - (r - SR)) (𝓝[<] (SR + 1)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using h1.const_sub 1, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr
      have : r < SR + 1 := hr
      show 0 < 1 - (r - SR)
      linarith
    exact h1.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp h2)

end IGBlueprint.PrintedIV.R4A
