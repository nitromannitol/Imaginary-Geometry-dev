import IGBlueprint.Lib.ExtMillerWuLg
import IGBlueprint.Lib.ExtMillerWuJt
import IGBlueprint.Lib.ExtMillerWuCh

/-!
# Miller–Wu, intersection dimension: the lower bound with positive probability for a legal pair
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE InteractingSLE.Dimension QuantumZipper QuantumZipper.RS
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

open IGBlueprint IGBlueprint.Lib

/-- **Chords carry windows with positive probability.** -/
theorem chordal_win {k r α η' : ℝ} {w : Word} (hk : 0 < k) (hk4 : k < 4) (hw : w.ready) (hl : w.legal) (hr0 : 0 ≤ r) (hr : r < 1 / 2)
    (hag : gg k r < rsLam k r) (hα : 0 ≤ α) (hη : 0 ≤ η') (hs : rsLam k r - gg k r + α + η' < 1) :
    ∃ (T : ℝ≥0) (c₀ L₀ b R : ℝ), 0 < T ∧ 0 < c₀ ∧ 0 < L₀ ∧ 0 < b ∧
      ¬ ∀ᵐ c ∂chordal k w, ¬ ∃ w' η, Drv c w' η ∧ ∃ s : ℝ≥0, 0 < s ∧ ∃ᶠ n : ℕ in atTop,
        Win (fun z => fwdMapInv (drA w' 1) (s ^ 2 * T) (s * z) / s) α η' (rsLam k r) 4 5 c₀ L₀ b R (1 / ((n : ℝ) + 1)) := by
  obtain ⟨e, X, hstd, hRun, hlaw⟩ := exists_std_run hk hl.1
  obtain ⟨hXm, ⟨F, B, hP, hE⟩, hfr⟩ := id hRun
  have hgood : ∀ᵐ ω ∂e.law, X ω ∈ StrongMarkov.GoodSt := by
    have := N6_5Fin.ae_goodSt_legal hk hl
    rw [← hlaw] at this
    exact ae_of_ae_map hXm.aemeasurable this
  have hsimple := n2_8 k w ⟨hk, hk4.le⟩ hw
  rw [← hlaw] at hsimple
  have hsimple := ae_of_ae_map hXm.aemeasurable hsimple
  have hζ : ∀ᵐ ω ∂e.law, (Drive.life ∘ (Stage.toDrive ∘ X)) ω = ⊤ := hgood.mono fun ω h => h.2.1
  obtain ⟨T, c₀, L₀, b, R, hT, hc₀, hL₀, hb, h⟩ := win_occurs hk hk4 hr0 hr hag hα hη hs hl.1 hE hζ
  refine ⟨T, c₀, L₀, b, R, hT, hc₀, hL₀, hb, fun hcon => h ?_⟩
  rw [chordal_eq_map hXm hlaw hgood] at hcon
  have h1 := ae_of_ae_map (PathMeasurable.measurable_path'.comp hXm).aemeasurable hcon
  filter_upwards [h1, hgood, hsimple] with ω h2 h3 h4 h5
  have hinj : InjOn (X ω).η univ := by
    have := h4.1
    rwa [show {t : ℝ≥0 | (t : ℝ≥0∞) < (X ω).life} = univ by ext t; simp [h3.2.1]] at this
  have h6 := drv_of_stage h3 hinj
  rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h3.1)] at h6
  exact h2 ⟨_, _, h6, h5⟩

/-- An exponent just below the critical one. -/
theorem exists_exp {k ρ a' : ℝ} (hk : 0 < k) (hk4 : k < 4) (hρ : -2 < ρ) (hρ₃ : ρ < k / 2 - 2) (ha' : a' < dI k ρ) :
    ∃ r η' : ℝ, 0 ≤ r ∧ r < 1 / 2 ∧ gg k r < rsLam k r ∧ 0 < η' ∧ η' < al k ρ ∧ rsLam k r - gg k r + al k ρ + η' < 1 ∧
      0 < rsLam k r ∧ a' < rsLam k r := by
  have h0 : 0 < rI k ρ := by
    unfold rI; rw [sub_pos, div_lt_iff₀ hk]; linarith
  have h1 : rI k ρ < 1 / 2 := by
    unfold rI
    have : 0 < (ρ + 2) / k := by apply div_pos <;> linarith
    linarith
  have hα : 0 < al k ρ := by
    unfold al
    have h1 : 0 < ρ + 2 := by linarith
    have h2 : 0 < ρ + 4 - k / 2 := by linarith
    positivity
  have hc : Continuous fun x : ℝ => rsLam k (rI k ρ - x) := by unfold rsLam; fun_prop
  have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), a' < rsLam k (rI k ρ - x) := by
    have := hc.tendsto 0
    rw [sub_zero, rsLam_rI hk] at this
    exact nhdsWithin_le_nhds (this.eventually_const_lt ha')
  have h3 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 (rI k ρ) := Ioo_mem_nhdsGT h0
  obtain ⟨x, h4, h5, h6⟩ := (h2.and h3).exists
  have hcr := crit_rI (ρ := ρ) hk (-x)
  rw [← sub_eq_add_neg] at hcr
  set r := rI k ρ - x with hr
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 / 2 := by linarith
  have h7 : 0 < x * (2 - k / 2) := mul_pos h5 (by linarith)
  refine ⟨r, min (al k ρ / 2) (x * (2 - k / 2) / 2), hr0.le, hr1, ?_, lt_min (by positivity) (by positivity),
    (min_le_left _ _).trans_lt (by linarith), ?_, ?_, h4⟩
  · unfold gg rsLam; nlinarith [mul_pos (mul_pos hk hr0) (by linarith : (0:ℝ) < 1 - r), mul_pos (mul_pos hk hr0) (by linarith : (0:ℝ) < 1 / 2 - r)]
  · have h8 := min_le_right (al k ρ / 2) (x * (2 - k / 2) / 2)
    nlinarith [mul_pos h5 (by linarith : (0:ℝ) < ρ + 2), mul_pos hk (mul_pos h5 h5)]
  · unfold rsLam; nlinarith [mul_pos (mul_pos hk hr0) (by linarith : (0:ℝ) < 1 - r)]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem ae_rect {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure (X × Y)} [IsProbabilityMeasure ν]
    {L : X → Measure Y} (hL : ∀ᵐ x ∂μ, IsProbabilityMeasure (L x))
    (h : ∀ S B, MeasurableSet S → MeasurableSet B → ν (S ×ˢ B) = ∫⁻ x in S, L x B ∂μ) {E : Set (X × Y)}
    (hE : MeasurableSet E) (ha : ∀ᵐ p ∂ν, p ∈ E) : ∀ᵐ x ∂μ, ∀ᵐ y ∂L x, (x, y) ∈ E := by
  have hν' : IsProbabilityMeasure (ν.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  obtain ⟨κ, hκ, he⟩ := N5_3Fin.exists_kernel (P := μ) (Q := (ν.map Prod.swap).fst) (L := L) (M := (ν.map Prod.swap).condKernel) hL
    (ae_of_all _ fun y => inferInstance) fun S B hS hB => by
      rw [← h S B hS hB, ← Measure.compProd_apply_prod hB hS, Measure.disintegrate,
        Measure.map_apply measurable_swap (hB.prod hS), Set.preimage_swap_prod]
  have e : ν = μ ⊗ₘ κ := Measure.ext_prod fun {S B} hS hB => by
    rw [h S B hS hB, Measure.compProd_apply_prod hS hB]
    exact lintegral_congr_ae (ae_restrict_of_ae (he.mono fun x hx => by simp only [hx]))
  rw [e] at ha
  filter_upwards [he, (Measure.ae_compProd_iff hE).1 ha] with x h1 h2
  rw [← h1]; exact h2

/-- **The lower bound for a legal pair, with positive probability.** -/
theorem low_legal {κ ρ θ₁ θ₂ a' : ℝ} {b : Steps} {h : Ω → HField} {ηR ηL : Ω → ℝ≥0 → ℂ} {ζR ζL : Ω → ℝ≥0∞} {w : Word}
    (hκ : 0 < κ) (hκ4 : κ < 4) (hb : b.valid) (hρ : -2 < ρ) (hρ₃ : ρ < κ / 2 - 2) (hθ : (θ₂ - θ₁) * QuantumZipper.chiC κ = lam κ * (ρ + 2))
    (hw : w.legal) (ht : (YuWays.tildeWord w ρ).legal) (cL : ∀ s r, 0 ≤ r → (b.word κ 0 θ₂).cum s r = w.cum s r)
    (cR : ∀ s r, 0 ≤ r → (b.word κ 0 θ₁).cum s r = (YuWays.tildeWord w ρ).cum s r)
    (hh : IsGFFWithBoundaryData P h b.value b.changes) (hR : IsFlowLine κ b.value b.changes 0 θ₁ P h ηR ζR)
    (hL : IsFlowLine κ b.value b.changes 0 θ₂ P h ηL ζL) (mL : AEMeasurable (fun ω => completedTrace (ηL ω) (ζL ω)) P)
    (mR : AEMeasurable (fun ω => completedTrace (ηR ω) (ζR ω)) P) (ha' : a' < dI κ ρ) :
    ¬ ∀ᵐ ω ∂P, dimH ((completedTrace (ηL ω) (ζL ω)).finiteTrace ∩ (completedTrace (ηR ω) (ζR ω)).finiteTrace ∩
      QuantumZipper.H) ≤ ENNReal.ofReal a' := by
  intro hcon
  have hord : ordinary κ := ⟨hκ, hκ4.le⟩
  have hwr := N5_2.ready_of_legal hw
  have hpr : IsProbabilityMeasure (chordal κ w) := StageLaw.isProbabilityMeasure_chordal hκ hw.1
  have hH := N5_3Fin.exists_holder hord hw ht hρ .right
  have mm := mL.prodMk mR
  have hpν : IsProbabilityMeasure (P.map fun ω => (completedTrace (ηL ω) (ζL ω), completedTrace (ηR ω) (ζR ω))) :=
    (Measure.isProbabilityMeasure_map_iff mm).2 inferInstance
  have h2 := ae_rect (μ := chordal κ w) (L := holderDraw κ (YuWays.tildeWord w ρ) .right ρ) (hH.mono fun c hc => hc.1)
    (fun S B hS hB => by
      rw [Measure.map_apply_of_aemeasurable mm (hS.prod hB)]
      exact (ExtYu.lines_joint hκ hκ4 hb hρ hθ hw ht cL cR hh hR hL hB).2 S hS)
    (measurableSet_dimH_le₂ a') ((ae_map_iff mm (measurableSet_dimH_le₂ a')).2 hcon)
  obtain ⟨r, η', e1, e2, e3, e4, e5, e6, e7, e8⟩ := exists_exp hκ hκ4 hρ hρ₃ ha'
  obtain ⟨T, c₀, L₀, bb, R, hT, hc₀, hL₀, hbb, hw'⟩ := chordal_win hκ hκ4 hwr hw e1 e2 e3 (e4.trans e5).le e4.le e6
  refine hw' ?_
  filter_upwards [h2, hH, N5_3Fin.legal_good hord hw] with c h3 h4 h5 ⟨w', η, h6, s, h7, h8⟩
  exact lower_given hκ hκ4.le hρ (by linarith) hρ₃ e7 h5 h6 e4 e5 h7 hc₀ hL₀ hbb h8 ht h4
    (h3.mono fun y hy => lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff e7).2 e8))

end IGBlueprint.Lib.ExtMillerWu
