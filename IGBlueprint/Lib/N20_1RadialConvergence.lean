import IGBlueprint.Lib.N20_1RadialEvents
import IGBlueprint.Lib.N20_1Convergence

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_1

open N20_1Z N20_1ForceEvent

/-- Restart at the first antipodal visit to turn a bound uniform in the driver at
that gap into a bound uniform in both initial marks. -/
theorem uniform_of_antipodal {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    {M : Set Radial} (hM : MeasurableSet M) {p : ℝ≥0∞} (hp : 0 < p)
    (hMp : ∀ w, p ≤ OneRadial q ρ μ w π M)
    (htransport : ∀ (r : Radial) (s : ℝ≥0), r.life = ⊤ → r.valid → Continuous r.W →
      (r.rest s).valid → r.rest s ∈ M → r ∈ M) :
    ∃ p' : ℝ≥0∞, 0 < p' ∧ ∀ w x, x ∈ Icc (0 : ℝ) (2 * π) → p' ≤ OneRadial q ρ μ w x M := by
  have hπ : π ∈ Ioo (0 : ℝ) (2 * π) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  obtain ⟨T, hT⟩ := exists_time_level_visit (μ := μ) hq hρ hπ (δ := 1 / 2) (by norm_num)
  let τ := levelStop π 0 T
  let c := ENNReal.ofReal (1 / 2)
  refine ⟨p * c, ENNReal.mul_pos hp.ne' (by dsimp [c]; norm_num), fun w x hx => ?_⟩
  let P := OneRadial q ρ μ w x
  haveI : IsProbabilityMeasure P := N20_1G.prob hρ hx
  have hcont : ∀ᵐ r ∂P, Continuous r.oneGap :=
    (ae_force_regularity (μ := μ) (w := w) hq hρ hx).mono fun _ hr => hr.2.1
  have hcap : c ≤ P {r | τ r < T} := by
    have hreal : 1 / 2 ≤ P.real {r | ∃ t : ℝ≥0, t < T ∧ r.oneGap t = π} := by
      have ht := hT w x hx
      convert ht using 1 <;> norm_num
    refine ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)).2 hreal).trans
      (measure_mono_ae ?_)
    filter_upwards [hcont] with r hr hmem
    obtain ⟨t, ht, he⟩ := hmem
    exact ((levelStop_le_iff hr ht).2 ⟨t, ⟨bot_le, le_rfl⟩, he⟩).trans_lt ht
  have hbound := measure_rest_of_levelStop hq hρ hx (show 0 ≤ T from bot_le) hcont hM hMp
  have hc' : p * c ≤ p * P {r | τ r < T} := by gcongr
  refine (hc'.trans hbound).trans (measure_mono_ae ?_)
  filter_upwards [N20_1G.good hq (w := w) (μ := μ) hρ hx,
    ae_valid_rest_at_recordStop hq hρ hx (recordStop_levelStop hcont π (show 0 ≤ T from bot_le))]
    with r hr hvalid hmem
  exact htransport r (τ r) hr.1 hr.2.1 hr.2.2.1 hvalid hmem.2

private theorem tipBound_rotate {r s : Radial} {w b : ℝ}
    (hrl : r.life = ⊤) (hrv : r.valid) (hrc : Continuous r.W)
    (hsl : s.life = ⊤) (hsv : s.valid) (hsc : Continuous s.W)
    (hw : s.W = fun t => w + r.W t) (hr : r ∈ tipBoundEvent b) : s ∈ tipBoundEvent b := by
  have hgenR (t : ℝ≥0) := hrv.2 t (by rw [hrl]; exact ENNReal.coe_lt_top)
  have hgenS (t : ℝ≥0) := hsv.2 t (by rw [hsl]; exact ENNReal.coe_lt_top)
  obtain ⟨N, hN⟩ := norm_tip_le_of_mem_Ev hrc hrv hrl hr.1
  refine tipBoundEvent_of_eventually hsc hgenS (eventually_atTop.2 ⟨N, fun t ht => ?_⟩)
  have hs := hgenS t
  change ‖radialTip s.W t‖ ≤ b
  rw [hw] at hs ⊢
  rw [radialTip_rotate hrc (hgenR t) w hs, norm_mul, norm_cis, one_mul]
  exact hN t ht

private theorem tipBound_transport {r : Radial} {s : ℝ≥0} {b : ℝ} (hb₀ : 0 ≤ b) (hb : b < 1)
    (hl : r.life = ⊤) (hv : r.valid) (hW : Continuous r.W)
    (hvr : (r.rest s).valid) (hr : r.rest s ∈ tipBoundEvent b) : r ∈ tipBoundEvent b := by
  have hl' : (r.rest s).life = ⊤ := by simp [Radial.rest, hl]
  have hgen (t : ℝ≥0) := hv.2 t (by rw [hl]; exact ENNReal.coe_lt_top)
  have hgen' (t : ℝ≥0) := hvr.2 t (by rw [hl']; exact ENNReal.coe_lt_top)
  obtain ⟨N, hN⟩ := norm_tip_le_of_mem_Ev (RadSew.continuous_shiftW hW s) hvr hl' hr.1
  refine tipBoundEvent_of_eventually hW hgen (eventually_atTop.2 ⟨s + N, fun t ht => ?_⟩)
  let u := t - s
  have hsu : s + u = t := add_tsub_cancel_of_le (le_self_add.trans ht)
  have hNu : (N : ℝ≥0) ≤ u := le_tsub_of_add_le_left ht
  have hs := norm_radialTip_add_le hW (hgen s).1 (hgen' u).1 hb (hN u hNu)
  rw [hsu] at hs
  have hnonneg : 0 ≤ (s : ℝ) * (1 - b) / (1 + b) :=
    div_nonneg (mul_nonneg s.2 (sub_nonneg.2 hb.le)) (by positivity)
  exact hs.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (neg_nonpos.2 hnonneg)) hb₀).trans_eq
    (mul_one _))

private theorem Cc_rotate {r s : Radial} {w : ℝ}
    (hrc : Continuous r.W) (hsc : Continuous s.W) (hw : s.W = fun t => w + r.W t)
    (hr : r ∈ Cc) : s ∈ Cc := by
  obtain ⟨n, hn⟩ := closure_dom_of_Cc hrc hr
  refine Cc_of_closure hsc (T := n) ?_
  change closure (radialDomain s.W n) ⊆ D
  rw [hw, closure_radialDomain_rotate]
  rintro z ⟨u, hu, rfl⟩
  exact mem_D_rotate w (hn hu)

private theorem Cc_transport {r : Radial} {s : ℝ≥0} (hl : r.life = ⊤)
    (hv : r.valid) (hW : Continuous r.W) (hr : r.rest s ∈ Cc) : r ∈ Cc := by
  obtain ⟨n, hn⟩ := closure_dom_of_Cc (RadSew.continuous_shiftW hW s) hr
  let K := closure (radialDomain (RadSew.shiftW r.W s) n)
  have hsub : K ⊆ D := hn
  have hpre : ∀ z ∈ closure D, radialInv r.W s z ∉ D → z ∈ Kᶜ :=
    fun z _ hz => fun hzK => hz (RadSew.radialInv_mem_D hW (hsub hzK))
  have hs := (hv.2 s (by rw [hl]; exact ENNReal.coe_lt_top)).1
  exact mem_Cc_of_compact_at_real hW
    ⟨s + n, (closure_radialDomain_add_subset_of_screen hW hs hpre disjoint_compl_left).2⟩

/-- The compact-tail probability has a fixed radius and is uniform in both initial marks. -/
theorem uniform_tipBound {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∃ p : ℝ≥0∞, 0 < p ∧ ∃ M : Set Radial,
      MeasurableSet M ∧ (∀ r ∈ M, Continuous r.W → TipSmall b r) ∧
        ∀ w x, x ∈ Icc (0 : ℝ) (2 * π) → p ≤ OneRadial q ρ μ w x M := by
  obtain ⟨b, hb₀, hb, hp⟩ := pos_tipBound_antipodal (μ := μ) hq hρ
  have hπ : π ∈ Icc (0 : ℝ) (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hM := measurableSet_tipBoundEvent b
  have hrot (w : ℝ) := measure_le_of_rotate (μ := μ) (w := w) hq hρ hπ hM hM
    (fun _ _ => tipBound_rotate)
  obtain ⟨p, hp, hbound⟩ := uniform_of_antipodal hq hρ hM hp hrot
    (fun _ _ => tipBound_transport hb₀ hb)
  exact ⟨b, hb₀, hb, p, hp, tipBoundEvent b, hM, fun _ hr => tipSmall_of_tipBoundEvent hr, hbound⟩

/-- The compact-target probability is uniform in both initial marks below the collision threshold. -/
theorem uniform_Cc {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hρa : ρ < avoid q) :
    ∃ p : ℝ≥0∞, 0 < p ∧ ∃ M : Set Radial, MeasurableSet M ∧
      (∀ r ∈ M, Continuous r.W → ∃ t : ℕ, closure (r.dom t) ⊆ D) ∧
        ∀ w x, x ∈ Icc (0 : ℝ) (2 * π) → p ≤ OneRadial q ρ μ w x M := by
  have hp := pos_Cc_antipodal (μ := μ) hq hρ hρa
  have hπ : π ∈ Icc (0 : ℝ) (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hM := measurableSet_Cc_full
  have hrot (w : ℝ) := measure_le_of_rotate (μ := μ) (w := w) hq hρ hπ hM hM
    (fun _ _ _ _ hW _ _ hW' => Cc_rotate hW hW')
  obtain ⟨p, hp, hbound⟩ := uniform_of_antipodal hq hρ hM hp hrot
    (fun _ _ h1 h2 h3 _ => Cc_transport h1 h2 h3)
  exact ⟨p, hp, Cc, hM, fun _ hr hc => closure_dom_of_Cc hc hr, hbound⟩

/-- The radial half of 20.1, including compact containment below the collision threshold. -/
theorem n20_1_radial (q ρ μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) :
    ∀ w x, x ∈ Icc (0 : ℝ) fullTurn → ∀ᵐ r ∂OneRadial q ρ μ w x,
      Tendsto r.tip atTop (𝓝 0) ∧
        (ρ < avoid q → ∃ t, IsCompact (closure (r.dom t)) ∧ closure (r.dom t) ⊆ D) := by
  intro w x hx
  have ht := ae_tip_of_positive q ρ μ hq hρ (uniform_tipBound hq hρ) w x hx
  by_cases h : ρ < avoid q
  · have hd := ae_compact q ρ μ (fun _ _ hu => N20_1G.prob hρ hu)
      (fun _ _ hu => RMk.radialMarkov_one hq hρ hu) (fun _ _ hu => N20_1G.good hq hρ hu)
      (uniform_Cc hq hρ h) w x hx
    exact ht.and (hd.mono fun _ hc _ => hc)
  · exact ht.mono fun _ ht' => ⟨ht', fun h' => (h h').elim⟩

/-- The whole-plane convergence conclusion needs only existence of the stationary entrance law. -/
theorem n20_1_from_planeLaw (q ρ μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ)
    (hplane : ∃ P, PlaneLaw q ρ μ P) :
    (∀ w x, x ∈ Icc (0 : ℝ) fullTurn → ∀ᵐ r ∂OneRadial q ρ μ w x,
      Tendsto r.tip atTop (𝓝 0) ∧
        (ρ < avoid q → ∃ t, IsCompact (closure (r.dom t)) ∧ closure (r.dom t) ⊆ D)) ∧
    ∀ᵐ a ∂wpLaw q ρ μ, Tendsto (pt ∘ a.η) atTop (𝓝 pole) :=
  n20_1_of_positive q ρ μ hq hρ (fun μ' => uniform_tipBound (μ := μ') hq hρ) (uniform_Cc hq hρ) hplane

end IGBlueprint.Lib.N20_1
