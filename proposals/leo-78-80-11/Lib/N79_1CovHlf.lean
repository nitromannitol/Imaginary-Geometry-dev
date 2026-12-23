import IGBlueprint.Lib.N79_1CovAsm
import IGBlueprint.Lib.N79_1PosOpnPts

/-!
# A second line near a contact with the real line

`coverHalf`: almost surely, near each contact of a boundary line with the real line where the data have no jump, the line runs, before and after the contact, along the
line of the same field from a rational point near the contact, before this second line leaves a small half disc about its start.

The contact is approached by exits of pockets (`first_pocket`); at an exit a second line meets the line just before the exit, in a small set (`ae_exit`); then the two
lines run together (`pair_join`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1Cov

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_6Fin IGBlueprint.Lib.N62_6Fin.Qk IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N79Edges (translate_injective')

local notation "I" => unitInterval

variable {k : ℝ} {b : Steps} {x θ : ℝ}

local instance : SecondCountableTopology Sph := CurveBorel.sph_secondCountable

/-- The closed sets used as neighbourhoods. -/
def nbs : Set (Set Sph) := closure '' TopologicalSpace.countableBasis Sph

/-- **What holds for almost every field**, for one line and all second lines. -/
def Full (b : Steps) (k x θ : ℝ) (h : HField) : Prop :=
  (b.line k x θ h).Simple ∧ (chd b k x θ h).Simple ∧ (chd b k x θ h).run 0 = pt 0 ∧ N5_2.CompletionData (chd b k x θ h) ∧
    (∀ u ∈ Ico (0:ℝ) 1, (chd b k x θ h).run u ≠ pole) ∧
  (∀ s : Side, ∀ z ∈ s.ray, ∀ t ∈ Ioo (0:ℝ) 1, (chd b k x θ h).run t = realPt z → limL b.value (z + x) = limR b.value (z + x) → Good b k θ (z + x) ∧
      ∀ δ > 0, ∃ q ∈ s.ray, |q| < |z| ∧ |q - z| < δ ∧ realPt q ∉ (chd b k x θ h).trace) ∧
  (∀ F ∈ nbs, ∀ s : Side, ∀ g : ℚ, Ext b k x θ F (Beyond s g) (chd b k x θ h) →
    ∃ v : ℚ, (b.word k v θ).ready ∧ Evt (v - x) F (Beyond s g) (chd b k x θ h) (chd b k v θ h)) ∧
  ∀ v : ℚ, (b.word k v θ).ready → (b.line k v θ h).Simple ∧ ((b.line k v θ h).run 1 = pole ∨ ∃ y : ℝ, (b.line k v θ h).run 1 = realPt y ∧ ¬ Good b k θ y) ∧
    (chd b k v θ h).Simple ∧ (chd b k v θ h).run 0 = pt 0 ∧ (chd b k v θ h).trace ⊆ closure half ∧ Joins b k θ (b.line k x θ h) (b.line k v θ h)

theorem ae_full (hk : flowing k) (hb : b.valid) (hw : (b.word k x θ).ready) : ∀ᵐ h ∂b.law, Full b k x θ h := by
  obtain ⟨_, _, _, h1⟩ := line_facts hk hb hw
  have h2 := contact_const hk hb hw
  have h3 := ae_exit hk hb hw (𝓕 := nbs) (𝓚 := range fun a : Side × ℚ => Beyond a.1 a.2) ((TopologicalSpace.countable_countableBasis Sph).image _)
    (by rintro _ ⟨O, -, rfl⟩; exact isClosed_closure) (countable_range _) (by rintro _ ⟨a, rfl⟩; exact isClosed_beyond _ _)
  have h4 : ∀ᵐ h ∂b.law, ∀ v : ℚ, (b.word k v θ).ready → (b.line k v θ h).Simple ∧
      ((b.line k v θ h).run 1 = pole ∨ ∃ y : ℝ, (b.line k v θ h).run 1 = realPt y ∧ ¬ Good b k θ y) ∧
      (chd b k v θ h).Simple ∧ (chd b k v θ h).run 0 = pt 0 ∧ (chd b k v θ h).trace ⊆ closure half ∧ Joins b k θ (b.line k x θ h) (b.line k v θ h) := by
    refine ae_all_iff.2 fun v => ?_
    by_cases hv : (b.word k v θ).ready
    swap
    · exact Eventually.of_forall fun _ h => absurd h hv
    obtain ⟨_, _, _, h5⟩ := line_facts hk hb hv
    filter_upwards [h5, pair_join hk hb hw hv] with h ⟨_, _, a1, a2, a3, a4, _, _, a5⟩ h6 _
    exact ⟨a1, a2, a3, a4, a5, h6⟩
  filter_upwards [h1, h2, h3, h4] with h ⟨_, _, a1, _, a3, a4, a5, a6, _⟩ h2 h3 h4
  refine ⟨a1, a3, a4, a5, a6, fun s z hz t ht e hLR => ?_, fun F hF s g => h3 F hF _ ⟨(s, g), rfl⟩, h4⟩
  obtain ⟨C₁, c1, c2, c3⟩ := h2 s z hz t ht e hLR
  exact ⟨⟨C₁, c1, c2⟩, c3⟩

theorem good_near {y : ℝ} (h : Good b k θ y) : ∃ δ > 0, ∀ y', |y' - y| < δ → Good b k θ y' := by
  have h0 := h
  obtain ⟨C₁, h1, h2⟩ := h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h2)
  refine ⟨δ, hδ, fun y' hy' => ?_⟩
  rcases eq_or_ne y' y with rfl | hne
  · exact h0
  refine ⟨C₁, h1, nhdsWithin_le_nhds ?_⟩
  filter_upwards [isOpen_ball.mem_nhds (show y' ∈ ball y δ by rw [mem_ball, Real.dist_eq]; exact hy'), isOpen_ne.mem_nhds hne] with w h3 h4 using hball h3 h4

theorem translate_pt (a : ℝ) (ζ : ℂ) : translate (a:ℂ) (pt ζ) = pt (ζ + a) := rfl

theorem pt_ball_open (z : ℂ) (r : ℝ) : IsOpen (pt '' ball z r) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball

/-- **The second line at one contact**, for one field: the times `r₁ < u` of the first line and `t₁` of the second. -/
theorem meet {h : HField} (H : Full b k x θ h) {u z ρ : ℝ} (hz0 : z ≠ 0) (hu : u ∈ Ioo (0:ℝ) 1) (huz : (chd b k x θ h).run u = realPt z)
    (hLR : limL b.value (z + x) = limR b.value (z + x)) (hρ : 0 < ρ) (hgood : ∀ y', |y' - (z + x)| < ρ → Good b k θ y') :
    ∃ v : ℚ, (b.word k v θ).ready ∧ ∃ r₁ ∈ Ico 0 u, ∃ t₁ ∈ Icc (0:ℝ) 1, translate ((v - x : ℝ):ℂ) ((chd b k v θ h).run t₁) = (chd b k x θ h).run r₁ ∧
      (∀ w ∈ Icc r₁ u, (chd b k x θ h).run w ∈ pt '' ball (z:ℂ) ρ) ∧ ∀ w ∈ Icc 0 t₁, translate ((v - x : ℝ):ℂ) ((chd b k v θ h).run w) ∈ pt '' ball (z:ℂ) ρ := by
  obtain ⟨-, hs, h0, hcd, hpole, hcon, hext, hsec⟩ := H
  set c := chd b k x θ h with hc
  have hcont : Continuous c.run := N17_2Window.continuous_run c
  obtain ⟨s, hz⟩ : ∃ s : Side, z ∈ s.ray := by
    rcases lt_or_gt_of_ne hz0 with e | e
    · exact ⟨.left, by simpa [Side.ray, Side.sign] using e⟩
    · exact ⟨.right, by simpa [Side.ray, Side.sign] using e⟩
  obtain ⟨-, hq⟩ := hcon s z hz u hu huz hLR
  -- a time `u₀` before `u` from which the line is near `z`
  obtain ⟨η, hη, hηV⟩ := Metric.isOpen_iff.1 ((pt_ball_open z ρ).preimage hcont) u (by show c.run u ∈ pt '' ball (z:ℂ) ρ; rw [huz]; exact ⟨z, mem_ball_self hρ, rfl⟩)
  set u₀ := max 0 (u - η/2) with hu₀
  have hu₀u : u₀ < u := max_lt hu.1 (by linarith)
  have hu₀0 : 0 ≤ u₀ := le_max_left _ _
  have hnear : ∀ w ∈ Icc u₀ u, c.run w ∈ pt '' ball (z:ℂ) ρ := fun w hw => hηV (by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor
    · have := (le_max_right 0 (u - η/2)).trans hw.1; linarith
    · linarith [hw.2])
  have hEc : IsClosed (c.run '' Icc 0 u₀) := (isCompact_Icc.image hcont).isClosed
  have hzE : realPt z ∉ c.run '' Icc 0 u₀ := by
    rintro ⟨w, hw, he⟩
    have := hs ⟨hw.1, hw.2.trans (hu₀u.trans hu.2).le⟩ (Ioo_subset_Icc_self hu) (he.trans huz.symm)
    linarith [hw.2]
  set V := pt '' ball (z:ℂ) ρ \ c.run '' Icc 0 u₀ with hV
  have hVo : IsOpen V := (pt_ball_open z ρ).sdiff hEc
  have hrc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 (hVo.preimage hrc) z ⟨⟨z, mem_ball_self hρ, rfl⟩, hzE⟩
  -- the pocket
  obtain ⟨q, hq1, hq2, hq3, hq4⟩ := hq δ hδ
  obtain ⟨g, p, hp, hps, hpu, hbef, hat, a, ha, hpe, hpa, haz⟩ := first_pocket hcd h0 hpole hz hu huz hq1 hq2 hq3 hq4
  have haV : c.run p.last ∈ V := by rw [hpa]; exact hδV (by rw [mem_ball, Real.dist_eq]; exact haz)
  obtain ⟨O, hO, haO, hOV⟩ := (TopologicalSpace.isBasis_countableBasis Sph).exists_closure_subset (hVo.mem_nhds haV)
  have haρ : |a - z| < ρ := by
    obtain ⟨⟨w, hw, he⟩, -⟩ := haV
    rw [hpa] at he
    rw [OnePoint.coe_injective he, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at hw
    exact hw
  have hE : Ext b k x θ (closure O) (Beyond s g) c := by
    obtain ⟨C₁, g1, g2⟩ := hgood (a + x) (by rw [add_sub_add_right_eq_sub]; exact haρ)
    exact ⟨p, hp, hpu.trans_lt hu.2, hbef, mem_of_superset (((TopologicalSpace.isBasis_countableBasis Sph).isOpen hO).mem_nhds haO) subset_closure,
      a, hps ▸ ha, hpe, C₁, g1, g2⟩
  obtain ⟨v, hv, q', hq', t₁, r₁, hr₁, hmeet, hstay⟩ := hext _ ⟨O, hO, rfl⟩ s g hE
  have hlI : p.last ∈ Icc (0:ℝ) 1 := ⟨hp.1.trans hp.2.1.le, hp.2.2.1⟩
  have hrun : ∀ (e : Curve) (t : I), e.run t = e.rep t := fun e => N17_2Chart.run_coe e
  have hrl : (r₁:ℝ) < p.last := by
    by_contra hn
    exact hq' ⟨p.last, hlI⟩ ((not_lt.1 hn).trans hr₁) (by rw [← hrun]; exact hat)
  have hr₀ : u₀ < r₁ := by
    by_contra hn
    have h1 := hOV (hstay t₁ le_rfl)
    rw [hmeet, ← hrun] at h1
    exact h1.2 ⟨r₁, ⟨r₁.2.1, not_lt.1 hn⟩, rfl⟩
  refine ⟨v, hv, r₁, ⟨r₁.2.1, hrl.trans_le hpu⟩, t₁, t₁.2, by rw [hrun, hrun]; exact hmeet, fun w hw => hnear w ⟨hr₀.le.trans hw.1, hw.2⟩, fun w hw => ?_⟩
  have h1 := hOV (hstay ⟨w, hw.1, hw.2.trans t₁.2.2⟩ hw.2)
  rw [← hrun] at h1
  exact h1.1

/-- **Two lines near a contact**, with the times of the common arc. -/
theorem cover_times (hk : flowing k) (hb : b.valid) (hw : (b.word k x θ).ready) : ∀ᵐ h ∂b.law, (b.line k x θ h).Simple ∧ ∀ τ ∈ Ioo (0:ℝ) 1, ∀ y₀ : ℝ,
    (b.line k x θ h).run τ = realPt y₀ → limL b.value y₀ = limR b.value y₀ → ∀ r : ℝ, 0 < r → ∀ τ₁, τ < τ₁ → ∃ x' : ℚ, |x' - y₀| < r ∧ (b.word k x' θ).ready ∧
      (b.line k x' θ h).Simple ∧ ∃ a a' t t' : ℝ, 0 ≤ a ∧ a < τ ∧ τ < a' ∧ a' ≤ 1 ∧ a' < τ₁ ∧ 0 ≤ t ∧ t < t' ∧ t' ≤ (b.line k x' θ h).firstTime (discOut x' r) ∧
        (b.line k x θ h).part a a' = (b.line k x' θ h).part t t' := by
  filter_upwards [ae_full hk hb hw] with h H
  refine ⟨H.1, fun τ hτ y₀ hy₀ hLR r hr τ₁ hτ₁ => ?_⟩
  set c := chd b k x θ h with hc
  have hLc : b.line k x θ h = c.map (translate (x:ℂ)) := line_chd b k x θ h
  have H' := H
  obtain ⟨hL, hs, h0, -, hpole, hcon, -, hsec⟩ := H'
  -- the time of the contact in the frame of the line
  obtain ⟨φ, hφ, hφr⟩ := N62_7Fin.map_clock hs (F := translate (x : ℂ)) (N5_2.continuous_translate _).continuousOn
  rw [← hLc] at hφr
  obtain ⟨u, hu, huτ⟩ := hφ.surj (Ioo_subset_Icc_self hτ)
  have huz : c.run u = realPt (y₀ - x) := by
    have h1 := hφr u hu
    rw [huτ, hy₀] at h1
    refine translate_injective' (x:ℂ) (h1.symm.trans ?_)
    show pt (y₀:ℂ) = pt (((y₀ - x : ℝ):ℂ) + x)
    congr 1; push_cast; ring
  have hu0 : u ≠ 0 := fun e => by rw [e, hφ.zero] at huτ; exact hτ.1.ne huτ
  have hu1 : u ≠ 1 := fun e => by rw [e, hφ.one] at huτ; exact hτ.2.ne huτ.symm
  have huI : u ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hu.1 hu0.symm, lt_of_le_of_ne hu.2 hu1⟩
  have hz0 : y₀ - x ≠ 0 := fun e => by
    rw [e] at huz
    exact hu0 (hs hu ⟨le_rfl, zero_le_one⟩ (huz.trans (by rw [h0]; simp [realPt])))
  have hyx : y₀ - x + x = y₀ := by ring
  have hG : Good b k θ y₀ := by
    rcases lt_or_gt_of_ne hz0 with e | e
    · have := (hcon .left (y₀ - x) (by simpa [Side.ray, Side.sign] using e) u huI huz (by rw [hyx]; exact hLR)).1
      rwa [hyx] at this
    · have := (hcon .right (y₀ - x) (by simpa [Side.ray, Side.sign] using e) u huI huz (by rw [hyx]; exact hLR)).1
      rwa [hyx] at this
  obtain ⟨δ, hδ, hδG⟩ := good_near hG
  set ρ := min δ (r/2) with hρ
  have hρ0 : 0 < ρ := lt_min hδ (by linarith)
  have hρδ : ρ ≤ δ := min_le_left _ _
  have hρr : ρ ≤ r/2 := min_le_right _ _
  obtain ⟨v, hv, r₁, hr₁, t₁, ht₁, hmeet, hstayL, hstayB⟩ := meet H hz0 huI huz (by rw [hyx]; exact hLR) hρ0
    (fun y' hy' => hδG y' (by rw [hyx] at hy'; exact hy'.trans_le hρδ))
  obtain ⟨hB, hBe, hd, hd0, hdt, hJ⟩ := hsec v hv
  set d := chd b k v θ h with hdd
  have hBd : b.line k v θ h = d.map (translate ((v:ℝ):ℂ)) := line_chd b k v θ h
  obtain ⟨φ', hφ', hφr'⟩ := N62_7Fin.map_clock hd (F := translate ((v:ℝ):ℂ)) (N5_2.continuous_translate _).continuousOn
  rw [← hBd] at hφr'
  have hshift : ∀ q : Sph, translate (x:ℂ) (translate ((v - x : ℝ):ℂ) q) = translate ((v:ℝ):ℂ) q := fun q => by
    induction q using OnePoint.rec with
    | infty => rfl
    | coe w => show pt (w + ((v - x : ℝ):ℂ) + x) = pt (w + ((v:ℝ):ℂ)); congr 1; push_cast; ring
  have hball : ∀ q : Sph, q ∈ pt '' ball ((y₀ - x : ℝ):ℂ) ρ → translate (x:ℂ) q ∈ pt '' ball (y₀:ℂ) ρ := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨w + x, ?_, rfl⟩
    rw [mem_ball, dist_eq_norm] at hw ⊢
    rwa [show w + (x:ℂ) - y₀ = w - ((y₀ - x : ℝ):ℂ) by push_cast; ring]
  have hreal : ∀ y : ℝ, realPt y ∈ pt '' ball (y₀:ℂ) ρ → Good b k θ y := by
    rintro y ⟨w, hw, he⟩
    rw [OnePoint.coe_injective he, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at hw
    exact hδG y (hw.trans_le hρδ)
  have hr₁I : r₁ ∈ Icc (0:ℝ) 1 := ⟨hr₁.1, (hr₁.2.trans huI.2).le⟩
  have hc1 : (b.line k x θ h).run (φ r₁) = (b.line k v θ h).run (φ' t₁) := by
    rw [hφr r₁ hr₁I, hφr' t₁ ht₁, ← hshift, hmeet]
  have hin : ∀ w ∈ Icc (φ r₁) τ, (b.line k x θ h).run w ∈ pt '' ball (y₀:ℂ) ρ := by
    intro w hw
    obtain ⟨w', hw', rfl⟩ := hφ.surj ⟨(hφ.maps hr₁I).1.trans hw.1, hw.2.trans hτ.2.le⟩
    rw [hφr w' hw']
    refine hball _ ?_
    rcases le_total w' r₁ with e | e
    · have : φ w' = φ r₁ := le_antisymm (hφ.mono hw' hr₁I e) hw.1
      have h2 := hφr w' hw'
      rw [this, hφr r₁ hr₁I] at h2
      rw [← translate_injective' _ h2]
      exact hstayL r₁ ⟨le_rfl, hr₁.2.le⟩
    · rcases le_total w' u with e' | e'
      · exact hstayL w' ⟨e, e'⟩
      · have : φ w' = φ u := le_antisymm (hw.2.trans huτ.ge) (hφ.mono hu hw' e')
        have h2 := hφr w' hw'
        rw [this, hφr u hu] at h2
        rw [← translate_injective' _ h2]
        exact hstayL u ⟨hr₁.2.le, le_rfl⟩
  have hinB : ∀ w ∈ Icc 0 (φ' t₁), (b.line k v θ h).run w ∈ pt '' ball (y₀:ℂ) ρ := by
    intro w hw
    obtain ⟨w', hw', rfl⟩ := hφ'.surj ⟨hw.1, hw.2.trans (hφ'.maps ht₁).2⟩
    rw [hφr' w' hw', ← hshift]
    refine hball _ ?_
    rcases le_total w' t₁ with e | e
    · exact hstayB w' ⟨hw'.1, e⟩
    · have : φ' w' = φ' t₁ := le_antisymm hw.2 (hφ'.mono ht₁ hw' e)
      have h2 := hφr' w' hw'
      rw [this, hφr' t₁ ht₁] at h2
      rw [← translate_injective' _ h2]
      exact hstayB t₁ ⟨ht₁.1, le_rfl⟩
  have hrτ : φ r₁ < τ := by
    refine lt_of_le_of_ne (huτ ▸ hφ.mono hr₁I hu hr₁.2.le) fun e => ?_
    have h2 := hφr r₁ hr₁I
    rw [e, ← huτ, hφr u hu] at h2
    exact hr₁.2.ne (hs hr₁I hu (translate_injective' _ h2).symm)
  have ht1 : φ' t₁ < 1 := by
    refine lt_of_le_of_ne (hφ'.maps ht₁).2 fun e => ?_
    have h2 := hinB (φ' t₁) ⟨(hφ'.maps ht₁).1, le_rfl⟩
    rw [e] at h2
    rcases hBe with h3 | ⟨y, h3, h4⟩
    · rw [h3] at h2; obtain ⟨w, -, h5⟩ := h2; exact OnePoint.coe_ne_infty _ h5
    · exact h4 (hreal y (h3 ▸ h2))
  obtain ⟨ρ', hρ', hjoin⟩ := hJ (φ r₁) (φ' t₁) τ (hφ.maps hr₁I).1 hrτ hτ.2 (hφ'.maps ht₁).1 ht1 hc1
    fun w hw y hy => hreal y (hy ▸ hin w hw)
  -- a little beyond the contact
  have hcont : Continuous (b.line k x θ h).run := N17_2Window.continuous_run _
  obtain ⟨η, hη, hηV⟩ := Metric.isOpen_iff.1 ((pt_ball_open (y₀:ℂ) ρ).preimage hcont) τ (by
    show (b.line k x θ h).run τ ∈ pt '' ball (y₀:ℂ) ρ; rw [hy₀]; exact ⟨_, mem_ball_self hρ0, rfl⟩)
  obtain ⟨r', hr'1, hr'3⟩ := exists_between (lt_min (lt_min hρ'.1 (show τ < τ + η by linarith)) hτ₁)
  have hr'2 := hr'3.trans_le (min_le_left _ _)
  obtain ⟨t', ht', heq⟩ := hjoin r' ⟨hr'1, hr'2.trans_le (min_le_left _ _)⟩
  have hr'n := hr'2.trans_le (min_le_right _ _)
  have hr'I : r' ≤ 1 := (hr'2.trans_le (min_le_left _ _)).le.trans hρ'.2
  have himg : (b.line k x θ h).run '' Icc (φ r₁) r' = (b.line k v θ h).run '' Icc (φ' t₁) t' := by
    have := congrArg Curve.trace heq
    rwa [N15_1.trace_part _ (hφ.maps hr₁I).1 (hrτ.trans hr'1).le hr'I, N15_1.trace_part _ (hφ'.maps ht₁).1 ht'.1.le ht'.2.le] at this
  have hinB' : ∀ w ∈ Icc 0 t', (b.line k v θ h).run w ∈ pt '' ball (y₀:ℂ) ρ := by
    intro w hw
    rcases le_total w (φ' t₁) with e | e
    · exact hinB w ⟨hw.1, e⟩
    · obtain ⟨w', hw', he⟩ := himg.ge (mem_image_of_mem _ ⟨e, hw.2⟩)
      rw [← he]
      rcases le_total w' τ with e' | e'
      · exact hin w' ⟨hw'.1, e'⟩
      · exact hηV (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hw'.2])
  have hvy : |(v:ℝ) - y₀| < ρ := by
    have h1 := hinB' 0 ⟨le_rfl, (hφ'.maps ht₁).1.trans ht'.1.le⟩
    have h2 := hφr' 0 ⟨le_rfl, zero_le_one⟩
    rw [hφ'.zero, hd0] at h2
    rw [h2] at h1
    obtain ⟨w, hw, he⟩ := h1
    have h3 : w = ((v:ℝ):ℂ) := (OnePoint.coe_injective he).trans (zero_add _)
    rwa [h3, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at hw
  have hft : t' ≤ (b.line k v θ h).firstTime (discOut v r) := by
    refine le_csInf (insert_nonempty _ _) ?_
    rintro w (rfl | ⟨hw, hwA⟩)
    · exact ht'.2.le
    by_contra hn
    refine hwA ?_
    obtain ⟨ζ, hζ, he⟩ := hinB' w ⟨hw.1, (not_le.1 hn).le⟩
    refine ⟨ζ, ⟨?_, ?_⟩, he⟩
    · obtain ⟨w', hw', rfl⟩ := hφ'.surj hw
      rw [hφr' w' hw'] at he
      have h1 : d.run w' = pt (ζ - ((v:ℝ):ℂ)) := translate_injective' ((v:ℝ):ℂ) (he.symm.trans (by show pt ζ = pt (ζ - ((v:ℝ):ℂ) + ((v:ℝ):ℂ)); rw [sub_add_cancel]))
      have h2 := hdt (mem_image_of_mem _ hw')
      have h3 : pt (ζ - ((v:ℝ):ℂ)) ∈ closure half := h1 ▸ h2
      have h4 := N59_2Fin.closure_half_im h3
      simpa using h4
    · rw [mem_ball, dist_eq_norm] at hζ
      have e : ζ - ((v:ℝ):ℂ) = (ζ - y₀) - (((v:ℝ) - y₀ : ℝ):ℂ) := by push_cast; ring
      rw [e]
      refine (norm_sub_le _ _).trans_lt ?_
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  exact ⟨v, by linarith, hv, hB, φ r₁, r', φ' t₁, t', (hφ.maps hr₁I).1, hrτ, hr'1, hr'I, hr'3.trans_le (min_le_right _ _), (hφ'.maps ht₁).1, ht'.1, hft, heq⟩

theorem coverHalf : CoverHalf := by
  intro k hk b hb x θ hw
  filter_upwards [cover_times hk hb hw] with h H
  refine ⟨H.1, fun τ hτ y₀ hy₀ hLR r hr => ?_⟩
  obtain ⟨v, h1, h2, -, a, a', t, t', h3, h4, h5, h6, -, h7, h8, h9, h10⟩ := H.2 τ hτ y₀ hy₀ hLR r hr (τ + 1) (by linarith)
  refine ⟨v, h1, h2, a, a', h3, h4, h5, h6, ?_⟩
  rw [h10]
  exact N79_1Pos.part_subarc _ h7 h8.le h9 (h7.trans_lt (h8.trans_le h9))

end IGBlueprint.Lib.N79_1Cov
