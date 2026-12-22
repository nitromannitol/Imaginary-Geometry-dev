import IGBlueprint.Lib.N36_1FinDefs

/-!
# Node 36.1: small caps in one window

`Site.spot_cap`: the cap of `N27_4Fin.Site.piece` at one place, with its size and with the receiver off it.
`Site.small`: at every contact in the window, caps of every size with a reading off a given null set.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N36_1Fin

open IGBlueprint InteractingSLE IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N42_1Fin
open QuantumZipper (Hbar)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℝ} {e : Side} {m θ xb : ℝ} {V : Set ℂ} {T : HField}
    {h : Ω → HField} {f g : Ω → Passage} {Γ Δ Γ' Δ' : Ω → ℝ≥0 → ℂ} {τ σ : Ω → ℝ → ℝ≥0} {W : Ω → ℂ → ℂ}
    {α : Ω → ℂ → ℝ} {s₀ t₀ : Ω → ℝ≥0} {a : Ω → Stage} {ρ : Ω → ℝ≥0 → ℝ≥0}

/-- A good cap at one place: valid, small, off the receiver until its time `S`, with a reading off `N`. -/
structure Good (k θ : ℝ) (e : Side) (h : HField) (f g : Passage) (τ : ℝ → ℝ≥0) (N : Set (Curve × Fld (hCap 2)))
    (S : ℝ≥0) (ε : ℝ) (p : ℂ) (C : RecordCap) : Prop where
  valid : C.valid e f g
  read : capObs k θ h g C ∉ N
  small : C.chart.f '' closure (halfDisk 2) ⊆ Metric.closedBall p ε
  off : ∀ r ∈ Ico (0 : ℝ) 1, τ r ≤ S → f.pos r ∉ C.chart.f '' halfDisk 2

theorem spot_cap (H : N27_4Fin.Site μ k e m θ xb V T h f g Γ Δ Γ' Δ' τ σ W α s₀ t₀ a ρ)
    {G : Set Ω} {Wr : Ω → ℂ → ℂ} {αr : Ω → ℂ → ℝ} {X : Ω → Curve × HField} {β : Ω → Stage}
    {κ : Ω → ℝ≥0 → ℝ≥0} (R : Reading μ k e m θ xb T h Γ Δ s₀ t₀ G Wr αr X β κ)
    {N : Set (Curve × Fld (hCap 2))} (hN : localReference k (Word.one e.opp 0 m) N = 0) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂μ, ω ∈ G → ∀ (S S' : ℝ≥0) (ε : ℝ) (p : ℂ), 0 < ε →
      Metric.closedBall p ε ⊆ V ∩ QuantumZipper.H →
      Spot V S S' c ε p (Γ ω) (Δ ω) (s₀ ω) (t₀ ω) (Wr ω) →
      ∃ C : RecordCap, Good k θ e (h ω) (f ω) (g ω) (τ ω) N S ε p C ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (f ω).pos s = (g ω).pos t → Γ' ω (τ ω s) = Γ ω (τ ω s) →
        (∃ r, σ ω t = κ ω r ∧ ∀ r' ≤ r, ‖(β ω).η r'‖ < c) → C.covers (f ω) (g ω) s t := by
  filter_upwards [H.scene, H.rideΓ, H.rideΔ, R.plate, R.field, R.view, R.avoid c hc N hN] with ω h1 h2 h3 h4 h5 h6 h7
    hg S S' ε p hε hp hs
  have up : ∀ s ∈ Ioc 0 (s₀ ω), 0 < (Γ ω s).im := fun s hs' => hs.upΓ s ⟨hs'.1, hs'.2.trans hs.hs.le⟩
  have up' : ∀ t ∈ Ioc 0 (t₀ ω), 0 < (Δ ω t).im := fun t ht => hs.upΔ t ⟨ht.1, ht.2.trans hs.ht.le⟩
  have hsc := h1 up up'
  obtain ⟨g1, g2, s₁, t₁, hV⟩ := h6 hg up up'
  obtain ⟨ζ, r1, r2⟩ := h2
  obtain ⟨ξ, r3, r4⟩ := h3
  obtain ⟨q1, q2⟩ := r2 S fun s hs' => hs.inΓ s ⟨bot_le, hs'⟩
  obtain ⟨q3, q4⟩ := r4 S' fun s hs' => hs.inΔ s ⟨bot_le, hs'⟩
  have hP := h4 hg
  have hball := hs.closed hc hP.cont
  have hxb : ε < dist (xb : ℂ) p := by
    by_contra h7
    have h8 := (hp (Metric.mem_closedBall.2 (not_lt.1 h7))).2
    have h9 : 0 < ((xb : ℝ) : ℂ).im := h8
    rw [Complex.ofReal_im] at h9
    exact lt_irrefl _ h9
  obtain ⟨C, c1, c2, c3, c4, c5⟩ := cap_of_view hV g1 hsc.Δ0 hsc.Γi hsc.Δi hsc.Γu hsc.Δu r1 r3 q1 q3 q2 q4 hc
    hball hxb (fun s hs' => by have : 2 * ε ≤ _ := hs.offΓ s hs'; linarith)
    (fun t ht => by have : 2 * ε ≤ _ := hs.offΔ t ht; linarith)
  refine ⟨C, ⟨c3, ?_, ?_, ?_⟩, c5⟩
  · have : capObs k θ (h ω) (g ω) C = capRead c (X ω) := by
      refine Prod.ext ?_ ?_
      · show C.segment (g ω) = _
        rw [c4, g2]; rfl
      · show C.field k θ (h ω) = restrictField (hCap 2) (pullAdd hWin _ _ (X ω).2)
        rw [h5 hg]
        show coordField (hCap 2) C.chart.f C.arg (chi k) _ = _
        rw [c1, c2]
        exact read_field hP hc H.van fun z hz hn =>
          (hp (hball z (show (0 : ℝ) ≤ z.im from (show (0 : ℝ) < z.im from hz).le) hn)).1
    rw [this]; exact h7 hg
  · rintro _ ⟨z, hz, rfl⟩
    have hz2 := closure_halfDisk_sub hz
    rw [c1]
    refine hball _ ?_ ?_
    · show 0 ≤ ((c : ℂ) * z).im
      rw [Complex.im_ofReal_mul]; exact mul_nonneg hc.le hz2.1
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
      nlinarith [hz2.2]
  · rintro r hr hrS ⟨z, hz, he⟩
    rw [c1] at he
    rw [r1.pos r hr, q2 _ hrS] at he
    refine hV.wedge.avoid _ ?_ _ he
    show 0 < ((c : ℂ) * z).im
    rw [Complex.im_ofReal_mul]; exact mul_pos hc hz.1

/-- **Small caps at the contacts of one window.** -/
theorem small (H : N27_4Fin.Site μ k e m θ xb V T h f g Γ Δ Γ' Δ' τ σ W α s₀ t₀ a ρ) (hk : flowing k)
    (hm : -2 < m) {N : Set (Curve × Fld (hCap 2))} (hN : localReference k (Word.one e.opp 0 m) N = 0) :
    ∀ᵐ ω ∂μ, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (f ω).pos s = (g ω).pos t →
        (∃ S > τ ω s, ∀ u ≤ S, Γ ω u ∈ V ∧ (0 < u → 0 < (Γ ω u).im)) →
        (∃ S > σ ω t, ∀ u ≤ S, Δ ω u ∈ V ∧ (0 < u → 0 < (Δ ω u).im)) →
        ∃ u₁ ∈ Ioo s 1, ∀ ε > 0, ∃ C, Good k θ e (h ω) (f ω) (g ω) (τ ω) N (τ ω u₁) ε ((f ω).pos s) C ∧
          C.covers (f ω) (g ω) s t := by
  have key1 : ∀ᵐ ω ∂μ, ∀ c : ℚ, 0 < (c : ℝ) → _ := ae_all_iff.2 fun c => by
    by_cases hc : 0 < (c : ℝ)
    · exact (spot_cap H (H.seed hk hm) hN hc).mono fun ω h1 _ => h1
    · exact Eventually.of_forall fun ω h1 => absurd h1 hc
  have key2 : ∀ᵐ ω ∂μ, ∀ q c : ℚ, 0 < (c : ℝ) → _ := ae_all_iff.2 fun q => ae_all_iff.2 fun c => by
    by_cases hc : 0 < (c : ℝ)
    · exact (spot_cap H (H.land hk hm (q : ℝ).toNNReal) hN hc).mono fun ω h1 _ => h1
    · exact Eventually.of_forall fun ω h1 => absurd h1 hc
  have hfut : ∀ᵐ ω ∂μ, ∀ t, (a ω).landingEnd (Word.one e.opp 0 m) e.opp m t → ∃ b, Later (a ω) t b :=
    H.full _ (landing_futures hk.1 hm e.opp)
  filter_upwards [key1, key2, H.scene, H.rideΓ, H.rideΔ, hfut, H.strand hk hm, H.first, H.farΔ] with ω k1 k2 hsc
    ⟨ζ, r1, r2⟩ ⟨ξ, r3, r4⟩ hF hst hfi hΔf s hs t ht hst' ⟨S₁, hS₁, hΓ⟩ ⟨T₁, hT₁, hΔ⟩
  obtain ⟨hSζ, eΓ⟩ := r2 S₁ fun u hu => (hΓ u hu).1
  have eΔ := (r4 T₁ fun u hu => (hΔ u hu).1).2
  have hmeet : Γ ω (τ ω s) = Δ ω (σ ω t) := by
    rw [← eΓ _ hS₁.le, ← eΔ _ hT₁.le, ← r1.pos s ⟨hs.1.le, hs.2⟩, ← r3.pos t ⟨ht.1.le, ht.2⟩, hst']
  obtain ⟨hsu, htv⟩ := hfi _ _ hmeet
  have hScene := hsc (fun u hu => (hΓ u ((hu.2.trans hsu).trans hS₁.le)).2 hu.1)
    fun u hu => (hΔ u ((hu.2.trans htv).trans hT₁.le)).2 hu.1
  have hP0 : (f ω).pos s = Γ ω (τ ω s) := by rw [r1.pos s ⟨hs.1.le, hs.2⟩, eΓ _ hS₁.le]
  rw [hP0]
  -- the time after the contact
  obtain ⟨u₁, hu₁, hu₁S⟩ := r1.surj S₁ hSζ
  refine ⟨u₁, ⟨(r1.mono.lt_iff_lt ⟨hs.1.le, hs.2⟩ hu₁).1 (hu₁S ▸ hS₁), hu₁.2⟩, fun ε₀ hε₀ => ?_⟩
  rw [hu₁S]
  set u := τ ω s with hu
  set v := σ ω t with hv
  have hu0 : 0 < u := hScene.s0.trans_le hsu
  have hPV : Γ ω u ∈ V ∩ QuantumZipper.H := ⟨(hΓ u hS₁.le).1, (hΓ u hS₁.le).2 hu0⟩
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.1 (H.op.inter QuantumZipper.isOpen_H) _ hPV
  obtain ⟨δ₂, hδ₂, hb₂⟩ := tail_gap hScene.Γc hScene.Γi hScene.Γf hS₁
  obtain ⟨δ₃, hδ₃, hb₃⟩ := tail_gap hScene.Δc hScene.Δi hΔf hT₁
  set ε := min ε₀ (min δ₁ (min δ₂ δ₃) / 3) with hεd
  have hε0 : 0 < ε := lt_min hε₀ (by positivity)
  have hε4 : ε ≤ min δ₁ (min δ₂ δ₃) / 3 := min_le_right _ _
  have hε1 : 3 * ε ≤ δ₁ := by linarith [min_le_left δ₁ (min δ₂ δ₃)]
  have hε2 : 3 * ε ≤ δ₂ := by linarith [min_le_right δ₁ (min δ₂ δ₃), min_le_left δ₂ δ₃]
  have hε3 : 3 * ε ≤ δ₃ := by linarith [min_le_right δ₁ (min δ₂ δ₃), min_le_right δ₂ δ₃]
  have hball : Metric.closedBall (Γ ω u) ε ⊆ V ∩ QuantumZipper.H := fun z hz => hb₁ (by
    rw [Metric.mem_ball]
    have h6 : dist z (Γ ω u) ≤ ε := hz
    linarith)
  have hspot : ∀ (W' : ℂ → ℂ) (c : ℝ), (∀ z ∈ Hbar, ‖z‖ ≤ 2 * c → ‖W' z - Γ ω u‖ < ε) →
      Spot V S₁ T₁ c ε (Γ ω u) (Γ ω) (Δ ω) (s₀ ω) (t₀ ω) W' := fun W' c hW' =>
    { hs := hsu.trans_lt hS₁, ht := htv.trans_lt hT₁
      inΓ := fun x hx => (hΓ x hx.2).1
      inΔ := fun x hx => (hΔ x hx.2).1
      upΓ := fun x hx => (hΓ x hx.2).2 hx.1
      upΔ := fun x hx => (hΔ x hx.2).2 hx.1
      offΓ := fun s' hs' => by
        show 2 * ε ≤ dist (Γ ω s') (Γ ω u)
        linarith [hb₂ s' hs']
      offΔ := fun t' ht' => by
        show 2 * ε ≤ dist (Δ ω t') (Γ ω u)
        have := hb₃ t' ht'
        rw [← hmeet] at this
        linarith
      near := fun z hz hn => by
        have h6 := hW' z (show (0 : ℝ) ≤ z.im from (show (0 : ℝ) < z.im from hz).le) hn.le
        rw [Metric.mem_closedBall, Complex.dist_eq]
        exact h6.le }
  have big : ∀ {C : RecordCap}, Good k θ e (h ω) (f ω) (g ω) (τ ω) N S₁ ε (Γ ω u) C →
      Good k θ e (h ω) (f ω) (g ω) (τ ω) N S₁ ε₀ (Γ ω u) C := fun hC =>
    ⟨hC.valid, hC.read, hC.small.trans (Metric.closedBall_subset_closedBall (min_le_left _ _)), hC.off⟩
  have hηc := hst.1.reg.cont
  -- the size
  obtain ⟨c₀, hc₀, hcov⟩ := hScene.cover (fun r _ hn ⟨u', hu', hv'⟩ => by
    obtain ⟨q, hq1, hq2⟩ := lands_index hn hu' hv'
    exact hF r (hq1 ▸ lands_end hηc hst.2 hq2)) hmeet hε0
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn hc₀
  have hag : Γ' ω u = Γ ω u := eΓ _ hS₁.le
  rcases hcov c hc1 hc2.le with ⟨h1, r', h2, h3⟩ | ⟨r, hr, hn, ⟨u', hu', hv'⟩, h1, h2⟩
  · obtain ⟨C, g1, g2⟩ := k1 c hc1 trivial S₁ T₁ ε _ hε0 hball (hspot _ c h1)
    exact ⟨C, big g1, g2 s hs t ht hst' hag ⟨r', h2, h3⟩⟩
  · obtain ⟨q, hq1, hq2⟩ := lands_index hn hu' hv'
    have h4 := laterOf_spec (hF r (hq1 ▸ lands_end hηc hst.2 hq2))
    obtain ⟨r', h5, h6⟩ := h2 _ h4
    have h7 : landAt a (q : ℝ).toNNReal ω = r := hq1
    obtain ⟨C, g1, g2⟩ := k2 q c hc1 hq2 S₁ T₁ ε _ hε0 hball (by
      rw [h7]
      exact hspot _ c h1)
    refine ⟨C, big g1, g2 s hs t ht hst' hag ⟨r', ?_, ?_⟩⟩
    · show v = ρ ω (landAt a _ ω + r')
      rw [h7]; exact h5
    · show ∀ r'' ≤ r', ‖(laterOf (a ω) (landAt a _ ω)).η r''‖ < c
      rw [h7]; exact h6

end IGBlueprint.Lib.N36_1Fin
