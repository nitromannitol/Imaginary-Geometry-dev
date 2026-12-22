import IGBlueprint.Lib.N28_2P2Strands
import IGBlueprint.Lib.N27_4FinRider

/-!
# Node 28.2, piece P2: from the wedge at a contact to `Behind`

`past_eq`: the closed past of a passage at an inner time is the arc up to this time. `cont_of_onto`: a strictly
increasing map of an interval onto an interval is continuous. `step_clock`: the second line after the contact is the
image of the strand, in one increasing clock from `[τ, 1)` onto `[0, 1)`. `step_goal`: part (b) of `gate_strands`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N28_2FinPer

namespace IGBlueprint.Lib.N28_2P2

section Past

variable {A : Passage} {Γ : ℝ≥0 → ℂ} {τ : ℝ → ℝ≥0}

theorem ride_cont (h : N27_4Fin.Rides A Γ ⊤ τ) : Continuous Γ := by
  have h1 := h.path
  simp only [ENNReal.coe_lt_top, ofPred_true] at h1
  exact continuousOn_univ.1 h1

theorem ride_inj (h : N27_4Fin.Rides A Γ ⊤ τ) : Function.Injective Γ := by
  have h1 := h.inj
  simp only [ENNReal.coe_lt_top, ofPred_true] at h1
  exact injOn_univ.1 h1

/-- The passage on `(0, u]` runs through the arc on `(0, τ u]`. -/
theorem ride_image (h : N27_4Fin.Rides A Γ ⊤ τ) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    A.pos '' (A.I ∩ Iic u) = Γ '' Ioc 0 (τ u) := by
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  rw [h.I]
  ext z; constructor
  · rintro ⟨v, ⟨hv, hvu⟩, rfl⟩
    have hv' : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
    exact ⟨τ v, ⟨by rw [← h.zero]; exact h.mono h0 hv' hv.1, h.mono.monotoneOn hv' hu hvu⟩, (h.pos v hv').symm⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨v, hv, rfl⟩ := h.surj t ENNReal.coe_lt_top
    have hv0 : 0 < v := (h.mono.lt_iff_lt h0 hv).1 (by rw [h.zero]; exact ht.1)
    exact ⟨v, ⟨⟨hv0, hv.2⟩, (h.mono.le_iff_le hv hu).1 ht.2⟩, h.pos v hv⟩

/-- The closed past at an inner time. -/
theorem past_eq (h : N27_4Fin.Rides A Γ ⊤ τ) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (h0 : 0 < τ u) :
    A.earlier u = Γ '' Icc 0 (τ u) := by
  show closure (A.pos '' (A.I ∩ Iic u)) = _
  rw [ride_image h hu]
  refine Subset.antisymm (closure_minimal (image_mono Ioc_subset_Icc_self)
    (isCompact_Icc.image (ride_cont h)).isClosed) ?_
  have h1 := image_closure_subset_closure_image (s := Ioc 0 (τ u)) (ride_cont h)
  rwa [closure_Ioc h0.ne] at h1

end Past

/-- A strictly increasing map of an interval onto an interval is continuous. -/
theorem cont_of_onto {f : ℝ → ℝ} {s t : Set ℝ} (hs : s.OrdConnected) (ht : t.OrdConnected)
    (hm : StrictMonoOn f s) (hi : f '' s = t) : ContinuousOn f s := by
  have h1 : OrdConnected (f '' s) := hi ▸ ht
  have h2 : Continuous fun x : s => f x := continuous_subtype_val.comp (hm.orderIso f s).continuous
  exact continuousOn_iff_continuous_domRestrict.2 h2

/-- **The clock behind a contact.** -/
theorem step_clock {Δ : ℝ≥0 → ℂ} {W : ℂ → ℂ} {t₁ : ℝ≥0} {κ : ℝ≥0 → ℝ≥0} {b : Stage} {B : Passage} {τb : ℝ → ℝ≥0}
    {τ : ℝ} (hF : N27_4Fin.Fut W Δ t₁ b.η κ) (hg : b.generated) (hl : b.life = ⊤) (hB : N27_4Fin.Rides B Δ ⊤ τb)
    (hτ : τ ∈ Ioo (0 : ℝ) 1) (hτ₁ : τb τ = t₁) :
    ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Ico τ 1) ∧ StrictMonoOn ρ (Ico τ 1) ∧ ρ τ = 0 ∧ (∀ t ∈ Ico τ 1, ρ t < 1) ∧
      Tendsto ρ (𝓝[<] 1) (𝓝 1) ∧ ∀ t ∈ Ico τ 1, B.pos t = W (value (b.path.run (ρ t))) := by
  have hi : Function.Injective b.η := fun s t h =>
    hF.mono.injective (ride_inj hB (by rw [← hF.read, ← hF.read, h]))
  obtain ⟨σ, hσ⟩ := N27_4Fin.rides_ct (Γ := b.η) (ζ := ⊤) ⟨hF.cont.continuousOn, fun _ => hg.2.2.2 hl⟩ hi.injOn
    (by simp) (by rw [hF.zero]; rfl) (fun t _ => hF.up t) 0 0
  have hpath : completedTrace b.η ⊤ = b.path := by rw [N5_2Fin.path_eq_ct hg, hl]
  rw [hpath] at hσ
  obtain ⟨u, u1, u2, u3, -⟩ := hσ.back
  choose! g hg' using hF.onto
  have hmem : ∀ t ∈ Ico τ 1, t ∈ Ico (0 : ℝ) 1 := fun t ht => ⟨hτ.1.le.trans ht.1, ht.2⟩
  have hτm : τ ∈ Ico τ 1 := ⟨le_rfl, hτ.2⟩
  have hge : ∀ t ∈ Ico τ 1, t₁ ≤ τb t := fun t ht =>
    hτ₁ ▸ hB.mono.monotoneOn (hmem τ hτm) (hmem t ht) ht.1
  have hκ : ∀ t ∈ Ico τ 1, κ (g (τb t)) = τb t := fun t ht => hg' _ (hge t ht)
  set ρ : ℝ → ℝ := fun t => u (g (τb t)) with hρ
  have hρm : StrictMonoOn ρ (Ico τ 1) := fun s hs t ht hst => by
    refine (u3 _ _ ENNReal.coe_lt_top).1 (hF.mono.lt_iff_lt.1 ?_)
    rw [hκ s hs, hκ t ht]
    exact hB.mono (hmem s hs) (hmem t ht) hst
  have hρI : ∀ t ∈ Ico τ 1, ρ t ∈ Ico (0 : ℝ) 1 := fun t _ => (u1 _ ENNReal.coe_lt_top).1
  have hon : ∀ r ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ico τ 1, ρ t = r := fun r hr => by
    obtain ⟨t, ht, h1⟩ := hB.surj (κ (σ r)) ENNReal.coe_lt_top
    have h2 : τ ≤ t := (hB.mono.le_iff_le (hmem τ hτm) ht).1 (by
      rw [hτ₁, h1, ← hF.start]; exact hF.mono.monotone bot_le)
    refine ⟨t, ⟨h2, ht.2⟩, ?_⟩
    have h3 : g (τb t) = σ r := hF.mono.injective (by rw [hκ t ⟨h2, ht.2⟩, h1])
    show u (g (τb t)) = r
    rw [h3, u2 r hr]
  have himg : ρ '' Ico τ 1 = Ico 0 1 := by
    ext r; constructor
    · rintro ⟨t, ht, rfl⟩; exact hρI t ht
    · intro hr; obtain ⟨t, ht, h1⟩ := hon r hr; exact ⟨t, ht, h1⟩
  refine ⟨ρ, cont_of_onto ordConnected_Ico ordConnected_Ico hρm himg, hρm, ?_, fun t ht => (hρI t ht).2, ?_,
    fun t ht => ?_⟩
  · have h1 : g (τb τ) = 0 := hF.mono.injective (by rw [hκ τ hτm, hF.start, hτ₁])
    show u (g (τb τ)) = 0
    rw [h1, ← hσ.zero]; exact u2 0 ⟨le_rfl, one_pos⟩
  · refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · obtain ⟨t, ht, h1⟩ := hon (max c 0) ⟨le_max_right _ _, max_lt hc one_pos⟩
      filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
      calc c ≤ max c 0 := le_max_left _ _
        _ = ρ t := h1.symm
        _ < ρ s := hρm ht ⟨ht.1.trans hs.1.le, hs.2⟩ hs.1
    · filter_upwards [Ioo_mem_nhdsLT hτ.2] with s hs
      exact (hρI s ⟨hs.1.le, hs.2⟩).2.trans hc
  · have h1 : value (b.path.run (ρ t)) = b.η (σ (ρ t)) := hσ.pos _ (hρI t ht)
    have h2 : σ (ρ t) = g (τb t) := (u1 _ ENNReal.coe_lt_top).2
    rw [h1, h2, hF.read, hκ t ht, hB.pos t (hmem t ht)]

/-- **(b) From the wedge at a contact to `Behind`.** -/
theorem step_goal : StepGoal := by
  intro e Γ Δ xb W α s₁ t₁ κ b A B τa τb τ hV hΔ0 hΓf hg hl hbs hbc hA hB hτ hτ₁
  have hcl : closure H = QuantumZipper.Hbar := N27_4Fin.closure_upper
  have hτ' : τ ∈ Ico (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
  have eA := earlier_one hA hΓf
  have eB : B.earlier τ = Δ '' Icc 0 t₁ := by rw [past_eq hB hτ' (by rw [hτ₁]; exact hV.t1), hτ₁]
  have hP := hV.wedge.plate
  refine ⟨isClosed_closure.union isClosed_closure, hP.hol, by rw [hcl]; exact hP.cont,
    by rw [hcl]; exact N27_4Fin.bank_inj hV.wedge.bank, by rw [hcl]; exact hP.far, hP.up, fun z hz => ?_, fun x => ?_,
    ⟨hbs, hbc⟩, step_clock hV.fut hg hl hB hτ hτ₁⟩
  · rw [eA, eB]
    rintro (⟨s, h1⟩ | ⟨t, ht, h1⟩)
    · exact hV.wedge.avoid z hz s h1.symm
    · refine hV.wedge.bank.off z hz ⟨(t₁ : ℝ) - t, ?_⟩
      rw [N27_4Fin.rim_pos hV.meet (sub_nonneg.2 (NNReal.coe_le_coe.2 ht.2)), N27_4Fin.back_time, h1]
  · rw [eA, eB]
    obtain ⟨v, hv⟩ := hV.wedge.bank.bd x
    rw [← hv]
    rcases le_total v 0 with h1 | h1
    · rw [N27_4Fin.rim_le h1]; exact Or.inl (Or.inl ⟨_, rfl⟩)
    · rw [N27_4Fin.rim_pos hV.meet h1]
      rcases le_total v t₁ with h2 | h2
      · rw [N27_4Fin.back_le h2]
        exact Or.inl (Or.inr ⟨_, ⟨bot_le, by rw [Real.toNNReal_le_iff_le_coe]; linarith⟩, rfl⟩)
      · rw [N27_4Fin.back_ge hΔ0 h2]; exact Or.inr (Complex.ofReal_im _)

end IGBlueprint.Lib.N28_2P2
