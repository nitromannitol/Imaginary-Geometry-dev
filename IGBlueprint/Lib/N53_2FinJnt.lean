import IGBlueprint.Lib.N53_2FinExt

/-!
# Node 53.2: one joint

`Jt`: a line `P` and the next line `B` above it, with their feet `h` and `l`, the two ends of the flanks at the feet, and the closed set `E` which bounds the
domain. `Jt.joint`: at the first common point of the two tails there is one boundary parameter `β`; the boundary runs along `P` from the first foot up to
`β`, and along `B` from the second foot down to `β`. All cases (contact at a foot, equal lines, no contact but the common end) are in the statement.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N45_1Fin (Chart lift)
open IGBlueprint.Lib.N29_5Fin (Diam pk pk_mem continuous_pk pk_injective lineArc lt Below Gap)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

/-- The data of one joint. -/
structure Jt (U : Window) (f : SphereMap) (s : ℝ) (E : Set ℂ) (P B : ℝ → ℂ) (Ψ Θ : ℂ → ℂ) (e e' h l X Y : ℝ) : Prop where
  ch : Chart U s f
  dom : Dom U E
  hP : ProperLine P
  hB : ProperLine B
  below : Below P B
  kR : Flk U f s P (downSet P) Ψ e h X
  kL : Flk U f s B (upSet B) Θ e' l Y
  gap : ∀ z ∈ Gap P B, z ∉ E
  memP : ∀ t, h ≤ t → P t ∈ E
  memB : ∀ u, l ≤ u → B u ∈ E
  offP : ∀ᶠ t in 𝓝[<] h, P t ∈ E → ∃ u, l ≤ u ∧ P t = B u
  offB : ∀ᶠ u in 𝓝[<] l, B u ∈ E → ∃ t, h ≤ t ∧ P t = B u
  sideP : ∀ t, h ≤ t → (∀ u, l ≤ u → P t ≠ B u) → Eᶜ ∈ 𝓝[upSet P] (P t)
  sideB : ∀ u, l ≤ u → (∀ t, h ≤ t → P t ≠ B u) → Eᶜ ∈ 𝓝[downSet B] (B u)
  flR : ∀ᶠ x : ℝ in 𝓝[<] X, ∃ G : Filter ℂ, G.NeBot ∧ downSet P ∩ Om U ∈ G ∧ Tendsto (psi f s) G (𝓝 (x : ℂ))
  flL : ∀ᶠ x : ℝ in 𝓝[>] Y, ∃ G : Filter ℂ, G.NeBot ∧ upSet B ∩ Om U ∈ G ∧ Tendsto (psi f s) G (𝓝 (x : ℂ))

variable {U : Window} {f : SphereMap} {s : ℝ} {E : Set ℂ} {P B : ℝ → ℂ} {Ψ Θ : ℂ → ℂ} {e e' X Y μ ν σ₁ τ₁ : ℝ}

theorem lt_mono_le {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) : lt a ≤ lt b ↔ a ≤ b := N29_5Fin.lt_strictMono.le_iff_le ha hb

/-- A point of a tail, in the parameter of `lineArc`. -/
theorem tail_pt {M : ℝ → ℂ} (hν : ν ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : lt ν ≤ u) : ∃ τ ∈ Ico ν 1, τ ∈ Ioo (0 : ℝ) 1 ∧ lt τ = u ∧ pk (M u) = lineArc M τ := by
  obtain ⟨τ, hτ, rfl⟩ := N29_5Fin.exists_lt u
  exact ⟨τ, ⟨(lt_mono_le hν hτ).1 hu, hτ.2⟩, hτ, rfl, (N29_5Fin.lineArc_mid hτ).symm⟩

/-- Points of a line near a point off a closed tail. -/
theorem off_tail {M N : ℝ → ℂ} (hM : ProperLine M) (hN : ProperLine N) (hν : ν ∈ Ioo (0 : ℝ) 1) {t₀ : ℝ}
    (h0 : ∀ τ ∈ Icc ν 1, pk (M t₀) ≠ lineArc N τ) : ∀ᶠ t in 𝓝 t₀, ∀ u, lt ν ≤ u → M t ≠ N u := by
  have hK : IsClosed (lineArc N '' Icc ν 1) :=
    (isCompact_Icc.image_of_continuousOn ((N29_5Fin.lineArc_continuousOn hN).mono (Icc_subset_Icc hν.1.le le_rfl))).isClosed
  have h1 : pk (M t₀) ∈ (lineArc N '' Icc ν 1)ᶜ := by rintro ⟨τ, h2, h3⟩; exact h0 τ h2 h3.symm
  filter_upwards [(continuous_pk.comp hM.cont).continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds h1)] with t ht u hu e
  obtain ⟨τ, h2, -, -, h3⟩ := tail_pt (M := N) hν hu
  exact ht ⟨τ, ⟨h2.1, h2.2.le⟩, by rw [← h3, ← e]; rfl⟩

namespace Jt

variable (J : Jt U f s E P B Ψ Θ e e' (lt μ) (lt ν) X Y) (hμ : μ ∈ Ioo (0 : ℝ) 1) (hν : ν ∈ Ioo (0 : ℝ) 1) (hσ : σ₁ ∈ Icc μ 1) (hτ : τ₁ ∈ Icc ν 1)
  (hc : lineArc P σ₁ = lineArc B τ₁) (hf : ∀ σ ∈ Icc μ 1, ∀ τ ∈ Icc ν 1, lineArc P σ = lineArc B τ → σ₁ ≤ σ ∧ τ₁ ≤ τ)

include J hμ hν hf in
/-- Before the contact there is a one-sided neighbourhood off `E`. -/
theorem sideP' : ∀ σ ∈ Ico μ σ₁, σ₁ ≤ 1 → Eᶜ ∈ 𝓝[upSet P] (P (lt σ)) := fun σ h1 h2 => by
  have h3 : σ ∈ Ioo (0 : ℝ) 1 := ⟨hμ.1.trans_le h1.1, h1.2.trans_le h2⟩
  refine J.sideP _ ((lt_mono_le hμ h3).2 h1.1) fun u hu e => ?_
  obtain ⟨τ, h4, -, -, h5⟩ := tail_pt (M := B) hν hu
  exact absurd (hf σ ⟨h1.1, h3.2.le⟩ τ ⟨h4.1, h4.2.le⟩ (by rw [N29_5Fin.lineArc_mid h3, e, h5])).1 (not_le.2 h1.2)

include J hμ hν hf in
theorem sideB' : ∀ τ ∈ Ico ν τ₁, τ₁ ≤ 1 → Eᶜ ∈ 𝓝[downSet B] (B (lt τ)) := fun τ h1 h2 => by
  have h3 : τ ∈ Ioo (0 : ℝ) 1 := ⟨hν.1.trans_le h1.1, h1.2.trans_le h2⟩
  refine J.sideB _ ((lt_mono_le hν h3).2 h1.1) fun t ht e => ?_
  obtain ⟨σ, h4, -, -, h5⟩ := tail_pt (M := P) hμ ht
  exact absurd (hf σ ⟨h4.1, h4.2.le⟩ τ ⟨h1.1, h3.2.le⟩ (by rw [N29_5Fin.lineArc_mid h3, ← e, h5])).2 (not_le.2 h1.2)

include J hμ hν hσ hτ hc hf in
/-- Shortly before the foot the first line is off `E`, unless there are contacts shortly before the first common point. -/
theorem offP' (h : μ < σ₁ ∨ ¬ Nr P B σ₁ τ₁) : ∀ᶠ t in 𝓝[<] (lt μ), P t ∉ E := by
  by_cases h1 : μ < σ₁
  · have h2 := off_tail J.hP J.hB hν (t₀ := lt μ) fun τ hτ e => absurd (hf μ ⟨le_rfl, hμ.2.le⟩ τ hτ (by rw [N29_5Fin.lineArc_mid hμ, e])).1 (not_le.2 h1)
    filter_upwards [J.offP, nhdsWithin_le_nhds h2] with t h3 h4 h5
    obtain ⟨u, h6, h7⟩ := h3 h5
    exact h4 u h6 h7
  · obtain rfl : μ = σ₁ := le_antisymm hσ.1 (not_lt.1 h1)
    have h2 := mt (nr_of J.hP J.hB J.below ⟨hμ.1, hμ.2.le⟩ ⟨hν.1.trans_le hτ.1, hτ.2⟩ hc) (h.resolve_left h1)
    rw [Filter.not_frequently] at h2
    filter_upwards [J.offP, ev_lt hμ h2] with t h3 h4 h5
    obtain ⟨u, h6, h7⟩ := h3 h5
    obtain ⟨σ, h8, rfl, h9⟩ := h4
    obtain ⟨τ, h10, -, -, h11⟩ := tail_pt (M := B) hν h6
    exact h9 ⟨τ, ⟨hν.1.le.trans h10.1, h10.2.le⟩, by rw [← h11, ← h7, N29_5Fin.lineArc_mid ⟨h8.1, h8.2.trans hμ.2⟩]⟩

include J hμ hν hσ hτ hc hf in
theorem offB' (h : ν < τ₁ ∨ ¬ Nr P B σ₁ τ₁) : ∀ᶠ u in 𝓝[<] (lt ν), B u ∉ E := by
  by_cases h1 : ν < τ₁
  · have h2 := off_tail J.hB J.hP hμ (t₀ := lt ν) fun σ hσ e => absurd (hf σ hσ ν ⟨le_rfl, hν.2.le⟩ (by rw [N29_5Fin.lineArc_mid hν, e])).2 (not_le.2 h1)
    filter_upwards [J.offB, nhdsWithin_le_nhds h2] with t h3 h4 h5
    obtain ⟨u, h6, h7⟩ := h3 h5
    exact h4 u h6 h7.symm
  · obtain rfl : ν = τ₁ := le_antisymm hτ.1 (not_lt.1 h1)
    have h2 := mt (nr_of' J.hP J.hB J.below ⟨hμ.1.trans_le hσ.1, hσ.2⟩ ⟨hν.1, hν.2.le⟩ hc) (h.resolve_left h1)
    rw [Filter.not_frequently] at h2
    filter_upwards [J.offB, ev_lt hν h2] with u h3 h4 h5
    obtain ⟨t, h6, h7⟩ := h3 h5
    obtain ⟨τ, h8, rfl, h9⟩ := h4
    obtain ⟨σ, h10, -, -, h11⟩ := tail_pt (M := P) hμ h6
    exact h9 ⟨σ, ⟨hμ.1.le.trans h10.1, h10.2.le⟩, by rw [← h11, h7, N29_5Fin.lineArc_mid ⟨h8.1, h8.2.trans hν.2⟩]⟩

theorem geP (hμ : μ ∈ Ioo (0 : ℝ) 1) {σ : ℝ} (h1 : μ < σ) (h2 : σ < 1) : lt μ < lt σ := N29_5Fin.lt_strictMono hμ ⟨hμ.1.trans h1, h2⟩ h1

include J hμ hν hσ hτ hc hf in
/-- The boundary function on the first line, before the contact. -/
theorem right_fun (h : μ < σ₁) : ∃ b : ℝ → ℝ, (∀ σ ∈ Ico μ σ₁, Om U ∈ 𝓝[upSet P] (P (lt σ)) ∧
    Tendsto (psi f s) (𝓝[upSet P] (P (lt σ))) (𝓝 (b σ : ℂ)) ∧ imp f s (b σ) = pt (lineArc P σ)) ∧ ContinuousOn b (Ico μ σ₁) ∧
      StrictMonoOn b (Ico μ σ₁) ∧ b μ = X := by
  obtain ⟨b, b1, b2, b3, b4⟩ := near_side J.ch J.dom (sd_up J.hP) J.kR hμ rfl h hσ.2 J.memP (fun σ hσ' => J.sideP' hμ hν hf σ hσ' hσ.2)
    (J.offP' hμ hν hσ hτ hc hf (.inl h))
  refine ⟨b, b1, b2, up_of h b2 b3 ?_, b4⟩
  rw [b4]
  filter_upwards [J.flR] with x hx σ h1 e
  obtain ⟨a1, a2, a3⟩ := b1 σ ⟨h1.1.le, h1.2⟩
  have h2 := h1.2.trans_le hσ.2
  rw [N29_5Fin.lineArc_mid ⟨hμ.1.trans h1.1, h2⟩] at a3
  rw [e] at a2 a3
  exact no_flank J.ch J.dom (sd_up J.hP) (Filter.mem_of_superset (Ioi_mem_nhds (geP hμ h1.1 h2)) fun t ht => J.memP t (le_of_lt ht)) a1 a2 a3 hx

include J hμ hν hσ hτ hc hf in
theorem left_fun (h : ν < τ₁) : ∃ b : ℝ → ℝ, (∀ τ ∈ Ico ν τ₁, Om U ∈ 𝓝[downSet B] (B (lt τ)) ∧
    Tendsto (psi f s) (𝓝[downSet B] (B (lt τ))) (𝓝 (b τ : ℂ)) ∧ imp f s (b τ) = pt (lineArc B τ)) ∧ ContinuousOn b (Ico ν τ₁) ∧
      StrictAntiOn b (Ico ν τ₁) ∧ b ν = Y := by
  obtain ⟨b, b1, b2, b3, b4⟩ := near_side J.ch J.dom (sd_down J.hB) J.kL hν rfl h hτ.2 J.memB (fun τ hτ' => J.sideB' hμ hν hf τ hτ' hτ.2)
    (J.offB' hμ hν hσ hτ hc hf (.inl h))
  refine ⟨b, b1, b2, down_of h b2 b3 ?_, b4⟩
  rw [b4]
  filter_upwards [J.flL] with x hx τ h1 e
  obtain ⟨a1, a2, a3⟩ := b1 τ ⟨h1.1.le, h1.2⟩
  have h2 := h1.2.trans_le hτ.2
  rw [N29_5Fin.lineArc_mid ⟨hν.1.trans h1.1, h2⟩] at a3
  rw [e] at a2 a3
  exact no_flank J.ch J.dom (sd_down J.hB) (Filter.mem_of_superset (Ioi_mem_nhds (geP hν h1.1 h2)) fun t ht => J.memB t (le_of_lt ht)) a1 a2 a3 hx

include J hμ in
theorem impX : imp f s X = pt (lineArc P μ) := by rw [N29_5Fin.lineArc_mid hμ]; exact J.kR.imp_eq J.ch J.dom (J.memP _ le_rfl)

include J hν in
theorem impY : imp f s Y = pt (lineArc B ν) := by rw [N29_5Fin.lineArc_mid hν]; exact J.kL.imp_eq J.ch J.dom (J.memB _ le_rfl)

include J hμ hν hσ hτ hc hf in
/-- **One joint.** -/
theorem joint : ∃ β : ℝ, imp f s β = pt (lineArc P σ₁) ∧ ShrU f s P μ σ₁ X β ∧ ShrD f s B ν τ₁ Y β := by
  have hσ' : σ₁ ∈ Ioc (0 : ℝ) 1 := ⟨hμ.1.trans_le hσ.1, hσ.2⟩
  have hτ' : τ₁ ∈ Ioc (0 : ℝ) 1 := ⟨hν.1.trans_le hτ.1, hτ.2⟩
  by_cases hN : Nr P B σ₁ τ₁
  · -- contacts shortly before the first common point: this point is a foot
    rcases hσ.1.eq_or_lt with rfl | h1
    · have hiX := J.impX hμ
      refine ⟨X, hiX, (shr_pt hiX).1, ?_⟩
      have hiX' : imp f s X = pt (lineArc B τ₁) := by rw [hiX, hc]
      rcases hτ.1.eq_or_lt with rfl | h2
      · have h3 : P (lt μ) = B (lt ν) := by rw [N29_5Fin.lineArc_mid hμ, N29_5Fin.lineArc_mid hν] at hc; exact pk_injective hc
        have h4 : Y = X := by
          refine (touch_two J.ch J.dom J.kR (J.memP _ le_rfl) J.kL h3.symm ?_ J.hP.cont ?_).symm
          · have h5 := ev_lt hμ (Filter.Eventually.of_forall fun σ => trivial)
            have h6 : ∀ᶠ t in 𝓝[<] (lt μ), ∀ u, lt ν ≤ u → P t ≠ B u := by
              filter_upwards [h5] with t ht u hu e
              obtain ⟨σ, h7, rfl, -⟩ := ht
              obtain ⟨τ, h8, h8', -, h9⟩ := tail_pt (M := B) hν hu
              have h10 := (N29_5Fin.contact_lt_iff J.hP J.hB J.below (s := σ) (t := μ) (s' := τ) (t' := ν) ⟨h7.1.le, (h7.2.trans hμ.2).le⟩ ⟨h8'.1.le, h8'.2.le⟩
                ⟨hμ.1.le, hμ.2.le⟩ ⟨hν.1.le, hν.2.le⟩ (by rw [N29_5Fin.lineArc_mid ⟨h7.1, h7.2.trans hμ.2⟩, e, h9]) hc).1 h7.2
              exact absurd h8.1 (not_le.2 h10)
            filter_upwards [J.offP, h6] with t h7 h8 h9
            obtain ⟨u, h10, h11⟩ := h7 h9
            exact h8 u h10 h11
          · intro a ha b hb
            obtain ⟨a', a1, rfl⟩ := N29_5Fin.exists_lt a
            obtain ⟨b', b1, rfl⟩ := N29_5Fin.exists_lt b
            obtain ⟨σ, s1, τ, s2, s3, s4, s5⟩ := hN a' ((N29_5Fin.lt_strictMono.lt_iff_lt a1 hμ).1 ha) b' ((N29_5Fin.lt_strictMono.lt_iff_lt b1 hν).1 hb)
            have s6 : σ ∈ Ioo (0 : ℝ) 1 := ⟨s3, s1.2.trans hμ.2⟩
            have s7 : τ ∈ Ioo (0 : ℝ) 1 := ⟨s4, s2.2.trans hν.2⟩
            refine ⟨lt σ, ⟨N29_5Fin.lt_strictMono a1 s6 s1.1, N29_5Fin.lt_strictMono s6 hμ s1.2⟩, lt τ,
              ⟨N29_5Fin.lt_strictMono b1 s7 s2.1, N29_5Fin.lt_strictMono s7 hν s2.2⟩, ?_⟩
            rw [N29_5Fin.lineArc_mid s6, N29_5Fin.lineArc_mid s7] at s5; exact pk_injective s5
        rw [h4]; exact (shr_pt hiX').2
      · obtain ⟨b, b1, b2, b3, b4⟩ := J.left_fun hμ hν hσ hτ hc hf h2
        refine shr_dn h2 b3 b2 b4 (lim_dn h2 b3.antitoneOn fun ε hε => ?_) (fun τ h => (b1 τ h).2.2) hiX'
        have h3 := (lt_tend hμ).eventually (touch J.ch J.dom J.kR (J.memP _ le_rfl) J.below.1 hε)
        obtain ⟨a, ha, h4⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h3
        rw [frequently_nhdsWithin_iff, Filter.frequently_iff]
        intro V hV
        obtain ⟨c, hc1, hc2⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (mem_nhdsWithin_of_mem_nhds hV)
        obtain ⟨σ, s1, τ, s2, s3, s4, s5⟩ := hN a ha (max c ν) (max_lt hc1 h2)
        have s8 : τ ∈ Ico ν τ₁ := ⟨(le_max_right _ _).trans s2.1.le, s2.2⟩
        refine ⟨τ, hc2 ⟨(le_max_left _ _).trans_lt s2.1, s2.2⟩, h4 s1 (b τ) ?_, s2.2⟩
        have s6 : σ ∈ Ioo (0 : ℝ) 1 := ⟨s3, s1.2.trans hμ.2⟩
        have s7 : τ ∈ Ioo (0 : ℝ) 1 := ⟨s4, s2.2.trans_le hτ.2⟩
        rw [N29_5Fin.lineArc_mid s6, N29_5Fin.lineArc_mid s7] at s5
        rw [pk_injective s5]; exact (b1 τ s8).2.1
    · have h2 : ν = τ₁ := by
        by_contra hn
        obtain ⟨σ, s1, τ, s2, s3, s4, s5⟩ := hN μ h1 ν (lt_of_le_of_ne hτ.1 hn)
        exact absurd (hf σ ⟨s1.1.le, s1.2.le.trans hσ.2⟩ τ ⟨s2.1.le, s2.2.le.trans hτ.2⟩ s5).1 (not_le.2 s1.2)
      subst h2
      have hiY := J.impY hν
      have hiY' : imp f s Y = pt (lineArc P σ₁) := by rw [hiY, hc]
      refine ⟨Y, hiY', ?_, (shr_pt hiY).2⟩
      obtain ⟨b, b1, b2, b3, b4⟩ := J.right_fun hμ hν hσ hτ hc hf h1
      refine shr_up h1 b3 b2 b4 (lim_up h1 b3.monotoneOn fun ε hε => ?_) (fun τ h => (b1 τ h).2.2) hiY'
      have h3 := (lt_tend hν).eventually (touch J.ch J.dom J.kL (J.memB _ le_rfl) J.below.2 hε)
      obtain ⟨a, ha, h4⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h3
      rw [frequently_nhdsWithin_iff, Filter.frequently_iff]
      intro V hV
      obtain ⟨c, hc1, hc2⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (mem_nhdsWithin_of_mem_nhds hV)
      obtain ⟨σ, s1, τ, s2, s3, s4, s5⟩ := hN (max c μ) (max_lt hc1 h1) a ha
      have s8 : σ ∈ Ico μ σ₁ := ⟨(le_max_right _ _).trans s1.1.le, s1.2⟩
      refine ⟨σ, hc2 ⟨(le_max_left _ _).trans_lt s1.1, s1.2⟩, h4 s2 (b σ) ?_, s1.2⟩
      have s6 : σ ∈ Ioo (0 : ℝ) 1 := ⟨s3, s1.2.trans_le hσ.2⟩
      have s7 : τ ∈ Ioo (0 : ℝ) 1 := ⟨s4, s2.2.trans hν.2⟩
      rw [N29_5Fin.lineArc_mid s6, N29_5Fin.lineArc_mid s7] at s5
      rw [← pk_injective s5]; exact (b1 σ s8).2.1
  · -- a cell of the gap ends at the first common point
    obtain ⟨F, C, c1, c2, c3, c4, c5, c6⟩ := far_end J.hP J.hB J.below hσ' hτ' hc (mt (nr_of J.hP J.hB J.below hσ' hτ' hc) hN)
    have cP : Cel E P (upSet P) σ₁ F C := ⟨c1, c2, c3, fun z hz => (c4 hz).1, fun z hz => J.gap z (c4 hz), c5, fun A hA => by
      obtain ⟨S, h1, h2, h3, h4, -⟩ := c6 A hA; exact ⟨S, h1, h2, h3, h4⟩⟩
    have cB : Cel E B (downSet B) τ₁ F C := ⟨c1, hc ▸ c2, c3, fun z hz => (c4 hz).2, fun z hz => J.gap z (c4 hz), c5, fun A hA => by
      obtain ⟨S, h1, h2, h3, -, h4⟩ := c6 A hA; exact ⟨S, h1, h2, h3, h4⟩⟩
    have hR : ∃ β : ℝ, Tendsto (psi f s) F (𝓝 (β : ℂ)) ∧ imp f s β = pt (lineArc P σ₁) ∧ ShrU f s P μ σ₁ X β := by
      rcases hσ.1.eq_or_lt with rfl | h1
      · exact ⟨X, far_foot J.ch J.dom (sd_up J.hP) J.kR hμ rfl (J.memP _ le_rfl) cP (J.offP' hμ hν hσ hτ hc hf (.inr hN)), J.impX hμ, (shr_pt (J.impX hμ)).1⟩
      · obtain ⟨b, b1, b2, b3, b4⟩ := J.right_fun hμ hν hσ hτ hc hf h1
        obtain ⟨β, a1, a2, a3⟩ := far_side J.ch J.dom hμ.1 h1 hσ.2 (fun h => J.memP _ (geP hμ h1 h).le) cP fun σ h => ⟨(b1 σ h).1, (b1 σ h).2.1⟩
        exact ⟨β, a1, a2, shr_up h1 b3 b2 b4 a3 (fun σ h => (b1 σ h).2.2) a2⟩
    have hL : ∃ β : ℝ, Tendsto (psi f s) F (𝓝 (β : ℂ)) ∧ ShrD f s B ν τ₁ Y β := by
      rcases hτ.1.eq_or_lt with rfl | h1
      · exact ⟨Y, far_foot J.ch J.dom (sd_down J.hB) J.kL hν rfl (J.memB _ le_rfl) cB (J.offB' hμ hν hσ hτ hc hf (.inr hN)), (shr_pt (J.impY hν)).2⟩
      · obtain ⟨b, b1, b2, b3, b4⟩ := J.left_fun hμ hν hσ hτ hc hf h1
        obtain ⟨β, a1, a2, a3⟩ := far_side J.ch J.dom hν.1 h1 hτ.2 (fun h => J.memB _ (geP hν h1 h).le) cB fun σ h => ⟨(b1 σ h).1, (b1 σ h).2.1⟩
        exact ⟨β, a1, shr_dn h1 b3 b2 b4 a3 (fun σ h => (b1 σ h).2.2) a2⟩
    obtain ⟨β, a1, a2, a3⟩ := hR
    obtain ⟨β', a4, a5⟩ := hL
    have := c1
    obtain rfl : β = β' := Complex.ofReal_injective (tendsto_nhds_unique a1 a4)
    exact ⟨β, a2, a3, a5⟩

end Jt

end IGBlueprint.Lib.N53_2Fin
