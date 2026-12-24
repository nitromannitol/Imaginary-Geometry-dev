import IGBlueprint.Lib.N29_5FinUnif

/-!
# Node 78.1, `TailReads`: the disk map of a cell between two different lines

`N29_5FinUnif.Cell.exists_disk` treats a line and its translate. Here the walls are two lines `f ≤ g ≤ deck 1 ∘ f`, such as two
consecutive ordered lifts. The proof is the one of that file; `no_period` and `translate_not_adm` are proved for the pair.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology Function
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N78_Btl

open IGBlueprint N29_1 N29_2 N29_5Fin

variable {f g : ℝ → ℂ} {s₀ s₁ t₀ t₁ : ℝ}

/-- Two points of a closed cell never differ by more than one sheet. -/
theorem no_period (h : Cell f g s₀ s₁ t₀ t₁) (hf : ProperLine f) (hg : ProperLine g)
    (hfg : Below f g) (hgf : Below g (deck 1 ∘ f)) {z : ℂ} {n : ℕ} (hn : 2 ≤ n)
    (hz : pk z ∈ closure (jordanIn (loop f g s₀ s₁ t₀ t₁)))
    (hz' : pk (deck n z) ∈ closure (jordanIn (loop f g s₀ s₁ t₀ t₁))) : False := by
  have hk := properLine_deck hf 1
  have hb := hfg.trans hgf
  have z1 := Adm_iff (h.closed_adm hf hg hfg hz)
  have z2 := Adm_iff (h.closed_adm hf hg hfg hz')
  -- the translates below the last one lie on `f`
  have hr : ∀ i : ℕ, i < n → ∃ σ ∈ Ioo (0 : ℝ) 1, f (lt σ) = deck i z := by
    intro i hi
    have a1 : deck n z ∉ upSet (deck ((n : ℤ) - i) ∘ f) := fun h3 =>
      z2.1 (hgf.2 ((below_deck hf hb (show (1 : ℤ) ≤ (n : ℤ) - i by omega)).2 h3))
    have a2 : deck n z ∉ downSet (deck ((n : ℤ) - i) ∘ f) := fun h3 => by
      have h4 := (below_deck hf hb (show (n : ℤ) - i ≤ n by omega)).1 h3
      have h5 := (side_deck hf 0 n z).2
      rw [zero_add, deck_zero_comp] at h5
      exact z1.2 (h5.1 h4)
    obtain ⟨x, hx⟩ := mem_range_of_notMem (properLine_deck hf _) a1 a2
    obtain ⟨σ, hσ, rfl⟩ := N29_5Fin.exists_lt x
    refine ⟨σ, hσ, ?_⟩
    have h3 := congrArg (deck (-((n : ℤ) - i))) hx
    rw [Function.comp_apply, deck_add, deck_add] at h3
    have e1 : -((n : ℤ) - i) + ((n : ℤ) - i) = 0 := by ring
    have e2 : -((n : ℤ) - i) + n = i := by ring
    rw [e1, e2] at h3
    rw [← h3]; simp [deck]
  choose! σ hσ hσz using hr
  -- the translates above the first one lie on `g`
  have hr' : ∀ i : ℕ, i < n → ∃ τ ∈ Ioo (0 : ℝ) 1, g (lt τ) = deck ((i + 1 : ℕ) : ℤ) z := by
    intro i hi
    have a1 : deck ((i + 1 : ℕ) : ℤ) z ∉ upSet g := by
      rcases Nat.lt_or_ge (i + 1) n with h3 | h3
      · rw [← hσz _ h3]; exact hfg.down hf _
      · rw [show i + 1 = n by omega]; exact z2.1
    have a2 : deck ((i + 1 : ℕ) : ℤ) z ∉ downSet g := by
      have : deck ((i + 1 : ℕ) : ℤ) z = (deck 1 ∘ f) (lt (σ i)) := by
        rw [Function.comp_apply, hσz i hi, deck_add]; congr 1; push_cast; ring
      rw [this]; exact hgf.up hk _
    obtain ⟨x, hx⟩ := mem_range_of_notMem hg a1 a2
    obtain ⟨τ, hτ, rfl⟩ := N29_5Fin.exists_lt x
    exact ⟨τ, hτ, hx⟩
  choose! τ hτ hτz using hr'
  have hI : ∀ i < n, σ i ∈ Icc (0 : ℝ) 1 := fun i hi => Ioo_subset_Icc_self (hσ i hi)
  have hI' : ∀ i < n, τ i ∈ Icc (0 : ℝ) 1 := fun i hi => Ioo_subset_Icc_self (hτ i hi)
  have hc : ∀ i, i + 1 < n → lineArc f (σ (i + 1)) = lineArc (deck 1 ∘ f) (σ i) := by
    intro i hi
    rw [lineArc_mid (hσ _ hi), lineArc_mid (hσ i (by omega)), hσz _ hi, Function.comp_apply,
      hσz i (by omega), deck_add]
    congr 2; push_cast; ring
  have hcf : ∀ i, i + 1 < n → lineArc f (σ (i + 1)) = lineArc g (τ i) := by
    intro i hi
    rw [lineArc_mid (hσ _ hi), lineArc_mid (hτ i (by omega)), hσz _ hi, hτz i (by omega)]
  have hcg : ∀ i, i < n → lineArc g (τ i) = lineArc (deck 1 ∘ f) (σ i) := by
    intro i hi
    rw [lineArc_mid (hτ _ hi), lineArc_mid (hσ i hi), hτz _ hi, Function.comp_apply,
      hσz i hi, deck_add]
    congr 2; push_cast; ring
  have hstep : ∀ i, i + 2 < n → (σ (i + 1) < σ (i + 2) ↔ σ i < σ (i + 1)) := fun i hi =>
    contact_lt_iff hf hk hb (hI _ (by omega)) (hI _ (by omega)) (hI _ hi) (hI _ (by omega))
      (hc i (by omega)) (hc (i + 1) hi)
  have hne : ∀ i, i + 1 < n → σ i ≠ σ (i + 1) := by
    intro i hi he
    have h1 := hσz i (by omega)
    rw [he, hσz _ hi] at h1
    exact deck_ne (by push_cast; omega) z h1
  have hsame : ∀ i, i + 1 < n → (σ i < σ (i + 1) ↔ σ 0 < σ 1) := by
    intro i
    induction i with
    | zero => intro _; exact Iff.rfl
    | succ i ih => intro hi; exact (hstep i hi).trans (ih (by omega))
  have hup : σ 0 < σ 1 → ∀ i, i + 1 < n → σ 0 < σ (i + 1) := by
    intro h01 i
    induction i with
    | zero => intro _; exact h01
    | succ i ih => intro hi; exact (ih (by omega)).trans ((hsame _ hi).2 h01)
  have hdn : σ 1 < σ 0 → ∀ i, i + 1 < n → σ (i + 1) < σ 0 := by
    intro h01 i
    induction i with
    | zero => intro _; exact h01
    | succ i ih =>
      intro hi
      refine lt_trans ?_ (ih (by omega))
      exact lt_of_le_of_ne (not_lt.1 fun h3 => absurd ((hsame _ hi).1 h3) h01.asymm) (hne _ hi).symm
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hZ : σ 0 ∈ Icc s₀ s₁ := by
    refine h.mem_times hf hf hg (Below.refl f) hfg h.s0I h.s1I h.slt rfl rfl (hI 0 (by omega)) ?_
    rw [lineArc_mid (hσ 0 (by omega)), hσz 0 (by omega)]
    simpa [deck] using hz
  have hT : τ (m + 1) ∈ Icc t₀ t₁ := by
    refine h.mem_times hf hg hg hfg (Below.refl _) h.t0I h.t1I h.tlt h.opening.symm h.closing.symm
      (hI' _ (by omega)) ?_
    rw [lineArc_mid (hτ _ (by omega)), hτz _ (by omega)]
    exact hz'
  have c0 := contact_le_iff hf hg hfg (hI 1 (by omega)) (hI' 0 (by omega)) h.s0I h.t0I
    (hcf 0 (by omega)) h.opening
  have c1 := contact_le_iff hf hg hfg h.s1I h.t1I (hI 1 (by omega)) (hI' 0 (by omega)) h.closing
    (hcf 0 (by omega))
  rcases le_or_gt (σ 1) s₀ with h3 | h3
  · have h4 := c0.1 h3
    have h5 : σ 1 < σ 0 := lt_of_le_of_ne (h3.trans hZ.1) (hne 0 (by omega)).symm
    have h6 := (contact_lt_iff hg hk hgf (hI' (m + 1) (by omega)) (hI (m + 1) (by omega)) (hI' 0 (by omega))
      (hI 0 (by omega)) (hcg _ (by omega)) (hcg _ (by omega))).2 (hdn h5 m (by omega))
    linarith [hT.1]
  · have h7 : s₁ ≤ σ 1 := by
      by_contra hcon
      exact h.free (σ 1) ⟨h3, not_le.1 hcon⟩ (τ 0) (hI' 0 (by omega)) (hcf 0 (by omega))
    have h4 := c1.1 h7
    have h5 : σ 0 < σ 1 := lt_of_le_of_ne (hZ.2.trans h7) (hne 0 (by omega))
    have h6 := (contact_lt_iff hg hk hgf (hI' 0 (by omega)) (hI 0 (by omega)) (hI' (m + 1) (by omega))
      (hI (m + 1) (by omega)) (hcg _ (by omega)) (hcg _ (by omega))).2 (hup h5 m (by omega))
    linarith [hT.2]

/-- Other translates of a point of the gap are far from the closed cell. -/
theorem translate_not_adm (hf : ProperLine f) (hfg : Below f g) (hgf : Below g (deck 1 ∘ f)) {z : ℂ}
    (hz : z ∈ Gap f g) {n : ℤ} (hn : n ≠ 0) : pk (deck n z) ∉ Adm f g := fun ha => by
  obtain ⟨a1, a2⟩ := Adm_iff ha
  exact N29_5Fin.translate_not_adm hf (hfg.trans hgf) ⟨hz.1, hgf.1 hz.2⟩ hn
    (pk_mem_Adm (fun h => a1 (hgf.2 h)) a2)

/-- **The uniformization of a cell between two lines.** -/
theorem exists_disk (h : Cell f g s₀ s₁ t₀ t₁) (hf : ProperLine f) (hg : ProperLine g)
    (hfg : Below f g) (hgf : Below g (deck 1 ∘ f)) : ∃ φ, DiskMap (jordanIn (loop f g s₀ s₁ t₀ t₁))
      (loop f g s₀ s₁ t₀ t₁) φ := by
  have hJ := h.jordan hf hg
  have hadm := h.closed_adm hf hg hfg
  have hin := h.inside_gap hf hg hfg
  have hDo := InteractingSLE.WangWu.isOpen_jordanIn hJ
  have hcl := InteractingSLE.WangWu.closure_jordanIn hJ
  have hno := fun {z : ℂ} {n : ℕ} => no_period h hf hg hfg hgf (z := z) (n := n)
  set J := loop f g s₀ s₁ t₀ t₁ with hJdef
  set D := jordanIn J with hD
  have hK : IsCompact (closure D) := (InteractingSLE.WangWu.isBounded_jordanIn hJ).isCompact_closure
  obtain ⟨p, hp⟩ : D.Nonempty := (InteractingSLE.WangWu.JordanSides hJ).2.2.2.1
  obtain ⟨z₀, hz₀, rfl⟩ := hin hp
  have hclD : closure D ⊆ Diam ∪ {1, -1} := by
    intro w hw
    rcases (hadm hw).1 with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  have hpole : ∀ w ∈ closure D, w ∈ Diam → Complex.exp ((unpk w - z₀) / 2) + 1 ≠ 0 := by
    intro w hw hwD he
    obtain ⟨k, hk⟩ := pole_half he
    apply translate_not_adm hf hfg hgf hz₀ (n := 2 * k + 1) (by omega)
    rw [← hk, pk_unpk hwD]
    exact hadm hw
  have hGc : ContinuousOn (thD z₀) (closure D) := continuousOn_thD hclD hpole
  have hGi : InjOn (thD z₀) (closure D) := by
    have key : ∀ w ∈ closure D, w ∈ Diam → ∀ v ∈ closure D, thD z₀ w = thD z₀ v → w = v := by
      intro w hw hwD v hv he
      rw [thD_mid z₀ hwD] at he
      rcases hclD hv with h1 | h1 | h1
      · rw [thD_mid z₀ h1] at he
        obtain ⟨k, hk⟩ := exp_half (th_inj (hpole w hw hwD) (hpole v hv h1) he)
        rcases lt_trichotomy k 0 with h2 | h2 | h2
        · exfalso
          have e : unpk v = deck ((2 * k.natAbs : ℕ) : ℤ) (unpk w) := by
            rw [hk, deck_add]
            have : ((2 * k.natAbs : ℕ) : ℤ) + 2 * k = 0 := by omega
            rw [this]; simp [deck]
          refine hno (z := unpk w) (n := 2 * k.natAbs) (by omega) ?_ ?_
          · rwa [pk_unpk hwD]
          · rwa [← e, pk_unpk h1]
        · rw [h2] at hk
          have : unpk w = unpk v := by rw [hk]; simp [deck]
          rw [← pk_unpk hwD, this, pk_unpk h1]
        · exfalso
          have e : unpk w = deck ((2 * k.natAbs : ℕ) : ℤ) (unpk v) := by
            rw [hk]; congr 1; omega
          refine hno (z := unpk v) (n := 2 * k.natAbs) (by omega) ?_ ?_
          · rwa [pk_unpk h1]
          · rwa [← e, pk_unpk hwD]
      · subst h1; rw [thD_one] at he
        exact absurd he (th_ne_one (hpole w hw hwD))
      · have h1 : v = -1 := h1
        subst h1; rw [thD_neg_one] at he
        exact absurd he (th_ne_neg_one (hpole w hw hwD))
    intro w hw v hv he
    rcases hclD hw with h1 | h1
    · exact key w hw h1 v hv he
    rcases hclD hv with h2 | h2
    · exact (key v hv h2 w hw he.symm).symm
    have h1 : w = 1 ∨ w = -1 := h1
    have h2 : v = 1 ∨ v = -1 := h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · rfl
    · rw [thD_one, thD_neg_one] at he; norm_num at he
    · rw [thD_one, thD_neg_one] at he; norm_num at he
    · rfl
  -- the open cell in the log coordinates
  set V : Set ℂ := pk ⁻¹' D with hV
  have hVo : IsOpen V := hDo.preimage continuous_pk
  have hDDiam : D ⊆ Diam := h.inside_Diam
  have hVD : pk '' V = D := by
    rw [hV, image_preimage_eq_iff, range_pk]; exact hDDiam
  have hTV : ∀ z, thD z₀ (pk z) = th z₀ z := fun z => by rw [thD_mid z₀ (pk_mem z), unpk_pk]
  have hTd : DifferentiableOn ℂ (th z₀) V := fun z hz => by
    refine (differentiableAt_th ?_).differentiableWithinAt
    have := hpole (pk z) (subset_closure hz) (pk_mem z)
    rwa [unpk_pk] at this
  have hTi : InjOn (th z₀) V := fun z hz w hw he => by
    rw [← hTV, ← hTV] at he
    exact pk_injective (hGi (subset_closure hz) (subset_closure hw) he)
  have hTimg : thD z₀ '' D = th z₀ '' V := by
    rw [← hVD, image_image]; exact image_congr fun z _ => hTV z
  have hGo : IsOpen (thD z₀ '' D) := by
    rw [hTimg]; exact QuantumZipper.CA.isOpen_image_of_injOn' hVo hTd hTi
  obtain ⟨hΓ, hpΓ, hcomp⟩ := image_jordanIn hJ hGc hGi hGo hp
  obtain ⟨φ₀, hc, hi, hd, -, hball, hsph⟩ :=
    InteractingSLE.Foundations.Schoenflies.schoenflies_disc hΓ hpΓ (by
      rw [hcomp]
      exact (hK.image_of_continuousOn hGc).isBounded.subset (image_mono subset_closure))
  rw [hcomp] at hball
  set I := invFunOn (thD z₀) (closure D) with hI
  have hIG : ∀ w ∈ closure D, I (thD z₀ w) = w := fun w hw => hGi.leftInvOn_invFunOn hw
  have hIc : ContinuousOn I (thD z₀ '' closure D) := continuousOn_invFunOn hK hGc hGi
  have hφimg : φ₀ '' closedBall 0 1 = thD z₀ '' closure D := by
    rw [← ball_union_sphere, image_union, hball, hsph, hcl, image_union]
  have hφm : MapsTo φ₀ (closedBall 0 1) (thD z₀ '' closure D) := fun w hw => hφimg ▸ ⟨w, hw, rfl⟩
  have hII : InjOn I (thD z₀ '' closure D) := by
    rintro _ ⟨w, hw, rfl⟩ _ ⟨v, hv, rfl⟩ he
    rw [hIG w hw, hIG v hv] at he
    rw [he]
  have hIim : ∀ S ⊆ closure D, I '' (thD z₀ '' S) = S := by
    intro S hS
    rw [image_image]
    calc _ = id '' S := image_congr fun w hw => hIG w (hS hw)
      _ = S := image_id S
  refine ⟨I ∘ φ₀, hIc.comp hc hφm, hII.comp hi hφm, ?_, ?_, ?_⟩
  · rw [image_comp, hball, hIim _ subset_closure]
  · rw [image_comp, hsph, hIim _ (hcl ▸ subset_union_right)]
  · set e := QuantumZipper.CA.univalentOPH hVo hTd hTi with he
    have h1 : EqOn (unpk ∘ I ∘ φ₀) (e.symm ∘ φ₀) (ball 0 1) := by
      intro w hw
      obtain ⟨z, hz, hzw⟩ : φ₀ w ∈ th z₀ '' V := by rw [← hTimg, ← hball]; exact ⟨w, hw, rfl⟩
      show unpk (I (φ₀ w)) = e.symm (φ₀ w)
      rw [← hzw, QuantumZipper.CA.univalentOPH_symm_apply_apply hVo hTd hTi hz, ← hTV,
        hIG _ (subset_closure hz), unpk_pk]
    refine DifferentiableOn.congr ?_ h1
    exact (QuantumZipper.CA.differentiableOn_univalentOPH_symm hVo hTd hTi).comp hd
      (fun w hw => by rw [← hTimg, ← hball]; exact ⟨w, hw, rfl⟩)

end IGBlueprint.Lib.N78_Btl
