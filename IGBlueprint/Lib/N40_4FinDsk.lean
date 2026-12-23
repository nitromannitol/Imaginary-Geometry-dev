import IGBlueprint.Lib.N29_5FinUnif

/-!
# Node 40.4: the uniformization of a cell between two lines

Node 29.5 treats the cells between a line and its next sheet. Here the upper line `g` is any proper line between `f` and the
next sheet of `f`. `no_period`: two points of a closed cell differ by at most one sheet, since the cell is in a cell of
node 29.5. `exists_disk`: a disk map of the closed cell which is conformal in the log coordinates.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology Function
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N29_5Fin

variable {f g : ℝ → ℂ} {s₀ s₁ t₀ t₁ : ℝ}

theorem adm_mono {g' : ℝ → ℂ} (h : Below g g') : Adm f g ⊆ Adm f g' := fun _ hw =>
  ⟨hw.1, fun h1 => hw.2.1 (image_mono h.2 h1), hw.2.2⟩

/-- **Two points of a closed cell never differ by more than one sheet.** -/
theorem no_period (h : Cell f g s₀ s₁ t₀ t₁) (hf : ProperLine f) (hg : ProperLine g)
    (hfg : Below f g) (hgd : Below g (deck 1 ∘ f)) {z : ℂ} {n : ℕ} (hn : 2 ≤ n)
    (hz : pk z ∈ closure (jordanIn (loop f g s₀ s₁ t₀ t₁)))
    (hz' : pk (deck n z) ∈ closure (jordanIn (loop f g s₀ s₁ t₀ t₁))) : False := by
  have hJ := h.jordan hf hg
  have hff := hfg.trans hgd
  have hG := properLine_deck hf 1
  obtain ⟨p, hp⟩ : (jordanIn (loop f g s₀ s₁ t₀ t₁)).Nonempty := (InteractingSLE.WangWu.JordanSides hJ).2.2.2.1
  obtain ⟨z₀, hz₀, rfl⟩ := h.inside_gap hf hg hfg hp
  obtain ⟨a₀, a₁, b₀, b₁, h', hin, -⟩ := exists_cell hf hG hff
    (show z₀ ∈ Gap f (deck 1 ∘ f) from ⟨hz₀.1, hgd.1 hz₀.2⟩)
  have h1 : jordanIn (loop f g s₀ s₁ t₀ t₁) ⊆ jordanIn (loop f (deck 1 ∘ f) a₀ a₁ b₀ b₁) := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := h.inside_gap hf hg hfg hw
    have e1 : y ∈ connectedComponentIn (Gap f g) z₀ := by rw [h.comp_eq hf hg hfg hp]; exact hw
    have e2 : y ∈ connectedComponentIn (Gap f (deck 1 ∘ f)) z₀ :=
      connectedComponentIn_mono _ (show Gap f g ⊆ Gap f (deck 1 ∘ f) from fun x hx => ⟨hx.1, hgd.1 hx.2⟩) e1
    rw [h'.comp_eq hf hG hff hin] at e2
    exact e2
  exact h'.no_period hf hff hn (closure_mono h1 hz) (closure_mono h1 hz')

/-- **The uniformization of a cell.** -/
theorem exists_disk (h : Cell f g s₀ s₁ t₀ t₁) (hf : ProperLine f) (hg : ProperLine g)
    (hfg : Below f g) (hgd : Below g (deck 1 ∘ f)) : ∃ φ, DiskMap (jordanIn (loop f g s₀ s₁ t₀ t₁))
      (loop f g s₀ s₁ t₀ t₁) φ := by
  have hff := hfg.trans hgd
  have hJ := h.jordan hf hg
  have hadm := h.closed_adm hf hg hfg
  have hin := h.inside_gap hf hg hfg
  have hDo := InteractingSLE.WangWu.isOpen_jordanIn hJ
  have hcl := InteractingSLE.WangWu.closure_jordanIn hJ
  have hno := fun {z : ℂ} {n : ℕ} => no_period (z := z) (n := n) h hf hg hfg hgd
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
    apply translate_not_adm hf hff ⟨hz₀.1, hgd.1 hz₀.2⟩ (n := 2 * k + 1) (by omega)
    rw [← hk, pk_unpk hwD]
    exact adm_mono hgd (hadm hw)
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

end IGBlueprint.Lib.N40_4Fin
