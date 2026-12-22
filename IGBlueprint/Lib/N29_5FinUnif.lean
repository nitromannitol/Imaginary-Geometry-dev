import IGBlueprint.Lib.N29_5FinDisk

/-!
# Node 29.5: the uniformization of a cell (continued)

`exists_disk`: a disk map of the closed cell which is conformal in the log coordinates.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology Function
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N29_5Fin

open IGBlueprint N29_1 N29_2

variable {f : ℝ → ℂ} {s₀ s₁ t₀ t₁ : ℝ}

/-- A map of the closed unit disk onto the closure of `D`, conformal in the log coordinates. -/
structure DiskMap (D J : Set ℂ) (φ : ℂ → ℂ) : Prop where
  cont : ContinuousOn φ (closedBall 0 1)
  inj : InjOn φ (closedBall 0 1)
  ball_eq : φ '' ball 0 1 = D
  sphere_eq : φ '' sphere 0 1 = J
  diff : DifferentiableOn ℂ (unpk ∘ φ) (ball 0 1)

theorem continuousOn_invFunOn {X : Type*} [TopologicalSpace X] [Nonempty X] {K : Set X}
    (hK : IsCompact K) {F : X → ℂ} (hF : ContinuousOn F K) (hinj : InjOn F K) : ContinuousOn (invFunOn F K) (F '' K) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨F '' (t ∩ K), ((hK.inter_left ht).image_of_continuousOn (hF.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hyt, x, hx, rfl⟩
    have hgx : invFunOn F K (F x) = x := hinj.leftInvOn_invFunOn hx
    refine ⟨⟨x, ⟨?_, hx⟩, rfl⟩, x, hx, rfl⟩
    rw [mem_preimage, hgx] at hyt
    exact hyt
  · rintro ⟨⟨x, hx, rfl⟩, -⟩
    have hgx : invFunOn F K (F x) = x := hinj.leftInvOn_invFunOn hx.2
    exact ⟨by rw [mem_preimage, hgx]; exact hx.1, x, hx.2, rfl⟩

/-- The real part tends to infinity at the right vertex of the diamond. -/
theorem tendsto_unpk_one : Tendsto (fun w => (unpk w).re) (𝓝[Diam] 1) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  have h1 : {w : ℂ | squeeze M < w.re} ∈ 𝓝 (1 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simpa using (abs_lt.1 (abs_squeeze_lt M)).2)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with w hw hD
  have h2 : squeeze (unpk w).re = w.re := by rw [← pk_re, pk_unpk hD]
  exact (strictMono_squeeze.lt_iff_lt.1 (by rw [h2]; exact hw)).le

theorem tendsto_unpk_neg_one : Tendsto (fun w => (unpk w).re) (𝓝[Diam] (-1)) atBot := by
  rw [Filter.tendsto_atBot]
  intro M
  have h1 : {w : ℂ | w.re < squeeze M} ∈ 𝓝 (-1 : ℂ) :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds
      (by simpa using (abs_lt.1 (abs_squeeze_lt M)).1)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with w hw hD
  have h2 : squeeze (unpk w).re = w.re := by rw [← pk_re, pk_unpk hD]
  exact (strictMono_squeeze.lt_iff_lt.1 (by rw [h2]; exact hw)).le

/-- The hyperbolic tangent in diamond coordinates, with its limits at the two vertices. -/
def thD (z₀ w : ℂ) : ℂ := if w = 1 then 1 else if w = -1 then -1 else th z₀ (unpk w)

theorem thD_one (z₀ : ℂ) : thD z₀ 1 = 1 := by simp [thD]

theorem thD_neg_one (z₀ : ℂ) : thD z₀ (-1) = -1 := by
  rw [thD, ite_eq_right (by norm_num), ite_eq_left rfl]

theorem thD_mid (z₀ : ℂ) {w : ℂ} (hw : w ∈ Diam) : thD z₀ w = th z₀ (unpk w) := by
  have h1 : w ≠ 1 := fun h => one_notMem_Diam (h ▸ hw)
  have h2 : w ≠ -1 := fun h => neg_one_notMem_Diam (h ▸ hw)
  rw [thD, ite_eq_right h1, ite_eq_right h2]

theorem differentiableAt_th {z z₀ : ℂ} (hz : Complex.exp ((z - z₀) / 2) + 1 ≠ 0) :
    DifferentiableAt ℂ (th z₀) z := by
  unfold th
  have h : DifferentiableAt ℂ (fun z : ℂ => Complex.exp ((z - z₀) / 2)) z := by fun_prop
  exact (h.sub_const 1).div (h.add_const 1) hz

theorem continuousOn_thD {z₀ : ℂ} {K : Set ℂ} (hK : K ⊆ Diam ∪ {1, -1})
    (hp : ∀ w ∈ K, w ∈ Diam → Complex.exp ((unpk w - z₀) / 2) + 1 ≠ 0) : ContinuousOn (thD z₀) K := by
  have e : thD z₀ =ᶠ[𝓝[Diam] 1] fun w => th z₀ (unpk w) :=
    eventually_mem_nhdsWithin.mono fun w hw => thD_mid z₀ hw
  have e' : thD z₀ =ᶠ[𝓝[Diam] (-1)] fun w => th z₀ (unpk w) :=
    eventually_mem_nhdsWithin.mono fun w hw => thD_mid z₀ hw
  intro w hw
  rcases hK hw with h | h | h
  · refine ContinuousAt.continuousWithinAt ?_
    have h1 : thD z₀ =ᶠ[𝓝 w] th z₀ ∘ unpk :=
      (isOpen_Diam.eventually_mem h).mono fun w hw => thD_mid z₀ hw
    exact ((differentiableAt_th (hp w hw h)).continuousAt.comp
      (continuousOn_unpk.continuousAt (isOpen_Diam.mem_nhds h))).congr h1.symm
  · subst h
    have h1 : ContinuousWithinAt (thD z₀) Diam 1 := by
      show Tendsto _ _ (𝓝 (thD z₀ 1))
      rw [thD_one]
      exact (tendsto_th_right z₀ tendsto_unpk_one).congr' e.symm
    have h2 : ContinuousWithinAt (thD z₀) {1, -1} 1 :=
      ((Set.toFinite ({1, -1} : Set ℂ)).continuousOn _) 1 (by simp)
    exact (h1.union h2).mono hK
  · have h : w = -1 := h
    subst h
    have h1 : ContinuousWithinAt (thD z₀) Diam (-1) := by
      show Tendsto _ _ (𝓝 (thD z₀ (-1)))
      rw [thD_neg_one]
      exact (tendsto_th_left z₀ tendsto_unpk_neg_one).congr' e'.symm
    have h2 : ContinuousWithinAt (thD z₀) {1, -1} (-1) :=
      ((Set.toFinite ({1, -1} : Set ℂ)).continuousOn _) (-1) (by simp)
    exact (h1.union h2).mono hK

/-- The image of the inside of a Jordan curve under a map which is continuous and injective on the
closed inside is a bounded complementary component of the image curve. -/
theorem image_jordanIn {J : Set ℂ} (hJ : LQGMetric.JordanMap.IsJordanCurve J) {G : ℂ → ℂ}
    (hG : ContinuousOn G (closure (jordanIn J))) (hi : InjOn G (closure (jordanIn J)))
    (ho : IsOpen (G '' jordanIn J)) {p : ℂ} (hp : p ∈ jordanIn J) :
    LQGMetric.JordanMap.IsJordanCurve (G '' J) ∧ G p ∈ (G '' J)ᶜ ∧
      connectedComponentIn (G '' J)ᶜ (G p) = G '' jordanIn J := by
  have hcl := InteractingSLE.WangWu.closure_jordanIn hJ
  have hsJ : J ⊆ closure (jordanIn J) := fun _ hw => InteractingSLE.WangWu.mem_closure_jordanIn hJ hw
  have hdis : G '' jordanIn J ⊆ (G '' J)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, he⟩
    exact hw.1 (hi (hsJ hv) (subset_closure hw) he ▸ hv)
  refine ⟨InteractingSLE.Foundations.Schoenflies.isJordanCurve_image hJ (hG.mono hsJ) (hi.mono hsJ),
    hdis ⟨p, hp, rfl⟩, Subset.antisymm ?_ ?_⟩
  · have hK : IsCompact (closure (jordanIn J)) :=
      (InteractingSLE.WangWu.isBounded_jordanIn hJ).isCompact_closure
    have hKo : IsOpen (G '' closure (jordanIn J))ᶜ := (hK.image_of_continuousOn hG).isClosed.isOpen_compl
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union ho hKo ?_ ?_
      ⟨G p, mem_connectedComponentIn (hdis ⟨p, hp, rfl⟩), ⟨p, hp, rfl⟩⟩
    · exact Set.disjoint_left.2 fun w hw hw' => hw' (image_mono subset_closure hw)
    · intro w hw
      by_cases h : w ∈ G '' closure (jordanIn J)
      · left
        rw [hcl, image_union] at h
        exact h.resolve_right (connectedComponentIn_subset _ _ hw)
      · exact Or.inr h
  · exact ((InteractingSLE.WangWu.isPreconnected_jordanIn hJ).image _
      (hG.mono subset_closure)).subset_connectedComponentIn ⟨p, hp, rfl⟩ hdis

/-- **The uniformization of a cell.** -/
theorem Cell.exists_disk (h : Cell f (deck 1 ∘ f) s₀ s₁ t₀ t₁) (hf : ProperLine f)
    (hfg : Below f (deck 1 ∘ f)) : ∃ φ, DiskMap (jordanIn (loop f (deck 1 ∘ f) s₀ s₁ t₀ t₁))
      (loop f (deck 1 ∘ f) s₀ s₁ t₀ t₁) φ := by
  have hg := properLine_deck hf 1
  have hJ := h.jordan hf hg
  have hadm := h.closed_adm hf hg hfg
  have hin := h.inside_gap hf hg hfg
  have hDo := InteractingSLE.WangWu.isOpen_jordanIn hJ
  have hcl := InteractingSLE.WangWu.closure_jordanIn hJ
  have hno := fun {z : ℂ} {n : ℕ} => h.no_period (z := z) (n := n) hf hfg
  set J := loop f (deck 1 ∘ f) s₀ s₁ t₀ t₁ with hJdef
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
    apply translate_not_adm hf hfg hz₀ (n := 2 * k + 1) (by omega)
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

end IGBlueprint.Lib.N29_5Fin
