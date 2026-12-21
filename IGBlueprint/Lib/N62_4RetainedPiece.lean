import IGBlueprint.Lib.N62_4FillMaximum
import InteractingSLE.Spec.Sec7.Lemma77Sep
import IGBlueprint.Lib.N62_4CompactFill

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped NNReal ComplexConjugate
namespace IGBlueprint.Lib.N62_4
open InteractingSLE
open QuantumZipper (H Hbar)

/-- A retained simple piece ending at or after its last real contact
admits a compact full symmetric filling. Its only real points lie
in the specified real span. The part added after the last real contact
is a slit, so a holomorphic inverse chart stays in the prescribed
physical collar if the old trace and real span lie in a small ball and
the fresh slit already lies in that collar. -/
theorem exists_retained_piece {η : ℝ≥0→ℂ} {t q : ℝ≥0} (htq : t≤q)
    (hc : Continuous η) (hi : InjOn η (Icc 0 q)) (h0 : η 0=0)
    (hH : ∀ u≤q,0≤(η u).im) (htReal : (η t).im=0)
    (hAfter : ∀ u∈Ioc t q,0<(η u).im)
    {l r : ℝ} (hl : l≤0) (hr : 0≤r)
    (hSpan : ∀ u≤q,(η u).im=0 → (η u).re∈Icc l r)
    {Z : ℂ→ℂ} (hZd : DifferentiableOn ℂ Z H) (hZc : ContinuousOn Z Hbar)
    {p : ℂ} {R : ℝ} {O : Set ℂ}
    (hOld : ∀ z∈η '' Icc 0 t,‖Z z-p‖≤R)
    (hBank : ∀ y∈Icc l r,‖Z y-p‖≤R)
    (hBall : closedBall p R⊆O)
    (hSlit : MapsTo Z (η '' Icc t q) O) :
    ∃ K : Set ℂ,IsCompact K ∧ IsPreconnected K ∧ IsPreconnected Kᶜ ∧
      MapsTo conj K K ∧ (0:ℂ)∈K ∧ η '' Icc 0 q⊆K ∧
      (∀ y : ℝ,(y:ℂ)∈K → y∈Icc l r) ∧
      MapsTo Z (K∩Hbar) O := by
  let I := ofReal '' Icc l r
  let A := η '' Icc 0 t
  let B := η '' Icc 0 q
  let D₀ := (A∪conj '' A)∪I
  let D := (B∪conj '' B)∪I
  have hA : IsCompact A := isCompact_Icc.image hc
  have hB : IsCompact B := isCompact_Icc.image hc
  have hI : IsCompact I := isCompact_Icc.image continuous_ofReal
  have hAc : IsPreconnected A := isPreconnected_Icc.image _ hc.continuousOn
  have hBc : IsPreconnected B := isPreconnected_Icc.image _ hc.continuousOn
  have hIc : IsPreconnected I := isPreconnected_Icc.image _ continuous_ofReal.continuousOn
  have h0A : (0:ℂ)∈A := ⟨0,⟨le_rfl,by positivity⟩,h0⟩
  have h0B : (0:ℂ)∈B := ⟨0,⟨le_rfl,by positivity⟩,h0⟩
  have h0I : (0:ℂ)∈I := ⟨0,⟨hl,hr⟩,by simp⟩
  have hD₀ : IsCompact D₀ := (hA.union (hA.image continuous_conj)).union hI
  have hD : IsCompact D := (hB.union (hB.image continuous_conj)).union hI
  have h0Bc : (0:ℂ)∈conj '' B := ⟨0,h0B,map_zero _⟩
  have h0Union : (0:ℂ)∈B∪conj '' B := Or.inl h0B
  have hDc : IsPreconnected D :=
    (hBc.union 0 h0B h0Bc (hBc.image _ continuous_conj.continuousOn)).union
      0 h0Union h0I hIc
  have hDsym : MapsTo conj D D := by
    intro z hz
    rcases hz with (hz|⟨w,hw,rfl⟩)|⟨w,hw,rfl⟩
    · exact Or.inl (Or.inr ⟨z,hz,rfl⟩)
    · exact Or.inl (Or.inl (by simpa using hw))
    · exact Or.inr ⟨w,hw,by simp⟩
  have hreal (y : ℝ) (hy : (y:ℂ)∈D) : y∈Icc l r := by
    rcases hy with (⟨u,hu,he⟩|⟨w,⟨u,hu,rfl⟩,he⟩)|⟨w,hw,he⟩
    · have hh := hSpan u hu.2 (by rw [he]; simp)
      simpa [he] using hh
    · have hh := hSpan u hu.2 (by have h := congrArg im he; simp at h; exact h)
      have h := congrArg re he
      simp at h
      simpa [h] using hh
    · have h := Complex.ofReal_injective he
      exact h ▸ hw
  have hrealK (y : ℝ) (hy : (y:ℂ)∈fillHoles D) : y∈Icc l r := by
    by_contra hn
    rcases lt_or_ge y l with hleft|hle
    · apply real_not_mem_fillHoles_of_ray (s:=Side.left) (A:=D) (x:=y) ?_ hy
      intro z hz hzD
      have hz' : z≤y := by simpa [Side.sign] using hz
      exact (hz'.trans_lt hleft).not_ge (hreal z hzD).1
    · have hright : r<y := lt_of_not_ge fun h=>hn ⟨hle,h⟩
      apply real_not_mem_fillHoles_of_ray (s:=Side.right) (A:=D) (x:=y) ?_ hy
      intro z hz hzD
      have hz' : y≤z := by simpa [Side.sign] using hz
      exact (hright.trans_le hz').not_ge (hreal z hzD).2
  have hAB : A⊆B := image_mono (Icc_subset_Icc_right htq)
  have hD0sub : D₀⊆D :=
    union_subset_union (union_subset_union hAB (image_mono hAB)) subset_rfl
  have hrealOld (y : ℝ) (hy : (y:ℂ)∈fillHoles D₀) : (y:ℂ)∈D₀ :=
    Or.inr ⟨y,hrealK y (fillHoles_mono hD0sub hy),rfl⟩
  have hbOld : ∀ z∈D₀∩Hbar,‖Z z-p‖≤R := by
    intro z hz
    rcases hz.1 with (hzA|⟨w,⟨u,hu,rfl⟩,rfl⟩)|⟨w,hw,rfl⟩
    · exact hOld z hzA
    · have hh : 0≤(η u).im := hH u (hu.2.trans htq)
      have hh' : (η u).im≤0 := by have h := hz.2; change 0≤(conj (η u)).im at h; rwa [conj_im,neg_nonneg] at h
      have he := conj_eq_iff_im.mpr (le_antisymm hh' hh)
      rw [he]
      exact hOld _ ⟨u,hu,rfl⟩
    · exact hBank w hw
  have hFilledOld := fill_upper_ball_bound hD₀ hrealOld hZd hZc hbOld
  let S := η '' Icc t q
  have hS : IsCompact S := isCompact_Icc.image hc
  have hSsym : IsCompact (conj '' S) := hS.image continuous_conj
  have hD_eq : D=(D₀∪S)∪conj '' S := by
    have hBA : B=A∪S := by dsimp [A,B,S]; rw [←image_union,Icc_union_Icc_eq_Icc (by positivity) htq]
    dsimp [D,D₀]
    rw [hBA,image_union]
    ac_rfl
  have hFillD : fillHoles D⊆(fillHoles D₀∪S)∪conj '' S := by
    by_cases he : t=q
    · subst q
      exact fun z hz=>Or.inl (Or.inl hz)
    have htlt := lt_of_le_of_ne htq he
    have hSc : IsPreconnected Sᶜ := Sec7.isPreconnected_compl_image_Icc htlt hc.continuousOn
      (hi.mono (Icc_subset_Icc_left (by positivity)))
    have hSbarc : IsPreconnected (conj '' S)ᶜ := by
      have he : (conj '' S)ᶜ=conj '' Sᶜ := by
        ext z
        constructor
        · intro hz
          exact ⟨conj z,fun h=>hz ⟨conj z,h,conj_conj z⟩,conj_conj z⟩
        · rintro ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
          have he' : w=z := by simpa using congrArg conj he
          exact hz (he' ▸ hw)
      rw [he]
      exact hSc.image _ continuous_conj.continuousOn
    have hInter : D₀∩S={η t} := by
      ext z
      constructor
      · rintro ⟨hz,⟨u,hu,rfl⟩⟩
        have hut : u=t := by
          rcases hz with (⟨v,hv,he⟩|⟨v,⟨w,hw,rfl⟩,he⟩)|⟨v,hv,he⟩
          · have he' := hi ⟨hv.1,hv.2.trans htq⟩ ⟨by positivity,hu.2⟩ he
            exact le_antisymm (he' ▸ hv.2) hu.1
          · by_contra hn
            have hp := hAfter u ⟨lt_of_le_of_ne hu.1 (Ne.symm hn),hu.2⟩
            have hh := hH w (hw.2.trans htq)
            have hh' := congrArg im he
            simp at hh'
            linarith
          · by_contra hn
            have hp := hAfter u ⟨lt_of_le_of_ne hu.1 (Ne.symm hn),hu.2⟩
            rw [←he] at hp
            simpa using hp
        rw [hut]
        exact mem_singleton _
      · rintro rfl
        exact ⟨Or.inl (Or.inl ⟨t,⟨by positivity,le_rfl⟩,rfl⟩),⟨t,⟨le_rfl,htq⟩,rfl⟩⟩
    have hInter₂ : (D₀∪S)∩conj '' S={η t} := by
      ext z
      constructor
      · rintro ⟨hz,⟨w,⟨u,hu,rfl⟩,rfl⟩⟩
        have hut : u=t := by
          by_contra hn
          have hp := hAfter u ⟨lt_of_le_of_ne hu.1 (Ne.symm hn),hu.2⟩
          rcases hz with ((⟨v,hv,he⟩|⟨w,⟨v,hv,rfl⟩,he⟩)|⟨v,hv,he⟩)|⟨v,hv,he⟩
          · have hh := hH v (hv.2.trans htq)
            have he' := congrArg im he
            simp at he'
            linarith
          · have he' := congrArg conj he
            simp at he'
            have huv := hi ⟨hv.1,hv.2.trans htq⟩ ⟨by positivity,hu.2⟩ he'
            exact hn (le_antisymm (huv ▸ hv.2) hu.1)
          · have he' := congrArg im he
            simp at he'
            linarith
          · have hh := hH v hv.2
            have he' := congrArg im he
            simp at he'
            linarith
        rw [hut,conj_eq_iff_im.mpr htReal]
        exact mem_singleton _
      · rintro rfl
        exact ⟨Or.inr ⟨t,⟨le_rfl,htq⟩,rfl⟩,
          ⟨η t,⟨t,⟨le_rfl,htq⟩,rfl⟩,conj_eq_iff_im.mpr htReal⟩⟩
    rw [hD_eq]
    exact (fillHoles_append (hD₀.union hS) hSsym (by rw [hInter₂]; exact isPreconnected_singleton) hSbarc).trans
      (union_subset_union (fillHoles_append hD₀ hS (by rw [hInter]; exact isPreconnected_singleton) hSc) subset_rfl)
  let K := fillHoles D
  obtain ⟨hK,hKc,hKfull⟩ := compact_fillHoles hD hDc (show (0:ℂ)∈D from Or.inr h0I)
  refine ⟨K,hK,hKc,hKfull,mapsTo_conj_fillHoles hDsym,
    subset_fillHoles D (Or.inr h0I),
    subset_union_left.trans (subset_union_left.trans (subset_fillHoles D)),hrealK,?_⟩
  intro z hz
  rcases hFillD hz.1 with (hOld|hFresh)|⟨w,⟨u,hu,rfl⟩,rfl⟩
  · exact hBall (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hFilledOld z ⟨hOld,hz.2⟩))
  · exact hSlit hFresh
  · have hh : 0≤(η u).im := hH u hu.2
    have hh' : (η u).im≤0 := by have h := hz.2; change 0≤(conj (η u)).im at h; rwa [conj_im,neg_nonneg] at h
    rw [conj_eq_iff_im.mpr (le_antisymm hh' hh)]
    exact hSlit ⟨u,hu,rfl⟩

end IGBlueprint.Lib.N62_4
