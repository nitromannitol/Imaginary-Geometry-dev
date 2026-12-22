import IGBlueprint.Lib.N30_1FinKoebeSetupIso

/-!
# One step of the iteration: holes and rings (for `GoalSetup`)

`nxt K j f D` are the holes after the hole `K j` has been mapped to `D` by `f`. For an `Iso (K j) D f g`
with a round disc `D` admissible holes stay admissible (`Config.step`) and disjoint rings stay
disjoint rings (`Rings.step`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N30_1FinKoebe

variable {n : ℕ}

theorem dom_sub (K : Fin n → Set ℂ) (j : Fin n) : dom K ⊆ (K j)ᶜ := fun _ hz h =>
  hz (mem_iUnion.2 ⟨j, h⟩)

theorem mem_dom {K : Fin n → Set ℂ} {z : ℂ} : z ∈ dom K ↔ ∀ j, z ∉ K j := by
  simp [dom]

/-- The outside of a single hole is connected. -/
theorem conn_compl_of_config {K : Fin n → Set ℂ} (h : Config K) (j : Fin n) :
    IsConnected (K j)ᶜ := by
  refine ⟨h.dom.nonempty.mono (dom_sub K j), ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  -- one of two separating open sets misses the domain, so it is compact and open
  have key : ∀ u v : Set ℂ, IsOpen u → IsOpen v → (K j)ᶜ ⊆ u ∪ v → (K j)ᶜ ∩ (u ∩ v) = ∅ →
      dom K ⊆ u → (K j)ᶜ ⊆ u := by
    intro u v hu hv huv hd hs z hz
    by_contra hzu
    set B : Set ℂ := (K j)ᶜ ∩ v with hB
    have hBo : IsOpen B := (h.comp j).isClosed.isOpen_compl.inter hv
    set P : Set ℂ := ⋃ l, ⋃ (_ : l ≠ j), K l with hP
    have hPc : IsCompact P := isCompact_iUnion fun l => isCompact_iUnion fun _ => h.comp l
    have hBu : ∀ x ∈ B, x ∉ u := fun x hx hxu =>
      (hd ▸ (⟨hx.1, hxu, hx.2⟩ : x ∈ (K j)ᶜ ∩ (u ∩ v)) : x ∈ (∅ : Set ℂ))
    have hBP : B ⊆ P := by
      intro x hx
      by_contra hxP
      refine hBu x hx (hs (mem_dom.2 fun l hl => ?_))
      by_cases e : l = j
      · exact hx.1 (e ▸ hl)
      · exact hxP (mem_iUnion₂.2 ⟨l, e, hl⟩)
    have hBc : IsClosed B := by
      refine isClosed_of_closure_subset fun x hx => ?_
      have hxP : x ∈ P := closure_minimal hBP hPc.isClosed hx
      obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hxP
      have hxj : x ∈ (K j)ᶜ := fun h1 => (h.disj l j hl).le_bot ⟨hxl, h1⟩
      rcases huv hxj with h1 | h1
      · obtain ⟨y, hyu, hyB⟩ := mem_closure_iff.1 hx u hu h1
        exact absurd hyu (hBu y hyB)
      · exact ⟨hxj, h1⟩
    have hne : B.Nonempty := ⟨z, hz, (huv hz).resolve_left hzu⟩
    have huniv : B = univ := IsClopen.eq_univ ⟨hBc, hBo⟩ hne
    exact noncompact_univ ℂ (huniv ▸ hPc.of_isClosed_subset hBc hBP)
  intro u v hu hv huv hd
  have h1 := isPreconnected_iff_subset_of_disjoint.1 h.dom.isPreconnected u v hu hv
    ((dom_sub K j).trans huv) (subset_empty_iff.1 fun x hx => hd ▸ ⟨dom_sub K j hx.1, hx.2⟩)
  rcases h1 with h1 | h1
  · exact Or.inl (key u v hu hv huv hd h1)
  · exact Or.inr (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h1)

/-- The holes after the hole `j` has been mapped to `D`. -/
def nxt (K : Fin n → Set ℂ) (j : Fin n) (f : ℂ → ℂ) (D : Set ℂ) (l : Fin n) : Set ℂ :=
  if l = j then D else f '' K l

theorem nxt_self (K : Fin n → Set ℂ) (j : Fin n) (f : ℂ → ℂ) (D : Set ℂ) : nxt K j f D j = D :=
  ite_eq_left rfl

theorem nxt_ne (K : Fin n → Set ℂ) {j l : Fin n} (f : ℂ → ℂ) (D : Set ℂ) (h : l ≠ j) :
    nxt K j f D l = f '' K l := ite_eq_right h

variable {K : Fin n → Set ℂ} {j : Fin n} {D : Set ℂ} {f g : ℂ → ℂ}

theorem Iso.disj_image {A S T : Set ℂ} (h : Iso A D f g) (hS : S ⊆ Aᶜ) (hT : T ⊆ Aᶜ)
    (hd : Disjoint S T) : Disjoint (f '' S) (f '' T) := by
  rw [disjoint_left] at hd ⊢
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  exact hd hx (h.injOn (hT hy) (hS hx) e ▸ hy)

theorem Config.sub (h : Config K) {l : Fin n} (e : l ≠ j) : K l ⊆ (K j)ᶜ :=
  fun _ hz h1 => (h.disj l j e).le_bot ⟨hz, h1⟩

/-- The domain is mapped onto the new domain. -/
theorem bijOn_dom_nxt (h : Config K) (hf : Iso (K j) D f g) :
    BijOn f (dom K) (dom (nxt K j f D)) := by
  refine ⟨fun z hz => mem_dom.2 fun l hl => ?_, hf.injOn.mono (dom_sub K j), fun w hw => ?_⟩
  · have hzj := dom_sub K j hz
    by_cases e : l = j
    · subst e
      rw [nxt_self] at hl
      exact hf.mf hzj hl
    · rw [nxt_ne K f D e] at hl
      obtain ⟨y, hy, hyz⟩ := hl
      exact mem_dom.1 hz l (hf.injOn (h.sub e hy) hzj hyz ▸ hy)
  · have hwD : w ∈ Dᶜ := by
      have := mem_dom.1 hw j
      rwa [nxt_self] at this
    refine ⟨g w, mem_dom.2 fun l hl => ?_, hf.fg w hwD⟩
    by_cases e : l = j
    · subst e
      exact hf.mg hwD hl
    · refine mem_dom.1 hw l ?_
      rw [nxt_ne K f D e]
      exact ⟨g w, hl, hf.fg w hwD⟩

/-- **Admissible holes stay admissible.** -/
theorem Config.step (h : Config K) (hf : Iso (K j) D f g) (hD : IsConnected D)
    (hD' : D.Nontrivial) : Config (nxt K j f D) := by
  have hc : ∀ l, l ≠ j → ContinuousOn f (K l) := fun l e => hf.df.continuousOn.mono (h.sub e)
  have hd : ∀ l, l ≠ j → Disjoint (f '' K l) D := fun l e => by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ h1
    exact hf.mf (h.sub e hz) h1
  refine ⟨fun l => ?_, fun l => ?_, fun l => ?_, fun l m hlm => ?_, ?_⟩
  · by_cases e : l = j
    · subst e; rw [nxt_self]; exact hf.cL
    · rw [nxt_ne K f D e]; exact hf.cpt (h.comp l) (h.sub e)
  · by_cases e : l = j
    · subst e; rw [nxt_self]; exact hD
    · rw [nxt_ne K f D e]; exact (h.conn l).image f (hc l e)
  · by_cases e : l = j
    · subst e; rw [nxt_self]; exact hD'
    · rw [nxt_ne K f D e]
      obtain ⟨x, hx, y, hy, hxy⟩ := h.nt l
      exact ⟨f x, mem_image_of_mem f hx, f y, mem_image_of_mem f hy, fun h1 =>
        hxy (hf.injOn (h.sub e hx) (h.sub e hy) h1)⟩
  · by_cases e : l = j
    · subst e
      rw [nxt_self, nxt_ne K f D hlm.symm]
      exact (hd m hlm.symm).symm
    · by_cases e' : m = j
      · subst e'
        rw [nxt_self, nxt_ne K f D e]
        exact hd l e
      · rw [nxt_ne K f D e, nxt_ne K f D e']
        exact hf.disj_image (h.sub e) (h.sub e') (h.disj l m hlm)
  · rw [← (bijOn_dom_nxt h hf).image_eq]
    exact h.dom.image f (hf.df.continuousOn.mono (dom_sub K j))

/-! ### Rings -/

/-- The closed annulus used in `Ring.cpt` lies in the open one. -/
theorem shell_sub {s q : ℝ} (h : s < q) : {ζ : ℂ | 1 < ‖ζ‖ ∧ ‖ζ‖ ≤ s} ⊆ Ann 1 q :=
  fun _ hζ => ⟨hζ.1, hζ.2.trans_lt h⟩

theorem ann_mono {s q : ℝ} (h : s ≤ q) : Ann 1 s ⊆ Ann 1 q := fun _ hζ => ⟨hζ.1, hζ.2.trans_le h⟩

/-- The ring around the hole which is mapped to a disc. -/
theorem Ring.step_self {A : Set ℂ} {q : ℝ} {a : ℂ → ℂ} (h : Ring A q a) (hf : Iso A D f g) :
    Ring D q (f ∘ a) := by
  have hm : MapsTo a (Ann 1 q) Aᶜ := fun ζ hζ h1 => h.disj.le_bot ⟨mem_image_of_mem a hζ, h1⟩
  have hs : ∀ T : Set ℂ, T ⊆ Ann 1 q → (A ∪ a '' T) \ A = a '' T := fun T hT => by
    rw [union_sdiff_left, (h.disj.mono_left (image_mono hT)).sdiff_eq_left]
  refine ⟨hf.df.comp h.diff hm, hf.injOn.comp h.inj hm, ?_, fun s h1 h2 => ?_, fun s h1 h2 => ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨ζ, hζ, rfl⟩ h1
    exact hf.mf (hm hζ) h1
  · have := hf.fill_open subset_union_left (h.opn s h1 h2)
    rwa [hs _ (ann_mono h2), ← image_comp] at this
  · have := hf.fill_cpt subset_union_left (h.cpt s h1 h2)
    rwa [hs _ (shell_sub h2), ← image_comp] at this

/-- The rings around the other holes. -/
theorem Ring.step_other {A B : Set ℂ} {q : ℝ} {a : ℂ → ℂ} (h : Ring A q a) (hf : Iso B D f g)
    (h1 : A ⊆ Bᶜ) (h2 : a '' Ann 1 q ⊆ Bᶜ) : Ring (f '' A) q (f ∘ a) := by
  have hm : MapsTo a (Ann 1 q) Bᶜ := fun ζ hζ => h2 (mem_image_of_mem a hζ)
  refine ⟨hf.df.comp h.diff hm, hf.injOn.comp h.inj hm, ?_, fun s hs hs' => ?_, fun s hs hs' => ?_⟩
  · rw [image_comp]
    exact hf.disj_image h2 h1 h.disj
  · rw [image_comp, ← image_union]
    exact hf.opn (h.opn s hs hs') (union_subset h1 ((image_mono (ann_mono hs')).trans h2))
  · rw [image_comp, ← image_union]
    exact hf.cpt (h.cpt s hs hs') (union_subset h1 ((image_mono (shell_sub hs')).trans h2))

/-- **Disjoint rings stay disjoint rings.** -/
theorem Rings.step {q : ℝ} {ψ : Fin n → ℂ → ℂ} (h : Rings K q ψ) (hf : Iso (K j) D f g) :
    Rings (nxt K j f D) q (fun l => f ∘ ψ l) := by
  have hr : ∀ l, ψ l '' Ann 1 q ⊆ (K j)ᶜ := fun l => by
    rw [subset_compl_iff_disjoint_right]
    by_cases e : l = j
    · exact e ▸ (h.ring l).disj
    · exact h.off l j e
  have hk : ∀ l, l ≠ j → K l ⊆ (K j)ᶜ := fun l e => subset_compl_iff_disjoint_right.2 (h.holes l j e)
  have hd : ∀ S : Set ℂ, S ⊆ (K j)ᶜ → Disjoint (f '' S) D := fun S hS => by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ h1
    exact hf.mf (hS hz) h1
  refine ⟨h.one_lt, fun l => ?_, fun l m hlm => ?_, fun l m hlm => ?_, fun l m hlm => ?_⟩
  · by_cases e : l = j
    · subst e; rw [nxt_self]; exact (h.ring l).step_self hf
    · rw [nxt_ne K f D e]; exact (h.ring l).step_other hf (hk l e) (hr l)
  · rw [image_comp]
    by_cases e : m = j
    · subst e; rw [nxt_self]; exact hd _ (hr l)
    · rw [nxt_ne K f D e]; exact hf.disj_image (hr l) (hk m e) (h.off l m hlm)
  · rw [image_comp, image_comp]
    exact hf.disj_image (hr l) (hr m) (h.disj l m hlm)
  · by_cases e : l = j
    · subst e
      rw [nxt_self, nxt_ne K f D hlm.symm]
      exact (hd _ (hk m hlm.symm)).symm
    · by_cases e' : m = j
      · subst e'
        rw [nxt_self, nxt_ne K f D e]
        exact hd _ (hk l e)
      · rw [nxt_ne K f D e, nxt_ne K f D e']
        exact hf.disj_image (hk l e) (hk m e') (h.holes l m hlm)

end IGBlueprint.Lib.N30_1FinKoebe
