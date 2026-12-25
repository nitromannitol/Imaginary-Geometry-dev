import MoT.Sk15JoinB
import MoT.S15B51A
import MoT.S15B52

/-!
# Section 15, the join, part C: uniqueness of the length quotient

Deterministic. (These steps for the whole chain are not in the plan; they are those.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk15

open MoT.Anc

variable {γ : ℝ} {r : RawChain (Dec hWin 1)} {d : Side → CutData}

/-- The conclusions of `S15B51.bead_target` and `S15B52.extends_interface` for one realization, all beads together. -/
def Extends (r : RawChain (Dec hWin 1)) (d : Side → CutData) (ℓ : ℕ → ℝ → ℝ≥0∞) (I : Set ℕ) (a b : ℕ → ℝ≥0∞) (t : Side → ℕ → ℕ)
    (p : ℕ → ℝ≥0∞ → Sph) (G : Side → ℕ → SphereMap) (τ : ℕ → ℕ) : Prop :=
  ∀ i l h c, r i = some (l, h, c) →
    τ i ∈ I ∧ Ioo (ℓ i 0) (ℓ i 1) ⊆ Ioo (a (τ i)) (b (τ i)) ∧
    (∀ s m, ((d s).out m).isSome → (d s).idx m = i → t s m = τ i) ∧
    ∃ Φ : SphereMap, ContinuousOn Φ (closure half) ∧ MapsTo Φ (closure half) (closure half) ∧
      MapsTo Φ (frontier half) (frontier half) ∧ MapsTo Φ (half \ (c 0).trace) half ∧ InjOn Φ (half \ (c 0).trace) ∧
      (∀ z, pt z ∈ half \ (c 0).trace → DifferentiableAt ℂ (localCoord Φ) z) ∧
      (∀ u ∈ unitInterval, Φ ((c 0).run u) = p (τ i) (ℓ i u)) ∧
      ∀ s m, ((d s).out m).isSome → (d s).idx m = i → EqOn (G s m) (Φ ∘ ((d s).piece m).F) half

/-- **15.B5, put together.** -/
theorem ae_extends {W₁ W₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    ∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ d, IsCut γ r d → ∀ ℓ, InterfaceClock γ r d ℓ →
      ∀ I a b t p G, LenRealization γ (fun s => (d s).out) I a b t p G → ∃ τ, Extends r d ℓ I a b t p G τ := by
  filter_upwards [MoT.S15B51.bead_target hγ h₁ h₂, MoT.S15B52.extends_interface hγ h₁ h₂] with r h1 h2 d hd ℓ hℓ I a b t p G hL
  have h3 : ∀ i, ∃ n, (r i).isSome → n ∈ I ∧ Ioo (ℓ i 0) (ℓ i 1) ⊆ Ioo (a n) (b n) ∧
      ∀ s m, ((d s).out m).isSome → (d s).idx m = i → t s m = n := fun i => by
    by_cases hi : (r i).isSome
    · obtain ⟨n, hn⟩ := h1 d hd ℓ hℓ I a b t p G hL i hi
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose τ hτ using h3
  refine ⟨τ, fun i l h c hi => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hτ i (by rw [hi]; rfl)
  exact ⟨e1, e2, e3, h2 d hd ℓ hℓ I a b t p G hL i l h c hi (τ i) e1 e2 e3⟩

/-- The conclusion of `S15B3.conformal_off_chord` for one chord. -/
def Removes (c : Curve) : Prop :=
  ∀ Φ : SphereMap, ContinuousOn Φ (closure half) → MapsTo Φ (closure half) (closure half) →
    MapsTo Φ (frontier half) (frontier half) → MapsTo Φ (half \ c.trace) half → InjOn Φ (half \ c.trace) →
    (∀ z, pt z ∈ half \ c.trace → DifferentiableAt ℂ (localCoord Φ) z) →
    BijOn Φ half half ∧ (Φ (pt 0) = pt 0 → Φ pole = pole → ∃ x : ℝ, 0 < x ∧ EqOn Φ (dilation x) (closure half))

/-- **Two ambient beads do not go into one target disk.** -/
theorem target_inj {k : ℝ} {ws : Side → ℝ} (hd : IsCut γ r d)
    (hg : ∀ i l h c, r i = some (l, h, c) → S12G.ChordGeom k ws (c 0)) (hR : ∀ i l h c, r i = some (l, h, c) → Removes (c 0))
    {ℓ : ℕ → ℝ → ℝ≥0∞} (hℓ : InterfaceClock γ r d ℓ) {I : Set ℕ} {a b : ℕ → ℝ≥0∞} {t : Side → ℕ → ℕ} {p : ℕ → ℝ≥0∞ → Sph}
    {G : Side → ℕ → SphereMap} (hL : LenRealization γ (fun s => (d s).out) I a b t p G) {τ : ℕ → ℕ} (hE : Extends r d ℓ I a b t p G τ)
    {i j : ℕ} (hi : (r i).isSome) (hj : (r j).isSome) (hij : τ i = τ j) : i = j := by
  obtain ⟨⟨l, h, c⟩, ei⟩ := Option.isSome_iff_exists.1 hi
  obtain ⟨⟨l', h', c'⟩, ej⟩ := Option.isSome_iff_exists.1 hj
  obtain ⟨hτ, hsub, hts, Φ, f1, f2, f3, f4, f5, f6, f7, f8⟩ := hE i l h c ei
  obtain ⟨-, -, hts', -⟩ := hE j l' h' c' ej
  obtain ⟨U₀, hU₀⟩ := exists_comp (hg j l' h' c' ej)
  obtain ⟨⟨s₀, m₀⟩, ⟨hm₀, hi₀, -⟩, -⟩ := pieces_unique hd ej (hg j l' h' c' ej) hU₀
  have t₀ : t s₀ m₀ = τ i := (hts' s₀ m₀ hm₀ hi₀).trans hij.symm
  obtain ⟨V, hV, hVu⟩ := hL.conf s₀ m₀ hm₀
  rw [t₀] at hV
  obtain ⟨z, hz⟩ : V.Nonempty := hVu.2.1.2.nonempty
  have hzA : z ∈ half \ p (τ i) '' Icc (a (τ i)) (b (τ i)) := by
    obtain ⟨y, -, rfl⟩ := hV
    exact connectedComponentIn_subset _ _ hz
  have hB := (hR i l h c ei Φ f1 f2 f3 f4 f5 f6).1
  obtain ⟨w, hw, rfl⟩ := hB.surjOn hzA.1
  obtain ⟨hm, -⟩ := hℓ.1 i hi
  have hlt : ℓ i 0 < ℓ i 1 := hm unitInterval.zero_mem unitInterval.one_mem zero_lt_one
  obtain ⟨ha, hb⟩ := (Ioo_subset_Ioo_iff hlt).1 hsub
  have hw' : w ∈ half \ (c 0).trace := by
    refine ⟨hw, fun ⟨u, hu, e⟩ => hzA.2 ⟨ℓ i u, ⟨?_, ?_⟩, ?_⟩⟩
    · exact ha.trans (hm.monotoneOn unitInterval.zero_mem hu hu.1)
    · exact (hm.monotoneOn hu unitInterval.one_mem hu.2).trans hb
    · rw [← f7 u hu, e]
  obtain ⟨⟨s, m⟩, ⟨h1, h2, h3⟩, -⟩ := pieces_unique hd ei (hg i l h c ei) (U := connectedComponentIn (half \ (c 0).trace) w) ⟨w, hw', rfl⟩
  have h1 : ((d s).out m).isSome := h1
  have h2 : (d s).idx m = i := h2
  have h3 : ((d s).piece m).U = _ := h3
  obtain ⟨l₂, k₂, c₂, e₂, hp⟩ := out_bead hd h1
  have hF : ((d s).piece m).F '' half = connectedComponentIn (half \ (c 0).trace) w := (piece_geom hp).2.2.2.1.trans h3
  have tm : t s m = τ i := hts s m h1 h2
  obtain ⟨V', hV', hVu'⟩ := hL.conf s m h1
  rw [tm] at hV'
  have hzV' : Φ w ∈ V' := by
    obtain ⟨y, hy, e⟩ : w ∈ ((d s).piece m).F '' half := hF ▸ mem_connectedComponentIn hw'
    rw [← e]
    have h5 : G s m y = Φ (((d s).piece m).F y) := f8 s m h1 h2 hy
    exact h5 ▸ hVu'.2.2.1.mapsTo hy
  have hVV : V' = V := comp_eq_of_mem hV' hV hzV' hz
  have := hL.distinct s m s₀ m₀ h1 hm₀ (tm.trans t₀.symm) (by rw [hVu'.2.2.1.image_eq, hVu.2.2.1.image_eq, hVV])
  obtain ⟨rfl, rfl⟩ := this
  exact h2.symm.trans hi₀

/-- **15.4, uniqueness of the length quotient.** -/
theorem realization_unique {k : ℝ} {ws : Side → ℝ} (hd : IsCut γ r d)
    (hg : ∀ i l h c, r i = some (l, h, c) → S12G.ChordGeom k ws (c 0)) (hR : ∀ i l h c, r i = some (l, h, c) → Removes (c 0))
    {ℓ : ℕ → ℝ → ℝ≥0∞} (hℓ : InterfaceClock γ r d ℓ) (hD : Dense (⋃ i ∈ {i | (r i).isSome}, Ioo (ℓ i 0) (ℓ i 1)))
    {I : Set ℕ} {a b : ℕ → ℝ≥0∞} {t : Side → ℕ → ℕ} {p : ℕ → ℝ≥0∞ → Sph}
    {G : Side → ℕ → SphereMap} (hL : LenRealization γ (fun s => (d s).out) I a b t p G) {τ : ℕ → ℕ} (hE : Extends r d ℓ I a b t p G τ) :
    ∃ e : ℕ → ℕ, BijOn e I {i | (r i).isSome} ∧ (∀ s m, ((d s).out m).isSome → e (t s m) = (d s).idx m) ∧
      ∀ i ∈ I, a i = ℓ (e i) 0 ∧ b i = ℓ (e i) 1 ∧ ∃ x : ℝ, 0 < x ∧
        (∀ l h c, r (e i) = some (l, h, c) → ∀ u ∈ unitInterval, p i (ℓ (e i) u) = dilation x ((c 0).run u)) ∧
        ∀ s m, ((d s).out m).isSome → t s m = i → EqOn (G s m) (dilation x ∘ ((d s).piece m).F) half := by
  have inj : ∀ {i j}, (r i).isSome → (r j).isSome → τ i = τ j → i = j := fun hi hj h => target_inj hd hg hR hℓ hL hE hi hj h
  have bead : ∀ s m, ((d s).out m).isSome → (r ((d s).idx m)).isSome ∧ t s m = τ ((d s).idx m) := fun s m hm => by
    obtain ⟨l, h, c, e, -⟩ := out_bead hd hm
    exact ⟨by rw [e]; rfl, (hE _ l h c e).2.2.1 s m hm rfl⟩
  have hn : ∀ n, ∃ i, n ∈ I → (r i).isSome ∧ τ i = n := fun n => by
    by_cases h : n ∈ I
    · obtain ⟨s, m, hm, ht⟩ := hL.onto n h
      exact ⟨_, fun _ => ⟨(bead s m hm).1, (bead s m hm).2.symm.trans ht⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose e he using hn
  have hτI : ∀ i, (r i).isSome → τ i ∈ I := fun i hi => by
    obtain ⟨⟨l, h, c⟩, e⟩ := Option.isSome_iff_exists.1 hi
    exact (hE i l h c e).1
  have heτ : ∀ i, (r i).isSome → e (τ i) = i := fun i hi =>
    inj (he _ (hτI i hi)).1 hi (he _ (hτI i hi)).2
  have hsub : ∀ i, (r i).isSome → Ioo (ℓ i 0) (ℓ i 1) ⊆ Ioo (a (τ i)) (b (τ i)) := fun i hi => by
    obtain ⟨⟨l, h, c⟩, e⟩ := Option.isSome_iff_exists.1 hi
    exact (hE i l h c e).2.1
  have hlt : ∀ i, (r i).isSome → ℓ i 0 < ℓ i 1 := fun i hi => (hℓ.1 i hi).1 unitInterval.zero_mem unitInterval.one_mem zero_lt_one
  -- a length position in the target interval `n` which lies in some bead lies in the bead `e n`
  have key : ∀ n ∈ I, ∀ O : Set ℝ≥0∞, IsOpen O → O.Nonempty → O ⊆ Ioo (a n) (b n) → ∃ y ∈ O, y ∈ Ioo (ℓ (e n) 0) (ℓ (e n) 1) :=
    fun n hnI O hO hne hOs => by
      obtain ⟨y, hyO, hy⟩ := hD.inter_open_nonempty O hO hne
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy
      have h1 : τ j = n := by
        by_contra h
        exact Set.disjoint_left.1 (hL.disj (hτI j hj) hnI h) (hsub j hj hyj) (hOs hyO)
      exact ⟨y, hyO, by rwa [← h1, heτ j hj]⟩
  refine ⟨e, ⟨fun n hnI => (he n hnI).1, fun n hnI n' hn' h => ?_, fun i hi => ⟨τ i, hτI i hi, heτ i hi⟩⟩, fun s m hm => ?_, fun n hnI => ?_⟩
  · rw [← (he n hnI).2, h, (he n' hn').2]
  · rw [(bead s m hm).2, heτ _ (bead s m hm).1]
  · obtain ⟨hi, hτ⟩ := he n hnI
    obtain ⟨ha, hb⟩ := (Ioo_subset_Ioo_iff (hlt _ hi)).1 (hτ ▸ hsub _ hi)
    have ea : a n = ℓ (e n) 0 := by
      refine le_antisymm ha (not_lt.1 fun h => ?_)
      obtain ⟨y, hy, hy'⟩ := key n hnI (Ioo (a n) (ℓ (e n) 0)) isOpen_Ioo (nonempty_Ioo.2 h)
        (Ioo_subset_Ioo_right ((hlt _ hi).le.trans hb))
      exact lt_irrefl _ (hy.2.trans hy'.1)
    have eb : b n = ℓ (e n) 1 := by
      refine le_antisymm (not_lt.1 fun h => ?_) hb
      obtain ⟨y, hy, hy'⟩ := key n hnI (Ioo (ℓ (e n) 1) (b n)) isOpen_Ioo (nonempty_Ioo.2 h)
        (Ioo_subset_Ioo_left (ha.trans (hlt _ hi).le))
      exact lt_irrefl _ (hy.1.trans hy'.2)
    refine ⟨ea, eb, ?_⟩
    obtain ⟨⟨l, h, c⟩, ei⟩ := Option.isSome_iff_exists.1 hi
    obtain ⟨-, -, hts, Φ, f1, f2, f3, f4, f5, f6, f7, f8⟩ := hE _ l h c ei
    rw [hτ] at hts f7
    have hc := (hg _ l h c ei).chord
    have h0 : Φ (pt 0) = pt 0 := by
      have := f7 0 unitInterval.zero_mem
      rw [show (c 0).run 0 = pt 0 from hc.1, ← ea, hL.start n hnI] at this
      exact this
    have h1 : Φ pole = pole := by
      have := f7 1 unitInterval.one_mem
      rw [show (c 0).run 1 = pole from hc.2.1, ← eb, hL.finish n hnI] at this
      exact this
    obtain ⟨x, hx, hΦ⟩ := (hR _ l h c ei Φ f1 f2 f3 f4 f5 f6).2 h0 h1
    refine ⟨x, hx, fun l' h' c' ei' u hu => ?_, fun s m hm ht z hz => ?_⟩
    · rw [ei] at ei'
      cases ei'
      rw [← f7 u hu]
      exact hΦ (hc.2.2 (mem_image_of_mem _ hu))
    · have hidx : (d s).idx m = e n := by
        rw [← ht, (bead s m hm).2, heτ _ (bead s m hm).1]
      obtain ⟨l₂, k₂, c₂, e₂, hp⟩ := out_bead hd hm
      rw [f8 s m hm hidx hz]
      refine hΦ (subset_closure ?_)
      have h3 := piece_geom hp
      have h4 : ((d s).piece m).F z ∈ ((d s).piece m).U := h3.2.2.2.1 ▸ mem_image_of_mem _ hz
      obtain ⟨y, -, hy⟩ := h3.1
      rw [hy] at h4
      exact (connectedComponentIn_subset _ _ h4).1

end MoT.Sk15
