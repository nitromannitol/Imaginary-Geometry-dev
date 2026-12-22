import IGBlueprint.Lib.N47_2FinCovCls

/-!
# Node 47.2: a band under an embedding

`pre_map`: a map which is an embedding on the closed band and conformal inside the disks carries the band to a band, with the images of
the disks as disks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

variable {Φ : SphereMap} {X : Curve} {Z : BankPair} {G : Set Chamber} {C : Chamber}

/-- An embedding of the closed band which is conformal inside the disks. -/
structure Emb (Φ : SphereMap) (Z : BankPair) (G : Set Chamber) : Prop where
  cont : ContinuousOn Φ Z.closed
  inj : InjOn Φ Z.closed
  off : ∀ C ∈ G, pole ∉ C.U
  conf : ∀ C ∈ G, ∀ z, pt z ∈ C.U → Φ (pt z) ≠ pole ∧ DifferentiableAt ℂ (localCoord Φ) z

theorem image_enter : (C.image Φ).enter = Φ C.enter := rfl
theorem image_leave : (C.image Φ).leave = Φ C.leave := rfl
theorem image_U : (C.image Φ).U = Φ '' C.U := rfl

theorem walk_closed (s : Side) : (Z s).trace ⊆ Z.closed := fun w hw => Or.inr (by
  cases s; exacts [Or.inl hw, Or.inr hw])

theorem strip_img (h : Pre Z G X) (hΦ : Emb Φ Z G) (hC : C ∈ G) {f : SphereMap} {x y : Sph} (hf : StripChart f C.U x y) :
    StripChart (Φ ∘ f) (C.image Φ).U (Φ x) (Φ y) :=
  strip_after hf (hΦ.off C hC) (hΦ.cont.mono (disk_closed (h.fit hC))) (hΦ.inj.mono (disk_closed (h.fit hC))) (hΦ.conf C hC)

theorem close_img (h : Pre Z G X) (hΦ : Emb Φ Z G) (hC : C ∈ G) :
    closure (C.image Φ).U = Φ '' closure C.U ∧ frontier (C.image Φ).U = Φ '' frontier C.U := by
  obtain ⟨f, hf, -⟩ := (h.fit hC).2.2.2
  have h1 := N38_1Fin.frontier_strip hf
  have h2 := N38_1Fin.frontier_strip (strip_img h hΦ hC hf)
  rw [h2.1, h2.2.1, h1.1, h1.2.1, image_comp, image_comp]
  exact ⟨rfl, rfl⟩

/-- **The band goes over.** -/
theorem pre_map (h : Pre Z G X) (hΦ : Emb Φ Z G) : Pre (Z.projected Φ) ((fun C => C.image Φ) '' G) (X.map Φ) := by
  have hXcl := trace_closed h
  obtain ⟨τ, hτ⟩ := exists_seen (hΦ.cont.mono hXcl) (hΦ.inj.mono hXcl)
  have hw : ∀ s, ∃ σ, Seen (Z s) (Z.projected Φ s) Φ σ := fun s =>
    exists_seen (hΦ.cont.mono (walk_closed s)) (hΦ.inj.mono (walk_closed s))
  choose σ hσ using hw
  have hcc : Z.contacts ⊆ Z.closed := fun w hw => walk_closed .left hw.1
  have hcon : (Z.projected Φ).contacts = Φ '' Z.contacts := by
    show (Z.projected Φ .left).trace ∩ (Z.projected Φ .right).trace = _
    rw [(hσ .left).trace, (hσ .right).trace]
    exact (hΦ.inj.image_inter (walk_closed _) (walk_closed _)).symm
  have hcon' : ∀ {w}, w ∈ Z.closed → (Φ w ∈ (Z.projected Φ).contacts ↔ w ∈ Z.contacts) := fun {w} hw => by
    rw [hcon]; exact hΦ.inj.mem_image_iff hcc hw
  have hcX : ∀ {w}, w ∈ Z.contacts → w ∈ X.trace := fun hw => rim_trace h (Or.inl hw.1)
  have hen : ∀ {C}, C ∈ G → C.enter ∈ Z.contacts := fun hC => (h.fit hC).1
  have hle : ∀ {C}, C ∈ G → C.leave ∈ Z.contacts := fun hC => (h.fit hC).2.1
  have hac : ∀ {C}, C ∈ G → ∀ s, (Z.projected Φ).across (C.image Φ) s = (Z.across C s).map Φ ∧
      ((Z.projected Φ).across (C.image Φ) s).openTrace = Φ '' (Z.across C s).openTrace := fun {C} hC s =>
    ⟨(hσ s).between ((h.fit hC).2.2.1 s), ((hσ s).between_trace ((h.fit hC).2.2.1 s)).2⟩
  have hacl : ∀ {C}, C ∈ G → ∀ s, (Z.across C s).openTrace ⊆ Z.closed := fun {C} hC s =>
    ((open_sub _).trans (across_sub (h.fit hC))).trans (walk_closed s)
  have hfirst : ∀ {C}, C ∈ G → (C.image Φ).first (X.map Φ) = τ (C.first X) := fun hC => hτ.first (hcX (hen hC))
  have hlast : ∀ {C}, C ∈ G → (C.image Φ).last (X.map Φ) = τ (C.last X) := fun hC => hτ.first (hcX (hle hC))
  have hinjG : ∀ {C B}, C ∈ G → B ∈ G → C.image Φ = B.image Φ → C = B := fun {C B} hC hB e => by
    have e1 : Φ '' C.U = Φ '' B.U := congrArg Chamber.U e
    have e2 : Φ C.enter = Φ B.enter := congrArg Chamber.enter e
    have e3 : Φ C.leave = Φ B.leave := congrArg Chamber.leave e
    have h1 := (hΦ.inj.image_eq_image_iff (subset_closure.trans (disk_closed (h.fit hC))) (subset_closure.trans (disk_closed (h.fit hB)))).1 e1
    have h2 := hΦ.inj (hcc (hen hC)) (hcc (hen hB)) e2
    have h3 := hΦ.inj (hcc (hle hC)) (hcc (hle hB)) e3
    cases C; cases B; simp only at h1 h2 h3; subst h1; subst h2; subst h3; rfl
  have hne : ∀ {C B}, C ∈ G → C.image Φ ≠ B.image Φ → C ≠ B := fun _ h1 h2 => h1 (by rw [h2])
  have hmem : ∀ (C : Chamber) (c : Curve), C.first c ∈ I ∧ C.last c ∈ I := fun C c => ⟨N4_1.firstTime_mem _ _, N4_1.firstTime_mem _ _⟩
  refine ⟨fun s => ⟨(hσ s).simple.2 (h.walk s).1, ?_, ?_⟩, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, fun s => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [(hσ s).start, (h.walk s).2.1, hτ.finish]
  · rw [(hσ s).finish, (h.walk s).2.2, hτ.start]
  · rw [hcon]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [(hσ .left).precedes hx.1 hy.1, (hσ .right).precedes hx.2 hy.2]
    exact h.order x hx y hy
  · -- no simple curve in the contacts
    intro c hc hsub
    rw [hcon] at hsub
    have hK : IsCompact Z.contacts := ((N9_8.isClosed_trace _).inter (N9_8.isClosed_trace _)).isCompact
    have hJ := N14_1.continuousOn_inverseOn hK (hΦ.cont.mono hcc) (hΦ.inj.mono hcc)
    have hJ' : ∀ q ∈ Φ '' Z.contacts, InverseOn Φ Z.contacts q ∈ Z.contacts ∧ Φ (InverseOn Φ Z.contacts q) = q :=
      fun q hq => N14_1.inverseOn_spec hq
    have hJi : InjOn (InverseOn Φ Z.contacts) c.trace := fun p hp q hq e => by
      rw [← (hJ' p (hsub hp)).2, e, (hJ' q (hsub hq)).2]
    obtain ⟨ρ, hρ⟩ := exists_seen (hJ.mono hsub) hJi
    refine h.thin _ (hρ.simple.2 hc) ?_
    rw [hρ.trace]
    rintro _ ⟨q, hq, rfl⟩
    exact (hJ' q (hsub hq)).1
  · -- the edges
    rintro s w ⟨hw, hwc⟩
    have hw' : w ∈ Φ '' (Z s).trace := (hσ s).trace ▸ hw
    obtain ⟨v, hv, rfl⟩ := hw'
    have hvc : v ∉ Z.contacts := fun h1 => hwc ((hcon' (walk_closed s hv)).2 h1)
    obtain ⟨C, ⟨hC, h1⟩, h2⟩ := h.edge s v ⟨hv, hvc⟩
    refine ⟨C.image Φ, ⟨⟨C, hC, rfl⟩, by rw [(hac hC s).2]; exact mem_image_of_mem Φ h1⟩, ?_⟩
    rintro _ ⟨⟨B, hB, rfl⟩, h3⟩
    dsimp only at h3
    rw [(hac hB s).2] at h3
    exact congrArg (fun C => C.image Φ) (h2 B ⟨hB, (hΦ.inj.mem_image_iff (hacl hB s) (walk_closed s hv)).1 h3⟩)
  · rintro _ ⟨C, hC, rfl⟩ _ ⟨B, hB, rfl⟩ hCB
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    have e' : q = p := hΦ.inj (disk_closed (h.fit hB) (subset_closure hq)) (disk_closed (h.fit hC) (subset_closure hp)) e
    exact disjoint_left.1 (h.apart C hC B hB (hne hC hCB)) hp (e' ▸ hq)
  · rintro _ ⟨C, hC, rfl⟩
    obtain ⟨⟨f, hf⟩, h1, h2, h3, h4, h5⟩ := h.tiled.1 C hC
    refine ⟨⟨Φ ∘ f, strip_img h hΦ hC hf⟩, hτ.trace ▸ mem_image_of_mem Φ h1, hτ.trace ▸ mem_image_of_mem Φ h2, ?_, ?_, ?_⟩
    · rw [hfirst hC, hlast hC]; exact hτ.mono (hmem _ _).1 (hmem _ _).2 h3
    · show ((X.map Φ).between (Φ C.enter) (Φ C.leave)).trace ⊆ _
      rw [(hτ.between_trace ⟨h1, h2, h3.le⟩).1, (close_img h hΦ hC).1]
      exact image_mono h4
    · show _ ⊆ ((X.map Φ).between (Φ C.enter) (Φ C.leave)).trace
      rw [(hτ.between_trace ⟨h1, h2, h3.le⟩).1, (close_img h hΦ hC).2]
      exact image_mono h5
  · rintro _ ⟨C, hC, rfl⟩ _ ⟨B, hB, rfl⟩ hCB
    unfold Chamber.prior
    rw [hfirst hC, hlast hC, hfirst hB, hlast hB]
    rcases h.tiled.2.1 C hC B hB (hne hC hCB) with h1 | h1
    · exact Or.inl (hτ.mono.monotoneOn (hmem _ _).2 (hmem _ _).1 h1)
    · exact Or.inr (hτ.mono.monotoneOn (hmem _ _).2 (hmem _ _).1 h1)
  · intro p q hp hpq hq
    obtain ⟨u, hu, rfl⟩ := hτ.surj ⟨hp, hpq.le.trans hq⟩
    obtain ⟨v, hv, rfl⟩ := hτ.surj ⟨hp.trans hpq.le, hq⟩
    obtain ⟨C, hC, r, hr, hr'⟩ := h.tiled.2.2 u v hu.1 ((hτ.mono.lt_iff_lt hu hv).1 hpq) hv.2
    have hr0 : r ∈ I := ⟨hu.1.trans hr.1.le, hr.2.le.trans hv.2⟩
    refine ⟨_, ⟨C, hC, rfl⟩, τ r, ⟨hτ.mono hu hr0 hr.1, hτ.mono hr0 hv hr.2⟩, ?_⟩
    show τ r ∈ Ioo ((C.image Φ).first (X.map Φ)) ((C.image Φ).last (X.map Φ))
    rw [hfirst hC, hlast hC]
    exact ⟨hτ.mono (hmem _ _).1 hr0 hr'.1, hτ.mono hr0 (hmem _ _).2 hr'.2⟩
  · rw [(hσ s).trace, hτ.trace]; exact image_mono (h.back s).1
  · rw [(hσ s).trace]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [(hσ s).precedes hx hy, hτ.precedes ((h.back s).1 hy) ((h.back s).1 hx)]
    exact (h.back s).2 x hx y hy
  · rintro _ ⟨C, hC, rfl⟩ _ ⟨B, hB, rfl⟩ hCB
    unfold Chamber.prior
    rw [hlast hC, hfirst hB, hτ.mono.le_iff_le (hmem _ _).2 (hmem _ _).1, image_enter, image_leave,
      (hσ .left).precedes (hen hB).1 (hle hC).1]
    exact h.prior C hC B hB (hne hC hCB)
  · rw [hcon]
    rintro _ ⟨z, hz, rfl⟩
    rw [hτ.visits (hcX hz)]; exact h.once z hz
  · rintro w ⟨hw, hwc⟩
    rw [hτ.trace] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    have hvc : v ∉ Z.contacts := fun h1 => hwc ((hcon' (hXcl hv)).2 h1)
    have hint : ∀ {C}, C ∈ G → ((X.map Φ).times (Φ v) ⊆ (C.image Φ).interval (X.map Φ) ↔ X.times v ⊆ C.interval X) := fun {C} hC => by
      unfold Chamber.interval
      rw [hfirst hC, hlast hC, hτ.times hv]
      constructor
      · intro h1 t ht
        have h2 := h1 (mem_image_of_mem τ ht)
        exact ⟨(hτ.mono.le_iff_le (hmem _ _).1 ht.1).1 h2.1, (hτ.mono.le_iff_le ht.1 (hmem _ _).2).1 h2.2⟩
      · rintro h1 _ ⟨t, ht, rfl⟩
        exact ⟨hτ.mono.monotoneOn (hmem _ _).1 ht.1 (h1 ht).1, hτ.mono.monotoneOn ht.1 (hmem _ _).2 (h1 ht).2⟩
    obtain ⟨C, ⟨hC, h1, h2⟩, h3⟩ := h.inside v ⟨hv, hvc⟩
    refine ⟨C.image Φ, ⟨⟨C, hC, rfl⟩, by rw [(close_img h hΦ hC).1]; exact mem_image_of_mem Φ h1, (hint hC).2 h2⟩, ?_⟩
    rintro _ ⟨⟨B, hB, rfl⟩, h4, h5⟩
    dsimp only at h4 h5
    rw [(close_img h hΦ hB).1] at h4
    exact congrArg (fun C => C.image Φ) (h3 B ⟨hB, (hΦ.inj.mem_image_iff (disk_closed (h.fit hB)) (hXcl hv)).1 h4, (hint hB).1 h5⟩)
  · rintro _ ⟨C, hC, rfl⟩
    obtain ⟨-, -, h3, f, hf, hfb⟩ := h.fit hC
    refine ⟨(hcon' (hcc (hen hC))).2 (hen hC), (hcon' (hcc (hle hC))).2 (hle hC), fun s =>
      ((hσ s).precedes (contact_on s (hle hC)) (contact_on s (hen hC))).2 (h3 s), Φ ∘ f, strip_img h hΦ hC hf, fun s => ?_⟩
    rw [(hac hC s).2, ← hfb s]
    exact image_comp _ _ _

/-- The closed band goes over. -/
theorem closed_map (h : Pre Z G X) (hΦ : Emb Φ Z G) : (Z.projected Φ).closed = Φ '' Z.closed := by
  rw [closed_eq (pre_map h hΦ), closed_eq h, image_union, image_iUnion₂]
  congr 1
  · ext w
    simp only [mem_iUnion, exists_prop, mem_image, exists_exists_and_eq_and]
    rfl
  · obtain ⟨σ, hσ⟩ := exists_seen (hΦ.cont.mono (walk_closed .left)) (hΦ.inj.mono (walk_closed .left))
    obtain ⟨σ', hσ'⟩ := exists_seen (hΦ.cont.mono (walk_closed .right)) (hΦ.inj.mono (walk_closed .right))
    show ((Z .left).map Φ).trace ∪ ((Z .right).map Φ).trace = _
    rw [hσ.trace, hσ'.trace, ← image_union]; rfl

end IGBlueprint.Lib.N47_2Fin
