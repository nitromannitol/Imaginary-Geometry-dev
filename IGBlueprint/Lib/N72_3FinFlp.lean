import IGBlueprint.Lib.N72_3FinText
import IGBlueprint.Lib.N47_2FinCovMap
import IGBlueprint.Lib.N15_8FinStrip
import IGBlueprint.Lib.N60_4FinMod

/-!
# Node 72.3: the mirrored band

`flipB Z`: the two sides under `mirror`, exchanged. `flip_ordered`: it is a band of the mirrored path. (As `N47_2Fin.pre_map`, for the reflection.)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin

local notation "I" => unitInterval

/-- The mirrored pair of banks. -/
def flipB (Z : BankPair) : BankPair := fun s => (Z s.opp).map mirror

theorem M_M (x : Sph) : mirror (mirror x) = x := N1_1.mirror_mirror x
theorem M_inj : Function.Injective mirror := (Function.LeftInverse.injective M_M)

/-- The reflection as a homeomorphism. -/
def homM : Sph ≃ₜ Sph := ⟨⟨mirror, mirror, M_M, M_M⟩, N3_2.continuous_mirror, N3_2.continuous_mirror⟩

theorem close_M (U : Set Sph) : closure (mirror '' U) = mirror '' closure U ∧ frontier (mirror '' U) = mirror '' frontier U :=
  ⟨(homM.image_closure U).symm, (homM.image_frontier U).symm⟩

theorem closeC (C : Chamber) : closure (C.image mirror).U = mirror '' closure C.U ∧ frontier (C.image mirror).U = mirror '' frontier C.U := close_M C.U

theorem ray_M (s : Side) : mirror '' s.physicalRay = s.opp.physicalRay := by
  have key : ∀ s : Side, mirror '' s.physicalRay ⊆ s.opp.physicalRay := by
    rintro s _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [N5_4.mirror_realPt]
    refine ⟨-x, ?_, rfl⟩
    have h1 : 0 < s.sign * x := hx
    show 0 < s.opp.sign * -x
    rw [N6_6.opp_sign]; linarith
  refine subset_antisymm (key s) fun x hx => ⟨mirror x, ?_, M_M x⟩
  have := key s.opp ⟨x, hx, rfl⟩
  cases s <;> exact this

theorem strip_M {f : SphereMap} {U : Region} {x y : Sph} (hU : pole ∉ U) (hf : StripChart f U x y) :
    StripChart (mirror ∘ f ∘ mirror) (mirror '' U) (mirror x) (mirror y) := N15_8Fin.strip_mirror hf hU

variable {X : Curve} {Z : BankPair} {G : Set Chamber}

theorem pre_flip (h : Pre Z G X) (hoff : ∀ C ∈ G, pole ∉ C.U) : Pre (flipB Z) ((fun C => C.image mirror) '' G) (X.map mirror) := by
  have hXcl := trace_closed h
  obtain ⟨τ, hτ⟩ := exists_seen (c := X) N3_2.continuous_mirror.continuousOn M_inj.injOn
  have hw : ∀ s, ∃ σ, Seen (Z s.opp) (flipB Z s) mirror σ := fun s =>
    exists_seen N3_2.continuous_mirror.continuousOn M_inj.injOn
  choose σ hσ using hw
  have hcc : Z.contacts ⊆ Z.closed := fun w hw => walk_closed .left hw.1
  have hcon : (flipB Z).contacts = mirror '' Z.contacts := by
    show (flipB Z .left).trace ∩ (flipB Z .right).trace = _
    rw [(hσ .left).trace, (hσ .right).trace]
    rw [← image_inter M_inj, inter_comm]; rfl
  have hcon' : ∀ {w}, w ∈ Z.closed → (mirror w ∈ (flipB Z).contacts ↔ w ∈ Z.contacts) := fun {w} hw => by
    rw [hcon]; exact M_inj.mem_set_image
  have hcX : ∀ {w}, w ∈ Z.contacts → w ∈ X.trace := fun hw => rim_trace h (Or.inl hw.1)
  have hen : ∀ {C}, C ∈ G → C.enter ∈ Z.contacts := fun hC => (h.fit hC).1
  have hle : ∀ {C}, C ∈ G → C.leave ∈ Z.contacts := fun hC => (h.fit hC).2.1
  have hac : ∀ {C}, C ∈ G → ∀ s, (flipB Z).across (C.image mirror) s = (Z.across C s.opp).map mirror ∧
      ((flipB Z).across (C.image mirror) s).openTrace = mirror '' (Z.across C s.opp).openTrace := fun {C} hC s =>
    ⟨(hσ s).between ((h.fit hC).2.2.1 s.opp), ((hσ s).between_trace ((h.fit hC).2.2.1 s.opp)).2⟩
  have hacl : ∀ {C}, C ∈ G → ∀ s : Side, (Z.across C s.opp).openTrace ⊆ Z.closed := fun {C} hC s =>
    ((open_sub _).trans (across_sub (h.fit hC))).trans (walk_closed s.opp)
  have hfirst : ∀ {C}, C ∈ G → (C.image mirror).first (X.map mirror) = τ (C.first X) := fun hC => hτ.first (hcX (hen hC))
  have hlast : ∀ {C}, C ∈ G → (C.image mirror).last (X.map mirror) = τ (C.last X) := fun hC => hτ.first (hcX (hle hC))
  have hinjG : ∀ {C B}, C ∈ G → B ∈ G → C.image mirror = B.image mirror → C = B := fun {C B} hC hB e => by
    have e1 : mirror '' C.U = mirror '' B.U := congrArg Chamber.U e
    have e2 : mirror C.enter = mirror B.enter := congrArg Chamber.enter e
    have e3 : mirror C.leave = mirror B.leave := congrArg Chamber.leave e
    have h1 := M_inj.image_injective e1
    have h2 := M_inj e2
    have h3 := M_inj e3
    cases C; cases B; simp only at h1 h2 h3; subst h1; subst h2; subst h3; rfl
  have hne : ∀ {C B}, C ∈ G → C.image mirror ≠ B.image mirror → C ≠ B := fun _ h1 h2 => h1 (by rw [h2])
  have hmem : ∀ (C : Chamber) (c : Curve), C.first c ∈ I ∧ C.last c ∈ I := fun C c => ⟨N4_1.firstTime_mem _ _, N4_1.firstTime_mem _ _⟩
  refine ⟨fun s => ⟨(hσ s).simple.2 (h.walk s.opp).1, ?_, ?_⟩, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, fun s => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [(hσ s).start, (h.walk s.opp).2.1, hτ.finish]
  · rw [(hσ s).finish, (h.walk s.opp).2.2, hτ.start]
  · rw [hcon]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [(hσ .left).precedes hx.2 hy.2, (hσ .right).precedes hx.1 hy.1]
    exact (h.order x hx y hy).symm
  · -- no simple curve in the contacts
    intro c hc hsub
    rw [hcon] at hsub
    have hK : IsCompact Z.contacts := ((N9_8.isClosed_trace _).inter (N9_8.isClosed_trace _)).isCompact
    have hJ := N14_1.continuousOn_inverseOn hK N3_2.continuous_mirror.continuousOn M_inj.injOn
    have hJ' : ∀ q ∈ mirror '' Z.contacts, InverseOn mirror Z.contacts q ∈ Z.contacts ∧ mirror (InverseOn mirror Z.contacts q) = q :=
      fun q hq => N14_1.inverseOn_spec hq
    have hJi : InjOn (InverseOn mirror Z.contacts) c.trace := fun p hp q hq e => by
      rw [← (hJ' p (hsub hp)).2, e, (hJ' q (hsub hq)).2]
    obtain ⟨ρ, hρ⟩ := exists_seen (hJ.mono hsub) hJi
    refine h.thin _ (hρ.simple.2 hc) ?_
    rw [hρ.trace]
    rintro _ ⟨q, hq, rfl⟩
    exact (hJ' q (hsub hq)).1
  · -- the edges
    rintro s w ⟨hw, hwc⟩
    have hw' : w ∈ mirror '' (Z s.opp).trace := (hσ s).trace ▸ hw
    obtain ⟨v, hv, rfl⟩ := hw'
    have hvc : v ∉ Z.contacts := fun h1 => hwc ((hcon' (walk_closed s.opp hv)).2 h1)
    obtain ⟨C, ⟨hC, h1⟩, h2⟩ := h.edge s.opp v ⟨hv, hvc⟩
    refine ⟨C.image mirror, ⟨⟨C, hC, rfl⟩, by rw [(hac hC s).2]; exact mem_image_of_mem mirror h1⟩, ?_⟩
    rintro _ ⟨⟨B, hB, rfl⟩, h3⟩
    dsimp only at h3
    rw [(hac hB s).2] at h3
    exact congrArg (fun C => C.image mirror) (h2 B ⟨hB, M_inj.mem_set_image.1 h3⟩)
  · rintro _ ⟨C, hC, rfl⟩ _ ⟨B, hB, rfl⟩ hCB
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    have e' : q = p := M_inj e
    exact disjoint_left.1 (h.apart C hC B hB (hne hC hCB)) hp (e' ▸ hq)
  · rintro _ ⟨C, hC, rfl⟩
    obtain ⟨⟨f, hf⟩, h1, h2, h3, h4, h5⟩ := h.tiled.1 C hC
    refine ⟨⟨_, strip_M (hoff C hC) hf⟩, hτ.trace ▸ mem_image_of_mem mirror h1, hτ.trace ▸ mem_image_of_mem mirror h2, ?_, ?_, ?_⟩
    · rw [hfirst hC, hlast hC]; exact hτ.mono (hmem _ _).1 (hmem _ _).2 h3
    · show ((X.map mirror).between (mirror C.enter) (mirror C.leave)).trace ⊆ _
      rw [(hτ.between_trace ⟨h1, h2, h3.le⟩).1, (closeC C).1]
      exact image_mono h4
    · show _ ⊆ ((X.map mirror).between (mirror C.enter) (mirror C.leave)).trace
      rw [(hτ.between_trace ⟨h1, h2, h3.le⟩).1, (closeC C).2]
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
    show τ r ∈ Ioo ((C.image mirror).first (X.map mirror)) ((C.image mirror).last (X.map mirror))
    rw [hfirst hC, hlast hC]
    exact ⟨hτ.mono (hmem _ _).1 hr0 hr'.1, hτ.mono hr0 (hmem _ _).2 hr'.2⟩
  · rw [(hσ s).trace, hτ.trace]; exact image_mono (h.back s.opp).1
  · rw [(hσ s).trace]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [(hσ s).precedes hx hy, hτ.precedes ((h.back s.opp).1 hy) ((h.back s.opp).1 hx)]
    exact (h.back s.opp).2 x hx y hy
  · rintro _ ⟨C, hC, rfl⟩ _ ⟨B, hB, rfl⟩ hCB
    unfold Chamber.prior
    rw [hlast hC, hfirst hB, hτ.mono.le_iff_le (hmem _ _).2 (hmem _ _).1, image_enter, image_leave,
      (hσ .left).precedes (hen hB).2 (hle hC).2]
    exact (h.prior C hC B hB (hne hC hCB)).trans (h.order _ (hen hB) _ (hle hC))
  · rw [hcon]
    rintro _ ⟨z, hz, rfl⟩
    rw [hτ.visits (hcX hz)]; exact h.once z hz
  · rintro w ⟨hw, hwc⟩
    rw [hτ.trace] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    have hvc : v ∉ Z.contacts := fun h1 => hwc ((hcon' (hXcl hv)).2 h1)
    have hint : ∀ {C}, C ∈ G → ((X.map mirror).times (mirror v) ⊆ (C.image mirror).interval (X.map mirror) ↔ X.times v ⊆ C.interval X) := fun {C} hC => by
      unfold Chamber.interval
      rw [hfirst hC, hlast hC, hτ.times hv]
      constructor
      · intro h1 t ht
        have h2 := h1 (mem_image_of_mem τ ht)
        exact ⟨(hτ.mono.le_iff_le (hmem _ _).1 ht.1).1 h2.1, (hτ.mono.le_iff_le ht.1 (hmem _ _).2).1 h2.2⟩
      · rintro h1 _ ⟨t, ht, rfl⟩
        exact ⟨hτ.mono.monotoneOn (hmem _ _).1 ht.1 (h1 ht).1, hτ.mono.monotoneOn ht.1 (hmem _ _).2 (h1 ht).2⟩
    obtain ⟨C, ⟨hC, h1, h2⟩, h3⟩ := h.inside v ⟨hv, hvc⟩
    refine ⟨C.image mirror, ⟨⟨C, hC, rfl⟩, by rw [(closeC C).1]; exact mem_image_of_mem mirror h1, (hint hC).2 h2⟩, ?_⟩
    rintro _ ⟨⟨B, hB, rfl⟩, h4, h5⟩
    dsimp only at h4 h5
    rw [(closeC B).1] at h4
    exact congrArg (fun C => C.image mirror) (h3 B ⟨hB, M_inj.mem_set_image.1 h4, (hint hB).1 h5⟩)
  · rintro _ ⟨C, hC, rfl⟩
    obtain ⟨-, -, h3, f, hf, hfb⟩ := h.fit hC
    refine ⟨(hcon' (hcc (hen hC))).2 (hen hC), (hcon' (hcc (hle hC))).2 (hle hC), fun s =>
      ((hσ s).precedes (contact_on s.opp (hle hC)) (contact_on s.opp (hen hC))).2 (h3 s.opp), _, strip_M (hoff C hC) hf, fun s => ?_⟩
    rw [(hac hC s).2, ← hfb s.opp]
    show (mirror ∘ f ∘ mirror) '' s.physicalRay = mirror '' (f '' s.opp.physicalRay)
    rw [image_comp, image_comp, ray_M]

/-- **The mirrored band.** -/
theorem flip_ordered (hZ : Z.ordered X) (hoff : ∀ C ∈ Z.disks, pole ∉ C.U) :
    (flipB Z).ordered (X.map mirror) ∧ (flipB Z).closed = mirror '' Z.closed ∧ (flipB Z).disks = (fun C => C.image mirror) '' Z.disks ∧
      (flipB Z).contacts = mirror '' Z.contacts ∧ (flipB Z).rim = mirror '' Z.rim := by
  have hm := pre_flip (pre_of_ordered hZ) hoff
  have ht : ∀ s, (flipB Z s).trace = mirror '' (Z s.opp).trace := fun s => N30_2Trace.trace_map _ N3_2.continuous_mirror
  have hr : (flipB Z).rim = mirror '' Z.rim := by
    show (flipB Z .left).trace ∪ (flipB Z .right).trace = _
    rw [ht, ht, ← image_union, union_comm]; rfl
  have hk : (flipB Z).contacts = mirror '' Z.contacts := by
    show (flipB Z .left).trace ∩ (flipB Z .right).trace = _
    rw [ht, ht, ← image_inter M_inj, inter_comm]; rfl
  have hd := disks_eq hm
  have hc : (flipB Z).closed = mirror '' Z.closed := by
    show (flipB Z).occupied ∪ (flipB Z).rim = mirror '' (Z.occupied ∪ Z.rim)
    rw [image_union, hr]
    congr 1
    show (⋃ C ∈ (flipB Z).disks, C.U) = mirror '' ⋃ C ∈ Z.disks, C.U
    rw [hd, image_iUnion₂, biUnion_image]; rfl
  obtain ⟨c1, c2⟩ := N60_4Fin.closed_facts hZ
  refine ⟨ordered_of hm ?_ ?_, hc, hd, hk, hr⟩
  · rw [hc]; exact homM.isClosedMap _ c1
  · rw [hc, show (mirror '' Z.closed)ᶜ = mirror '' Z.closedᶜ from N60_4Fin.image_compl homM _]; exact c2.image _ N3_2.continuous_mirror.continuousOn

end IGBlueprint.Lib.N72_3Fin
