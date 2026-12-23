import IGBlueprint.Lib.N11_4TffGat

/-! # Node 11.4, the middle comparison: the change of charts of two chords with one common part

`Seen d g Φ V`: the chord `d` has gates `g i` with the pictures `Φ i`, and the common part has the picture `V`. For two such chords the change of charts
`φ` extends to the closure of the common part and to the closed gates (`exists_chg`), and so does its inverse. Hence `φ` is injective there and carries the
line into the line, also where both banks of the crossing are seen (`Chg.inj`, `Chg.bd`). An access of the common part is seen by both chords (`Chg.access`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tff
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfg

/-- The common part in the coordinates of the chord. -/
def inn (d : ChordData) (V : Set Sph) : Set Sph := half ∩ d.f ⁻¹' V

/-- The arcs of the gates. -/
def arcs (g : Fin 3 → Gate) : Set Sph := ⋃ i, g i '' transverse

/-- The closed common part and the closed gates. -/
def dom (d : ChordData) (g : Fin 3 → Gate) (V : Set Sph) : Set Sph := closure (inn d V) ∪ ⋃ i, g i '' withRails

/-- The common part and the open gates. -/
def ins (d : ChordData) (g : Fin 3 → Gate) (V : Set Sph) : Set Sph := inn d V ∪ ⋃ i, g i '' rect

/-- A chord with its gates and the common part, seen in the picture. -/
structure Seen (d : ChordData) (g : Fin 3 → Gate) (Φ : Fin 3 → ℂ → Sph) (V : Set Sph) : Prop where
  good : d.good
  gt : ∀ i, Gt (g i)
  pic : ∀ i, EqOn (d.f ∘ g i) (Φ i) withRails
  sub : V ⊆ d.region
  nhd : ∀ q ∈ closure (inn d V), q ∉ arcs g → inn d V ∈ 𝓝[half] q

theorem chart_cont {d : ChordData} (h : d.good) : ContinuousOn d.f (closure half) := h.2.1.2
theorem chart_inj {d : ChordData} (h : d.good) : InjOn d.f half := h.2.1.1.2.2.1.injOn
theorem chart_mem {d : ChordData} {q : Sph} (h : q ∈ half) : d.f q ∈ d.region := ⟨q, h, rfl⟩

theorem inv_eq {f : SphereMap} (hi : InjOn f half) {x : Sph} (hx : x ∈ half) : InverseOn f half (f x) = x := by
  have h : InverseOn f half (f x) ∈ half ∧ f (InverseOn f half (f x)) = f x :=
    Classical.epsilon_spec (p := fun y => y ∈ half ∧ f y = f x) ⟨x, hx, rfl⟩
  exact hi h.1 hx h.2

variable {d d₀ d₁ : ChordData} {g g₀ g₁ : Fin 3 → Gate} {Φ : Fin 3 → ℂ → Sph} {V : Set Sph} {φ : SphereMap}

theorem inn_half : inn d V ⊆ half := inter_subset_left

namespace Seen

theorem ins_dom : ins d g V ⊆ dom d g V :=
  union_subset_union subset_closure (iUnion_mono fun _ => image_mono rect_sub)

theorem dom_cl (S : Seen d g Φ V) : dom d g V ⊆ closure half :=
  union_subset (closure_mono inn_half) (iUnion_subset fun i => (S.gt i).cl.image_subset)

theorem ins_half (S : Seen d g Φ V) : ins d g V ⊆ half :=
  union_subset inn_half (iUnion_subset fun i => (S.gt i).maps.image_subset)

theorem gate_dom (i : Fin 3) {z : ℂ} (hz : z ∈ withRails) : g i z ∈ dom d g V := Or.inr (mem_iUnion.2 ⟨i, z, hz, rfl⟩)

theorem gate_ins (i : Fin 3) {z : ℂ} (hz : z ∈ rect) : g i z ∈ ins d g V := Or.inr (mem_iUnion.2 ⟨i, z, hz, rfl⟩)

theorem dom_half (S : Seen d g Φ V) {q : Sph} (hq : q ∈ dom d g V) (h : q ∈ half) : q ∈ ins d g V := by
  have key : ∀ i, ∀ z ∈ withRails, g i z = q → q ∈ ins d g V := fun i z hz e => by
    subst e; exact gate_ins i ((S.gt i).mem_rect hz h)
  rcases hq with hq | hq
  · by_cases k : q ∈ arcs g
    · obtain ⟨i, z, hz, e⟩ := mem_iUnion.1 k
      exact key i z (trans_sub hz) e
    · exact Or.inl (mem_of_mem_nhdsWithin h (S.nhd q hq k))
  · obtain ⟨i, z, hz, e⟩ := mem_iUnion.1 hq
    exact key i z hz e

/-- The inner points are dense. -/
theorem dom_ins (S : Seen d g Φ V) : dom d g V ⊆ closure (ins d g V) := by
  refine union_subset (closure_mono subset_union_left) (iUnion_subset fun i => ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact (((S.gt i).cont z hz).mono rect_sub).mem_closure (rails_cl hz) fun w hw => gate_ins i hw

/-- The points near the closed common part and near the gates go to `Ω`. -/
theorem near (S : Seen d g Φ V) {Ω : Set Sph} (hV : V ⊆ Ω) (hΦ : ∀ i, Φ i '' rect ⊆ Ω) {q : Sph} (hq : q ∈ dom d g V) :
    ∀ᶠ z in 𝓝[half] q, d.f z ∈ Ω := by
  have key : ∀ i, ∀ z ∈ withRails, g i z = q → ∀ᶠ z in 𝓝[half] q, d.f z ∈ Ω := fun i z hz e => by
    subst e
    filter_upwards [(S.gt i).cover' hz] with p hp
    obtain ⟨w, hw, rfl⟩ := hp
    have e : d.f (g i w) = Φ i w := S.pic i (rect_sub hw)
    rw [e]; exact hΦ i ⟨w, hw, rfl⟩
  rcases hq with hq | hq
  · by_cases k : q ∈ arcs g
    · obtain ⟨i, z, hz, e⟩ := mem_iUnion.1 k
      exact key i z (trans_sub hz) e
    · filter_upwards [S.nhd q hq k] with p hp using hV hp.2
  · obtain ⟨i, z, hz, e⟩ := mem_iUnion.1 hq
    exact key i z hz e

end Seen

/-- The change of charts from `d₁` to `d₀`. -/
structure Chg (d₀ d₁ : ChordData) (g₁ : Fin 3 → Gate) (V : Set Sph) (φ : SphereMap) : Prop where
  cont : ContinuousOn φ (dom d₁ g₁ V)
  eq : EqOn (d₀.f ∘ φ) d₁.f (dom d₁ g₁ V)
  maps : MapsTo φ (ins d₁ g₁ V) half
  cl : MapsTo φ (dom d₁ g₁ V) (closure half)
  diff : ∀ z, pt z ∈ ins d₁ g₁ V → DifferentiableAt ℂ (localCoord φ) z

/-- **The change of charts**, up to the line. -/
theorem exists_chg (S : Seen d₁ g₁ Φ V) (h₀ : d₀.good) (hV : V ⊆ d₀.region) (hΦ : ∀ i, Φ i '' rect ⊆ d₀.region) :
    ∃ φ, Chg d₀ d₁ g₁ V φ := by
  have hgd : ∀ z, pt z ∈ half ∩ d₁.f ⁻¹' d₀.region → DifferentiableAt ℂ (localCoord d₁.f) z := by
    intro z hz
    exact S.good.2.1.1.2.2.2.2 z hz.1 (half_fin (h₀.2.2 hz.2))
  obtain ⟨φ, hc, he, hm, hmS, hdf⟩ := chart_change h₀.2.1 h₀.2.2 (chart_cont S.good) hgd S.dom_cl fun q hq => S.near hV hΦ hq
  have hint : ins d₁ g₁ V ⊆ half ∩ d₁.f ⁻¹' d₀.region := fun q hq => by
    have hh := S.ins_half hq
    refine ⟨hh, ?_⟩
    have h := S.near hV hΦ (Seen.ins_dom hq)
    rw [half_open.nhdsWithin_eq hh] at h
    exact h.self_of_nhds
  exact ⟨φ, hc.mono subset_union_left, he.mono subset_union_left, hm.mono_left hint, hmS, fun z hz => hdf z (hint hz)⟩

namespace Chg

theorem img (F : Chg d₀ d₁ g₁ V φ) (S₀ : Seen d₀ g₀ Φ V) (S₁ : Seen d₁ g₁ Φ V) : φ '' inn d₁ V = inn d₀ V := by
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨F.maps (Or.inl hp), ?_⟩
    have := F.eq (Seen.ins_dom (Or.inl hp))
    show (d₀.f ∘ φ) p ∈ V
    rw [this]; exact hp.2
  · obtain ⟨p, hp, e⟩ := S₁.sub hq.2
    have hpi : p ∈ inn d₁ V := ⟨hp, show d₁.f p ∈ V from e ▸ hq.2⟩
    exact ⟨p, hpi, chart_inj S₀.good (F.maps (Or.inl hpi)) hq.1 ((F.eq (Seen.ins_dom (Or.inl hpi))).trans e)⟩

theorem gate (F : Chg d₀ d₁ g₁ V φ) (S₀ : Seen d₀ g₀ Φ V) (S₁ : Seen d₁ g₁ Φ V) (i : Fin 3) : EqOn (φ ∘ g₁ i) (g₀ i) withRails := by
  have h : EqOn (φ ∘ g₁ i) (g₀ i) rect := fun z hz => by
    refine chart_inj S₀.good (F.maps (Seen.gate_ins i hz)) ((S₀.gt i).maps hz) ?_
    exact (F.eq (Seen.gate_dom i (rect_sub hz))).trans ((S₁.pic i (rect_sub hz)).trans (S₀.pic i (rect_sub hz)).symm)
  exact h.of_subset_closure (F.cont.comp (S₁.gt i).cont fun z hz => Seen.gate_dom i hz) (S₀.gt i).cont rect_sub rails_cl

theorem dom_dom (F : Chg d₀ d₁ g₁ V φ) (S₀ : Seen d₀ g₀ Φ V) (S₁ : Seen d₁ g₁ Φ V) : MapsTo φ (dom d₁ g₁ V) (dom d₀ g₀ V) := by
  rintro q (hq | hq)
  · refine Or.inl ?_
    rw [← F.img S₀ S₁]
    exact (F.cont.mono subset_union_left).image_closure ⟨q, hq, rfl⟩
  · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hq
    have e : φ (g₁ i z) = g₀ i z := F.gate S₀ S₁ i hz
    rw [e]; exact Seen.gate_dom i hz

/-- The change of charts has an inverse, up to the line. -/
theorem back (F : Chg d₀ d₁ g₁ V φ) (S₀ : Seen d₀ g₀ Φ V) (S₁ : Seen d₁ g₁ Φ V) :
    ∃ ψ, Chg d₁ d₀ g₀ V ψ ∧ EqOn (ψ ∘ φ) id (dom d₁ g₁ V) := by
  obtain ⟨ψ, G⟩ := exists_chg S₀ S₁.good S₁.sub fun i => by
    rintro _ ⟨z, hz, rfl⟩
    exact (S₁.pic i (rect_sub hz)) ▸ chart_mem ((S₁.gt i).maps hz)
  refine ⟨ψ, G, ?_⟩
  have h : EqOn (ψ ∘ φ) id (ins d₁ g₁ V) := fun q hq => by
    have hd := F.dom_dom S₀ S₁ (Seen.ins_dom hq)
    exact chart_inj S₁.good (G.maps (S₀.dom_half hd (F.maps hq))) (S₁.ins_half hq) ((G.eq hd).trans (F.eq (Seen.ins_dom hq)))
  exact h.of_subset_closure (G.cont.comp F.cont (F.dom_dom S₀ S₁)) continuousOn_id Seen.ins_dom S₁.dom_ins

/-- **The change of charts is injective**, also on the line. -/
theorem inj (F : Chg d₀ d₁ g₁ V φ) (S₀ : Seen d₀ g₀ Φ V) (S₁ : Seen d₁ g₁ Φ V) : InjOn φ (dom d₁ g₁ V) := by
  obtain ⟨ψ, -, h⟩ := F.back S₀ S₁
  intro p hp q hq e
  rw [← show ψ (φ p) = p from h hp, e, show ψ (φ q) = q from h hq]

/-- It carries the line into the line. -/
theorem bd (F : Chg d₀ d₁ g₁ V φ) (S₀ : Seen d₀ g₀ Φ V) (S₁ : Seen d₁ g₁ Φ V) {q : Sph} (hq : q ∈ dom d₁ g₁ V) (h : q ∉ half) : φ q ∉ half := by
  obtain ⟨ψ, G, e⟩ := F.back S₀ S₁
  intro k
  exact h (show id q ∈ half from e hq ▸ G.maps (S₀.dom_half (F.dom_dom S₀ S₁ hq) k))

/-- **An access of the inner part is seen by both chords.** -/
theorem access (F : Chg d₀ d₁ g₁ V φ) (h₀ : d₀.good) (S₁ : Seen d₁ g₁ Φ V) {T : Set Sph} (hT : T ⊆ ins d₁ g₁ V) {q : Sph}
    (hq : q ∈ closure T) (hd : q ∈ dom d₁ g₁ V) :
    ∃ l : Filter Sph, NeBot l ∧ l ≤ 𝓟 (d₁.f '' T) ∧ Tendsto id l (𝓝 (d₁.f q)) ∧ Tendsto (InverseOn d₀.f half) l (𝓝 (φ q)) ∧
      Tendsto (InverseOn d₁.f half) l (𝓝 q) := by
  have hTd : T ⊆ dom d₁ g₁ V := hT.trans Seen.ins_dom
  have h1 : NeBot (𝓝[T] q) := mem_closure_iff_nhdsWithin_neBot.1 hq
  refine ⟨map d₁.f (𝓝[T] q), inferInstance, ?_, ?_, ?_, ?_⟩
  · exact le_principal_iff.2 (image_mem_map self_mem_nhdsWithin)
  · exact tendsto_map'_iff.2 ((chart_cont S₁.good q (S₁.dom_cl hd)).mono (hTd.trans S₁.dom_cl))
  · refine tendsto_map'_iff.2 (((F.cont q hd).mono hTd).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with p hp
    show φ p = InverseOn d₀.f half (d₁.f p)
    rw [← show d₀.f (φ p) = d₁.f p from F.eq (hTd hp), inv_eq (chart_inj h₀) (F.maps (hT hp))]
  · refine tendsto_map'_iff.2 ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (inv_eq (chart_inj S₁.good) (S₁.ins_half (hT hp))).symm

end Chg

end IGBlueprint.Lib.N11_4Tff
