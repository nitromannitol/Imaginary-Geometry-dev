import IGBlueprint.Lib.N11_4TfaFfrm

/-! # Node 11.4, the middle comparison with the corrected third gate (copy of `N11_4TffPrt`): the two partitions

The core of the chord is `φ ∘ core`. `Sit.part₀`, `Sit.part₁`: both partitions are good; `Sit.enc₀`, `Sit.enc₁`: they enclose the start;
`Sit.cap₀`, `Sit.cap₁`: the pole lies beyond the third gate for both. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4TfaF
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4Tff

variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {N : ℕ} {B : ℝ}
  {alt : (ℝ × ℝ) × Key → ChordData} {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {g₀ : MidChord → Fin 2 → Gate}
  {g₁ : (ℝ × ℝ) × Key → Fin 2 → Gate} {G : (ℝ × ℝ) × Key × Key → ℂ → Sph} {γ : (ℝ × ℝ) × Key → Gate} {x : MidChord}

local notation "d₁" => alt (trim J₀ J₁ κ x)
local notation "Φ₁" => trio (phys (MidChord.key J₀ J₁ κ x)) (G (MidChord.key J₀ J₁ κ x))
local notation "g'" => trio (g₁ (trim J₀ J₁ κ x)) (γ (trim J₀ J₁ κ x))
local notation "Fl" => iUnion fun t => Curve.trace (MidChord.c x t)
local notation "Hu" => hull J₁ κ (MidChord.D₁ x)
local notation "Wi" => window J₁ (MidChord.D₁ x)
local notation "bb" => basePt J₀ J₁ κ phys x
local notation "Va" => part (ChordData.region (MidChord.d x)) Φ₁ bb

namespace Sit

variable {φ : SphereMap} (H : Sit J₀ J₁ κ r₀ r₁ ρ N₀ B₀ N B alt phys g₀ g₁ G γ x) (F : Phi J₀ J₁ κ alt phys g₁ G γ x φ)
  {co : SphereMap} (S : Cor J₀ J₁ κ g₁ γ x co)

local notation "g₀'" => trio (g₀ x) (φ ∘ γ (trim J₀ J₁ κ x))

section core
variable {g : Fin 3 → Gate}

/-- The image of a core. -/
theorem core_img {C : Set Sph} {a b : Sph} (S : StripChart co C a b) : co '' half = C := S.1.1.1.2.2.1.image_eq

theorem core_cl {C : Set Sph} {a b : Sph} (S : StripChart co C a b) : co '' closure half = closure C := by
  refine Subset.antisymm ?_ ?_
  · rw [← core_img S]; exact S.1.1.2.image_closure
  · refine closure_minimal ?_ (isClosed_closure.isCompact.image_of_continuousOn S.1.1.2).isClosed
    rw [← core_img S]; exact image_mono subset_closure

end core

include H

omit F S in
theorem cl_dom : closure (commOf g') ⊆ dom d₁ g' Va := by rw [← H.seen₁.1]; exact subset_union_left

omit F S in
/-- The picture of the closed common part. -/
theorem cl_part {q : Sph} (hq : q ∈ closure (commOf g')) : (d₁).f q ∈ closure Va := by
  rw [← H.seen₁.1] at hq
  have h := ((chart_cont H.first.good₁).mono (closure_mono (inn_half (d := d₁) (V := Va)))).image_closure ⟨q, hq, rfl⟩
  exact closure_mono (image_subset_iff.2 fun p hp => hp.2) h

omit F S in
/-- The closed common part does not see the hull. -/
theorem cl_hull {q : Sph} (hq : q ∈ closure (commOf g')) : (d₁).f q ∉ Hu := disjoint_left.1 H.pic.off_hull (H.cl_part hq)

include F

theorem phi_zero : φ (pt 0) = pt 0 := by
  have hd := H.cl_dom H.cross.zero
  exact H.first.tip₀ _ (F.cl hd) ((F.eq hd).trans H.first.start₁)

theorem img : φ '' commOf g' = inn x.d Va := by rw [← H.seen₁.1]; exact F.img (H.seen₀ F).2 H.seen₁.2

theorem gate_eq (i : Fin 3) {z : ℂ} (hz : z ∈ withRails) : φ (g' i z) = g₀' i z := F.gate (H.seen₀ F).2 H.seen₁.2 i hz

theorem inj : InjOn φ (dom d₁ g' Va) := F.inj (H.seen₀ F).2 H.seen₁.2

include S

omit F in
theorem core_dom : MapsTo co (closure half) (dom d₁ g' Va) := fun _ hz => H.cl_dom (core_cl S ▸ mem_image_of_mem co hz)

theorem core₀_img : (φ ∘ co) '' half = inn x.d Va := by rw [image_comp, core_img S, H.img F]

theorem core₀_cl : (φ ∘ co) '' closure half = closure (inn x.d Va) := by
  have hc : ContinuousOn (φ ∘ co) (closure half) := F.cont.comp S.1.1.2 (H.core_dom S)
  refine Subset.antisymm ?_ ?_
  · rw [← H.core₀_img F S]; exact hc.image_closure
  · refine closure_minimal ?_ (isClosed_closure.isCompact.image_of_continuousOn hc).isClosed
    rw [← H.core₀_img F S]; exact image_mono subset_closure

/-- **The core of the chord.** -/
theorem strip₀ : StripChart (φ ∘ co) (inn x.d Va) (pt 0) ((φ ∘ co) pole) := by
  have hbij := S.1.1.1.2.2.1
  have hi : InjOn (φ ∘ co) (closure half) := (H.inj F).comp S.2 (H.core_dom S)
  have hcom : commOf g' ⊆ ins d₁ g' Va := by rw [← H.seen₁.1]; exact subset_union_left
  have hhalf : ∀ q ∈ half, co q ∈ half := fun q hq => H.seen₁.2.ins_half (hcom (hbij.mapsTo hq))
  have ho : IsOpen (inn x.d Va) := by
    rw [(H.seen₀ F).1]
    exact (N11_4Tff.half_open.sdiff (isClosed_iUnion_of_finite fun i => ((H.seen₀ F).2.gt i).closed_trans)).connectedComponentIn
  have hcn : IsConnected (inn x.d Va) := by
    rw [← H.core₀_img F S]
    exact S.1.1.1.1.2.image _ ((F.cont.comp S.1.1.2 (H.core_dom S)).mono subset_closure)
  refine ⟨⟨⟨⟨S.1.1.1.1, ⟨ho, hcn⟩, ?_, ?_, ?_⟩, ?_⟩, ?_, rfl⟩, hi⟩
  · rw [← H.core₀_img F S]; exact (hi.mono subset_closure).bijOn_image
  · exact (F.cont.comp S.1.1.2 (H.core_dom S)).mono subset_closure
  · intro z hz _
    have hcp : co (pt z) ≠ pole := half_fin (hhalf _ hz)
    have h1 := S.1.1.1.2.2.2.2 z hz hcp
    have e1 : pt (localCoord co z) = co (pt z) := N17_2Chart.pt_value hcp
    have h2 : DifferentiableAt ℂ (localCoord φ) (localCoord co z) := F.diff _ (e1 ▸ hcom (hbij.mapsTo hz))
    refine (h2.comp z h1).congr_of_eventuallyEq ?_
    filter_upwards [(N11_4Tff.half_open.preimage OnePoint.continuous_coe).mem_nhds hz] with y hy
    show value (φ (co (pt y))) = value (φ (pt (value (co (pt y)))))
    rw [N17_2Chart.pt_value (half_fin (hhalf (pt y) hy))]
  · exact F.cont.comp S.1.1.2 (H.core_dom S)
  · show φ (co (pt 0)) = pt 0
    rw [S.1.2.1]; exact H.phi_zero F

/-- **The partition of the chord.** -/
theorem part₀ : PartOK ⟨x.d, φ ∘ co, g₀'⟩ N B where
  good := H.ok.good
  bounded := H.first.bounded₀
  gates := H.gates₀ F
  disj := fun i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    have e' : φ (g' j w) = φ (g' i z) := (H.gate_eq F j hw).trans (e.trans (H.gate_eq F i hz).symm)
    have := H.inj F (Seen.gate_dom (g := g') j hw) (Seen.gate_dom (g := g') i hz) e'
    exact disjoint_left.1 (H.cross.disj i j hij) ⟨z, hz, rfl⟩ ⟨w, hw, this⟩
  strip := by
    show StripChart (φ ∘ co) ((φ ∘ co) '' half) (pt 0) ((φ ∘ co) pole)
    rw [H.core₀_img F S]; exact H.strip₀ F S
  comp := by
    show IsComp (half \ arcs g₀') ((φ ∘ co) '' half)
    rw [H.core₀_img F S]
    refine ⟨_, ?_, (H.seen₀ F).1⟩
    have h : g₀ x 0 ⟨-2, 1/2⟩ ∈ inn x.d Va := ⟨(H.first.gates₀ 0).maps mid_near.1, by
      have e : x.d.f (g₀ x 0 ⟨-2, 1/2⟩) = bb := H.first.place₀ 0 (rect_sub mid_near.1)
      show x.d.f (g₀ x 0 ⟨-2, 1/2⟩) ∈ Va
      rw [e]; exact mem_connectedComponentIn H.pic.base⟩
    rw [(H.seen₀ F).1] at h
    exact connectedComponentIn_subset _ _ h
  left := fun i z hz => by
    show g₀' i z ∈ (φ ∘ co) '' half ↔ z.re < 0
    rw [H.core₀_img F S, ← H.cross.left i z hz, ← H.img F, ← H.gate_eq F i (rect_sub hz)]
    constructor
    · rintro ⟨p, hp, e⟩
      exact H.inj F (H.cl_dom (subset_closure hp)) (Seen.gate_dom (g := g') i (rect_sub hz)) e ▸ hp
    · exact fun h => ⟨_, h, rfl⟩

theorem enc₀ : Enclosed ⟨x.d, φ ∘ co, g₀'⟩ := by
  have e : (φ ∘ co) '' half = inn x.d Va := H.core₀_img F S
  refine enclosed_of (fun q hq hq' => ?_) ?_ ?_
  · change q ∈ closure ((φ ∘ co) '' half) at hq
    show (φ ∘ co) '' half ∈ _
    rw [e] at hq ⊢
    exact (H.seen₀ F).2.nhd q hq hq'
  · show pt 0 ∈ closure ((φ ∘ co) '' half)
    rw [e, ← H.core₀_cl F S]
    exact ⟨pt 0, zero_mem_closure_half, by show φ (co (pt 0)) = pt 0; rw [S.1.2.1]; exact H.phi_zero F⟩
  · show closure ((φ ∘ co) '' half) ⊆ _
    rw [e, ← H.core₀_cl F S]

omit F

/-- **The partition of the alternative chord.** -/
theorem part₁ : PartOK ⟨d₁, co, g'⟩ N B where
  good := H.first.good₁
  bounded := H.first.bounded₁
  gates := H.gates₁
  disj := H.cross.disj
  strip := by
    show StripChart co (co '' half) (pt 0) (co pole)
    rw [core_img S]; exact S
  comp := by
    show IsComp (half \ arcs g') (co '' half)
    rw [core_img S]; exact ⟨_, H.base_half, rfl⟩
  left := fun i z hz => by
    show g' i z ∈ co '' half ↔ z.re < 0
    rw [core_img S]; exact H.cross.left i z hz

theorem enc₁ : Enclosed ⟨d₁, co, g'⟩ := by
  refine enclosed_of (fun q hq hq' => ?_) ?_ ?_
  · change q ∈ closure (co '' half) at hq
    show co '' half ∈ _
    rw [core_img S, ← H.seen₁.1] at hq ⊢
    exact H.seen₁.2.nhd q hq hq'
  · show pt 0 ∈ closure (co '' half)
    rw [core_img S]; exact H.cross.zero
  · show closure (co '' half) ⊆ co '' closure half
    rw [core_img S, core_cl S]

end Sit

end IGBlueprint.Lib.N11_4TfaF
