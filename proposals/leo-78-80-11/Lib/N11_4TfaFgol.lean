import IGBlueprint.Lib.N11_4TfaFprt

/-! # Node 11.4, the middle comparison with the corrected third gate (copy of `N11_4TffGol`): the pole and the boundary

`Sit.cap₀`, `Sit.cap₁`: for both chords the pole lies beyond the third gate. `Sit.boundary`: both chords read the same on the boundary of the common
part. `Sit.short`: the common part sees the flanks only between the cuts. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4TfaF
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4Tff

/-- **The pole lies beyond the third gate**, if the domain near the pole is seen from the first two gates. -/
theorem cap_chord {d : ChordData} (hd : d.good) (hg : d.goal ∉ d.region) {g : Fin 3 → Gate} {Φ : Fin 3 → ℂ → Sph} (gt : ∀ i, Gt (g i))
    (pic : ∀ i, EqOn (d.f ∘ g i) (Φ i) withRails) {b' : Sph} (hb : b' ∈ half \ arcs g)
    (hr : Φ 2 '' rect ⊆ connectedComponentIn (d.region \ two Φ) (d.f b'))
    (hf : ∀ᶠ w in 𝓝[half] pole, d.f w ∈ connectedComponentIn (d.region \ two Φ) (d.f b'))
    (hn : g 2 '' nea ⊆ connectedComponentIn (half \ arcs g) b') (hC : pole ∉ closure (connectedComponentIn (half \ arcs g) b')) :
    pole ∈ connectedComponentIn (closure half \ (g 2 '' transverse)) (g 2 (1 + rCenter)) := by
  have : LocallyConnectedSpace Sph := inferInstance
  set W : Set Sph := ⋃ i : Fin 2, g i.castSucc '' transverse with hW
  have hWa : W ⊆ arcs g := iUnion_subset fun i => subset_iUnion (fun i => g i '' transverse) i.castSucc
  have hiff : ∀ p ∈ half, p ∈ W ↔ d.f p ∈ two Φ := fun p hp => by
    constructor
    · intro h
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨i, z, hz, (pic i.castSucc (trans_sub hz)).symm⟩
    · intro h
      obtain ⟨i, z, hz, e⟩ := mem_iUnion.1 h
      have e' : d.f (g i.castSucc z) = d.f p := (pic i.castSucc (trans_sub hz)).trans e
      have h1 : g i.castSucc z ∈ half := by_contra fun k =>
        N11_4Tch.bdry_off hd hg ((gt i.castSucc).cl (trans_sub hz)) k (e' ▸ chart_mem hp)
      exact mem_iUnion.2 ⟨i, z, hz, chart_inj hd h1 hp e'⟩
  have hK := comp_pull hd (Z := two Φ) (W := W) hiff (b := b') ⟨hb.1, fun k => hb.2 (hWa k)⟩
  have hWc : IsClosed W := isClosed_iUnion_of_finite fun i => (gt i.castSucc).closed_trans
  have hKs : connectedComponentIn (half \ W) b' ⊆ half \ W := connectedComponentIn_subset _ _
  refine cap_of gt (K := connectedComponentIn (half \ W) b') (N11_4Tff.half_open.sdiff hWc).connectedComponentIn isPreconnected_connectedComponentIn
    (fun p hp => (hKs hp).1) (fun i hi => ?_) ?_ ?_ hn hC
  · refine disjoint_left.2 fun p hp k => (hKs hp).2 ?_
    have key : ∀ i : Fin 3, i ≠ 2 → ∃ j : Fin 2, j.castSucc = i := by decide
    obtain ⟨j, rfl⟩ := key i hi
    exact mem_iUnion.2 ⟨j, k⟩
  · rw [← hK]
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(gt 2).maps hz, hr ⟨z, hz, ?_⟩⟩
    exact (pic 2 (rect_sub hz)).symm
  · rw [← hK]
    filter_upwards [hf, self_mem_nhdsWithin] with w hw hw' using ⟨hw', hw⟩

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

omit H F S in
theorem two_eq (Ω : Set Sph) : connectedComponentIn (Ω \ two Φ₁) bb =
    connectedComponentIn (Ω \ ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse) bb := by
  unfold two
  simp only [trio_cast]

include H

theorem cap₁ : pole ∈ connectedComponentIn (closure half \ (g' 2 '' transverse)) (g' 2 (1 + rCenter)) := by
  refine cap_chord H.first.good₁ H.goal₁' H.gt₁ H.place₁ H.base_half ?_ ?_ ?_ fun k => ?_
  · rw [H.base_eq]
    have h := H.pic.gate_wide H.nea_part
    rw [← H.pic.same] at h
    exact h.trans (Pic.wide_first _ _ _ _)
  · rw [H.base_eq, two_eq]; exact H.first.far₁
  · rintro _ ⟨z, hz, rfl⟩
    exact (H.cross.left 2 z hz.1).2 hz.2
  · refine H.cl_hull k ?_
    rw [show (d₁).f pole = (d₁).goal from rfl, H.first.goal₁]; exact end_hull _ _ _

include F

theorem cap₀ : pole ∈ connectedComponentIn (closure half \ (g₀' 2 '' transverse)) (g₀' 2 (1 + rCenter)) := by
  have hh : g₀ x 0 ⟨-2, 1/2⟩ ∈ inn x.d Va := by
    refine ⟨(H.first.gates₀ 0).maps mid_near.1, ?_⟩
    have e : x.d.f (g₀ x 0 ⟨-2, 1/2⟩) = bb := H.first.place₀ 0 (rect_sub mid_near.1)
    show x.d.f (g₀ x 0 ⟨-2, 1/2⟩) ∈ Va
    rw [e]; exact mem_connectedComponentIn H.pic.base
  have e : x.d.f (g₀ x 0 ⟨-2, 1/2⟩) = bb := H.first.place₀ 0 (rect_sub mid_near.1)
  have hs := (H.seen₀ F).1
  refine cap_chord H.ok.good H.goal₀' (fun i => gt_rails (H.gates₀ F i)) (H.place₀ F) (b' := g₀ x 0 ⟨-2, 1/2⟩)
    (connectedComponentIn_subset _ _ (hs ▸ hh)) ?_ ?_ ?_ fun k => ?_
  · rw [e]; exact (H.pic.gate_wide H.nea_part).trans (Pic.wide_first _ _ _ _)
  · rw [e, two_eq]; exact H.first.far₀
  · rw [← hs]
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(H.gates₀ F 2).maps hz.1, ?_⟩
    have e2 : x.d.f (g₀' 2 z) = Φ₁ 2 z := H.place₀ F 2 (rect_sub hz.1)
    show x.d.f (g₀' 2 z) ∈ Va
    rw [e2]; exact H.nea_part ⟨z, hz, rfl⟩
  · rw [← hs] at k
    have h := ((chart_cont H.ok.good).mono (closure_mono (inn_half (d := x.d) (V := Va)))).image_closure ⟨_, k, rfl⟩
    exact disjoint_left.1 H.pic.off_hull (closure_mono (image_subset_iff.2 fun p hp => hp.2) h) H.goal_hull

include S

/-- **Both chords read the same on the boundary of the common part.** -/
theorem boundary {z : Sph} (hz : z ∈ closure half \ half) (hw : (φ ∘ co) z ∉ arcs g₀') : x.d.sameReading d₁ ((φ ∘ co) z) (co z) := by
  have hq : co z ∈ closure (commOf g') := core_cl S ▸ mem_image_of_mem co hz.1
  refine H.read F (T := commOf g') ?_ ?_ hq (H.cl_dom hq) (fun k => hz.2 ?_) (H.cl_hull hq)
  · rw [← H.seen₁.1]; exact subset_union_left
  · rw [← H.seen₁.1]
    exact (image_subset_iff.2 fun p hp => hp.2 : (d₁).f '' inn d₁ Va ⊆ Va).trans H.pic.part_wide
  · have h1 : co z ∉ arcs g' := fun k' => by
      obtain ⟨i, w, hw', e⟩ := mem_iUnion.1 k'
      refine hw (mem_iUnion.2 ⟨i, w, hw', ?_⟩)
      show g₀' i w = φ (co z)
      rw [← e]; exact (H.gate_eq F i (trans_sub hw')).symm
    rw [← H.seen₁.1] at hq
    have h2 : co z ∈ inn d₁ Va := mem_of_mem_nhdsWithin k (H.seen₁.2.nhd _ hq h1)
    rw [H.seen₁.1, ← core_img S] at h2
    obtain ⟨w, hw', e⟩ := h2
    exact S.2 (subset_closure hw') hz.1 e ▸ hw'

omit F

/-- **The common part sees the flanks only between the cuts.** -/
theorem short (t : Side) : ((d₁).f ∘ co) '' closure half ∩ (x.c t).trace ⊆ ((trim J₀ J₁ κ x).2.1 t).trace := by
  rintro _ ⟨⟨z, hz, rfl⟩, ht⟩
  have hq : co z ∈ closure (commOf g') := core_cl S ▸ mem_image_of_mem co hz
  have h1 : (d₁).f (co z) ∈ closure (connectedComponentIn (x.d.region \ ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse) bb) := by
    rw [← two_eq]
    exact closure_mono (H.pic.part_wide.trans (Pic.wide_first _ _ _ _)) (H.cl_part hq)
  exact (H.first.short₀ t ⟨h1, ht⟩).resolve_right fun k => H.cl_hull hq (H.far.late t k)

end Sit

end IGBlueprint.Lib.N11_4TfaF
