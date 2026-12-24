import IGBlueprint.Lib.N11_4TffCmp
import IGBlueprint.Lib.N11_4TffPic
import IGBlueprint.Lib.N11_4TffLev
import IGBlueprint.Lib.N11_4TfaLev
import IGBlueprint.Lib.N11_4TchLft

/-! # Node 11.4, the middle comparison with the corrected third gate (copy of `N11_4TffSit`): the two chords and the picture

`Sit`: the hypotheses of `FrameStep` at one chord. `Sit.pic`: the picture of `N11_4TffPic`. `Sit.seen₁`: the alternative chord sees the common part. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4TfaF
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4Tff

/-- The arcs of the gates, in the half plane and in the picture. -/
theorem arcs_iff {d : ChordData} (hd : d.good) (hg : d.goal ∉ d.region) {g : Fin 3 → Gate} {Φ : Fin 3 → ℂ → Sph} (gt : ∀ i, Gt (g i))
    (pic : ∀ i, EqOn (d.f ∘ g i) (Φ i) withRails) {p : Sph} (hp : p ∈ half) : p ∈ arcs g ↔ d.f p ∈ three Φ := by
  constructor
  · intro h
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨i, z, hz, (pic i (trans_sub hz)).symm⟩
  · intro h
    obtain ⟨i, z, hz, e⟩ := mem_iUnion.1 h
    have e' : d.f (g i z) = d.f p := (pic i (trans_sub hz)).trans e
    have h1 : g i z ∈ half := by_contra fun k =>
      N11_4Tch.bdry_off hd hg ((gt i).cl (trans_sub hz)) k (e' ▸ chart_mem hp)
    exact mem_iUnion.2 ⟨i, z, hz, chart_inj hd h1 hp e'⟩

/-- A chord sees the part of its domain which the gates cut off. -/
theorem seen_of {d : ChordData} (hd : d.good) (hg : d.goal ∉ d.region) {g : Fin 3 → Gate} {Φ : Fin 3 → ℂ → Sph} (gt : ∀ i, Gt (g i))
    (pic : ∀ i, EqOn (d.f ∘ g i) (Φ i) withRails) {b' : Sph} (hb : b' ∈ half \ arcs g) :
    inn d (part d.region Φ (d.f b')) = connectedComponentIn (half \ arcs g) b' ∧ Seen d g Φ (part d.region Φ (d.f b')) := by
  have h := comp_pull hd (Z := three Φ) (W := arcs g) (fun p hp => arcs_iff hd hg gt pic hp) hb
  refine ⟨h, hd, gt, pic, (connectedComponentIn_subset _ _).trans sdiff_subset, fun q hq hq' => ?_⟩
  have h' : inn d (part d.region Φ (d.f b')) = connectedComponentIn (half \ arcs g) b' := h
  rw [h'] at hq ⊢
  exact comp_nhds (isClosed_iUnion_of_finite fun i => (gt i).closed_trans) hq hq'

/-- The hypotheses of `FrameStep` at one chord. -/
structure Sit (J₀ J₁ : Junction) (κ : Shape) (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ) (N : ℕ) (B : ℝ)
    (alt : (ℝ × ℝ) × Key → ChordData) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (g₀ : MidChord → Fin 2 → Gate)
    (g₁ : (ℝ × ℝ) × Key → Fin 2 → Gate) (G : (ℝ × ℝ) × Key × Key → ℂ → Sph) (γ : (ℝ × ℝ) × Key → Gate) (x : MidChord) : Prop where
  E : MidChord.Ends J₀ J₁
  a₀ : J₀.allows κ
  a₁ : J₁.allows κ
  ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀
  first : FirstAtF J₀ J₁ κ alt phys g₀ g₁ x N B
  far : N11_4Tfa.FarGateW J₀ J₁ κ x (G (x.key J₀ J₁ κ))
  lift : Lifts (alt (trim J₀ J₁ κ x)).f (G (x.key J₀ J₁ κ)) (γ (trim J₀ J₁ κ x))
  cross : Cross3 (trio (g₁ (trim J₀ J₁ κ x)) (γ (trim J₀ J₁ κ x)))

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

theorem gate_of {g : Fin 3 → Gate} (C : Cross3 g) (i : Fin 3) : Gt (g i) :=
  ⟨C.cont i, C.inj i, C.maps i, fun z hz => by obtain ⟨-, y, -, e⟩ := C.rails i z hz; exact ⟨y, e⟩⟩

theorem trio_cast {α : Type*} (g : Fin 2 → α) (a : α) (i : Fin 2) : trio g a i.castSucc = g i := by fin_cases i <;> rfl

theorem gt_rails {g : Gate} {d : ChordData} (h : Rails g d) : Gt g :=
  ⟨h.cont, h.inj, h.maps, fun z hz => by obtain ⟨-, y, -, e, -⟩ := h.rails z hz; exact ⟨y, e⟩⟩

theorem fin3 {p : Fin 3 → Prop} (h : ∀ i : Fin 2, p i.castSucc) (h2 : p 2) : ∀ i, p i := by
  intro i; fin_cases i
  · exact h 0
  · exact h 1
  · exact h2

namespace Sit

variable (H : Sit J₀ J₁ κ r₀ r₁ ρ N₀ B₀ N B alt phys g₀ g₁ G γ x)
include H

theorem gt₁ (i : Fin 3) : Gt (g' i) := gate_of H.cross i

theorem place₁ : ∀ i, EqOn ((d₁).f ∘ g' i) (Φ₁ i) withRails :=
  fin3 (fun i => by rw [trio_cast, trio_cast]; exact H.first.place₁ i) H.lift.eq

theorem goal₀ : x.d.goal ∉ half := by rw [H.ok.goal]; exact end_off _
theorem goal₁ : (d₁).goal ∉ half := by rw [H.first.goal₁]; exact end_off _

theorem goal₀' : x.d.goal ∉ x.d.region := fun h => H.goal₀ (H.ok.good.2.2 h)
theorem goal₁' : (d₁).goal ∉ (d₁).region := fun h => H.goal₁ (H.first.good₁.2.2 h)

theorem comp_sub : x.d.region ⊆ half \ (Fl ∪ x.P.trace) := by
  obtain ⟨z, -, e⟩ := H.ok.region
  rw [e]; exact connectedComponentIn_subset _ _

theorem to_region {S : Set Sph} (hS : IsPreconnected S) (hs : S ⊆ half \ (Fl ∪ x.P.trace)) {q : Sph} (hq : q ∈ S) (hq' : q ∈ x.d.region) :
    S ⊆ x.d.region := by
  obtain ⟨z, -, e⟩ := H.ok.region
  rw [e] at hq' ⊢
  rw [connectedComponentIn_eq hq']
  exact hS.subset_connectedComponentIn hq hs

theorem wi_off {q : Sph} (hq : q ∈ closure half) (h : q ∈ Wi) : q ∉ x.P.trace := fun k =>
  path_off H.E H.a₀ H.ok k hq (window_cl H.E.ok₁ _ (subset_closure h))

/-- The tip is not near the window. -/
theorem tip_off : x.d.launch ∉ closure Wi := fun h => by
  have h1 : x.d.launch ∈ closure half := by
    have h2 := (chart_cont H.ok.good).image_closure ⟨pt 0, zero_mem_closure_half, rfl⟩
    exact closure_mono H.ok.good.2.2 h2
  refine path_off H.E H.a₀ H.ok ?_ h1 (window_cl H.E.ok₁ _ h)
  rw [H.ok.tip]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- **The third gate lies in the domain of the chord.** -/
theorem far_in : G (x.key J₀ J₁ κ) '' rect ⊆ x.d.region := by
  set K := connectedComponentIn ((half \ ⋃ t, (x.c t).trace) ∩ window J₁ x.D₁) (G (x.key J₀ J₁ κ) ⟨-2, 1/2⟩) with hK
  have hKs : K ⊆ (half \ Fl) ∩ Wi := connectedComponentIn_subset _ _
  obtain ⟨p, ⟨w, hw, e⟩, hp⟩ := H.ok.meets₁
  have h1 : x.d.f w ∈ K := by
    refine H.far.seat ⟨⟨p, hp, ?_⟩, chart_mem hw⟩
    rw [← e]
    show dilation (Real.exp (J₁.e.sign * x.height₁ J₁ κ)) (dilation (Real.exp (-(J₁.e.sign * x.height₁ J₁ κ))) (x.d.f w)) = x.d.f w
    have h := N8_1Fin.dil_cancel (Real.exp_pos (J₁.e.sign * x.height₁ J₁ κ)).ne' (x.d.f w)
    rwa [← Real.exp_neg] at h
  have h2 : K ⊆ x.d.region := H.to_region isPreconnected_connectedComponentIn
    (fun q hq => ⟨(hKs hq).1.1, fun k => k.elim (hKs hq).1.2 (H.wi_off (subset_closure (hKs hq).1.1) (hKs hq).2)⟩) h1 (chart_mem hw)
  have h3 : G (x.key J₀ J₁ κ) ⟨-2, 1/2⟩ ∈ K := by
    refine mem_connectedComponentIn (by_contra fun k => ?_)
    rw [hK, connectedComponentIn_eq_empty k] at h1
    exact h1
  refine H.to_region (re_conv.isPreconnected.image _ (H.far.cont.mono rect_sub)) ?_ ⟨_, mid_near.1, rfl⟩ (h2 h3)
  intro q hq
  have h4 := H.far.inside hq
  exact ⟨h4.1, fun k => k.elim h4.2 (H.wi_off (subset_closure h4.1) (H.far.level (image_mono rect_sub hq)))⟩

theorem rect₀ : ∀ i, Φ₁ i '' rect ⊆ x.d.region := fin3 (fun i => by
  rw [trio_cast]
  rintro _ ⟨z, hz, rfl⟩
  exact (H.first.place₀ i (rect_sub hz)) ▸ chart_mem ((H.first.gates₀ i).maps hz)) H.far_in

theorem base_half : g' 0 ⟨-2, 1/2⟩ ∈ half \ arcs g' :=
  connectedComponentIn_subset _ _ ((H.cross.left 0 _ mid_near.1).2 mid_near.2)

theorem base_eq : (d₁).f (g' 0 ⟨-2, 1/2⟩) = bb := H.place₁ 0 (rect_sub mid_near.1)

/-- **The picture of the two chords.** -/
theorem pic : Pic x.d.region (d₁).region Fl Hu Wi Φ₁ bb where
  o₀ := region_open H.ok.good
  c₀ := region_conn H.ok.good
  o₁ := region_open H.first.good₁
  off := fun q hq => ⟨(H.comp_sub hq).1, fun k => (H.comp_sub hq).2 (Or.inl k)⟩
  r₀ := H.rect₀
  rim := fun z hz => by
    obtain ⟨t, ht⟩ := H.far.rails z hz
    exact mem_iUnion.2 ⟨t, trim_flank_sub J₀ J₁ κ x t ht⟩
  cont := fun i => ((chart_cont H.first.good₁).comp (H.gt₁ i).cont (H.gt₁ i).cl).congr fun z hz => (H.place₁ i hz).symm
  op := open_img rect_open (H.far.cont.mono rect_sub) (H.far.inj.mono rect_sub) fun z hz => half_fin (H.far.inside ⟨z, hz, rfl⟩).1
  inj := H.far.inj
  hcl := hull_closed H.E.ok₁ κ _
  away := fun i => by rw [trio_cast]; exact H.first.away i
  lev := H.far.level
  offH := H.far.off
  closes := H.far.closes
  cap := H.far.cap
  same := by
    have e : ∀ Ω : Set Sph, wide Ω Hu Φ₁ bb = connectedComponentIn (Ω \ firstCut J₀ J₁ κ phys x) bb := fun Ω => by
      unfold wide firstCut two
      simp only [trio_cast]
    rw [e, e]; exact H.first.same
  base := by
    refine ⟨H.rect₀ 0 ⟨_, mid_near.1, rfl⟩, fun k => H.base_half.2 ?_⟩
    rw [arcs_iff H.first.good₁ H.goal₁' H.gt₁ H.place₁ H.base_half.1, H.base_eq]
    exact k
  low := fun k => disjoint_left.1 (H.first.away 0) ⟨_, rect_sub mid_near.1, rfl⟩ k

/-- **The alternative chord sees the common part**, and the core is a chart of it. -/
theorem seen₁ : inn d₁ (part x.d.region Φ₁ bb) = commOf g' ∧ Seen d₁ g' Φ₁ (part x.d.region Φ₁ bb) := by
  have h := seen_of H.first.good₁ H.goal₁' H.gt₁ H.place₁ H.base_half
  rw [H.base_eq, H.pic.same_part] at h
  exact h

theorem nea_part : Φ₁ 2 '' nea ⊆ part x.d.region Φ₁ bb := by
  rintro _ ⟨z, hz, rfl⟩
  have h := (H.cross.left 2 z hz.1).2 hz.2
  rw [← H.seen₁.1] at h
  exact (H.place₁ 2 (rect_sub hz.1)) ▸ h.2

theorem goal_hull : x.d.goal ∈ Hu := by rw [H.ok.goal]; exact end_hull _ _ _

end Sit

end IGBlueprint.Lib.N11_4TfaF
