import IGBlueprint.Lib.N11_4TfaFsit

/-! # Node 11.4, the middle comparison with the corrected third gate (copy of `N11_4TffFrm`): the gates and the readings of the chord

`φ` is the change of charts from the alternative chord to the chord. The third gate of the chord is `φ ∘ γ` (`Sit.far_rails`), and with it the chord
sees the common part as well (`Sit.seen₀`). Both chords read the same at the accesses of the common part and on the rails (`Sit.read`, `Sit.rails`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4TfaF
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4Tff

/-- The change of charts from the alternative chord to the chord. -/
abbrev Phi (J₀ J₁ : Junction) (κ : Shape) (alt : (ℝ × ℝ) × Key → ChordData) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph)
    (g₁ : (ℝ × ℝ) × Key → Fin 2 → Gate) (G : (ℝ × ℝ) × Key × Key → ℂ → Sph) (γ : (ℝ × ℝ) × Key → Gate) (x : MidChord) (φ : SphereMap) : Prop :=
  Chg x.d (alt (trim J₀ J₁ κ x)) (trio (g₁ (trim J₀ J₁ κ x)) (γ (trim J₀ J₁ κ x)))
    (part x.d.region (trio (phys (x.key J₀ J₁ κ)) (G (x.key J₀ J₁ κ))) (basePt J₀ J₁ κ phys x)) φ

/-- The core of the alternative chord. -/
abbrev Cor (J₀ J₁ : Junction) (κ : Shape) (g₁ : (ℝ × ℝ) × Key → Fin 2 → Gate) (γ : (ℝ × ℝ) × Key → Gate) (x : MidChord) (co : SphereMap) : Prop :=
  StripChart co (commOf (trio (g₁ (trim J₀ J₁ κ x)) (γ (trim J₀ J₁ κ x)))) (pt 0) (co pole)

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

include H

theorem exists_phi : ∃ φ, Chg x.d d₁ g' Va φ :=
  exists_chg H.seen₁.2 H.ok.good ((connectedComponentIn_subset _ _).trans sdiff_subset) H.rect₀

omit H in
theorem gam_dom {z : ℂ} (hz : z ∈ withRails) : γ (trim J₀ J₁ κ x) z ∈ dom d₁ g' Va := Seen.gate_dom (g := g') 2 hz

include F

theorem gam_eq {z : ℂ} (hz : z ∈ withRails) : x.d.f (φ (γ (trim J₀ J₁ κ x) z)) = G (x.key J₀ J₁ κ) z :=
  (F.eq (gam_dom hz)).trans (H.lift.eq hz)

/-- **The third gate of the chord**, off the marks. -/
theorem far_rails : Rails (φ ∘ γ (trim J₀ J₁ κ x)) x.d where
  cont := F.cont.comp H.lift.cont fun z hz => gam_dom hz
  inj := fun z hz w hw e => by
    refine H.far.inj hz hw ?_
    rw [← H.gam_eq F hz, ← H.gam_eq F hw]
    exact congrArg x.d.f e
  maps := fun z hz => F.maps (Seen.gate_ins (g := g') 2 hz)
  rails := fun z hz => by
    have e := H.gam_eq F hz.1
    have hw : G (x.key J₀ J₁ κ) z ∈ Wi := H.far.level ⟨z, hz.1, rfl⟩
    have h1 : φ (γ (trim J₀ J₁ κ x) z) ∉ half := fun k => H.pic.rim_off z hz (show G (x.key J₀ J₁ κ) z ∈ _ from e ▸ chart_mem k)
    have h2 : φ (γ (trim J₀ J₁ κ x) z) ≠ pole := fun k => by
      rw [k] at e
      exact disjoint_left.1 H.far.off ⟨z, hz.1, rfl⟩ (e ▸ H.goal_hull)
    obtain ⟨y, hy⟩ := bdry_real (F.cl (gam_dom hz.1)) h1 h2
    have h3 : y ≠ 0 := by
      rintro rfl
      rw [hy, show realPt 0 = pt 0 by simp [realPt]] at e
      exact H.tip_off (subset_closure (show x.d.f (pt 0) ∈ Wi from e ▸ hw))
    have h4 : y ∉ x.d.w.marks := fun k => by
      refine H.ok.clean₁ y k h3 ?_
      show dilation (Real.exp (-(J₁.e.sign * x.height₁ J₁ κ))) (x.d.f (realPt y)) ∈ J₁.e.near (-(20 * J₁.L))
      rw [N11_4F.near_dil, ← hy, e]
      refine N11_4Rdn.near_mono ?_ hw
      have h5 : x.height₁ J₁ κ ≤ x.D₁ + J₁.L := add_le_add le_rfl (off_le H.E.ok₁ κ)
      have := H.E.ok₁.pos
      linarith
    rcases lt_or_gt_of_ne h3 with k | k
    · exact ⟨.left, y, show 0 < Side.left.sign * y by simp only [Side.sign]; linarith, hy, h4⟩
    · exact ⟨.right, y, show 0 < Side.right.sign * y by simp only [Side.sign]; linarith, hy, h4⟩

theorem gates₀ : ∀ i, Rails (trio (g₀ x) (φ ∘ γ (trim J₀ J₁ κ x)) i) x.d :=
  fin3 (fun i => by rw [trio_cast]; exact H.first.gates₀ i) (H.far_rails F)

theorem place₀ : ∀ i, EqOn (x.d.f ∘ trio (g₀ x) (φ ∘ γ (trim J₀ J₁ κ x)) i) (Φ₁ i) withRails :=
  fin3 (fun i => by rw [trio_cast, trio_cast]; exact H.first.place₀ i) fun _ hz => H.gam_eq F hz

/-- **The chord sees the common part.** -/
theorem seen₀ : inn x.d Va = connectedComponentIn (half \ arcs (trio (g₀ x) (φ ∘ γ (trim J₀ J₁ κ x)))) (g₀ x 0 ⟨-2, 1/2⟩) ∧
    Seen x.d (trio (g₀ x) (φ ∘ γ (trim J₀ J₁ κ x))) Φ₁ Va := by
  have gt : ∀ i, Gt (trio (g₀ x) (φ ∘ γ (trim J₀ J₁ κ x)) i) := fun i => gt_rails (H.gates₀ F i)
  have hh : g₀ x 0 ⟨-2, 1/2⟩ ∈ half := (H.first.gates₀ 0).maps mid_near.1
  have e : x.d.f (g₀ x 0 ⟨-2, 1/2⟩) = bb := H.first.place₀ 0 (rect_sub mid_near.1)
  have hb : g₀ x 0 ⟨-2, 1/2⟩ ∈ half \ arcs (trio (g₀ x) (φ ∘ γ (trim J₀ J₁ κ x))) := by
    refine ⟨hh, fun k => H.pic.base.2 ?_⟩
    rw [arcs_iff H.ok.good H.goal₀' gt (H.place₀ F) hh, e] at k
    exact k
  have h := seen_of H.ok.good H.goal₀' gt (H.place₀ F) hb
  rw [e] at h
  exact h

omit H F in
theorem wide_eq : wide x.d.region Hu Φ₁ bb = firstPart J₀ J₁ κ phys x := by
  unfold wide firstPart firstCut two
  simp only [trio_cast]

/-- **Both chords read the same at an access from the wide part.** -/
theorem read {T : Set Sph} (hT : T ⊆ ins d₁ g' Va) (hw : (d₁).f '' T ⊆ wide x.d.region Hu Φ₁ bb) {q : Sph} (hq : q ∈ closure T)
    (hd : q ∈ dom d₁ g' Va) (hh : q ∉ half) (hu : (d₁).f q ∉ Hu) : x.d.sameReading d₁ (φ q) q := by
  obtain ⟨l, h1, h2, h3, h4, h5⟩ := F.access H.ok.good H.seen₁.2 hT hq hd
  rw [wide_eq] at hw
  exact H.first.reads l (h2.trans (principal_mono.2 hw)) (φ q) ⟨F.cl hd, F.bd (H.seen₀ F).2 H.seen₁.2 hd hh⟩ q ⟨H.seen₁.2.dom_cl hd, hh⟩ _ hu h3 h4 h5

theorem rails : ∀ i, ∀ z ∈ withRails \ rect, x.d.sameReading d₁ (trio (g₀ x) (φ ∘ γ (trim J₀ J₁ κ x)) i z) (g' i z) :=
  fin3 (fun i => by rw [trio_cast, trio_cast]; exact H.first.rails i) fun z hz => by
    have h2 : (d₁).f (γ (trim J₀ J₁ κ x) z) = G (x.key J₀ J₁ κ) z := H.lift.eq hz.1
    refine H.read F (T := g' 2 '' rect) ?_ ?_ ?_ (gam_dom hz.1) ((H.gt₁ 2).rim_off hz) ?_
    · rintro _ ⟨w, hw, rfl⟩; exact Seen.gate_ins 2 hw
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have h3 : (d₁).f (g' 2 w) = Φ₁ 2 w := H.place₁ 2 (rect_sub hw)
      rw [h3]
      exact H.pic.gate_wide H.nea_part ⟨w, hw, rfl⟩
    · exact (((H.gt₁ 2).cont z hz.1).mono rect_sub).mem_closure_image (rails_cl hz.1)
    · rw [h2]; exact disjoint_left.1 H.far.off ⟨z, hz.1, rfl⟩

omit F in
/-- The rails of the alternative chord are off its marks. -/
theorem gates₁ : ∀ i, Rails (g' i) d₁ := fin3 (fun i => by rw [trio_cast]; exact H.first.gates₁ i)
  ⟨H.cross.cont 2, H.cross.inj 2, H.cross.maps 2, fun z hz => by
    obtain ⟨s, y, hy, e⟩ := H.cross.rails 2 z hz
    refine ⟨s, y, hy, e, fun k => ?_⟩
    have h0 : y ≠ 0 := by
      rintro rfl
      have h : 0 < s.sign * (0 : ℝ) := hy
      simp at h
    refine H.first.clean y k h0 ?_
    rw [← e]
    have h2 : (d₁).f (g' 2 z) = G (x.key J₀ J₁ κ) z := H.lift.eq hz.1
    rw [h2]
    exact H.far.level ⟨z, hz.1, rfl⟩⟩

end Sit

end IGBlueprint.Lib.N11_4TfaF
