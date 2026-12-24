import IGBlueprint.Lib.N11_4TgcReg

/-! # A chord and its alternative off the two ends (node 11.4)

`mid_same`: off a closed set `C` in the levels `6L` of the two ends the two regions agree, and a point which both charts see, and which does not lie in the common part `K₀` of the lane
near the first end, is seen on the same side: it is on one flank only, by `Strip.apart`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Tgm IGBlueprint.Lib.N11_4F

local notation "I" => unitInterval

variable {J₀ J₁ : Junction} {x x₀ : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {s α β r τ σ : Side → ℝ}

theorem off_half {S : Set Sph} : half \ S = (halfᶜ ∪ S)ᶜ := by ext p; simp

theorem trace_flk (J₀ : Junction) (x : MidChord) (t : Side) : (x.c t).trace = flk J₀ x t '' I := by
  ext p; rw [trace_path J₀]; exact Iff.rfl

theorem mid_same (E : MidChord.Ends J₀ J₁) (hfar : J₀.FarArc .redraw) (ok₀ : x₀.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx₀ : HalfFlanks x₀)
    (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) (T : ∀ t, Times J₀ J₁ x t (s t) (α t) (β t) (r t) (τ t) (σ t))
    {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {R : MidRec → Curve} (C : TrimCompleted J₀ J₁ .redraw phys x₀ R x)
    (G : TrimGateAt J₀ J₁ .redraw phys W x) {a : ChordData} (A : TrimRegionAt J₀ J₁ .redraw phys a x) {Sl : Set Sph}
    (S : Strip a J₀.e (J₁.e.turn (pt 0)) (N11_4Tgm.win J₀ x.D₀ 6) (N11_4Tgm.win J₁ x.D₁ 6) Sl (base₀ J₀ J₁ x₀ (R (trim J₀ J₁ .redraw x)) x) (base₁ J₀ J₁ x₀ x) (flk J₀ x) s α β r)
    (l : a.launch = x.d.launch) (hP : x.P.trace ∩ closure half ⊆ N11_4Tgm.win J₀ x.D₀ 6) :
    ∃ C : Set Sph, IsClosed C ∧ C ⊆ N11_4Tgm.win J₀ x.D₀ 6 ∪ N11_4Tgm.win J₁ x.D₁ 6 ∧ a.region \ C = x.d.region \ C ∧
      ∀ (s₀ s' : Side) (u v : ℝ), u ∈ s₀.ray → v ∈ s'.ray → a.f (realPt u) ∉ C → a.f (realPt u) ∉ low₀ (base₀ J₀ J₁ x₀ (R (trim J₀ J₁ .redraw x)) x) (flk J₀ x) s α →
        x.d.f (realPt v) = a.f (realPt u) → s₀ = s' := by
  have hL₀ := E.ok₀.pos
  have hL₁ := E.ok₁.pos
  have fs := fin_side
  set Rx := R (trim J₀ J₁ .redraw x) with hRx
  have cP : IsCompact (x.P.trace ∩ closure half) := (N4_1.isCompact_trace _).inter_right isClosed_closure
  obtain ⟨c, c5, c6, hc⟩ := in_cap hL₀ (S.comp₀.union cP) (union_subset S.A₀V hP)
  obtain ⟨b, b5, b6, hb⟩ := in_cap hL₁ (isCompact_iUnion S.comp₁) (iUnion_subset S.A₁V)
  set V := capV J₀ x.D₀ c ∪ capV J₁ x.D₁ b with hV
  have clV : IsClosed V := (capV_closed _ _ _).union (capV_closed _ _ _)
  have v0 : N11_4Tgm.win J₀ x.D₀ 5 ⊆ V := (win_mono hL₀ c5).trans ((win_cap _ _ _).trans subset_union_left)
  have v1 : N11_4Tgm.win J₁ x.D₁ 5 ⊆ V := (win_mono hL₁ b5).trans ((win_cap _ _ _).trans subset_union_right)
  have NA : endsA J₀ J₁ x₀ Rx x ⊆ V := union_subset ((subset_union_left.trans hc).trans subset_union_left) (hb.trans subset_union_right)
  have ND : endsD J₀ x s r ⊆ V := by
    refine union_subset ((subset_union_right.trans hc).trans subset_union_left) (iUnion_subset fun t => union_subset ?_ ?_)
    · rintro _ ⟨v, hv, rfl⟩; exact v0 (low_win E ok hx T hv)
    · rintro _ ⟨v, hv, rfl⟩; exact v1 (high_win E ok hx T hv)
  have pc : ∀ t {u v : ℝ}, 0 ≤ u → v ≤ 1 → IsClosed (flk J₀ x t '' Icc u v) := fun t u v h h' =>
    (isCompact_Icc.image_of_continuousOn ((flk_cont J₀ x t).mono (Icc_subset_Icc h h'))).isClosed
  have clR : IsClosed (core J₀ x s r) := half_closed'.union (isClosed_iUnion_of_finite fun t => pc t (T t).s0 (T t).r1)
  have clA : IsClosed (endsA J₀ J₁ x₀ Rx x) := S.comp₀.isClosed.union (isCompact_iUnion S.comp₁).isClosed
  have clD : IsClosed (endsD J₀ x s r) := cP.isClosed.union (isClosed_iUnion_of_finite fun t => (pc t le_rfl (T t).low₀.sI.2).union (pc t (T t).rI.1 le_rfl))
  have wR : halfᶜ ⊆ core J₀ x s r := subset_union_left
  have cV : IsPreconnected (half \ V) := off_conn _ _ _ _ _ _
  -- the two regions as components
  have eA : half \ (base₀ J₀ J₁ x₀ Rx x ∪ ⋃ t, (flk J₀ x t '' Icc (s t) (r t) ∪ base₁ J₀ J₁ x₀ x t)) = (core J₀ x s r ∪ endsA J₀ J₁ x₀ Rx x)ᶜ := by
    rw [off_half]; congr 1
    unfold core endsA
    rw [iUnion_union_distrib]
    ext p; simp only [mem_union]; tauto
  have eD : half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace) = (core J₀ x s r ∪ endsD J₀ x s r)ᶜ := by
    have hI : ∀ t, flk J₀ x t '' I = flk J₀ x t '' Icc (s t) (r t) ∪ (flk J₀ x t '' Icc 0 (s t) ∪ flk J₀ x t '' Icc (r t) 1) := fun t => by
      have h1 : s t ≤ r t := ((T t).sα.trans ((T t).αβ.trans (T t).βr)).le
      rw [show I = Icc (0 : ℝ) 1 from rfl, img_split (T t).s0 (h1.trans (T t).r1), img_split h1 (T t).r1]
      ext p; simp only [mem_union]; tauto
    ext p
    unfold core endsD
    rw [iUnion_congr fun t => (trace_flk J₀ x t).trans (hI t), iUnion_union_distrib]
    constructor
    · rintro ⟨h1, h2⟩ ((k | k) | (k | k))
      exacts [k h1, h2 (Or.inl (Or.inl k)), h2 (Or.inr k.1), h2 (Or.inl (Or.inr k))]
    · intro h
      have hh : p ∈ half := by by_contra k; exact h (Or.inl (Or.inl k))
      refine ⟨hh, ?_⟩
      rintro ((k | k) | k)
      exacts [h (Or.inl (Or.inr k)), h (Or.inr (Or.inr k)), h (Or.inr (Or.inl ⟨k, subset_closure hh⟩))]
  obtain ⟨zA, hzA, eA'⟩ := S.region
  obtain ⟨zD, hzD, eD'⟩ := ok.region
  rw [eA] at eA'
  rw [eD] at eD'
  have good : ∀ {a : ChordData}, a.good → IsOpen a.region ∧ IsPreconnected a.region := fun h => ⟨h.2.1.1.2.1.1, h.2.1.1.2.1.2.isPreconnected⟩
  obtain ⟨q, qA, qD, qV⟩ := common_point E ok G A (l ▸ S.A₀V (S.SlA S.launch)) c6 b6
  have sA : Disjoint a.region (core J₀ x s r ∪ endsA J₀ J₁ x₀ Rx x) := disjoint_left.2 fun p hp => connectedComponentIn_subset _ _ (eA'.subset hp)
  have sD : Disjoint x.d.region (core J₀ x s r ∪ endsD J₀ x s r) := disjoint_left.2 fun p hp => connectedComponentIn_subset _ _ (eD'.subset hp)
  have AD : a.region \ V ⊆ x.d.region := comp_move (clR.union clA) clR clD clV wR subset_union_left ND cV (link_D E ok hx T hfar ok₀ hx₀ hP NA)
    (good S.good).1 (good S.good).2 sA ⟨zD, eD'⟩ qA qD qV
  have DA : x.d.region \ V ⊆ a.region := comp_move (clR.union clD) clR clA clV wR subset_union_left NA cV (link_A E ok hx T hfar ok₀ hx₀ C S.A₀V v0 v1)
    (good ok.good).1 (good ok.good).2 sD ⟨zA, eA'⟩ qD qA qV
  refine ⟨V, clV, union_subset_union (cap_win hL₀ c6) (cap_win hL₁ b6), Subset.antisymm (fun p hp => ⟨AD hp, hp.2⟩) fun p hp => ⟨DA hp, hp.2⟩, ?_⟩
  -- the sides
  intro s₀ s' u v hu hv hz hK e
  set z := a.f (realPt u) with hzdef
  have h1 : z ∈ flk J₀ x (departSide J₀.e s₀) '' Icc (α (departSide J₀.e s₀)) (r (departSide J₀.e s₀)) ∪ base₁ J₀ J₁ x₀ x (departSide J₀.e s₀) := by
    have := ((S.chord (e₁ := J₁.e) rfl).banks s₀ ⟨realPt u, ⟨u, hu, rfl⟩, rfl⟩).resolve_left hK
    rwa [S.side_eq] at this
  have h2 : z ∈ flk J₀ x (departSide J₀.e s') '' Icc (α (departSide J₀.e s')) (r (departSide J₀.e s')) ∪ base₁ J₀ J₁ x₀ x (departSide J₀.e s') := by
    have h3 : z ∈ (x.c (departSide J₀.e s')).trace ∪ x.P.trace := ok.banks s' ⟨realPt v, ⟨v, hv, rfl⟩, e⟩
    have hcl : z ∈ closure half := e ▸ image_cl' ok.good (N7_3Fin.realPt_mem v)
    rcases h3 with h3 | h3
    swap
    · exact absurd (ND (Or.inl ⟨h3, hcl⟩)) hz
    rw [trace_flk J₀] at h3
    obtain ⟨w, hw, ew⟩ := h3
    set t := departSide J₀.e s'
    refine Or.inl ⟨w, ⟨le_of_not_gt fun k => ?_, le_of_not_gt fun k => ?_⟩, ew⟩
    · rcases le_total w (s t) with k' | k'
      · exact hz (ew ▸ v0 (low_win E ok hx T ⟨hw.1, k'⟩))
      · exact hK (Or.inl (Or.inr (mem_iUnion.2 ⟨t, w, ⟨k', k.le⟩, ew⟩)))
    · exact hz (ew ▸ v1 (high_win E ok hx T ⟨k.le, hw.2⟩))
  by_contra ne
  have hg : z = J₁.e.turn (pt 0) := by
    have hl : ∀ q, q ∈ flk J₀ x .left '' Icc (α .left) (r .left) ∪ base₁ J₀ J₁ x₀ x .left → q ∈ flk J₀ x .right '' Icc (α .right) (r .right) ∪ base₁ J₀ J₁ x₀ x .right →
      q = J₁.e.turn (pt 0) := fun q h h' => S.apart ⟨h, h'⟩
    cases s₀ <;> cases s' <;> cases h : J₀.e <;> rw [h] at h1 h2 <;> first | exact absurd rfl ne | exact hl _ h1 h2 | exact hl _ h2 h1
  exact hz (NA (Or.inr (mem_iUnion.2 ⟨.left, hg ▸ S.gA .left⟩)))

end IGBlueprint.Lib.N11_4Tgc
