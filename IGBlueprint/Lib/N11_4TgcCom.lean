import IGBlueprint.Lib.N11_4TgcCap
import IGBlueprint.Lib.N11_4Tgj
import IGBlueprint.Lib.N11_4TfrSid
import IGBlueprint.Lib.N11_4TffLev

/-! # A common point of a chord and its alternative off the two ends (node 11.4)

The common first part of the two regions comes near the tip, and it cannot stay near the first end: else it would be a whole part of the region between the gates, which reaches the goal. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Tgm

variable {J₀ J₁ : Junction} {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- A part which stays away from `H` is a part without the cut `H`. -/
theorem part_whole {D T H K : Set Sph} (hD : IsOpen D) (hT : IsClosed T) (hH : IsClosed H) (hK : IsClosed K) (hKH : Disjoint K H) {z : Sph} (hz : z ∈ D \ (T ∪ H))
    (h : connectedComponentIn (D \ (T ∪ H)) z ⊆ K) : connectedComponentIn (D \ T) z ⊆ K := by
  have : LocallyConnectedSpace Sph := inferInstance
  set W := connectedComponentIn (D \ (T ∪ H)) z with hW
  have oW : IsOpen W := (hD.sdiff (hT.union hH)).connectedComponentIn
  have cW : IsPreconnected W := isPreconnected_connectedComponentIn
  have zW : z ∈ W := mem_connectedComponentIn hz
  have cG : IsPreconnected (connectedComponentIn (D \ T) z) := isPreconnected_connectedComponentIn
  have zG : z ∈ connectedComponentIn (D \ T) z := mem_connectedComponentIn ⟨hz.1, fun k => hz.2 (Or.inl k)⟩
  refine Subset.trans (fun p hp => ?_) h
  by_contra hpW
  have back : ∀ q ∈ connectedComponentIn (D \ T) z, q ∈ closure W → q ∈ W := fun q hq k => by
    have hq' := connectedComponentIn_subset _ _ hq
    have c1 : IsPreconnected (insert q W) := cW.subset_closure (subset_insert _ _) (insert_subset k subset_closure)
    have off : q ∈ D \ (T ∪ H) := ⟨hq'.1, fun k' => k'.elim hq'.2 (disjoint_left.1 hKH (hK.closure_subset_iff.2 h k))⟩
    exact c1.subset_connectedComponentIn (Or.inr zW) (insert_subset off (connectedComponentIn_subset _ _)) (mem_insert _ _)
  obtain ⟨q, -, hq1, hq2⟩ := cG W (closure W)ᶜ oW isClosed_closure.isOpen_compl (fun q hq => by
    by_cases k : q ∈ closure W
    · exact Or.inl (back q hq k)
    · exact Or.inr k) ⟨z, zG, zW⟩ ⟨p, hp, fun k => hpW (back p hp k)⟩
  exact hq2 (subset_closure hq1)

/-- **The common point.** -/
theorem common_point (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph}
    {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} (G : TrimGateAt J₀ J₁ .redraw phys W x) {a : ChordData} (A : TrimRegionAt J₀ J₁ .redraw phys a x)
    (tip : x.d.launch ∈ N11_4Tgm.win J₀ x.D₀ 6) {c b : ℝ} (hc : c < 6) (hb : b < 6) :
    ∃ q, q ∈ a.region ∧ q ∈ x.d.region ∧ q ∉ capV J₀ x.D₀ c ∪ capV J₁ x.D₁ b := by
  have hL₀ := E.ok₀.pos
  have hL₁ := E.ok₁.pos
  by_contra hno
  push Not at hno
  set P := firstPart J₀ J₁ .redraw phys x with hP
  have PA : P ⊆ a.region := fun q hq => (connectedComponentIn_subset _ _ (A.same.symm.subset hq)).1
  have PD : P ⊆ x.d.region := fun q hq => (connectedComponentIn_subset _ _ hq).1
  have PV : P ⊆ capV J₀ x.D₀ c ∪ capV J₁ x.D₁ b := fun q hq => hno q (PA hq) (PD hq)
  have hd := ok.good
  have cP : IsPreconnected P := isPreconnected_connectedComponentIn
  have dj : Disjoint (N11_4Tgm.win J₀ x.D₀ 6) (N11_4Tgm.win J₁ x.D₁ 6) := win_disj E ok (by norm_num)
  have lim : ∀ {u : Sph}, u ∈ closure half → Tendsto x.d.f (𝓝[half] u) (𝓝 (x.d.f u)) := fun {u} hu =>
    (hd.2.1.2 _ hu).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
  -- near the tip
  obtain ⟨w, hw, hw'⟩ : ∃ w, x.d.f w ∈ P ∧ x.d.f w ∈ N11_4Tgm.win J₀ x.D₀ 6 := by
    have : (𝓝[half] (pt 0)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 zero_mem_closure_half
    exact (G.near₀.and ((lim zero_mem_closure_half).eventually ((win_open J₀ x.D₀ 6).mem_nhds tip))).exists
  have P0 : P ⊆ capV J₀ x.D₀ c := fun q hq => (PV hq).resolve_right fun k => by
    obtain ⟨z, -, h1, h2⟩ := cP _ _ (win_open J₀ x.D₀ 6) (win_open J₁ x.D₁ 6) (PV.trans (union_subset_union (cap_win hL₀ hc) (cap_win hL₁ hb))) ⟨_, hw, hw'⟩
      ⟨q, hq, cap_win hL₁ hb k⟩
    exact disjoint_left.1 dj h1 h2
  have hH : hull J₁ .redraw x.D₁ ⊆ N11_4Tgm.win J₁ x.D₁ 6 := fun q hq => by
    refine N11_4Rdn.near_mono ?_ (N11_4Tgj.hull_near E.ok₁ x.D₁ hq)
    have := deep_le E.ok₁ x.D₁
    linarith
  have hT : IsClosed (⋃ i, phys (x.key J₀ J₁ .redraw) i '' transverse) := isClosed_iUnion_of_finite fun i => N11_4Tfr.arc_closed (G.clear i).cont
  have hbp : basePt J₀ J₁ .redraw phys x ∈ x.d.region \ firstCut J₀ J₁ .redraw phys x := connectedComponentIn_nonempty_iff.1 ⟨_, hw⟩
  have oD : IsOpen x.d.region := hd.2.1.1.2.1.1
  have all := part_whole oD hT (N11_4Tff.hull_closed E.ok₁ .redraw x.D₁) (capV_closed J₀ x.D₀ c)
    (disjoint_left.2 fun q h1 h2 => disjoint_left.1 dj (cap_win hL₀ hc h1) (hH h2)) hbp P0
  obtain ⟨v, hv, hv'⟩ : ∃ v, x.d.f v ∈ capV J₀ x.D₀ c ∧ x.d.f v ∈ N11_4Tgm.win J₁ x.D₁ 6 := by
    have : (𝓝[half] pole).NeBot := mem_closure_iff_nhdsWithin_neBot.1 N11_4Sqo.pole_cl
    have hg : x.d.f pole ∈ N11_4Tgm.win J₁ x.D₁ 6 := by
      rw [show x.d.f pole = J₁.e.turn (pt 0) from ok.goal]; exact N11_4Rfl.end_near _ _
    exact ((G.far₀.mono fun w hw => all hw).and ((lim N11_4Sqo.pole_cl).eventually ((win_open J₁ x.D₁ 6).mem_nhds hg))).exists
  exact disjoint_left.1 dj (cap_win hL₀ hc hv) hv'

end IGBlueprint.Lib.N11_4Tgc
