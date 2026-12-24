import IGBlueprint.Lib.N11_4TfrCro
import IGBlueprint.Lib.N11_4TffLev
import IGBlueprint.Lib.N1_1LiftChart

/-! # Node 11.4, the middle comparison: `RailStep`

The third gate lies in the domain of the chord (`gate_region`: the box lies between the flanks, the chord meets it, and the path does not reach the window).
So the facts about one chord are those of `Cfg` (`cfg_of`), and `railStep` follows for all shapes. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfr
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

variable {J₀ J₁ : Junction} {κ : Shape} {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

theorem dil_back (e : End) (h : ℝ) (q : Sph) : dilation (Real.exp (e.sign * h)) (dilation (Real.exp (-(e.sign * h))) q) = q := by
  have := N11_4Rdn.zm_dil e (-h) q
  simpa [N11_4Rdn.zm] using this

/-- The window is an upper part of the levels which the path does not reach. -/
theorem window_low (hJ : J₁.OK) (D : ℝ) : window J₁ D ⊆ J₁.e.near (D - 13 * J₁.L) := subset_closure.trans (N11_4Tff.window_cl hJ D)

/-- **A connected set in the window, off the flanks, which meets the domain lies in it.** -/
theorem in_region (E : MidChord.Ends J₀ J₁) (hκ : J₀.allows κ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) {A : Set Sph} (hA : IsPreconnected A)
    (hs : A ⊆ (half \ ⋃ t, (x.c t).trace) ∩ window J₁ x.D₁) {q : Sph} (hq : q ∈ A) (hr : q ∈ x.d.region) : A ⊆ x.d.region := by
  obtain ⟨z, hz, e⟩ := ok.region
  rw [e] at hr ⊢
  rw [connectedComponentIn_eq hr]
  refine hA.subset_connectedComponentIn hq fun p hp => ⟨(hs hp).1.1, fun k => k.elim (hs hp).1.2 fun k => ?_⟩
  exact N11_4Tff.path_off E hκ ok k (subset_closure (hs hp).1.1) (window_low E.ok₁ _ (hs hp).2)

/-- **The third gate lies in the domain of the chord.** -/
theorem gate_region (E : MidChord.Ends J₀ J₁) (hκ : J₀.allows κ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) {G : Gate} (F : FarGate J₀ J₁ κ x G) :
    G '' rect ⊆ x.d.region := by
  obtain ⟨_, ⟨u, hu, rfl⟩, hb⟩ := ok.meets₁
  have h1 : x.d.f u ∈ x.d.region := ⟨u, hu, rfl⟩
  have h2 := F.seat ⟨_, hb, dil_back J₁.e _ (x.d.f u)⟩
  have h3 := in_region E hκ ok isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) h2 h1
  have hs : G '' rect ⊆ (half \ ⋃ t, (x.c t).trace) ∩ window J₁ x.D₁ := fun p hp => ⟨F.inside hp, F.level (image_mono rect_sub hp)⟩
  exact in_region E hκ ok (rect_conv.isPreconnected.image _ (F.cont.mono rect_sub)) hs ⟨_, mid_lo.1, rfl⟩
    (h3 (mem_connectedComponentIn (hs ⟨_, mid_lo.1, rfl⟩)))

/-- **The facts at one chord.** -/
theorem cfg_of (E : MidChord.Ends J₀ J₁) (hκ : J₀.allows κ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) {N : ℕ} {B : ℝ}
    {alt : (ℝ × ℝ) × Key → ChordData} {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {g₀ : MidChord → Fin 2 → Gate}
    {g₁ : (ℝ × ℝ) × Key → Fin 2 → Gate} (A : FirstAtF J₀ J₁ κ alt phys g₀ g₁ x N B) {G : Gate} (F : FarGate J₀ J₁ κ x G) :
    Cfg x.d.region (alt (trim J₀ J₁ κ x)).region (alt (trim J₀ J₁ κ x)).f (phys (x.key J₀ J₁ κ)) (g₁ (trim J₀ J₁ κ x)) G
      (⋃ t, (x.c t).trace) (hull J₁ κ x.D₁) (window J₁ x.D₁) := by
  obtain ⟨U, V, eU, eV, hUV, -⟩ := A.part
  have hx : Extended x.d.f half x.d.region := ok.good.2.1
  have hxh : x.d.region ⊆ half := ok.good.2.2
  have RS : x.d.region ⊆ half \ ⋃ t, (x.c t).trace := by
    obtain ⟨z, -, e⟩ := ok.region
    intro p hp
    rw [e] at hp
    have := connectedComponentIn_subset _ _ hp
    exact ⟨this.1, fun k => this.2 (Or.inl k)⟩
  have hgoal : J₁.e.turn (pt 0) ∈ hull J₁ κ x.D₁ := N11_4Tff.end_hull J₁ κ x.D₁
  refine
    { Ro := by
        have := chart_open hx hxh Subset.rfl N17_2Far.isOpen_half
        rwa [hx.1.2.2.1.image_eq] at this
      Rc := by
        have h0 : IsPreconnected half := (convex_halfSpace_im_gt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
        have h := h0.image _ (hx.2.mono subset_closure)
        exact h
      RS := RS
      Gc := F.cont
      Gi := F.inj
      Gin := fun w hw => gate_region E hκ ok F ⟨w, hw, rfl⟩
      Grail := fun w hw h => by
        obtain ⟨t, ht⟩ := F.rails w hw
        exact (RS h).2 (mem_iUnion.2 ⟨t, trim_flank_sub J₀ J₁ κ x t ht⟩)
      GW := fun w hw => F.level ⟨w, hw, rfl⟩
      GH := fun w hw => disjoint_left.1 F.off ⟨w, hw, rfl⟩
      away := fun i w hw => disjoint_left.1 (A.away i) ⟨w, hw, rfl⟩
      Hc := N11_4Tff.hull_closed E.ok₁ κ x.D₁
      closes := F.closes.mono_left subset_closure
      cap := F.cap
      far := ?_
      hf := A.good₁.2.1
      hR' := A.good₁.2.2
      gc := fun i => (A.gates₁ i).cont
      gi := fun i => (A.gates₁ i).inj
      gm := fun i => (A.gates₁ i).maps
      gr := fun i z hz => by
        obtain ⟨s, y, hy, e, -⟩ := (A.gates₁ i).rails z hz
        exact ⟨s, y, hy, e⟩
      gd := fun i j hij => ?_
      place := A.place₁
      pU := fun i w hw => ?_
      pV := fun i w hw => ?_
      same := A.same
      near := A.near₁
      tip := ?_
      goal := ?_ }
  · have : (𝓝[half] pole).NeBot := mem_closure_iff_nhdsWithin_neBot.1 N1_1.pole_mem_closure_half
    have h1 : Tendsto x.d.f (𝓝[half] pole) (𝓝 (J₁.e.turn (pt 0))) := by
      have := (hx.2 pole N1_1.pole_mem_closure_half).mono subset_closure
      rwa [ContinuousWithinAt, show x.d.f pole = J₁.e.turn (pt 0) from ok.goal] at this
    obtain ⟨w, h2, h3⟩ := (A.far₀.and (h1 ((N10_9Fin.isOpen_near J₁.e (x.D₁ + 8 * J₁.L)).mem_nhds (N11_4Rfl.end_near _ _)))).exists
    exact ⟨_, Or.inl (subset_closure h3), h2⟩
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact A.disj₁
    · exact A.disj₁.symm
    · exact absurd rfl hij
  · have := (hUV i w hw).1
    rwa [eU] at this
  · have := (hUV i w hw).2
    rwa [eV] at this
  · have h1 : (alt (trim J₀ J₁ κ x)).f (pt 0) = x.P.finish := A.start₁.trans ok.tip
    intro k
    rw [h1] at k
    have h2 : x.P.finish ∈ closure half := by
      rw [← ok.tip]
      exact ((hx.2 _ zero_mem_closure_half).mono subset_closure).mem_closure zero_mem_closure_half fun u hu => hxh (hx.1.2.2.1.mapsTo hu)
    exact N11_4Tff.path_off E hκ ok ⟨1, N11_3Fin.I1, rfl⟩ h2 (N11_4Tff.window_cl E.ok₁ _ k)
  · rw [show (alt (trim J₀ J₁ κ x)).f pole = J₁.e.turn (pt 0) from A.goal₁]
    exact hgoal

/-- **The third gate lifts to the alternative chart, and its three gates cut off one common part**, for all shapes. -/
theorem railStep_all (κ : Shape) : RailStep κ := by
  intro J₀ J₁ E a₀ _ r₀ r₁ _ _ ρ _ N₀ B₀ N B alt phys g₀ g₁ G x ok _ A F
  have C := cfg_of E a₀ ok A F
  exact ⟨C.lift, fun γ h => C.cross h⟩

/-- **`RailStep` at the redrawing shape.** -/
theorem railStep : RailStep .redraw := railStep_all .redraw

end IGBlueprint.Lib.N11_4Tfr
