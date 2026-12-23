import IGBlueprint.Lib.N11_4RdpLoc
import IGBlueprint.Lib.N11_4RdgJoin
import IGBlueprint.Lib.S2_N11_4FrWUse

/-!
# Node 11.4, `DepPart`: the departure of the redrawn chord with room after the rear segments

`body_of_rear`: the proof of `redrawDesign_of_steps` with one more clause, the room of the reversed alternative chord in a tube `T`.
`redraw_room`: the comparison with the alternative chord named and with this room.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Rdp

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg
open IGBlueprint.Lib.N14_1FinTrcRom (beyondU)

/-- What `RearStep` and `IdleStep` say for one junction and a tube `T`. -/
def RearIn (J : Junction) (T : Tube) : Prop := ∀ (P : Set Sph) (r₀ : ℝ) (K₁ U₀ S : Set Sph),
  IsClosed P → halfᶜ ⊆ P → Disjoint P (J.box .free).F.box.area → (∀ c ∈ J.midK J.i, Disjoint P c.trace) →
  FreeDomain J r₀ K₁ U₀ S → S ⊆ J.e.near (-(5 * J.L)) → P ∩ K₁ ⊆ (Win J)ᶜ →
  ∀ (r : Side → ℝ) (ε : ℝ) (N₀ : ℕ) (B₀ : ℝ), ∃ δ : ℝ, 0 < δ ∧
    ∀ x : DepChord, x.OK J .redraw r N₀ B₀ → FlankFacts J P x → KeyFits J K₁ x →
      ∀ (U : Set Sph) (a : ChordData) (b ℓ : Side → ℝ), RedrawDomain J r₀ K₁ U₀ S (x.key J) U →
        RedrawChart J r r₀ K₁ ε (x.key J) U a b ℓ → ∀ u, (J.box .redraw).F.rear u →
          (J.box .redraw).F.segment u ∈ (J.box .redraw).F.K → beyondU T a.reverse (r ∘ Side.opp) δ u

theorem body_of_rear {J : Junction} (hJ : J.OK) (hU : ∃ c, Uses (J.box .redraw).X J.e c) {T : Tube} (rear : RearIn J T)
    (r : Side → ℝ) (hr : ∀ s, -2 < r s) (N₀ : ℕ) (B₀ : ℝ) :
    ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      ∃ (alt : Key → ChordData) (core : Key → SphereMap) (gate : Key → Fin 1 → Gate), Measurable alt ∧
        DesignBody beyondU J .redraw r N₀ B₀ N B δ H alt core gate ∧
        ∀ x : DepChord, x.OK J .redraw r N₀ B₀ → ∀ u, (J.box .redraw).F.rear u →
          (J.box .redraw).F.segment u ∈ (J.box .redraw).F.K → beyondU T (alt (x.key J)).reverse (r ∘ Side.opp) δ u := by
  have P1 := N11_4Rfl.flankStep
  have P2 : BaseStepA := N11_4Rch.baseStep'
  have P3 : ChartStepA := N11_4Rch.chartStepR
  have P4 := measStep
  have P5 := N11_4Rga.gateStepU
  have P6 := markStepU
  have P7 := reverseStepU
  have P8 := frontRoomStepU
  have P9 := N11_4Rus.useStepA
  classical
  obtain ⟨P, hPc, hPh, hPb, hPm, hF⟩ := P1 J hJ hU
  obtain ⟨r₀, K₁, U₀, S, D, hS, hPK, hK⟩ := P2 J hJ hU P hPc hPh hPb hPm
  obtain ⟨ε, hε, hC⟩ := P3 J hJ P r₀ K₁ U₀ S D hS hPb hPK r hr
  obtain ⟨alt, hm, halt⟩ := P4 J hJ r₀ K₁ U₀ S D r ε hε
  obtain ⟨δ₁, H₁, hδ₁, hH₁, hG⟩ := P5 J hJ r₀ K₁ U₀ S D hS r ε
  obtain ⟨δ₂, hδ₂, hM⟩ := P6 J hJ r₀ K₁ U₀ S D r
  obtain ⟨N₃, B₃, δ₃, H₃, hδ₃, hR⟩ := P7 J hJ r₀ K₁ U₀ S D r
  obtain ⟨δ₄, hδ₄, hW⟩ := P8 J hJ r₀ K₁ U₀ S D r
  -- the gate of a key
  let Pr : Key → SphereMap × (Fin 1 → Gate) → Prop := fun k p => ∃ (U : Set Sph) (b ℓ : Side → ℝ),
    RedrawDomain J r₀ K₁ U₀ S k U ∧ RedrawChart J r r₀ K₁ ε k U (alt k) b ℓ ∧
      (∀ N B, (alt k).bounded N B → Partition.validW ⟨alt k, p.1, p.2⟩ N B δ₁) ∧
      Placed J K₁ S ℓ ⟨alt k, p.1, p.2⟩ ∧ |level ((alt k).f (p.2 0 rCenter))| ≤ H₁
  let G : Key → SphereMap × (Fin 1 → Gate) := fun k => if h : ∃ p, Pr k p then h.choose else default
  have hPr : ∀ x : DepChord, x.OK J .redraw r N₀ B₀ → Pr (x.key J) (G (x.key J)) := by
    intro x ok
    have hf := hF r N₀ B₀ x ok
    obtain ⟨hk, U, R⟩ := hK r N₀ B₀ x ok hf
    obtain ⟨a, b, ℓ, C⟩ := hC N₀ B₀ x ok hf hk U R
    obtain ⟨b', ℓ', C'⟩ := halt _ U a b ℓ R C
    obtain ⟨core, gate, h1, h2, h3⟩ := hG _ U _ b' ℓ' R C'
    have h : ∃ p, Pr (x.key J) p := ⟨(core, gate), U, b', ℓ', R, C', h1, h2, h3⟩
    show Pr _ (if h : ∃ p, Pr (x.key J) p then h.choose else default)
    rw [dite_eq_left h]
    exact h.choose_spec
  obtain ⟨δ₅, hδ₅, hrear⟩ := rear P r₀ K₁ U₀ S hPc hPh hPb hPm D hS hPK r ε N₀ B₀
  obtain ⟨δ, hδ, d5, d1, d2, d3, d4⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₅ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ ∧ δ ≤ δ₄ := by
    obtain ⟨δ, hδ, d1, d2, d3, d4⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ ∧ δ ≤ δ₄ :=
      ⟨min δ₁ (min δ₂ (min δ₃ δ₄)), lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ hδ₄)), min_le_left _ _,
          (min_le_right _ _).trans (min_le_left _ _),
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    exact ⟨min δ₅ δ, lt_min hδ₅ hδ, min_le_left _ _, (min_le_right _ _).trans d1, (min_le_right _ _).trans d2,
      (min_le_right _ _).trans d3, (min_le_right _ _).trans d4⟩
  set B := max (|r .left| + |r .right| + 1) B₃ with hB
  have hB0 : 0 < B := lt_max_of_lt_left (by positivity)
  refine ⟨max 2 N₃, B, δ, max H₁ H₃, hB0, hδ, lt_max_of_lt_left hH₁, alt, fun k => (G k).1, fun k => (G k).2, hm,
    fun x ok => ?_, fun x ok u hu hseg => ?_⟩
  swap
  · obtain ⟨U, b, ℓ, R, C, -⟩ := hPr x ok
    have hf := hF r N₀ B₀ x ok
    exact N11_4FrW.shrinks_beyondU _ _ _ _ _ _ (hrear x ok hf (hK r N₀ B₀ x ok hf).1 U _ b ℓ R C u hu hseg) d5
  obtain ⟨U, b, ℓ, R, C, hv, hp, hl⟩ := hPr x ok
  have hf := hF r N₀ B₀ x ok
  have hk := (hK r N₀ B₀ x ok hf).1
  set k := x.key J with hkd
  set Q : Partition 1 := altPart alt (fun k => (G k).1) (fun k => (G k).2) k with hQ
  have hbd := bounded_box C.toBoxChart
  have hv0 := hv _ _ (bounded_mono hbd (le_max_left 2 N₃) (le_max_left _ B₃))
  have hvQ : Partition.validW Q (max 2 N₃) B δ := validW_anti hv0 d1
  have hoff : ∀ q ∈ fitDom Q, (alt k).f q ∈ closure U ∧ (alt k).f q ∉ K₁ := fun q hq =>
    image_off hJ D R C (hp.fit hq)
  have hwin : ∀ q ∈ fitDom Q, (alt k).f q ∈ Win J := fun q hq => off_cut_win D (hoff q hq).2
  obtain ⟨hM1, hM2⟩ := hM U _ b R.sub R.inner C.toBoxChart C.unit
  obtain ⟨E, hE1, hE2, hE3, hE4, hE5⟩ := hR U _ b R.sub R.inner C.toBoxChart
  obtain ⟨u1, u2, u3, u4⟩ := P9 J hJ P r₀ K₁ U₀ S hPb D hS r N₀ B₀ x ok hf hk ε U Q b ℓ R C ⟨_, _, _, hδ, hvQ⟩ hp
  have hreg : (alt k).region ⊆ half := C.good.2.2
  have hcl : ∀ u ∈ closure half, (alt k).f u ∈ closure half := fun u hu =>
    closure_mono (show (alt k).f '' half ⊆ half from hreg) (C.good.2.1.2.image_closure (mem_image_of_mem _ hu))
  refine ⟨⟨hvQ, C.launch, ⟨C.goal, b, fun s => ⟨?_, C.word s⟩, ?_⟩, ?_, ?_, fun h => ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨d2.trans (hM1 s).1, (hM1 s).2.trans (inv_anti₀ hδ d2)⟩
  · intro c hc hs z hz hz' s
    exact (hM2 c hc hs hz hz' s).mono_right fun y hy => lt_of_lt_of_le hy d2
  · exact fun c hc h => beyond_anti (hW U _ b R.sub R.inner C.toBoxChart c hc h) d4
  · exact ⟨E, comparison_anti (comparison_validW_mono hE1 (le_max_right _ _) (le_max_right _ _)) d3,
      bands_mono hE2 (le_max_right _ _), hE3, hE4, hE5⟩
  · exact absurd h (by simp)
  · intro i
    rw [Subsingleton.elim i 0]
    exact hl.trans (le_max_left _ _)
  -- the images of the chart
  · refine ⟨rcut J K₁ k, rcut_closed D k, fun p hp => Or.inl (Or.inl hp), ?_, ?_, u1, u2, fun q hq hK => ?_⟩
    · have h : (alt k).region = U := C.region
      rw [h]
      exact R.comp
    · have h : (alt k).f pole = (J.box .free).F.box.F ⟨r₀, 0⟩ := C.goal.trans D.launch
      rw [h]
      refine Or.inl (Or.inr (D.block ⟨⟨r₀, 0⟩, ⟨⟨le_rfl, ?_⟩, ?_⟩, rfl⟩))
      · exact D.range.2.le.trans (by norm_num)
      · show |(0 : ℝ)| ≤ 8 / 5
        norm_num
    · exact ⟨hk.low _ hK (hoff q hq).2, R.punct _ (hoff q hq).1 (hoff q hq).2⟩
  -- the line
  · intro s y hy hq
    have hyl := mem_seg hy (hp.fit hq)
    obtain ⟨h1, h2, -, h4⟩ := C.shore s y hy hyl
    refine ⟨win_sub hJ h2, fun h => h4 ?_, ?_, ?_, read_box C.toBoxChart (hyl.trans (C.short s).2)⟩
    · rw [depFlank_eq] at h
      exact hk.apart _ _ (hcl _ (N2_9.realPt_mem_closure_half y)) h2 h1 h
    · rwa [show (x.zoomed J .redraw).launch = J.e.turn (pt 0) from ok.launch]
    · rw [show (x.zoomed J .redraw).goal = J.e.turn pole from ok.goal]
      exact fun h => goal_out J.e _ (h ▸ h2)
  -- the goal
  · exact ⟨hp.pole_off, 0, hp.cap, u3⟩
  -- the fronts
  · intro c hc hc0 hch
    refine ⟨fun hfr => ?_, u4 c hc hc0 hch⟩
    have htr : (c.map (alt k).f).trace = (alt k).f '' c.trace := N53_2Fin.trace_map_on (C.good.2.1.2.mono hch)
    have hcS := front_hull hJ D hfr (by
      rw [htr]
      rintro _ ⟨u, hu, rfl⟩
      exact hcl u (hch hu))
    rw [htr] at hcS
    refine hp.holds _ ?_ hch ?_ hcS
    · exact isPreconnected_Icc.image _ (N1_2.continuousOn_run c)
    · rw [← hc0]
      exact ⟨0, by simp, rfl⟩

/-- **The departure of the redrawn chord, with room after the rear segments in the tube `T`.** -/
theorem redraw_room {J : Junction} (hJ : J.OK) (hU : ∃ c, Uses (J.box .redraw).X J.e c) {T : Tube} (rear : RearIn J T)
    (r : Side → ℝ) (hr : ∀ s, -2 < r s) (N₀ : ℕ) (B₀ : ℝ) :
    ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧ N11_4R.boxValid (J.box .redraw).F N H ∧
      ∃ (alt : Key → ChordData) (place : Key → Fin 1 → ℂ → Sph), Measurable alt ∧
        ∀ x : DepChord, x.OK J .redraw r N₀ B₀ →
          ∃ A : Comparison 1, departureW (J.box .redraw).F A r N B δ H ∧
            A.before.d = x.zoomed J .redraw ∧ A.alt.d = alt (x.key J) ∧
            A.alt.d.launch = (J.box .redraw).F.point ∧
            (∀ u, (J.box .redraw).F.rear u → (J.box .redraw).F.segment u ∈ (J.box .redraw).F.K →
              beyondU T A.alt.d.reverse (r ∘ Side.opp) δ u) ∧
            ∀ i, EqOn (A.before.place i) (place (x.key J) i) withRails := by
  obtain ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, hm, hb, hrear⟩ := body_of_rear hJ hU rear r hr N₀ B₀
  obtain ⟨N', B', H', hB', hH', hv, h⟩ := local_of_body hJ (show J.allows .redraw from trivial) hB hδ hH
    (geometry_of_body hJ (show J.allows .redraw from trivial) hb)
  refine ⟨N', B', δ, H', hB', hδ, hH', hv, alt, fun k i z => (alt k).f (gate k i z), hm, fun x ok => ?_⟩
  obtain ⟨A, h1, h2, h3, h4, -, h6⟩ := h x ok
  exact ⟨A, h1, h2, h3, h4, by rw [h3]; exact hrear x ok, h6⟩

end Lib.N11_4Rdp
end IGBlueprint
