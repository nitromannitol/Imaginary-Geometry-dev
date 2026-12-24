import IGBlueprint.Lib.N11_4WlkJoin
import IGBlueprint.Lib.N11_4RdpDes

/-!
# Node 11.4, `CompareStep`: the design of a walk with the alternative chord named

`Design1`: the text of `N11_4Wlk.DesignOn` for one chord. `design_named`: the proof of `N11_4Wlk.designOn_of_steps` with one more clause, the room
of the reversed alternative chord after the rear segments, for the chords in `Y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint.Lib.N11_4Sdp.Rr

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg
open IGBlueprint.Lib.N11_4Wlk
open IGBlueprint.Lib.N14_1FinTrcRom (beyondU)

/-- What `DesignOn` asks for one chord. -/
def Design1 (J : Junction) (r : Side → ℝ) (N : ℕ) (B δ H : ℝ) (alt : Key → ChordData) (core : Key → SphereMap) (gate : Key → Fin 1 → Gate)
    (x : DepChord) : Prop :=
    let k := x.key J
    let Q := altPart alt core gate k
    (Partition.validW Q N B δ ∧
      (alt k).launch = (J.box .redraw).F.point ∧
      (J.box .redraw).F.changes (alt k) r δ ∧
      (∀ c, (J.box .redraw).F.front c → (alt k).launch = c.start →
        (J.box .redraw).F.small.beyond (alt k) (fun _ => 0) δ c) ∧
      (∃ E : Comparison 1, Comparison.validW E N B δ ∧ E.bands H ∧
        E.before.d = (alt k).reverse ∧ E.alt.d = (J.box .redraw).F.fixed ∧
        E.shieldsAll (J.box .redraw).F.rear) ∧
      (∀ i, |level ((alt k).f (gate k i rCenter))| ≤ H)) ∧
    (∃ K : Set Sph, IsClosed K ∧ halfᶜ ⊆ K ∧ IsComp Kᶜ (alt k).region ∧ (alt k).f pole ∈ K ∧
      (∃ q ∈ fitDom Q, (alt k).f q ∈ (x.zoomed J .redraw).region) ∧
      (∀ q ∈ fitDom Q, (alt k).f q ∉ closure (depCut J .redraw x \ K)) ∧
      (∀ q ∈ fitDom Q, (alt k).f q ∈ K →
        (alt k).f q ∈ depCut J .redraw x ∧ IsPreconnected (K \ {(alt k).f q}))) ∧
    (∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q →
      (alt k).f (realPt y) ∈ J.e.near (-(20 * J.L)) ∧
      (alt k).f (realPt y) ∉ depFlank J .redraw x s.opp ∧
      (alt k).f (realPt y) ≠ (x.zoomed J .redraw).launch ∧
      (alt k).f (realPt y) ≠ (x.zoomed J .redraw).goal ∧
      (alt k).w.cum s |y| = r s) ∧
    (pole ∉ closure Q.common ∧ ∃ i, Q.inCap i pole ∧
      ∃ S : Set Sph, IsPreconnected S ∧ S ⊆ closure half ∧ pole ∈ S ∧
        (∃ u ∈ S, (x.zoomed J .redraw).f u = (alt k).f (gate k i (1 + rCenter))) ∧
        Disjoint ((x.zoomed J .redraw).f '' S) ((alt k).f '' (gate k i '' transverse))) ∧
    (∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
      ((J.box .redraw).F.front (c.map (alt k).f) →
        c.trace ⊆ closure Q.common ∧ Disjoint c.trace Q.excluded) ∧
      ((J.box .redraw).F.front (c.map (x.zoomed J .redraw).f) →
        (∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧
          c'.map (alt k).f = c.map (x.zoomed J .redraw).f ∧
          (x.zoomed J .redraw).f '' c.trace ⊆ (alt k).f '' c'.trace) ∧
        ∀ u ∈ c.trace, ∀ v ∈ closure half,
          (x.zoomed J .redraw).f v = (x.zoomed J .redraw).f u → v = u))

/-- **The design for a set of chords, with the alternative chord named.** -/
theorem design_named {J : Junction} (hJ : N11_4Wlk.Fit J) (hd : Fed J) {P Z : Set Sph} {γ : Curve} (hP : Seat J P Z) (hγ : Way J P γ)
    {r : Side → ℝ} (hr : ∀ s, -2 < r s) {N₀ : ℕ} {B₀ : ℝ} {X Y : DepChord → Prop} (hX : ∀ x, X x → Chd J x r N₀ B₀ ∧ Flanks J P Z x)
    (rear : ∀ (r₀ : ℝ) (K₁ U₀ S : Set Sph), FreeDomain J r₀ K₁ U₀ S → ∀ ε : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ x, X x → Y x → KeyFits J K₁ x →
      ∀ (U : Set Sph) (a : ChordData) (b ℓ : Side → ℝ), RedrawDomain J r₀ K₁ U₀ S (x.key J) U →
        N11_4Wlk.RedrawChart J r r₀ K₁ ε (x.key J) U a b ℓ → ∀ u, (J.box .redraw).F.rear u →
          beyondU (J.box .redraw).F.outer a.reverse (r ∘ Side.opp) δ u) :
    ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      ∃ (alt : Key → ChordData) (core : Key → SphereMap) (gate : Key → Fin 1 → Gate), Measurable alt ∧
        (∀ x, X x → Design1 J r N B δ H alt core gate x) ∧
        ∀ x, X x → Y x → ∀ u, (J.box .redraw).F.rear u →
          beyondU (J.box .redraw).F.outer (alt (x.key J)).reverse (r ∘ Side.opp) δ u := by
  have P2 := Rba.baseStepG
  have P3 := Rch.chartStepG
  have P4 := N11_4Wlk.Rdg.measStepG
  have P5 := Rga.gateStepG
  have P6 := markStepG
  have P7 := reverseStepG
  have P8 := frontRoomStepG
  have P9 := Rus.useStepG
  classical
  obtain ⟨r₀, K₁, U₀, S, D, hS, hPK, hK⟩ := P2 J hJ hd P Z γ hP hγ
  obtain ⟨ε, hε, hC⟩ := P3 J hJ P Z r₀ K₁ U₀ S hP D hS hPK r hr
  obtain ⟨alt, hm, halt⟩ := P4 J hJ r₀ K₁ U₀ S D r ε hε
  obtain ⟨δ₁, H₁, hδ₁, hH₁, hG⟩ := P5 J hJ r₀ K₁ U₀ S D hS r ε
  obtain ⟨δ₂, hδ₂, hM⟩ := P6 J hJ r₀ K₁ U₀ S D r
  obtain ⟨N₃, B₃, δ₃, H₃, hδ₃, hR⟩ := P7 J hJ r₀ K₁ U₀ S D r
  obtain ⟨δ₄, hδ₄, hW⟩ := P8 J hJ r₀ K₁ U₀ S D r
  obtain ⟨δ₅, hδ₅, hrear⟩ := rear r₀ K₁ U₀ S D ε
  -- the gate of a key
  let Pr : Key → SphereMap × (Fin 1 → Gate) → Prop := fun k p => ∃ (U : Set Sph) (b ℓ : Side → ℝ),
    RedrawDomain J r₀ K₁ U₀ S k U ∧ N11_4Wlk.RedrawChart J r r₀ K₁ ε k U (alt k) b ℓ ∧
      (∀ N B, (alt k).bounded N B → Partition.validW ⟨alt k, p.1, p.2⟩ N B δ₁) ∧
      N11_4Wlk.Placed J K₁ S ℓ ⟨alt k, p.1, p.2⟩ ∧ |level ((alt k).f (p.2 0 rCenter))| ≤ H₁
  let G : Key → SphereMap × (Fin 1 → Gate) := fun k => if h : ∃ p, Pr k p then h.choose else default
  have hPr : ∀ x : DepChord, X x → Pr (x.key J) (G (x.key J)) := by
    intro x hx
    obtain ⟨ok, hf⟩ := hX x hx
    obtain ⟨hk, U, R⟩ := hK r N₀ B₀ x ok hf
    obtain ⟨a, b, ℓ, C⟩ := hC N₀ B₀ x ok hf hk U R
    obtain ⟨b', ℓ', C'⟩ := halt _ U a b ℓ R C
    obtain ⟨core, gate, h1, h2, h3⟩ := hG _ U _ b' ℓ' R C'
    have h : ∃ p, Pr (x.key J) p := ⟨(core, gate), U, b', ℓ', R, C', h1, h2, h3⟩
    show Pr _ (if h : ∃ p, Pr (x.key J) p then h.choose else default)
    rw [dite_eq_left h]
    exact h.choose_spec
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
    fun x hx => ?_, fun x hx hy u hu => ?_⟩
  swap
  · obtain ⟨U, b, ℓ, R, C, -⟩ := hPr x hx
    obtain ⟨ok, hf⟩ := hX x hx
    exact N11_4FrW.shrinks_beyondU _ _ _ _ _ _ (hrear x hx hy (hK r N₀ B₀ x ok hf).1 U _ b ℓ R C u hu) d5
  obtain ⟨U, b, ℓ, R, C, hv, hp, hl⟩ := hPr x hx
  unfold Design1
  obtain ⟨ok, hf⟩ := hX x hx
  have hk := (hK r N₀ B₀ x ok hf).1
  set k := x.key J with hkd
  set Q : Partition 1 := altPart alt (fun k => (G k).1) (fun k => (G k).2) k with hQ
  have hbd := bounded_box C.toBoxChart
  have hv0 := hv _ _ (bounded_mono hbd (le_max_left 2 N₃) (le_max_left _ B₃))
  have hvQ : Partition.validW Q (max 2 N₃) B δ := validW_anti hv0 d1
  have hoff : ∀ q ∈ fitDom Q, (alt k).f q ∈ closure U ∧ (alt k).f q ∉ K₁ := fun q hq =>
    N11_4Wlk.image_off hJ D R C (hp.fit hq)
  have hwin : ∀ q ∈ fitDom Q, (alt k).f q ∈ Win J := fun q hq => off_cut_win D (hoff q hq).2
  obtain ⟨hM1, hM2⟩ := hM U _ b R.sub R.inner C.toBoxChart C.unit
  obtain ⟨E, hE1, hE2, hE3, hE4, hE5⟩ := hR U _ b R.sub R.inner C.toBoxChart
  obtain ⟨u1, u2, u3, u4⟩ := P9 J hJ P Z r₀ K₁ U₀ S hP D hS r N₀ B₀ x ok hf hk ε U Q b ℓ R C ⟨_, _, _, hδ, hvQ⟩ hp
  have hreg : (alt k).region ⊆ half := C.good.2.2
  have hcl : ∀ u ∈ closure half, (alt k).f u ∈ closure half := fun u hu =>
    closure_mono (show (alt k).f '' half ⊆ half from hreg) (C.good.2.1.2.image_closure (mem_image_of_mem _ hu))
  refine ⟨⟨hvQ, C.launch, ⟨C.goal, b, fun s => ⟨?_, C.word s⟩, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨d2.trans (hM1 s).1, (hM1 s).2.trans (inv_anti₀ hδ d2)⟩
  · intro c hc hs z hz hz' s
    exact (hM2 c hc hs hz hz' s).mono_right fun y hy => lt_of_lt_of_le hy d2
  · exact fun c hc h => beyond_anti (hW U _ b R.sub R.inner C.toBoxChart c hc h) d4
  · exact ⟨E, comparison_anti (comparison_validW_mono hE1 (le_max_right _ _) (le_max_right _ _)) d3,
      bands_mono hE2 (le_max_right _ _), hE3, hE4, hE5⟩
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

end IGBlueprint.Lib.N11_4Sdp.Rr
