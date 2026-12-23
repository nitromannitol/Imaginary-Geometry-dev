import IGBlueprint.Lib.N11_4ArvPcs

/-!
# Node 11.4, the arrival: the repaired design with a component as alternative domain

`N11_4Arv.DesignAt` asks that the alternative region is the WHOLE complement of `K`. Between a flank (or a slit) and the line
there may be pockets; so at the shapes `redraw` and `walk s` the region is one component of it. `DesignW` is the text
of `DesignFor` with the clause `cut` in this form. It is weaker than `DesignFor` (`DesignFor.toW`), and it is enough
for the arrival comparison (`arrivalAt_of_designW`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Arw

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Arv

/-- The clauses of the design about one chord. All but `cut` are those of `N11_4Arv.DesignFor`. -/
structure DesignW (J : Junction) (κ : Shape) (r : Side → ℝ) (N : ℕ) (B δ H : ℝ) (Q : Partition 2) (x : ArrChord) : Prop where
  valid : Partition.validW Q N B δ
  goal : Q.d.goal = (J.box κ).F.point
  once : ∀ u ∈ closure half, Q.d.f u = (J.box κ).F.point → u = pole
  legal : Q.d.w.legal
  one : Q.d.w.atMostOne
  total : ∀ s, Q.d.w.cum s 0 = 0 ∧ Q.d.w.total s = r s
  room : κ = .free → (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
    (J.box κ).X.longer.room Q.d r δ
  level : ∀ i, |level (Q.d.f (Q.gate i rCenter))| ≤ H
  launch : Q.d.launch = (x.zoomed J κ).launch
  -- the region is a component of the complement of `K`
  cut : ∃ K : Set Sph, IsClosed K ∧ halfᶜ ⊆ K ∧ IsComp Kᶜ Q.d.region ∧ Q.d.f pole ∈ K ∧
    (∃ q ∈ fitDom Q, Q.d.f q ∈ (x.zoomed J κ).region) ∧
    (∀ q ∈ fitDom Q, Q.d.f q ∉ closure (arrCut J κ x \ K)) ∧
    ∀ q ∈ fitDom Q, Q.d.f q ∈ K → Q.d.f q ∈ arrCut J κ x
  -- where the chord reaches a boundary value of the core, it comes from the alternative region
  back : ∀ q ∈ fitDom Q, ∀ p ∈ closure half, (x.zoomed J κ).f p = Q.d.f q →
    ∀ᶠ z in 𝓝[half] p, (x.zoomed J κ).f z ∈ Q.d.region
  line : ∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q →
    Q.d.f (realPt y) ∈ J.e.near (-(20 * J.L)) ∧
    ((Q.d.f (realPt y) ∉ arrPath J κ x ∧ Q.d.f (realPt y) ∉ arrFlank J κ x s.opp ∧
        Q.d.f (realPt y) ≠ (x.zoomed J κ).launch ∧ Q.d.f (realPt y) ≠ (x.zoomed J κ).goal ∧
        Q.d.w.cum s |y| = r s) ∨
      ((∀ u ∈ uIcc 0 y, realPt u ∈ fitDom Q) ∧ Q.d.w.cum s |y| = 0))
  zero : ∃ ρ > (0 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) ρ, 0 < z.im → pt z ∈ Q.common
  pole : IGBlueprint.pole ∈ closure Q.common
  shield : ∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
    (J.box κ).F.arrivalArc (c.map Q.d.f) → c.trace ⊆ closure Q.common ∧ Disjoint c.trace Q.excluded
  cover : ∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
    (J.box κ).F.arrivalArc (c.map (x.zoomed J κ).f) →
      ∀ p ∈ (c.map (x.zoomed J κ).f).trace, ∀ᶠ z in 𝓝 p, z ∈ (x.zoomed J κ).region → z ∈ Q.d.f '' Q.common

/-- What the design asks at the shape `κ` of one junction, for a set of chords. -/
def DesignOnW (J : Junction) (κ : Shape) (r : Side → ℝ) (X : ArrChord → Prop) : Prop :=
  ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
    ∃ (alt : Key → ChordData) (core : Key → SphereMap) (gate : Key → Fin 2 → Gate), Measurable alt ∧
      ∀ x : ArrChord, X x → DesignW J κ r N B δ H (altPart alt core gate (x.key J κ)) x

/-- **The repaired design of the arrival comparison at the shape `κ`, with a component.** -/
def DesignAtW (κ : Shape) : Prop :=
  ∀ (J : Junction), J.OK → J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), DesignOnW J κ r fun x => x.OK J κ r N₀ B₀

/-- The two regions from the position of the image of the fit domain; the alternative region is a component. -/
theorem slitRegions_of_comp {n N : ℕ} {B δ : ℝ} {d : ChordData} {Q : Partition n}
    (hQ : Partition.validW Q N B δ) (hQg : Q.d.good)
    {K T : Set Sph} (hK : IsClosed K) (hT : IsClosed T) (hhK : halfᶜ ⊆ K)
    (hΩ : IsComp Kᶜ Q.d.region) (hD : IsComp Tᶜ d.region) (hpole : Q.d.f pole ∈ K)
    (hmeet : ∃ q ∈ fitDom Q, Q.d.f q ∈ d.region)
    (hfar : ∀ q ∈ fitDom Q, Q.d.f q ∉ closure (T \ K))
    (hfar' : ∀ q ∈ fitDom Q, Q.d.f q ∈ K → Q.d.f q ∈ T)
    (hback : ∀ q ∈ fitDom Q, ∀ p ∈ closure half, d.f p = Q.d.f q → ∀ᶠ z in 𝓝[half] p, d.f z ∈ Q.d.region)
    (hl : LocalAt d.region d.launch) : SlitRegions d Q := by
  have hf : Extended Q.d.f half Q.d.region := hQg.2.1
  have hEc : fitDom Q ⊆ closure half := fitDom_subset_closure hQ
  have hDo : IsOpen d.region := by
    obtain ⟨z0, -, h⟩ := hD
    exact h ▸ hT.isOpen_compl.connectedComponentIn
  have hDT : d.region ⊆ Tᶜ := by
    obtain ⟨z0, -, h⟩ := hD
    exact h ▸ connectedComponentIn_subset _ _
  have hΩK : Q.d.region ⊆ Kᶜ := by
    obtain ⟨z0, -, h⟩ := hΩ
    exact h ▸ connectedComponentIn_subset _ _
  have hW : ∀ q ∈ fitDom Q, ∃ W ∈ 𝓝[half] q, IsPreconnected W ∧ W ⊆ half ∧
      ∀ z ∈ W, Q.d.f z ∉ T ∧ (Q.d.f q ∈ d.region → Q.d.f z ∈ d.region) := by
    intro q hq
    have hc : Tendsto Q.d.f (𝓝[half] q) (𝓝 (Q.d.f q)) :=
      (hf.2 q (hEc hq)).mono subset_closure
    have h1 : ∀ᶠ z in 𝓝[half] q, Q.d.f z ∉ T := by
      filter_upwards [hc (isClosed_closure.isOpen_compl.mem_nhds (hfar q hq)),
        self_mem_nhdsWithin] with z hz hzh hzT
      exact hz (subset_closure ⟨hzT, hΩK (hf.1.2.2.1.mapsTo hzh)⟩)
    have h2 : ∀ᶠ z in 𝓝[half] q, Q.d.f q ∈ d.region → Q.d.f z ∈ d.region := by
      by_cases h : Q.d.f q ∈ d.region
      · filter_upwards [hc (hDo.mem_nhds h)] with z hz _
        exact hz
      · exact Eventually.of_forall fun _ h' => absurd h' h
    obtain ⟨W, hWs, hWn, hWc, hWh⟩ := half_local (h1.and h2)
    exact ⟨W, hWn, hWc, hWh, fun z hz => hWs hz⟩
  choose! W hWn hWc hWh hWf using hW
  set S := ⋃ q ∈ fitDom Q, W q with hS
  have hSc : IsPreconnected S :=
    preconnected_collar (fitDom_preconnected hQ) hEc W hWn hWc hWh
  have hSh : S ⊆ half := iUnion₂_subset hWh
  have himg : IsPreconnected (Q.d.f '' S) :=
    hSc.image _ (hf.2.mono (hSh.trans subset_closure))
  have himgT : Q.d.f '' S ⊆ Tᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hz
    exact (hWf q hq z hzq).1
  have hSD : Q.d.f '' S ⊆ d.region := by
    obtain ⟨q0, hq0, hmem⟩ := hmeet
    have : (𝓝[half] q0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hEc hq0)
    obtain ⟨z1, hz1⟩ := Filter.nonempty_of_mem (hWn q0 hq0)
    have hz1D : Q.d.f z1 ∈ d.region := (hWf q0 hq0 z1 hz1).2 hmem
    have hz1S : z1 ∈ S := mem_iUnion₂.2 ⟨q0, hq0, hz1⟩
    have h := himg.subset_connectedComponentIn (mem_image_of_mem _ hz1S) himgT
    obtain ⟨z0, -, e⟩ := hD
    rw [e] at hz1D ⊢
    rwa [connectedComponentIn_eq hz1D]
  refine ⟨fun q hq => ?_, hback, fun w hw hwh => ?_, hl⟩
  · filter_upwards [hWn q hq] with z hz
    exact hSD (mem_image_of_mem _ (mem_iUnion₂.2 ⟨q, hq, hz⟩))
  · have hwd : w ∈ fitDom Q := Or.inl hw
    exact fun h => hDT h (hfar' w hwd (boundary_mem_cut hK hhK hΩ hf hpole (hEc hwd) hwh))

/-- The regions of a chord with a design. -/
theorem DesignW.regions {J : Junction} {κ : Shape} {r : Side → ℝ} {N N₀ : ℕ} {B B₀ δ H : ℝ}
    {Q : Partition 2} {x : ArrChord} (ok : x.OK J κ r N₀ B₀) (D : DesignW J κ r N B δ H Q x) : SlitRegions (x.zoomed J κ) Q := by
  obtain ⟨K, hK, hhK, hΩ, hpole, hmeet, hfar, hfar'⟩ := D.cut
  exact slitRegions_of_comp D.valid D.valid.1 hK ((arrShift J κ x).isClosedMap _ (isClosed_arrBase x)) hhK hΩ (isComp_arrCut ok) hpole
    hmeet hfar hfar' D.back (arrChord_localAt_launch ok)

/-- The old words give the new ones. -/
theorem _root_.IGBlueprint.Lib.N11_4Arv.DesignFor.toW {J : Junction} {κ : Shape} {r : Side → ℝ} {N N₀ : ℕ} {B B₀ δ H : ℝ}
    {Q : Partition 2} {x : ArrChord} (ok : x.OK J κ r N₀ B₀) (D : DesignFor J κ r N B δ H Q x) : DesignW J κ r N B δ H Q x := by
  obtain ⟨K, hK, hhK, hΩ, hpole, hmeet, hfar, hfar'⟩ := D.cut
  have hhT : halfᶜ ⊆ arrCut J κ x := by
    intro z hz
    refine ⟨(arrShift J κ x).symm z, Or.inl fun hm => hz ?_, (arrShift J κ x).apply_symm_apply z⟩
    have := (dilationHomeo_mem_half (Real.exp_pos (-(J.e.sign * x.height J κ))) ((arrShift J κ x).symm z)).2 hm
    change (arrShift J κ x) ((arrShift J κ x).symm z) ∈ half at this
    rwa [(arrShift J κ x).apply_symm_apply] at this
  have hR := slitRegions_of_image D.valid D.valid.1 hK ((arrShift J κ x).isClosedMap _ (isClosed_arrBase x)) hhK hhT
      hΩ (isComp_arrCut ok) ok.good hpole hmeet hfar hfar' (arrChord_localAt_launch ok)
  exact ⟨D.valid, D.goal, D.once, D.legal, D.one, D.total, D.room, D.level, D.launch,
    ⟨K, hK, hhK, isComp_of_region_eq D.valid.1.2.1 hΩ, hpole, hmeet, hfar, fun q hq h => by_contra fun h' =>
      hfar' q hq (subset_closure ⟨h, h'⟩)⟩, hR.back, D.line, D.zero, D.pole, D.shield, D.cover⟩

theorem designAtW_of_designAt {κ : Shape} (h : DesignAt κ) : DesignAtW κ := by
  intro J hJ hκ hU r hr N₀ B₀
  obtain ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, hm, hx⟩ := h J hJ hκ hU r hr N₀ B₀
  exact ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, hm, fun x ok => (hx x ok).toW ok⟩

/-- **The change of charts of one chord.** The proof of `DesignFor.fit`, with the regions from `DesignW.regions`. -/
theorem DesignW.fit {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) {r : Side → ℝ} {N N₀ : ℕ} {B B₀ δ H : ℝ}
    {Q : Partition 2} {x : ArrChord} (ok : x.OK J κ r N₀ B₀) (D : DesignW J κ r N B δ H Q x) :
    (∀ u ∈ closure half, (x.zoomed J κ).f u = (J.box κ).F.point → u = IGBlueprint.pole) ∧
      ∃ φ : SphereMap, Fit (x.zoomed J κ) Q φ ∧ (pair (x.zoomed J κ) Q φ).shieldsAll (J.box κ).F.arrivalArc := by
  have hR := D.regions ok
  obtain ⟨K, hK, hhK, hΩ, hpole, hmeet, hfar, hfar'⟩ := D.cut
  obtain ⟨ρ, hρ, hnear⟩ := D.zero
  have hpc := D.pole
  have hQ := D.valid
  set d := x.zoomed J κ with hd
  have hQg : Q.d.good := hQ.1
  have hl : Q.d.launch = d.launch := D.launch
  have hg : LocalAt d.region d.goal := arrChord_localAt_goal ok
  have hpoint : (J.box κ).F.point = J.e.turn (pt 0) := by
    obtain ⟨A0, hbox⟩ := labelBox_box hJ hκ
    show (J.box κ).F.endAt.turn (pt 0) = _
    rw [hbox.side]
  have hzg : d.goal = (J.box κ).F.point := by
    rw [hpoint]
    exact ok.goal
  obtain ⟨φ, hc, hfit⟩ := exists_fit_two hQ ok.good hR hl
  have h0c : pt 0 ∈ closure Q.common := by
    have h := core_mapsTo_closure hQ zero_mem_closure_half
    have e : Q.core (pt 0) = pt 0 := hQ.2.2.2.2.1.1.2.1
    rwa [e] at h
  have h0 : φ (pt 0) = pt 0 :=
    change_fixes ok.good hc.agree hc.maps zero_mem_closure_half (Or.inl h0c) hl hR.launch
  have hDT : d.region ⊆ (arrCut J κ x)ᶜ := by
    obtain ⟨z0, -, e⟩ := isComp_arrCut ok
    rw [hd, e]
    exact connectedComponentIn_subset _ _
  have hfix : φ IGBlueprint.pole = IGBlueprint.pole :=
    change_fixes ok.good hc.agree hc.maps pole_mem_closure_half (Or.inl hpc) (D.goal.trans hzg.symm) hg
  have hinT : ∀ t : ℝ, realPt t ∈ fitDom Q → realPt t ∉ half ∧ Q.d.f (realPt t) ∈ arrCut J κ x := by
    intro t hq
    have hrn : realPt t ∉ half := by
      rintro ⟨w, hw, e⟩
      obtain rfl := OnePoint.coe_injective e
      exact lt_irrefl _ (show ((t : ℂ)).im > 0 from hw)
    exact ⟨hrn, hfar' _ hq (boundary_mem_cut hK hhK hΩ hQg.2.1 hpole (fitDom_subset_closure hQ hq) hrn)⟩
  have hbanks : ∀ s : Side, ∀ u ∈ s.ray, d.f (realPt u) ∈ arrFlank J κ x s := by
    intro s u hu
    show arrShift J κ x (x.d.f (realPt u)) ∈ _
    exact mem_image_of_mem _ (ok.banks s (mem_image_of_mem _ (mem_image_of_mem _ hu)))
  have hL : LineValues d Q φ := by
    refine lineValues_of_key hQ h0 (fun _ => hfix) (W := J.e.near (-(20 * J.L)))
      (fun u hu hu0 => ok.clean u hu hu0) fun s y hy hq => ?_
    obtain ⟨hW, hcase⟩ := D.line s y hy hq
    refine ⟨hW, ?_⟩
    rcases hcase with ⟨hP, hF, hf0, hfp, hcum⟩ | ⟨hseg, hcum⟩
    · obtain ⟨u, hu, e, hfx⟩ := line_point ok.good hc hDT hbanks hq (hinT y hq).2 hF hf0 hfp
      refine ⟨u, hu, e, hfx, ?_⟩
      exact ((ok.readings s u hu (hfx ▸ hW)).1 fun hm =>
        hP (hfx ▸ mem_image_of_mem _ hm)).trans hcum.symm
    · have hout : ∀ t ∈ uIcc 0 y, φ (realPt t) ∉ half := by
        intro t ht h
        refine hDT (ok.good.2.1.1.2.2.1.mapsTo h) ?_
        have e : d.f (φ (realPt t)) = Q.d.f (realPt t) := hc.agree (hseg t ht)
        rw [e]
        exact (hinT t (hseg t ht)).2
      obtain ⟨u, hu, e⟩ := change_side hc.toChanges hc.int hc.diff h0 (Or.inl hpc) hfix hρ hnear hy hseg hout
      have hfx : d.f (realPt u) = Q.d.f (realPt y) := e ▸ hc.agree hq
      refine ⟨u, hu, e, hfx, Eq.trans ?_ hcum.symm⟩
      refine cum_bank_zero ok hc h0 (Or.inl hpc) hfix hρ hnear hy hseg hout
        (fun t ht htr => (D.line s t htr (hseg t ht)).1) hu e
  refine ⟨fun u hu e => chord_unique ok.good hg pole_mem_closure_half hu (e.trans hzg.symm), φ,
    hfit hL (Or.inl ⟨hpc, hfix⟩), ?_⟩
  exact shieldsAll_pair_two hQ hc D.shield fun c a b e hu =>
    lift_of_cover hQ ok.good hc h0 a b e (D.cover c a b e hu)

/-- **The arrival comparison at `κ` from the repaired design at `κ`.** -/
theorem arrivalAt_of_designW {κ : Shape} (h : DesignAtW κ) : ArrivalAt κ := by
  intro J hJ hκ hU r hr N₀ B₀
  obtain ⟨A0, hbox⟩ := labelBox_box hJ hκ
  obtain ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, halt, hx⟩ := h J hJ hκ hU r hr N₀ B₀
  refine ⟨max N (max N₀ J.N), max B B₀, δ, max H J.H, lt_max_of_lt_left hB, hδ,
    lt_max_of_lt_left hH,
    boxValid_mono hbox.valid ((le_max_right _ _).trans (le_max_right _ _)) (le_max_right _ _),
    alt, fun k i z => (alt k).f (gate k i z), halt, fun x ok => ?_⟩
  have D := hx x ok
  obtain ⟨hpt', φ, F, hsh⟩ := D.fit hJ hκ ok
  have hd : (x.zoomed J κ).bounded (max N (max N₀ J.N)) (max B B₀) :=
    bounded_mono ok.bounded ((le_max_left _ _).trans (le_max_right _ _)) (le_max_right _ _)
  have hQ' := partition_validW_mono D.valid (le_max_left N (max N₀ J.N)) (le_max_left B B₀)
  have hplace : ∀ i, EqOn ((pair (x.zoomed J κ) (altPart alt core gate (x.key J κ)) φ).before.place i)
      (fun z => (alt (x.key J κ)).f (gate (x.key J κ) i z)) withRails := fun i z hz =>
    F.agree (gate_mem_fitDom (altPart alt core gate (x.key J κ)) i hz)
  have hpoint : (J.box κ).F.point = J.e.turn (pt 0) := by
    show (J.box κ).F.endAt.turn (pt 0) = _
    rw [hbox.side]
  refine ⟨pair (x.zoomed J κ) (altPart alt core gate (x.key J κ)) φ,
    ⟨pair_validW hQ' F hδ ok.good hd, ?_, hsh, ?_, D.goal, ok.launch, ?_, D.legal, D.one, D.total⟩,
    rfl, rfl, D.room, hplace⟩
  · intro i
    have hc : rCenter ∈ withRails := by
      refine ⟨by simp [rCenter], ?_, ?_⟩ <;> simp [rCenter] <;> norm_num
    rw [hplace i hc]
    exact (D.level i).trans (le_max_left _ _)
  · rw [hpoint]
    exact ok.goal
  · intro t u hu
    cases t
    · exact hpt' u hu
    · exact D.once u hu

/-- The three shapes together give the statement of the other group. -/
theorem arrivalLocal_of_designsW (h : ∀ κ, DesignAtW κ) : ArrivalLocalStmt :=
  fun J hJ κ hκ => arrivalAt_of_designW (h κ) J hJ hκ

end Lib.N11_4Arw
end IGBlueprint
