import IGBlueprint.Lib.N11_4WlkRusKeep
import IGBlueprint.Lib.S2_N11_4FreAsm
import IGBlueprint.Lib.S2_N11_4FirstChord
import IGBlueprint.Lib.N27_4_MapArc
import IGBlueprint.Lib.N53_2FinTra
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N11_4WlkChd
import IGBlueprint.Lib.N11_4WlkFrC

/-!
# Node 11.4, the departure of the redrawn chord, part R9: the box and the fronts

`meet_region`: a point of the common part is sent into the region of the chord (here `P` must miss the box).
`front_lift`: a front of the chord is drawn in the alternative chart.

Copy of `N11_4RusFrt` for a walk, written by `scratch/F114K/go2.py`: `Fit J` for `Fit J`, `Chd` for `x.OK J .redraw`, the level `6L`
for `5L`; the proofs are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Wlk.Rus

open IGBlueprint.Lib.N11_4Rus

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg

variable {J : Junction} {x : DepChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {P : Set Sph}
  {r₀ ε : ℝ} {K₁ U₀ S U : Set Sph} {a : ChordData} {b ℓ : Side → ℝ} {k : Key}

/-- The box of the middle lies near the level zero. -/
theorem area_near (hJ : Fit J) : (J.box .free).F.box.area ⊆ half ∩ J.e.near (-(14 * J.L)) := by
  intro p harea
  have hlb := hJ.box
  have hA := hJ.vband
  have harea' : p ∈ (J.A.mid J.i).B.area := by
    rw [← hlb.box]
    exact harea
  have hph : p ∈ half := hA.1.2.2 harea'
  refine ⟨hph, ?_⟩
  have hb := hA.2.1 harea'
  have hL := hJ.pos
  have h0 : p ≠ pt 0 := fun h => zero_not_half (h ▸ hph)
  have hpo : p ≠ pole := fun h => pole_not_half (h ▸ hph)
  have h1 : level p ≤ J.L / 2 := by
    by_contra h
    exact hb.1 (Or.inr ⟨h0, by rw [zero_add]; exact not_le.1 h⟩)
  have h2 : -(J.L / 2) ≤ level p := by
    by_contra h
    exact hb.2 (Or.inr ⟨hpo, by rw [zero_sub]; exact not_le.1 h⟩)
  show low (-(-(14 * J.L))) (J.e.turn p)
  rw [neg_neg]
  have hne : J.e.turn p ≠ pole := fun h => pole_not_half (h ▸ (turn_mem_half _ _).2 hph)
  refine Or.inr ⟨hne, ?_⟩
  cases he : J.e
  · show level p < 14 * J.L
    linarith
  · show level (exchange p) < 14 * J.L
    rw [N10_8Fin.level_exch h0 hpo]
    linarith

theorem area_conn (hJ : Fit J) : IsPreconnected (J.box .free).F.box.area := by
  have h : (J.box .free).F.box.valid := (hJ.box).valid.1
  have hf : Convex ℝ EndBox.frame := by
    have e : EndBox.frame = {z : ℂ | (-4 : ℝ) ≤ z.re} ∩ {z : ℂ | z.re ≤ 5} ∩ ({z : ℂ | (-4 : ℝ) ≤ z.im} ∩ {z : ℂ | z.im ≤ 4}) := by
      ext z
      simp [EndBox.frame, abs_le, and_assoc]
    rw [e]
    exact ((convex_halfSpace_re_ge _).inter (convex_halfSpace_re_le _)).inter
      ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _))
  exact hf.isPreconnected.image _ h.1

/-- **The box lies in the region of every chord.** -/
theorem area_region (hJ : Fit J) (ok : Chd J x r N₀ B₀) (hf : FlankFacts J P x)
    (hPb : Disjoint P (J.box .free).F.box.area) : (J.box .free).F.box.area ⊆ (x.zoomed J .redraw).region := by
  obtain ⟨p, hp, hpa⟩ := ok.meets
  have hoff : (J.box .free).F.box.area ⊆ (depCut J .redraw x)ᶜ := by
    intro q hq hc
    obtain ⟨h1, h2⟩ := area_near hJ hq
    rw [cut_eq] at hc
    rcases hc with h | h
    · exact h h1
    · obtain ⟨t, ht⟩ := mem_iUnion.1 h
      exact disjoint_left.1 hPb (hf.inP t ⟨ht, h2⟩) hq
  obtain ⟨z, -, e⟩ := comp_depCut ok
  rw [e] at hp ⊢
  rw [connectedComponentIn_eq hp]
  exact (area_conn hJ).subset_connectedComponentIn hpa hoff

/-! ### The alternative chart over the hull -/

theorem hull_inj (D : FreeDomain J r₀ K₁ U₀ S) (hS : S ⊆ J.e.near (-(6 * J.L))) (C : RedrawChart J r r₀ K₁ ε k U a b ℓ) :
    IsCompact (closure half ∩ a.f ⁻¹' S) ∧ ContinuousOn a.f (closure half ∩ a.f ⁻¹' S) ∧
      InjOn a.f (closure half ∩ a.f ⁻¹' S) :=
  ⟨(C.good.2.1.2.preimage_isClosed_of_isClosed isClosed_closure D.hull.isClosed).isCompact,
    C.good.2.1.2.mono inter_subset_left, fun _ hu v hv e => C.inj v (over_hull D hS C hv.1 hv.2) _ hu.1 e⟩

theorem end_cl (hJ : Fit J) (C : RedrawChart J r r₀ K₁ ε k U a b ℓ) : J.e.turn (pt 0) ∈ closure U :=
  alt_zero hJ C ▸ alt_cl C zero_mem_closure_half

/-- **The first clause of `UseStep`.** -/
theorem meet_region (hJ : Fit J) (ok : Chd J x r N₀ B₀) (hf : FlankFacts J P x)
    (hPb : Disjoint P (J.box .free).F.box.area) (D : FreeDomain J r₀ K₁ U₀ S) (hS : S ⊆ J.e.near (-(6 * J.L)))
    (R : RedrawDomain J r₀ K₁ U₀ S k U) {Q : Partition 1} (C : RedrawChart J r r₀ K₁ ε k U Q.d b ℓ)
    (hp : Placed J K₁ S ℓ Q) : ∃ q ∈ fitDom Q, Q.d.f q ∈ (x.zoomed J .redraw).region := by
  obtain ⟨E, hES, hE, h0, h1, hEU⟩ := R.join
  obtain ⟨t1, t2, t3⟩ := hull_inj D hS C
  have hcov : E ⊆ Q.d.f '' (closure half ∩ Q.d.f ⁻¹' S) := by
    intro p hpE
    have hcl : p ∈ closure U := by
      by_cases h : p = J.e.turn (pt 0)
      · exact h ▸ end_cl hJ C
      · exact subset_closure (hEU ⟨hpE, h⟩)
    obtain ⟨u, hu, e⟩ := alt_ex C hcl
    exact ⟨u, ⟨hu, show Q.d.f u ∈ S from e.symm ▸ hES hpE⟩, e⟩
  have hY := lift_conn t1 t2 t3 hE.isPreconnected hcov
  obtain ⟨q, hq, e⟩ := hcov h1
  have h2 := (hp.holds _ hY (fun u hu => hu.1.1)
    ⟨⟨zero_mem_closure_half, show Q.d.f (pt 0) ∈ S from alt_zero hJ C ▸ D.base⟩, show Q.d.f (pt 0) ∈ E from alt_zero hJ C ▸ h0⟩
    (by rintro _ ⟨u, hu, rfl⟩; exact hu.1.2)).1 ⟨hq, show Q.d.f q ∈ E from e.symm ▸ h1⟩
  refine ⟨q, Or.inl h2, area_region hJ ok hf hPb ?_⟩
  rw [e]
  refine mem_image_of_mem _ ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  show |(0 : ℝ)| ≤ 4
  norm_num

/-! ### The fronts -/

/-- The image of a front of the chord lies in the closure of the alternative domain. -/
theorem front_cl (ok : Chd J x r N₀ B₀) (hk : KeyFits J K₁ x) (D : FreeDomain J r₀ K₁ U₀ S)
    (R : RedrawDomain J r₀ K₁ U₀ S (x.key J) U) {c : Curve} (hch : c.trace ⊆ closure half)
    (hS : (x.zoomed J .redraw).f '' c.trace ⊆ S) {q₀ : Sph} (hq₀ : q₀ ∈ c.trace) (hU : (x.zoomed J .redraw).f q₀ ∈ U) :
    (x.zoomed J .redraw).f '' c.trace ⊆ closure U := by
  set φ := (x.zoomed J .redraw).f with hφ
  have hg : Extended φ half (x.zoomed J .redraw).region := ok.good.2.1
  have hUo := U_open D R
  have hW : ∀ q ∈ c.trace, ∃ W ∈ 𝓝[half] q, IsPreconnected W ∧ W ⊆ half ∧
      ∀ z ∈ W, φ z ∉ K₁ ∧ (φ q ∈ U → φ z ∈ U) := by
    intro q hq
    have hc : Tendsto φ (𝓝[half] q) (𝓝 (φ q)) := (hg.2 q (hch hq)).mono subset_closure
    have h1 : ∀ᶠ z in 𝓝[half] q, φ z ∉ K₁ :=
      hc (D.closed.isOpen_compl.mem_nhds fun h => disjoint_left.1 D.hull_off (hS (mem_image_of_mem _ hq)) h)
    have h2 : ∀ᶠ z in 𝓝[half] q, φ q ∈ U → φ z ∈ U := by
      by_cases h : φ q ∈ U
      · filter_upwards [hc (hUo.mem_nhds h)] with z hz _
        exact hz
      · exact Eventually.of_forall fun _ h' => absurd h' h
    obtain ⟨W, hWs, hWn, hWc, hWh⟩ := half_local (h1.and h2)
    exact ⟨W, hWn, hWc, hWh, fun z hz => hWs hz⟩
  choose! W hWn hWc hWh hWf using hW
  have hcc : IsPreconnected c.trace := isPreconnected_Icc.image _ (N1_2.continuousOn_run c)
  have hG := preconnected_collar hcc hch W hWn hWc hWh
  set G := ⋃ q ∈ c.trace, W q with hGd
  have hGh : G ⊆ half := iUnion₂_subset hWh
  have himg : IsPreconnected (φ '' G) := hG.image _ (hg.2.mono (hGh.trans subset_closure))
  have hoff : φ '' G ⊆ (rcut J K₁ (x.key J))ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ hcut
    obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hz
    exact region_off ok (mem_image_of_mem _ (hGh hz)) (hk.low _ hcut (hWf q hq z hzq).1)
  have hGU : φ '' G ⊆ U := by
    have : (𝓝[half] q₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hch hq₀)
    obtain ⟨z₁, hz₁⟩ := Filter.nonempty_of_mem (hWn q₀ hq₀)
    have h1 : φ z₁ ∈ U := (hWf q₀ hq₀ z₁ hz₁).2 hU
    have h := himg.subset_connectedComponentIn (mem_image_of_mem _ (mem_iUnion₂.2 ⟨q₀, hq₀, hz₁⟩)) hoff
    obtain ⟨z, -, e⟩ := R.comp
    rw [e] at h1 ⊢
    rwa [connectedComponentIn_eq h1]
  rintro _ ⟨q, hq, rfl⟩
  have : (𝓝[half] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hch hq)
  have hc : Tendsto φ (𝓝[half] q) (𝓝 (φ q)) := (hg.2 q (hch hq)).mono subset_closure
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [hWn q hq] with z hz
  exact hGU (mem_image_of_mem _ (mem_iUnion₂.2 ⟨q, hq, hz⟩))

/-- **The last clause of `UseStep`.** -/
theorem front_lift (hJ : Fit J) (ok : Chd J x r N₀ B₀) (hf : FlankFacts J P x) (hk : KeyFits J K₁ x)
    (D : FreeDomain J r₀ K₁ U₀ S) (hS : S ⊆ J.e.near (-(6 * J.L))) (R : RedrawDomain J r₀ K₁ U₀ S (x.key J) U)
    (C : RedrawChart J r r₀ K₁ ε (x.key J) U a b ℓ) (c : Curve) (hc : c.Simple) (hc0 : c.start = pt 0)
    (hch : c.trace ⊆ closure half) (hfr : (J.box .redraw).F.front (c.map (x.zoomed J .redraw).f)) :
    (∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧
      c'.map a.f = c.map (x.zoomed J .redraw).f ∧ (x.zoomed J .redraw).f '' c.trace ⊆ a.f '' c'.trace) ∧
    ∀ u ∈ c.trace, ∀ v ∈ closure half, (x.zoomed J .redraw).f v = (x.zoomed J .redraw).f u → v = u := by
  set φ := (x.zoomed J .redraw).f with hφ
  have hg : Extended φ half (x.zoomed J .redraw).region := ok.good.2.1
  have hcont : ContinuousOn φ c.trace := hg.2.mono hch
  have htr : (c.map φ).trace = φ '' c.trace := N53_2Fin.trace_map_on hcont
  have hfr' : (J.box .free).F.front (c.map φ) := hfr
  have hXS : φ '' c.trace ⊆ S := by
    have h := front_hull hJ D hfr' (by
      rw [htr]
      rintro _ ⟨u, hu, rfl⟩
      exact chord_cl ok (hch hu))
    rwa [htr] at h
  have hL := hJ.pos
  have huniq : ∀ u ∈ c.trace, ∀ v ∈ closure half, φ v = φ u → v = u := fun u hu v hv e =>
    chord_unique ok hf (hch hu) hv (near_sub _ (by linarith) (hS (hXS (mem_image_of_mem _ hu)))) e
  refine ⟨?_, huniq⟩
  -- the crossing starts in the domain
  obtain ⟨q₀, hq₀, hqU⟩ : ∃ q ∈ c.trace, φ q ∈ U := by
    have hbox := hJ.box
    have h1 := (hbox.valid.2.2.2.2.2.2.2.1 _ hfr'.2.2.1).2.2.2
    have h2 : ((J.box .free).F.box.crossing (c.map φ)).start ∈ ((J.box .free).F.box.crossing (c.map φ)).trace :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have h3 := crossing_trace_sub _ (c.map φ) h2
    rw [htr] at h3
    obtain ⟨q, hq, e⟩ := h3
    refine ⟨q, hq, e ▸ R.inner ?_⟩
    obtain ⟨z, hz, e'⟩ := h1 h2
    exact ⟨z, ⟨⟨by linarith [hz.2.1], by linarith [hz.2.2, D.range.1]⟩, by linarith [show |z.im| < 1 from hz.1.2]⟩, e'⟩
  have hXU := front_cl ok hk D R hch hXS hq₀ hqU
  obtain ⟨t1, t2, t3⟩ := hull_inj D hS C
  set T : Set Sph := closure half ∩ a.f ⁻¹' S with hT
  have hcov : φ '' c.trace ⊆ a.f '' T := fun p hp => by
    obtain ⟨u, hu, e⟩ := alt_ex C (hXU hp)
    exact ⟨u, ⟨hu, show a.f u ∈ S from e.symm ▸ hXS hp⟩, e⟩
  set h : SphereMap := Function.invFunOn a.f T with hh
  have hhc : ContinuousOn h (φ '' c.trace) := (inv_cont t1 t2 t3).mono hcov
  have hhm : ∀ p ∈ φ '' c.trace, h p ∈ T := fun p hp => Function.invFunOn_mem (hcov hp)
  have hhe : ∀ p ∈ φ '' c.trace, a.f (h p) = p := fun p hp => Function.invFunOn_eq (hcov hp)
  have htc : IsCompact c.trace := isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run _)
  set g : SphereMap := h ∘ φ with hgd
  have hgc : ContinuousOn g c.trace := hhc.comp hcont fun u hu => mem_image_of_mem _ hu
  have hgm : MapsTo g c.trace T := fun u hu => hhm _ (mem_image_of_mem _ hu)
  have hge : ∀ u ∈ c.trace, a.f (g u) = φ u := fun u hu => hhe _ (mem_image_of_mem _ hu)
  have hgi : InjOn g c.trace := fun u hu v hv e => huniq v hv u (hch hu) (by rw [← hge u hu, e, hge v hv])
  obtain ⟨h1, h2⟩ := N27_4.map_simple_trace htc subset_rfl hgc hgi hc
  refine ⟨c.map g, h1, ?_, ?_, ?_, ?_⟩
  · have hs : pt 0 ∈ c.trace := hc0 ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    rw [N53_2Fin.start_map_on hgc, hc0]
    refine t3 (hgm hs) ⟨zero_mem_closure_half, show a.f (pt 0) ∈ S from alt_zero hJ C ▸ D.base⟩ ?_
    rw [hge _ hs, alt_zero hJ C]
    exact ok.launch
  · rw [h2]
    rintro _ ⟨u, hu, rfl⟩
    exact (hgm hu).1
  · rw [N17_2Chart.map_map htc t1 subset_rfl hgc hgm t2, N17_2Chart.map_congr (f := a.f ∘ g) (g := φ) subset_rfl hge]
  · rw [h2]
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨g u, mem_image_of_mem _ hu, hge u hu⟩

end Lib.N11_4Wlk.Rus
end IGBlueprint
