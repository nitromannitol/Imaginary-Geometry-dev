import IGBlueprint.Lib.N11_4WlkRchShr
import IGBlueprint.Lib.S2_N11_4DepartureDesign
import IGBlueprint.Lib.N11_4WlkChd
import IGBlueprint.Lib.N11_4WlkFrC

/-!
# Node 11.4, `ChartStepR`: the key of a chord

`bars_of`: the near parts of the flanks of a chord. `Ctx.orient`: next to the end, the side `s` of the chart of the domain lies on the
flank on the physical side `departSide s`. There the domain agrees with the region of the chord, whose two banks lie on its two flanks.

Copy of `N11_4RchKey` for a walk, written by `scratch/F114K/go2.py`: `Fit J` for `Fit J`, `Chd` for `x.OK J .redraw`, the level `6L`
for `5L`; the proofs are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Wlk.Rch

open IGBlueprint.Lib.N11_4Rch

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg
open IGBlueprint.Lib.N11_4FrC (wl on_line line_off line_cl pole_off U_half turn_ne turn_cl line_turn turn_win box_valid line_K)

variable {J : Junction} {r₀ : ℝ} {K₁ U₀ S P : Set Sph} {U : Set Sph} {f : SphereMap} {x : DepChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}

theorem win_14 (hJ : Fit J) : Win J ⊆ J.e.near (-(14 * J.L)) := near_sub _ (by linarith [hJ.pos])

/-- The flanks are off the box. -/
theorem flk_area (hJ : Fit J) (hP : Disjoint P (J.box .free).F.box.area) (hf : FlankFacts J P x) (t : Side) :
    Disjoint (flk J x t) (J.box .free).F.box.area := disjoint_left.2 fun _ h h' =>
  disjoint_left.1 hP (hf.inP t ⟨h, area_near hJ (by norm_num) h'⟩) h'

theorem bars_of (hJ : Fit J) (D : FreeDomain J r₀ K₁ U₀ S) (hP : Disjoint P (J.box .free).F.box.area) (hPK : P ∩ K₁ ⊆ (Win J)ᶜ)
    (hf : FlankFacts J P x) (hk : KeyFits J K₁ x) : Bars J K₁ (x.key J) := by
  have hw : ∀ t, J.e.wallValue (J.p.wall t) = 0 → ∀ p ∈ bar J (x.key J) t, p ∈ J.e.near (-(19 * J.L)) → p ∈ closure t.physicalRay :=
    fun t ht p hp hn => ((hf.wall t ht).2 hp).resolve_right fun h => h hn
  refine ⟨fun t => ?_, fun t p hp hpw => ?_, hw, fun t ht => ?_, fun t p hc hpw hs hp => ?_⟩
  · by_cases ht : J.e.wallValue (J.p.wall t) = 0
    · exact disjoint_left.2 fun p h h' =>
        ray_off t (hw t ht p h (area_near hJ (by norm_num) h')) ((box_valid hJ).2.2 h')
    · exact (flk_area hJ hP hf t).mono_left (hf.sub t ht).1
  · by_cases ht : J.e.wallValue (J.p.wall t) = 0
    · exact line_K D (ray_off t (hw t ht p hp (win_19 hJ hpw))) hpw
    · exact fun h => hPK ⟨hf.inP t ⟨(hf.sub t ht).1 hp, win_14 hJ hpw⟩, h⟩ hpw
  · obtain ⟨-, h1, g, g1, g2, g3, g4, g5, g6⟩ := hf.arc t ht
    exact ⟨(hf.sub t ht).1.trans h1, g, g1, g2, g3, g4, g5, g6⟩
  · by_cases ht : J.e.wallValue (J.p.wall t.opp) = 0
    · have h1 : p ∈ closure t.opp.physicalRay := hw _ ht p hp (win_19 hJ hpw)
      by_cases ht' : J.e.wallValue (J.p.wall t) = 0
      · rw [show shoreOf J (x.key J) t = closure t.physicalRay from ite_eq_left ht'] at hs
        exact both_rays hs h1 hpw
      · rw [show shoreOf J (x.key J) t = bar J (x.key J) t from ite_eq_right ht'] at hs
        refine hk.apart t.opp p hc hpw ?_ ?_
        · rw [show shoreOf J (x.key J) t.opp = closure t.opp.physicalRay from ite_eq_left ht]; exact h1
        · rw [show t.opp.opp = t by cases t <;> rfl]; exact (hf.sub t ht').1 hs
    · exact hk.apart t p hc hpw hs ((hf.sub _ ht).1 hp)

theorem mem_depCut {p : Sph} : p ∈ depCut J .redraw x ↔ p ∉ half ∨ ∃ t, p ∈ flk J x t := by
  have e : depCut J .redraw x = halfᶜ ∪ ⋃ t, flk J x t := by
    unfold depCut flk
    rw [image_union, depShift_compl_half, image_iUnion]
  rw [e, mem_union, mem_iUnion]
  rfl

/-- In `near (-5L)` the flanks of the chord are their near parts. -/
theorem flk_near (hJ : Fit J) (hf : FlankFacts J P x) {t : Side} {p : Sph} (hn : p ∈ J.e.near (-(6 * J.L))) (hp : p ∈ flk J x t) :
    p ∈ shoreOf J (x.key J) t := by
  by_cases ht : J.e.wallValue (J.p.wall t) = 0
  · rw [show shoreOf J (x.key J) t = closure t.physicalRay from ite_eq_left ht]
    exact (hf.wall t ht).1 ⟨hp, near_sub _ (by linarith [hJ.pos]) hn⟩
  · rw [show shoreOf J (x.key J) t = bar J (x.key J) t from ite_eq_right ht]
    by_contra h
    exact (hf.sub t ht).2 ⟨hp, h⟩ hn

theorem cut_near (hJ : Fit J) (hf : FlankFacts J P x) {p : Sph} (hn : p ∈ J.e.near (-(6 * J.L))) (hp : p ∈ depCut J .redraw x) :
    p ∈ rcut J K₁ (x.key J) := by
  by_cases hh : p ∈ half
  · obtain ⟨t, ht⟩ := (mem_depCut.1 hp).resolve_left fun h => h hh
    have h1 := flk_near hJ hf hn ht
    by_cases hw : J.e.wallValue (J.p.wall t) = 0
    · rw [show shoreOf J (x.key J) t = closure t.physicalRay from ite_eq_left hw] at h1
      exact absurd hh (ray_off t h1)
    · rw [show shoreOf J (x.key J) t = bar J (x.key J) t from ite_eq_right hw] at h1
      exact mem_rcut.2 (Or.inr ⟨t, h1⟩)
  · exact mem_rcut.2 (Or.inl (Or.inl hh))

/-- The box is in the region of the chord. -/
theorem area_region (hJ : Fit J) (hP : Disjoint P (J.box .free).F.box.area) (hf : FlankFacts J P x) (ok : Chd J x r N₀ B₀) :
    (J.box .free).F.box.area ⊆ (x.zoomed J .redraw).region := by
  have hc : IsPreconnected (J.box .free).F.box.area := by
    have hf : Convex ℝ EndBox.frame := by
      have e : EndBox.frame = {z : ℂ | (-4 : ℝ) ≤ z.re} ∩ {z : ℂ | z.re ≤ 5} ∩ ({z : ℂ | (-4 : ℝ) ≤ z.im} ∩ {z : ℂ | z.im ≤ 4}) := by
        ext z
        simp [EndBox.frame, abs_le, and_assoc]
      rw [e]
      exact ((convex_halfSpace_re_ge _).inter (convex_halfSpace_re_le _)).inter
        ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _))
    exact hf.isPreconnected.image _ (box_valid hJ).1
  have hs : (J.box .free).F.box.area ⊆ (depCut J .redraw x)ᶜ := fun p hp h => by
    rcases mem_depCut.1 h with h | ⟨t, h⟩
    · exact h ((box_valid hJ).2.2 hp)
    · exact disjoint_left.1 (flk_area hJ hP hf t) h hp
  obtain ⟨q, hq1, hq2⟩ := ok.meets
  obtain ⟨z, hz, e⟩ := comp_depCut ok
  have hq2' : q ∈ (J.box .free).F.box.area := hq2
  rw [e] at hq1 ⊢
  rw [connectedComponentIn_eq hq1]
  exact hc.subset_connectedComponentIn hq2' hs

/-- Near the end the inside of the chart of the chord goes into the domain of the key. -/
theorem launch_in (X : Ctx J r₀ K₁ U₀ S (x.key J) U f) (hS : S ⊆ J.e.near (-(6 * J.L)))
    (hP : Disjoint P (J.box .free).F.box.area) (hf : FlankFacts J P x) (hk : KeyFits J K₁ x) (ok : Chd J x r N₀ B₀) :
    ∀ᶠ u in 𝓝[half] (pt 0), (x.zoomed J .redraw).f u ∈ U := by
  set W := (x.zoomed J .redraw).region with hW
  have hφ : Extended (x.zoomed J .redraw).f half W := ok.good.2.1
  have hWc := comp_depCut ok
  have hWs : W ⊆ (depCut J .redraw x)ᶜ := by
    obtain ⟨z, -, h⟩ := hWc
    rw [hW, h]
    exact connectedComponentIn_subset _ _
  have hWh : W ⊆ half := fun p hp => by_contra fun h => hWs hp (mem_depCut.2 (Or.inl h))
  have hl : (x.zoomed J .redraw).launch = J.e.turn (pt 0) := ok.launch
  -- the end is a limit of points in both
  obtain ⟨C, hCS, hC, c0, c1, hCU⟩ := X.red.join
  have hF1 : (J.box .free).F.box.F ⟨1, 0⟩ ∈ W := area_region X.ok hP hf ok ⟨_, F1_frame, rfl⟩
  have hcl : J.e.turn (pt 0) ∈ closure (C ∩ W) := by
    by_contra h
    obtain ⟨p, hp, hp1, hp2⟩ := hC.isPreconnected W (closure (C ∩ W))ᶜ hφ.1.2.1.1 isClosed_closure.isOpen_compl (fun p hp => by
      by_contra k
      rw [mem_union, not_or] at k
      have hp1 : p ∈ closure (C ∩ W) := not_not.1 k.2
      have hpe : p ≠ J.e.turn (pt 0) := fun e => h (e ▸ hp1)
      have hpU : p ∈ U := hCU ⟨hp, hpe⟩
      exact R_sub X.red hpU (cut_near X.ok hf (hS (hCS hp)) (comp_cut hWc (closure_mono inter_subset_right hp1) k.1)))
      ⟨_, c1, hF1⟩ ⟨_, c0, h⟩
    exact hp2 (subset_closure ⟨hp, hp1⟩)
  -- a connected neighbourhood in the region of the chord
  have hO : W ∩ K₁ᶜ ∈ 𝓝[W] (x.zoomed J .redraw).launch := by
    rw [hl]
    exact inter_mem_nhdsWithin W (X.dom.closed.isOpen_compl.mem_nhds X.end_K)
  obtain ⟨V, hV, hVn, hVc⟩ := local_launch ok hf _ hO
  rw [hl] at hVn
  obtain ⟨O, hOo, hO0, hOV⟩ := mem_nhdsWithin.1 hVn
  obtain ⟨p, hpO, hpC, hpW⟩ := mem_closure_iff.1 hcl O hOo hO0
  have hpU : p ∈ U := hCU ⟨hpC, fun e => turn_ne J.e ((show p = _ from e) ▸ hWh hpW)⟩
  have hVs : V ⊆ (rcut J K₁ (x.key J))ᶜ := fun q hq h => hWs (hV hq).1 (hk.low q h (hV hq).2)
  have hVU : V ⊆ U := by
    obtain ⟨z, hz, e⟩ := X.red.comp
    rw [e] at hpU ⊢
    rw [connectedComponentIn_eq hpU]
    exact hVc.subset_connectedComponentIn (hOV ⟨hpO, hpW⟩) hVs
  have ht : Tendsto (x.zoomed J .redraw).f (𝓝[half] (pt 0)) (𝓝[W] (J.e.turn (pt 0))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := (hφ.2 _ N11_4.zero_mem_closure_half).tendsto.mono_left (nhdsWithin_mono _ (subset_closure (s := half)))
      rwa [show (x.zoomed J .redraw).f (pt 0) = J.e.turn (pt 0) from hl] at h1
    · filter_upwards [self_mem_nhdsWithin] with u hu using hφ.1.2.2.1.mapsTo hu
  filter_upwards [ht hVn] with u hu using hVU hu

/-- **Next to the end each side lies on its own shore.** -/
theorem orient (X : Ctx J r₀ K₁ U₀ S (x.key J) U f) (hS : S ⊆ J.e.near (-(6 * J.L)))
    (hP : Disjoint P (J.box .free).F.box.area) (hf : FlankFacts J P x) (hk : KeyFits J K₁ x) (ok : Chd J x r N₀ B₀)
    (s : Side) : ∀ δ > 0, ∃ η, 0 < η ∧ η < δ ∧ f (realPt (s.sign * η)) ∈ shoreOf J (x.key J) (departSide J.e s) := by
  intro δ hδ
  set φ := (x.zoomed J .redraw).f with hφd
  have hφ : Extended φ half (x.zoomed J .redraw).region := ok.good.2.1
  have hl : φ (pt 0) = J.e.turn (pt 0) := ok.launch
  have hnear : ∀ᶠ y : ℝ in 𝓝 0, φ (realPt y) ∈ J.e.near (-(6 * J.L)) := by
    have h1 : ContinuousAt (fun y : ℝ => φ (realPt y)) 0 := continuousOn_univ.1
      (hφ.2.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn fun y _ => line_cl y) |>.continuousAt
    refine h1.eventually ?_
    have h2 : φ (realPt 0) = J.e.turn (pt 0) := by rw [← hl]; simp [realPt]
    show ∀ᶠ y in 𝓝 (φ (realPt 0)), _
    rw [h2]
    exact near_mem_nhds _ _
  obtain ⟨δ₁, hδ₁, h, h0, hc, hh, hs⟩ := side_keep X.chart.1 hφ X.pole_U (hl.trans X.chart.2.1.symm) (by
    rw [X.chart.2.1]
    filter_upwards [X.dom.closed.isOpen_compl.mem_nhds X.end_K] with q hq u hu v hv e1 e2
    exact X.uniq_off hu hv (e1 ▸ hq) (e2.trans e1.symm)) (launch_in X hS hP hf hk ok) (by
    filter_upwards [hnear] with y hy hU
    have h1 := comp_cut (comp_depCut ok) ((N77_3Fin.closure_eq hφ) ▸ mem_image_of_mem _ (line_cl y))
      (N77_3Fin.Sup.ext_out hφ (line_cl y) (line_off y))
    exact R_sub X.red hU (cut_near X.ok hf hy h1))
  have hsign : Continuous fun η : ℝ => s.sign * η := by fun_prop
  have h1 : ∀ᶠ y : ℝ in 𝓝 0, |h y| < δ := by
    have h2 : |h 0| < δ := by rw [h0, abs_zero]; exact hδ
    exact (hc.continuousAt (Ioo_mem_nhds (neg_lt_zero.2 hδ₁) hδ₁)).abs.eventually (gt_mem_nhds h2)
  have h2 : ∀ᶠ y : ℝ in 𝓝 0, y ∈ Ioo (-δ₁) δ₁ := Ioo_mem_nhds (neg_lt_zero.2 hδ₁) hδ₁
  have h3 := ((hsign.tendsto' 0 0 (mul_zero _)).eventually (hnear.and (h1.and h2)))
  obtain ⟨η, ⟨e1, e2, e3⟩, hη⟩ := ((h3.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  have hη' : (0 : ℝ) < η := hη
  have e4 : s.sign * |h (s.sign * η)| = h (s.sign * η) ∧ 0 < |h (s.sign * η)| := by
    cases s
    · have := (hs _ e3).2 (by simp only [Side.sign]; linarith)
      exact ⟨by rw [abs_of_neg this]; simp [Side.sign], abs_pos.2 this.ne⟩
    · have := (hs _ e3).1 (by simp only [Side.sign]; linarith)
      exact ⟨by rw [abs_of_pos this]; simp [Side.sign], abs_pos.2 this.ne'⟩
  refine ⟨_, e4.2, e2, ?_⟩
  rw [e4.1, hh _ e3]
  refine flk_near X.ok hf e1 (flank_banks ok s _ ?_)
  cases s
  · show 0 < (-1 : ℝ) * (-1 * η); linarith
  · show 0 < (1 : ℝ) * (1 * η); linarith

end Lib.N11_4Wlk.Rch
end IGBlueprint
