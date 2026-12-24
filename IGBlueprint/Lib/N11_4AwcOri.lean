import IGBlueprint.Lib.N11_4AwcChd

/-!
# Node 11.4, `ChartStepC`: near the end each side of the chart lies on its own shore

`Arm`: the near part of a flank with a shield as a path from the end. `launch_in`: near the end the inside of the chord goes into the domain
of the key. `orient`: so the sides of the two charts correspond.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Awc

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N11_4Awt IGBlueprint.Lib.N11_4Arb
open IGBlueprint.Lib.N11_4Rdg (bar flk shoreOf)
open IGBlueprint.Lib.N11_4Wlk (Fit)
open IGBlueprint.Lib.N11_4FrC (line_cl line_off pole_off turn_ne exch_half)
open IGBlueprint.Lib.N11_4Wlk.Rch (shore_wall shore_bar ray_off end_win)

local notation "I" => unitInterval

variable {J : Junction} {Z P S : Set Sph} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : ArrChord} {U : Set Sph} {f : SphereMap}

/-- The near part of the flank with a shield on the side `t`, as a path from the end. -/
structure Arm (J : Junction) (Z : Set Sph) (k : Key) (t : Side) (g : ℝ → Sph) (s τ : ℝ) : Prop where
  s0 : 0 ≤ s
  st : s ≤ τ
  cont : ContinuousOn g (Icc 0 τ)
  inj : InjOn g (Icc 0 τ)
  im : g '' Icc 0 τ = shoreOf J k t
  zero : g 0 = J.e.turn (pt 0)
  near : ∀ u ∈ Icc 0 s, g u ∈ J.e.near (-(5 * J.L))
  late : ∀ u ∈ Icc s τ, g u ∈ Z ∨ g u ∉ J.e.near (-(14 * J.L))
  sep : ∀ u ∈ Icc s τ, g u ∈ Win J → g u ∉ shoreOf J k t.opp

theorem exists_arm (hS : SplitB J Z x) {t : Side} (ht : J.e.wallValue (J.p.wall t) ≠ 0) :
    ∃ (g : ℝ → Sph) (s τ : ℝ), Arm J Z (x.key J .redraw) t g s τ := by
  obtain ⟨g, s, τ, h0, h1, h2, c, i, -, b, z, n, l, e⟩ := hS t ht
  have hs : Icc 0 τ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl h2
  have hs' : Icc s τ ⊆ Icc s 1 := Icc_subset_Icc le_rfl h2
  exact ⟨g, s, τ, h0, h1, c.mono hs, i.mono hs, by rw [b, shore_bar ht], z, n, fun u hu => l u (hs' hu), fun u hu => e u (hs' hu)⟩

theorem shore_cl (F : FlanksA J P Z x) (t : Side) : shoreOf J (x.key J .redraw) t ⊆ closure half := by
  by_cases ht : J.e.wallValue (J.p.wall t) = 0
  · rw [shore_wall ht]
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨y, -, rfl⟩
    exact line_cl y
  · rw [shore_bar ht]
    exact (F.facts.sub t ht).1.trans (F.facts.arc t ht).2.1

theorem flk_shore (hJ : Fit J) (F : FlanksA J P Z x) {t : Side} {p : Sph} (hp : p ∈ flk J (dep x) t) (hn : p ∈ J.e.near (-(5 * J.L))) :
    p ∈ shoreOf J (x.key J .redraw) t := by
  by_cases ht : J.e.wallValue (J.p.wall t) = 0
  · rw [shore_wall ht]
    exact (F.facts.wall t ht).1 ⟨hp, near_sub _ (by linarith [hJ.pos]) hn⟩
  · rw [shore_bar ht]
    by_contra h
    exact (F.facts.sub t ht).2 ⟨hp, h⟩ hn

/-- Within `6L` and off `Z` the cut of the chord is in the cut of the key. -/
theorem cut_near (hJ : Fit J) (F : FlanksA J P Z x) (hR : RestA J x) (hS : SplitB J Z x) {p : Sph} (hp : p ∈ arrCut J .redraw x)
    (hn : p ∈ J.e.near (-(6 * J.L))) (hZ : p ∉ Z) : p ∈ gcut J (x.key J .redraw) := by
  rw [N11_4Aws.arrCut_eq] at hp
  rcases hp with (hp | hp) | hp
  · exact low_gcut hp
  · obtain ⟨t, hp⟩ := mem_iUnion.1 hp
    by_cases ht : J.e.wallValue (J.p.wall t) = 0
    · exact low_gcut (ray_off t ((F.facts.wall t ht).1 ⟨hp, near_sub _ (by linarith [hJ.pos]) hn⟩))
    · obtain ⟨g, s, τ, h0, h1, h2, c, i, im, b, z, n, l, e⟩ := hS t ht
      rw [← im] at hp
      obtain ⟨u, hu, rfl⟩ := hp
      rcases le_total u τ with h | h
      · exact shore_gcut (t := t) (by rw [shore_bar ht, ← b]; exact mem_image_of_mem g ⟨hu.1, h⟩)
      · rcases l u ⟨h1.trans h, hu.2⟩ with k | k
        · exact absurd k hZ
        · exact absurd (near_sub _ (by linarith [hJ.pos]) hn) k
  · exact slit_gcut (path_near hR hp hn)

theorem end_Z (hP : SeatA J P Z) : J.e.turn (pt 0) ∉ Z := fun h =>
  disjoint_left.1 hP.hull h (Or.inr (Or.inr ⟨subset_closure (point_near J _), N11_4FrC.turn_cl J.e zero_mem_closure_half⟩))

theorem chd_line (ok : ChdA J x r N₀ B₀) (y : ℝ) : (x.zoomed J .redraw).f (realPt y) ∈ arrCut J .redraw x := by
  have hE : Extended (x.zoomed J .redraw).f half (x.zoomed J .redraw).region := ok.good.2.1
  exact N11_4Wlk.Rch.comp_cut (chd_isComp ok) (hE.2.image_closure (mem_image_of_mem _ (line_cl y)) |> fun h => by
    rwa [show (x.zoomed J .redraw).f '' half = _ from hE.1.2.2.1.image_eq] at h) (N77_3Fin.Sup.ext_out hE (line_cl y) (line_off y))

theorem gcut_near (F : FlanksA J P Z x) (hR : RestA J x) {p : Sph} (hw : p ∈ Win J) (hp : p ∈ gcut J (x.key J .redraw)) :
    p ∈ arrCut J .redraw x := by
  rcases hp with ((h | h) | h) | h
  · exact half_arrCut x h
  · exact absurd hw h
  · obtain ⟨h', -, -, hU, -⟩ := hR.rest
    exact path_cut x (hU ▸ Or.inl h)
  · obtain ⟨t, ht⟩ := mem_iUnion.1 h
    exact shore_arrCut F t ht

/-- Near the tip all points off the cut are in the region of the chord. -/
theorem tip_in (hJ : Fit J) (ok : ChdA J x r N₀ B₀) :
    ∀ᶠ y in 𝓝 ((x.zoomed J .redraw).f (pt 0)), y ∉ arrCut J .redraw x → y ∈ (x.zoomed J .redraw).region := by
  set F := (x.back J .redraw).run with hF
  have hE : Extended (x.zoomed J .redraw).f half (x.zoomed J .redraw).region := ok.good.2.1
  have hF0 : F 0 = (x.zoomed J .redraw).f (pt 0) := chd_back_start ok
  have h0h : F 0 ∈ half := by
    obtain ⟨z, hz, e⟩ := ok.launch
    rw [hF0]
    exact (fit_box_near hJ).1.2.2 ⟨z, hz.1, e⟩
  have hfin := finite_side
  rw [← hF0]
  refine N11_4Aws.near_tip (B := halfᶜ ∪ ⋃ t, flk J (dep x) t) (N11_3Fin.run_cont _) (chd_back_simple ok)
    (N17_2Far.isOpen_half.isClosed_compl.union (isClosed_iUnion_of_finite (N11_4Aws.flk_closed x))) ?_ h0h ?_ (chd_isComp ok) ?_
  · rw [N11_4Aws.arrCut_eq, ← chd_back_trace]; rfl
  · rintro (h | h)
    · exact h h0h
    · obtain ⟨t, w, hw, e⟩ := mem_iUnion.1 h
      have h1 : arrShift J .redraw x w = arrShift J .redraw x x.P.finish := e.trans (hF0.trans (by rw [← ok.tip]; rfl))
      exact ok.tip_off t ((arrShift J .redraw x).injective h1 ▸ hw)
  · rw [hF0]
    have h := hE.2.image_closure (mem_image_of_mem _ zero_mem_closure_half)
    rwa [show (x.zoomed J .redraw).f '' half = _ from hE.1.2.2.1.image_eq] at h

/-- The end is a limit of common points of the two regions. -/
theorem common_near (hJ : Fit J) (ok : ChdA J x r N₀ B₀) (F : FlanksA J P Z x) (hR : RestA J x) (hS : SplitB J Z x) (hH : HullS J Z S)
    (D : DomB J S (x.key J .redraw) U) : ∃ᶠ y in 𝓝 (J.e.turn (pt 0)), y ∈ (x.zoomed J .redraw).region ∧ y ∈ U := by
  set W := (x.zoomed J .redraw).region with hW
  have hE : Extended (x.zoomed J .redraw).f half W := ok.good.2.1
  obtain ⟨C, hCS, hC, c0, c1, hCU⟩ := D.join
  set a := (x.key J .redraw).2.start with ha
  set e := J.e.turn (pt 0) with he
  have hae : a ≠ e := by
    rw [show a = (x.zoomed J .redraw).f (pt 0) from hR.tip]
    intro h
    obtain ⟨z, hz, h1⟩ := ok.launch
    have h2 := (fit_box_near hJ).1.2.2 ⟨z, hz.1, h1⟩
    rw [show (x.zoomed J .redraw).launch = e from h] at h2
    exact turn_ne J.e h2
  obtain ⟨O, hO, hOo, hOa⟩ := eventually_nhds_iff.1 (tip_in hJ ok)
  rw [show (x.zoomed J .redraw).f (pt 0) = a from hR.tip.symm] at hOa
  -- points of `C` in `U` near the end are off the cut of the chord
  have hoff : ∀ p ∈ C, p ≠ a → p ≠ e → p ∉ arrCut J .redraw x := fun p hp h1 h2 h => by
    have hpU : p ∈ U := hCU ⟨hp, fun h => h.elim h1 h2⟩
    exact dom_sub D hpU (cut_near hJ F hR hS h (hH.near (hCS hp)) (disjoint_left.1 hH.off (hCS hp)))
  have hcl : e ∈ closure (C ∩ (W ∩ U)) := by
    by_contra h
    set A := closure (C ∩ (W ∩ U)) with hA
    obtain ⟨p, hp, hp1, hp2, hp3⟩ := hC.isPreconnected (W ∪ (O \ {e})) (Aᶜ ∩ {a}ᶜ) (hE.1.2.1.1.union (hOo.sdiff isClosed_singleton))
      (isClosed_closure.isOpen_compl.inter isOpen_compl_singleton) (fun p hp => by
        by_cases h1 : p = a
        · exact Or.inl (Or.inr ⟨h1 ▸ hOa, fun h => hae (h1 ▸ h)⟩)
        by_cases h2 : p ∈ A
        · have h3 : p ≠ e := fun h' => h (h' ▸ h2)
          left; left
          by_contra h4
          refine hoff p hp h1 h3 (N11_4Wlk.Rch.comp_cut (chd_isComp ok) (closure_mono (fun q hq => hq.2.1) h2) h4)
        · exact Or.inr ⟨h2, h1⟩) ⟨a, c0, Or.inr ⟨hOa, hae⟩⟩ ⟨e, c1, h, fun h => hae h.symm⟩
    have h1 : p ≠ a := hp3
    have h2 : p ≠ e := by
      rintro rfl
      rcases hp1 with h' | h'
      · exact turn_ne _ (region_half ok h')
      · exact h'.2 rfl
    have h3 : p ∈ W := hp1.elim id fun h' => hO p h'.1 (hoff p hp h1 h2)
    exact hp2 (subset_closure ⟨hp, h3, hCU ⟨hp, fun h => h.elim h1 h2⟩⟩)
  exact (mem_closure_iff_frequently.1 hcl).mono fun y hy => hy.2

/-- **Near the end the inside of the chord goes into the domain of the key.** -/
theorem launch_in (hJ : Fit J) (ok : ChdA J x r N₀ B₀) (F : FlanksA J P Z x) (hR : RestA J x) (hS : SplitB J Z x) (hH : HullS J Z S)
    (D : DomB J S (x.key J .redraw) U) : ∀ᶠ z in 𝓝[half] pole, (x.zoomed J .redraw).f z ∈ U := by
  have hgo : (x.zoomed J .redraw).f pole = J.e.turn (pt 0) := ok.goal
  have hcut : J.e.turn (pt 0) ∈ arrCut J .redraw x := half_arrCut x (turn_ne _)
  refine N11_4Aws.near_once ok.good.2.1 (chd_isComp ok) D.comp N4_5.pole_mem_closure_half ?_ ?_ (hgo ▸ common_near hJ ok F hR hS hH D)
  · refine N11_4Aws.local_of_conn ok N4_5.pole_mem_closure_half (hgo ▸ hcut) ?_
    rw [hgo, N11_4Aws.arrCut_eq]
    refine N11_4Aws.base_conn ok F (point_near J _) (N11_4FrC.turn_cl J.e zero_mem_closure_half) fun y hy _ => ?_
    obtain ⟨q, hq, hqh⟩ := path_low ok
    exact ⟨_, fun z hz => ⟨hz, fun h => N11_4Aws.end_path ok (mem_singleton_iff.1 h ▸ hz)⟩, path_conn x, hy, q, hq, hqh⟩
  · rw [hgo]
    filter_upwards [(isOpen_near J.e _).mem_nhds (end_win J)] with y hy h using gcut_near F hR hy h

theorem bank_val (ok : ChdA J x r N₀ B₀) {s : Side} {y : ℝ} (hy : y ∈ s.ray) :
    (x.zoomed J .redraw).f (realPt y) ∈ flk J (dep x) (arriveSide J.e s) ∨ (x.zoomed J .redraw).f (realPt y) ∈ arrPath J .redraw x := by
  rcases ok.banks s (mem_image_of_mem _ (mem_image_of_mem realPt hy)) with h | h
  · exact Or.inl (mem_image_of_mem (arrShift J .redraw x) h)
  · exact Or.inr (mem_image_of_mem (arrShift J .redraw x) h)

theorem real_exch : Continuous fun y : ℝ => exchange (realPt y) :=
  (turnHomeo .top).continuous.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal)

/-- **Near the end each side of the chart lies on its own shore.** -/
theorem orient (X : Ctx J S (x.key J .redraw) U f) (ok : ChdA J x r N₀ B₀) (hP : SeatA J P Z) (F : FlanksA J P Z x) (hR : RestA J x)
    (hS : SplitB J Z x) (hH : HullS J Z S) (s : Side) :
    ∃ Y > 0, ∀ y ≥ Y, f (realPt (s.sign * y)) ∈ shoreOf J (x.key J .redraw) (arriveSide J.e s) := by
  have hJ := X.ok
  set φ := (x.zoomed J .redraw).f with hφd
  have hφ : Extended φ half (x.zoomed J .redraw).region := ok.good.2.1
  have hgo : φ pole = J.e.turn (pt 0) := ok.goal
  have e0 : exchange (pt 0) = pole := N33_1Fin.exchange_zero
  -- the values of the chord near the end
  have hnear : ∀ᶠ y : ℝ in 𝓝 0, φ (exchange (realPt y)) ∈ J.e.near (-(5 * J.L)) ∩ (Zᶜ ∩ (arrPath J .redraw x)ᶜ) := by
    have h1 : Continuous fun y : ℝ => φ (exchange (realPt y)) :=
      hφ.2.comp_continuous real_exch fun y => N3_2.mapsTo_exchange (line_cl y)
    refine h1.continuousAt.eventually ?_
    have h2 : φ (exchange (realPt 0)) = J.e.turn (pt 0) := by rw [← hgo, ← e0]; simp [realPt]
    show ∀ᶠ y in 𝓝 (φ (exchange (realPt 0))), _
    rw [h2]
    exact ((isOpen_near J.e _).inter (hP.central.isOpen_compl.inter (path_closed x).isOpen_compl)).mem_nhds
      ⟨point_near J _, end_Z hP, N11_4Aws.end_path ok⟩
  have hin : ∀ᶠ u in 𝓝[half] (pt 0), φ (exchange u) ∈ U := by
    have h1 : Tendsto exchange (𝓝[half] (pt 0)) (𝓝[half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun u hu => exch_half.2 hu⟩
      rw [← e0]
      exact (turnHomeo .top).continuous.continuousAt.mono_left nhdsWithin_le_nhds
    exact h1 (launch_in hJ ok F hR hS hH X.dom)
  obtain ⟨δ, hδ, h, h0, hc, hh, hs⟩ := N11_4Rch.side_keep (N16_1Fin.mob_exchange.pre X.chart.1) (N16_1Fin.mob_exchange.pre hφ) X.pole_U
    (show φ (exchange (pt 0)) = f (exchange (pt 0)) by rw [e0, hgo, X.end_val]) (by
      show ∀ᶠ q in 𝓝 (f (exchange (pt 0))), _
      rw [e0, X.end_val]
      filter_upwards [((isOpen_near J.e _).inter (trace_closed _).isOpen_compl).mem_nhds ⟨end_win J, end_slit X.slit⟩] with q hq u hu v hv e1 e2
      have h3 := X.uniq (N3_2.mapsTo_exchange hu) (N3_2.mapsTo_exchange hv) (by rw [show f (exchange u) = q from e1]; exact hq.1)
        (by rw [show f (exchange u) = q from e1]; exact hq.2) ((show f (exchange v) = q from e2).trans (show f (exchange u) = q from e1).symm)
      rw [← N3_2.exchange_exchange v, h3, N3_2.exchange_exchange]) hin (by
      filter_upwards [hnear] with y hy hU
      have h1 : φ (exchange (realPt y)) ∈ arrCut J .redraw x := by
        by_cases hy0 : y = 0
        · rw [hy0, show realPt 0 = pt 0 by simp [realPt], e0, hgo]; exact half_arrCut x (turn_ne _)
        · rw [N11_4Avc.exch_real hy0]; exact chd_line ok _
      exact dom_sub X.dom hU (cut_near hJ F hR hS h1 (near_sub _ (by linarith [hJ.pos]) hy.1) hy.2.1))
  obtain ⟨ε, hε, hεn⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  set c := min δ ε / 2 with hcd
  have hc0 : 0 < c := by have := lt_min hδ hε; rw [hcd]; linarith
  have hcδ : c < δ := by have := min_le_left δ ε; have := lt_min hδ hε; rw [hcd]; linarith
  have hcε : c < ε := by have := min_le_right δ ε; have := lt_min hδ hε; rw [hcd]; linarith
  have hsub : uIcc 0 (-(s.sign * c)) ⊆ Ioo (-δ) δ := by
    intro y hy
    cases s <;> simp only [Side.sign, neg_one_mul, one_mul, neg_neg, uIcc_of_le hc0.le, uIcc_of_ge (neg_nonpos.2 hc0.le), mem_Icc] at hy <;>
      constructor <;> linarith [hy.1, hy.2]
  set h₁ := h (-(s.sign * c)) with hh1
  have hside : 0 < -(s.sign * h₁) := by
    have h2 := hs _ (hsub right_mem_uIcc)
    cases s
    · simp only [Side.sign, neg_one_mul, neg_neg] at h2 hh1 ⊢
      rw [hh1]; exact h2.1 hc0
    · simp only [Side.sign, one_mul] at h2 hh1 ⊢
      rw [hh1]; linarith [h2.2 (by linarith)]
  refine ⟨(-(s.sign * h₁))⁻¹, inv_pos.2 hside, fun y hy => ?_⟩
  have hy0 : 0 < y := (inv_pos.2 hside).trans_le hy
  have hyi : y⁻¹ ≤ -(s.sign * h₁) := by
    have := inv_anti₀ (inv_pos.2 hside) hy
    rwa [inv_inv] at this
  have hy2 : 0 < y⁻¹ := inv_pos.2 hy0
  obtain ⟨u, hu, e⟩ := intermediate_value_uIcc (hc.mono hsub) (show -(s.sign * y)⁻¹ ∈ uIcc (h 0) (h (-(s.sign * c))) by
    rw [h0, ← hh1]
    cases s
    · simp only [Side.sign, neg_one_mul, neg_neg, inv_neg] at hyi ⊢
      exact mem_uIcc.2 (Or.inl ⟨hy2.le, hyi⟩)
    · simp only [Side.sign, one_mul] at hyi ⊢
      exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩))
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [h0] at e
    have : s.sign * y ≠ 0 := mul_ne_zero (by cases s <;> simp [Side.sign]) hy0.ne'
    exact neg_ne_zero.2 (inv_ne_zero this) e.symm
  have huε : u ∈ Metric.ball (0 : ℝ) ε := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    cases s <;> simp only [Side.sign, neg_one_mul, one_mul, neg_neg, uIcc_of_le hc0.le, uIcc_of_ge (neg_nonpos.2 hc0.le), mem_Icc] at hu <;>
      constructor <;> linarith [hu.1, hu.2]
  have hray : -u⁻¹ ∈ s.ray := by
    show 0 < s.sign * _
    cases s <;> simp only [Side.sign, neg_one_mul, one_mul, neg_neg, uIcc_of_le hc0.le, uIcc_of_ge (neg_nonpos.2 hc0.le), mem_Icc] at hu ⊢
    · exact inv_pos.2 (hu.1.lt_of_ne hu0.symm)
    · exact neg_pos.2 (inv_lt_zero.2 (hu.2.lt_of_ne hu0))
  have h3 : f (exchange (realPt (h u))) = φ (exchange (realPt u)) := hh u (hsub hu)
  have h4 := hεn u huε
  rw [e, exch_side s hy0] at h3
  rw [h3]
  refine flk_shore hJ F ?_ h4.1
  rw [N11_4Avc.exch_real hu0] at h4 ⊢
  exact (bank_val ok hray).resolve_right h4.2.2

end Lib.N11_4Awc
end IGBlueprint
