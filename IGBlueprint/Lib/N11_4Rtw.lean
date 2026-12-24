import IGBlueprint.Lib.N11_4RtwReg
import IGBlueprint.Lib.N11_4RtwArc
import IGBlueprint.Lib.N11_4RmtCar
import IGBlueprint.Lib.N11_4Rdm2Trm
import IGBlueprint.Lib.N11_4RdmBank

/-! # Node 11.4: `TwinPartB`, two middle chords after the same path whose labels match near the ends

`twinPartB`. The flanks match near both ends (`N11_4Rmt.flanks_at`). The path is inside the window at the bottom and off the window at the top, so
`Pairing.agrees` and `Pairing.order` give the domains and the order of the accesses. The arcs match at the top since the crossing is far below
(`drop_head`), and at the bottom since both arcs follow the same crossing (`drop_common`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Rtw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.R11w.Rdm IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Rgd (mcd)
open IGBlueprint.Lib.N11_4Rok (area_high box_far)
open IGBlueprint.Lib.N11_4Rmt (flanks_at cross_ends drop_head top_through arc_flank rev_start' rev_finish')

variable {k : ℝ} {p : Profile} {L D D₀ D₁ a : ℝ} {A : Scheme} {J₀ J₁ : Junction} {C : Copy A} {w w' : Walks} {d d' : ChordData} {u m m' : Curve}

/-- The size of the path, with the height of the box. -/
theorem path_bound (hB : Based p L A J₀ J₁) (hu : (box₀ J₀).front u) (hc : (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).trace ⊆ closure half) :
    ∀ q ∈ (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).trace, ∃ z : ℂ, q = pt z ∧ ‖z‖ ≤ Real.exp (max (4 * J₀.L) J₀.H - h₀ J₀ D₀) := by
  set c := Real.exp (-(J₀.e.sign * -(h₀ J₀ D₀))) with hcdef
  have c0 : 0 < c := Real.exp_pos _
  have ec : c = Real.exp (-(h₀ J₀ D₀)) := by
    rw [hcdef, hB.bot, show End.bottom.sign = -1 from rfl, neg_one_mul, neg_neg]
  have tr : (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).trace = dilation c '' u.trace := N6_3Fin.map_trace_of (cont_zoom J₀.e (-(h₀ J₀ D₀))) u
  have huc : u.trace ⊆ closure half := fun q hq => by
    have h1 : dilation c q ∈ closure half := hc (tr ▸ mem_image_of_mem _ hq)
    have h2 := Lib.PocketExist.mapsTo_dil_closure (inv_pos.2 c0) h1
    have h3 : dilation c⁻¹ (dilation c q) = q := by
      induction q using OnePoint.rec with
      | infty => rfl
      | coe z =>
        show pt (((c⁻¹ : ℝ) : ℂ) * ((c : ℂ) * z)) = pt z
        rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ c0.ne', Complex.ofReal_one, one_mul]
    rwa [h3] at h2
  have e0 : u = zoomEnd J₀.e (-0) u := by rw [neg_zero, zoom_nil]
  intro q hq
  rw [tr] at hq
  obtain ⟨v, hv, rfl⟩ := hq
  obtain ⟨z, rfl, hz⟩ := depart_bound hB.ends.ok₀ hB.bot (h := 0) le_rfl hu e0 huc v hv
  refine ⟨(c : ℂ) * z, rfl, ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos c0, ec, sub_eq_add_neg, add_comm, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le

/-- An arc does not come back to the path. -/
theorem arc_off (hB : Based p L A J₀ J₁) {F : Side → Curve} {P : Curve} {ρ : Side → ℝ} {x : MidChord} (hS : Site F P.trace x.d P.finish ρ)
    (hx : x.D₁ = D₁) (h : x.Arc J₀ J₁ .redraw m) {c₀ : ℝ} (hP : ∀ q ∈ P.trace, ∃ z : ℂ, q = pt z ∧ ‖z‖ ≤ Real.exp c₀)
    (hf : c₀ < h₁ J₁ D₁ - 20 * J₁.L) : ∀ s ∈ Ioc (0 : ℝ) 1, m.run s ∉ P.trace := by
  subst hx
  intro s hs hq
  rcases hs.2.eq_or_lt with rfl | h1
  · obtain ⟨z, e, hz⟩ := hP _ hq
    have ok := hB.ends.ok₁
    have e1 : (zoomEnd J₁.e (h₁ J₁ x.D₁) m).finish = dilation (Real.exp (-(J₁.e.sign * h₁ J₁ x.D₁))) m.finish :=
      N62_6Fin.finish_map' (cont_zoom J₁.e (h₁ J₁ x.D₁)).continuousOn
    have h2 := (area_high ok (image_mono (fun _ h => h.1) h.finish : (zoomEnd J₁.e (h₁ J₁ x.D₁) m).finish ∈ (box₁ J₁).box.area)).2
    rw [e1, hB.top, show m.finish = pt z from e, show End.top.sign * h₁ J₁ x.D₁ = h₁ J₁ x.D₁ from one_mul _] at h2
    have h3 := box_far (Real.exp_lt_exp.2 hf) hz
    exact N10_8Fin.high_not_low (N14_1FinTrcFwd.high_of_not_low (by linarith [ok.pos]) h2) h3
  · exact hS.region_off (h.inside ⟨s, ⟨hs.1, h1⟩, rfl⟩) (Or.inr hq)

/-- The case of a large depth `a`. -/
theorem twins_deep (hB : Based p L A J₀ J₁) (T : Tied p L J₀ J₁ C D D₀ D₁) {c₀ R : ℝ} (hc₀ : c₀ = max (4 * J₀.L) J₀.H) (ha : |c₀| + 1 ≤ a)
    (hR : a + |c₀| + 21 * L ≤ R) (hD : 40 * L < D) (hD2 : 2 * R < D) : TwinsB k p C L D J₀ J₁ D₀ D₁ a R := by
  intro w hw w' hw' he d d' u m m' pI pI' ok ok' arc arc' hm
  have ok₀ := hB.ends.ok₀
  have ok₁ := hB.ends.ok₁
  have L0 : 0 < L := hB.len ▸ ok₀.pos
  have eL₀ : J₀.L = L := hB.len
  have eL₁ : J₁.L = L := hB.ends.scale.symm.trans hB.len
  have ep₁ : J₁.p = p := hB.ends.profile.symm.trans hB.prof
  have cle := le_abs_self c₀
  have cn := abs_nonneg c₀
  have val : ∀ e, (A e).valid p e L := fun e => by
    cases e
    · have := ok₀.valid; rwa [hB.lab₀, hB.prof, hB.bot, eL₀] at this
    · have := ok₁.valid; rwa [hB.lab₁, ep₁, hB.top, eL₁] at this
  have low₀ := T.low₀
  have low₁ := T.low₁
  -- heights of the boxes and of the shields
  have cast : ∀ {n : ℕ}, n ≤ 1 → 0 ≤ (n : ℝ) * L ∧ (n : ℝ) * L ≤ L := fun {n} hn => by
    have h1 : (n : ℝ) ≤ 1 := by exact_mod_cast hn
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    constructor <;> nlinarith
  have a₀ := cast ok₀.small.1
  have a₁ := cast ok₁.small.1
  have b₀ := cast (max_le ok₀.small.1 ok₀.small.2.1)
  have b₁ := cast (max_le ok₁.small.1 ok₁.small.2.1)
  have eh₀ : h₀ J₀ D₀ = D₀ + J₀.a * L := by rw [← eL₀]; rfl
  have eh₁ : h₁ J₁ D₁ = D₁ + J₁.a * L := by rw [← eL₁]; rfl
  have ed₀ : J₀.deep D₀ = D₀ + ((max J₀.a J₀.b : ℕ) : ℝ) * L := by rw [← eL₀]; rfl
  have ed₁ : J₁.deep D₁ = D₁ + ((max J₁.a J₁.b : ℕ) : ℝ) * L := by rw [← eL₁]; rfl
  -- the labels
  obtain ⟨g1, -, -, g4⟩ := hm .bottom
  obtain ⟨g1', -, -, g4'⟩ := hm .top
  simp only [T.deep₀, T.hgt₀] at g1 g4
  simp only [T.deep₁, T.hgt₁] at g1' g4'
  have f₀ := flanks_at L0 val hD hw hw' he g1
  have f₁ := flanks_at L0 val hD hw hw' he g1'
  -- the path
  have hu : (box₀ J₀).front u := by
    have h1 := ok.front
    have h2 : (mcd J₀ D₀ D₁ w u d).past J₀ .redraw = u := zoom_neg_cancel J₀.e (h₀ J₀ D₀) u
    rw [h2] at h1
    exact h1
  obtain ⟨S, eS⟩ := site_of hw.1.1 hB.bot hB.top ok pI
  obtain ⟨S', eS'⟩ := site_of hw'.1.1 hB.bot hB.top ok' pI'
  set P := zoomEnd J₀.e (-(h₀ J₀ D₀)) u with hP
  have Pc : P.trace ⊆ closure half := fun q hq => (S.sub hq).elim (fun h => by
    rw [mem_singleton_iff.1 h, zero_real]; exact real_cl 0) fun h => subset_closure h
  have Pb := path_bound hB hu Pc
  rw [← hc₀] at Pb
  have Pb' : ∀ q ∈ P.trace, ∃ z : ℂ, q = pt z ∧ ‖z‖ ≤ Real.exp c₀ := fun q hq => by
    obtain ⟨z, e, hz⟩ := Pb q hq
    exact ⟨z, e, hz.trans (Real.exp_le_exp.2 (by linarith [a₀.1]))⟩
  have Pin : ∀ r, r ≤ D₀ - a → P.trace ⊆ End.bottom.near r := fun r hr q hq => by
    obtain ⟨z, rfl, hz⟩ := Pb q hq
    exact N11_4Rdp.mem_near_pt.2 (hz.trans_lt (Real.exp_lt_exp.2 (by linarith [a₀.1])))
  have Plow : ∀ r, c₀ < r → ∀ q ∈ P.trace, q ∈ {z | low r z} := fun r hr q hq => by
    obtain ⟨z, rfl, hz⟩ := Pb' q hq
    have h1 := box_far (h := 0) (ℓ := -r) (R := Real.exp c₀) (Real.exp_lt_exp.2 (by linarith)) hz
    have e : dilation (Real.exp (-0)) (pt z) = pt z := by
      show pt (((Real.exp (-0) : ℝ) : ℂ) * z) = pt z
      simp
    rwa [e, neg_neg] at h1
  have off : ∀ r, ∀ z ∈ {z | low r z}, z ∉ End.top.near r := fun r z hz h => N10_8Fin.high_not_low (IGBlueprint.Lib.N11_4.near_top.1 h) hz
  -- the chords
  have pair : ∀ (e : End) (r : ℝ), (∀ t, OrderedMatch (e.near r) (flanks w t) (flanks w' t)) → (P.trace ⊆ e.near r ∨ Disjoint P.trace (e.near r)) →
      Pairing (flanks w) (flanks w') P.trace d d' P.finish (rdW k p) (e.near r) := fun e r h1 h2 => by
    refine ⟨S, S', N10_9Fin.isOpen_near e r, ?_, h1, h2⟩
    have h3 := reg_same hw.1.1 hw'.1.1 h1
    rw [eS, eS', sdiff_inter_right_comm, sdiff_inter_right_comm, h3]
  have F₀ : ∀ t, OrderedMatch (End.bottom.near (D₀ - a)) (flanks w t) (flanks w' t) := fun t =>
    ordered_anti (N10_9Fin.near_mono (by linarith [b₀.2])) (f₀ t)
  have F₁ : ∀ t, OrderedMatch (End.top.near (D₁ - a)) (flanks w t) (flanks w' t) := fun t =>
    ordered_anti (N10_9Fin.near_mono (by linarith [b₁.2])) (f₁ t)
  have W₀ := pair .bottom _ F₀ (Or.inl (Pin _ le_rfl))
  have W₁ := pair .top _ F₁ (Or.inr (disjoint_left.2 fun q hq h => off _ q (Plow _ (by linarith) q hq) h))
  -- the arcs
  obtain ⟨c1, c2⟩ := cross_ends (D₀ := D₀) hB hu
  have s : P.finish = m.start := (arc.start.trans S.launch).symm
  have s' : P.finish = m'.start := (arc'.start.trans S'.launch).symm
  have hfar : c₀ < h₁ J₁ D₁ - 20 * J₁.L := by rw [eh₁, eL₁]; linarith [a₁.1]
  have o := arc_off hB S rfl arc Pb' hfar
  have o' := arc_off hB S' rfl arc' Pb' hfar
  have M₀ : OrderedMatch (End.bottom.near (h₀ J₀ D₀ - R)) m m' :=
    drop_common (N10_9Fin.isOpen_near _ _) (Pin _ (by linarith [a₀.2]) (c2 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)) arc.simple arc'.simple (c1.trans s) (c1.trans s')
      (fun t ht h => o t ht (c2 h)) (fun t ht h => o' t ht (c2 h)) g4
  have M₁ : OrderedMatch (End.top.near (h₁ J₁ D₁ - R)) m m' :=
    drop_head (N11_4Rdp.isOpen_low (h₁ J₁ D₁ - R)) (off _) arc.simple arc'.simple (c2.trans (Plow _ (by linarith [a₁.1])))
      (c2.trans (Plow _ (by linarith [a₁.1]))) (c1.trans s) (c1.trans s') g4'
  have hf : ∀ {v : Walks}, v ∈ C.wTest p L D → ∀ t, halfChord (flanks v t) ∧ (flanks v t).Simple := fun {v} hv t =>
    ⟨arc_flank v t ▸ (hv.1.2 t false).2, arc_flank v t ▸ (hv.1.2 t false).1⟩
  refine ⟨?_, ⟨?_, ?_, fun t => ?_, ?_⟩, ⟨?_, ?_, fun t => ?_, ?_⟩⟩
  · -- the key
    refine Prod.ext rfl (Prod.ext (Prod.ext (funext fun t => ?_) rfl) (Prod.ext (funext fun t => ?_) rfl))
    · show J₀.nearArc (J₀.deep D₀) (flanks w t) = J₀.nearArc (J₀.deep D₀) (flanks w' t)
      exact N11_4Rdp.nearArc_match hB.bot (r := J₀.deep D₀ - R) (by rw [eL₀]; linarith) (hf hw t).1 (hf hw' t).1 (f₀ t)
    · have e : ∀ c : Curve, J₁.nearArc (J₁.deep D₁) c = (zoomEnd .top (J₁.deep D₁) c.rev).through (atLevel (-(20 * J₁.L))) := fun c => by
        unfold Junction.nearArc
        rw [hB.top, zoom_rev]
        show (Curve.rev _).through (atLevel ((1 : ℝ) * (-(20 * J₁.L)))) = _
        rw [one_mul]
      have hi : ∀ c : Curve, halfChord c → high (-(20 * J₁.L)) (dilation (Real.exp (-(End.top.sign * J₁.deep D₁))) (c.rev.run 0)) := fun c hc => by
        rw [show c.rev.run 0 = pole from (rev_start' c).trans hc.2.1]
        exact Or.inl rfl
      have lo : ∀ c : Curve, halfChord c → low (-(20 * J₁.L)) (dilation (Real.exp (-(End.top.sign * J₁.deep D₁))) (c.rev.run 1)) := fun c hc => by
        rw [show c.rev.run 1 = pt 0 from (rev_finish' c).trans hc.1]
        refine Or.inl ?_
        show pt (_ * 0) = pt 0
        rw [mul_zero]
      show J₁.nearArc (J₁.deep D₁) (flanks w t) = J₁.nearArc (J₁.deep D₁) (flanks w' t)
      rw [e, e]
      exact top_through (r := J₁.deep D₁ - R) (by rw [eL₁]; linarith) (orderedMatch_rev (hf hw t).2 (hf hw' t).2 (f₁ t)) (hi _ (hf hw t).1)
        (hi _ (hf hw' t).1) (lo _ (hf hw t).1) (lo _ (hf hw' t).1)
  · rw [hB.bot]; exact W₀.agrees
  · rw [hB.bot]; exact W₀.order
  · rw [hB.bot]; exact F₀ t
  · rw [hB.bot]; exact ordered_anti (N10_9Fin.near_mono (by linarith [a₀.2])) M₀
  · rw [hB.top]; exact W₁.agrees
  · rw [hB.top]; exact W₁.order
  · rw [hB.top]; exact F₁ t
  · rw [hB.top]; exact ordered_anti (N10_9Fin.near_mono (by linarith [a₁.2])) M₁

/-- `SameNear` for a smaller depth. -/
theorem SameNear.mono {J : Junction} {h h' : ℝ} (hh : h ≤ h') {x y : MidChord} (H : SameNear J h x y m m') : SameNear J h' x y m m' :=
  have s : J.e.near h' ⊆ J.e.near h := N10_9Fin.near_mono hh
  ⟨N11_1FinDefs.agrees_mono s H.agree, H.order.mono s, fun t => ordered_anti s (H.flank t), ordered_anti s H.arc⟩

/-- **P4. Two admissible chords with the same missing ends and the same path between the shields, whose labels match near the ends, agree near
the ends.** For any condition `Adm` on the labels. -/
theorem twinPartB (k : ℝ) (p : Profile) (Adm : Profile → ℝ → Scheme → Prop) : TwinPartB k p Adm := by
  refine Eventually.of_forall fun L A _ J₀ J₁ hB => ⟨40 * L + 1, fun a => ?_⟩
  set c₀ := max (4 * J₀.L) J₀.H with hc
  set b := max a (|c₀| + 1) with hb
  filter_upwards [eventually_ge_atTop (b + |c₀| + 21 * L)] with R hR C D D₀ D₁ hD T hcl
  have h := twins_deep (k := k) (a := b) hB T hc (le_max_right _ _) hR (by linarith) (by linarith [hcl.1])
  intro w hw w' hw' he d d' u m m' h1 h2 h3 h4 h5 h6 h7
  obtain ⟨g1, g2, g3⟩ := h w hw w' hw' he d d' u m m' h1 h2 h3 h4 h5 h6 h7
  have hab := le_max_left a (|c₀| + 1)
  exact ⟨g1, SameNear.mono (by linarith) g2, SameNear.mono (by linarith) g3⟩

end IGBlueprint.Lib.N11_4Rtw
