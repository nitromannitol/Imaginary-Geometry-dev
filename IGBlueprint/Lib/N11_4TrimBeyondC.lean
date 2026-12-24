import IGBlueprint.Lib.N11_4TrimNearCross
import IGBlueprint.Lib.N11_4TrimFirstSep
import IGBlueprint.Lib.N11_4TrimLanding
import IGBlueprint.Lib.N11_4FitChart
import IGBlueprint.Lib.N11_4SemiPartition
import IGBlueprint.Lib.N11_4CardMRestore
import IGBlueprint.Lib.N11_4TrimBarrier

/-! # Node 11.4: from a point of the set cut out, deep at the far end, to the end

A point of the set cut out, on the closed half plane and in the cap of the far end, is joined to the
far end point inside the set cut out, by a closed connected set.  Each of its points lies in the cap,
or on a trimmed flank inside the part of the flank which goes from the cap to the end. -/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

noncomputable section

open MeasureTheory Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

private theorem pt_real_cl (s : ℝ) : pt (s : ℂ) ∈ closure half := by
  have hc : Continuous fun y : ℝ => pt ((s : ℂ) + (y : ℂ) * I) :=
    OnePoint.continuous_coe.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have h0 : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact self_mem_Ici
  have := map_mem_closure hc h0 (t := half) fun y hy => ⟨(s : ℂ) + (y : ℂ) * I, by
    have : (0 : ℝ) < y := hy
    show 0 < ((s : ℂ) + (y : ℂ) * I).im
    simpa using this, rfl⟩
  simpa using this

private theorem turn_cl (e : End) {z : Sph} (hz : z ∈ closure half) : e.turn z ∈ closure half :=
  map_mem_closure (continuous_turn e) hz fun q hq => by
    obtain ⟨w, ew, hw⟩ := tw_turn_half e hq
    rw [ew]
    exact ⟨w, hw, rfl⟩

private theorem real_not_half (s : ℝ) : pt (s : ℂ) ∉ half := by
  rintro ⟨w, hw, h⟩
  have e1 : w = (s : ℂ) := OnePoint.coe_injective h
  have h2 : (0 : ℝ) < w.im := hw
  rw [e1, Complex.ofReal_im] at h2
  exact lt_irrefl _ h2

/-- The part of the line in the cap of an end. -/
private def capLine (e : End) (d : ℝ) : Set Sph :=
  (fun s : ℝ => e.turn (pt (s : ℂ))) '' Icc (-Real.exp (-d)) (Real.exp (-d))

private theorem capLine_compact (e : End) (d : ℝ) : IsCompact (capLine e d) :=
  isCompact_Icc.image ((continuous_turn e).comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal))

private theorem capLine_preconnected (e : End) (d : ℝ) : IsPreconnected (capLine e d) :=
  isPreconnected_Icc.image _
    ((continuous_turn e).comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).continuousOn

private theorem capLine_end (e : End) (d : ℝ) : e.turn (pt 0) ∈ capLine e d :=
  ⟨0, ⟨by have := Real.exp_pos (-d); linarith, (Real.exp_pos _).le⟩, by simp⟩

private theorem capLine_cap (e : End) (d : ℝ) : capLine e d ⊆ closure (e.near d) := by
  rintro _ ⟨s, hs, rfl⟩
  have hR := Real.exp_pos (-d)
  have hc : Continuous fun s : ℝ => e.turn (pt (s : ℂ)) :=
    (continuous_turn e).comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  have hs' : s ∈ closure (Ioo (-Real.exp (-d)) (Real.exp (-d))) := by
    rw [closure_Ioo (by linarith : -Real.exp (-d) ≠ Real.exp (-d))]
    exact hs
  refine map_mem_closure (f := fun s : ℝ => e.turn (pt (s : ℂ))) hc hs' fun u hu => ?_
  show low (-d) (e.turn (e.turn (pt (u : ℂ))))
  rw [turn_turn_end]
  by_cases h0 : u = 0
  · left
    rw [h0, Complex.ofReal_zero]
  · right
    refine ⟨OnePoint.coe_ne_infty _, ?_⟩
    show Real.log ‖(u : ℂ)‖ < -d
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Real.log_lt_iff_lt_exp (abs_pos.2 h0)).2 (abs_lt.2 hu)

private theorem capLine_cl (e : End) (d : ℝ) : capLine e d ⊆ closure half := by
  rintro _ ⟨s, -, rfl⟩
  exact turn_cl e (pt_real_cl s)

private theorem capLine_off (e : End) (d : ℝ) : capLine e d ⊆ halfᶜ := by
  rintro _ ⟨s, -, rfl⟩ h
  obtain ⟨w, ew, hw⟩ := tw_turn_half e h
  rw [turn_turn_end] at ew
  exact real_not_half s (ew ▸ ⟨w, hw, rfl⟩)

private theorem mem_capLine (e : End) (d : ℝ) {w : Sph} (hc : w ∈ closure (e.near d))
    (hl : w ∈ closure half) (hh : w ∉ half) : w ∈ capLine e d := by
  have hlow : e.turn w ∈ closure {q : Sph | low (-d) q} :=
    map_mem_closure (continuous_turn e) hc fun q hq => hq
  have hv : e.turn w ∈ closure half := turn_cl e hl
  have hvh : e.turn w ∉ half := by
    intro k
    obtain ⟨u, eu, hu⟩ := tw_turn_half e k
    rw [turn_turn_end] at eu
    exact hh (eu ▸ ⟨u, hu, rfl⟩)
  have disj : ∀ q : Sph, high (-d) q → q ∈ closure {q : Sph | low (-d) q} → False := by
    intro q hq hcl
    obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 hcl _ (N14_1.isOpen_high (-d)) hq
    rcases y1 with y1 | ⟨y1, y1'⟩ <;> rcases y2 with y2 | ⟨y2, y2'⟩
    · exact OnePoint.coe_ne_infty _ (y2.symm.trans y1)
    · exact y2 y1
    · exact y1 y2
    · exact lt_irrefl _ (y1'.trans y2')
  have key : ∀ v : Sph, v ∈ closure half → v ∉ half → v ∈ closure {q : Sph | low (-d) q} →
      v ∈ (fun s : ℝ => pt (s : ℂ)) '' Icc (-Real.exp (-d)) (Real.exp (-d)) := by
    intro v h1 h2 h3
    induction v using OnePoint.rec with
    | infty => exact (disj _ (Or.inl rfl) h3).elim
    | coe a =>
      have a0 : 0 ≤ a.im := im_nonneg_of_mem_closure_half h1
      have a1 : a.im = 0 := le_antisymm (le_of_not_gt fun k => h2 ⟨a, k, rfl⟩) a0
      have ea : ((a.re : ℝ) : ℂ) = a := Complex.ext (by simp) (by simp [a1])
      refine ⟨a.re, abs_le.1 (le_of_not_gt fun k => ?_), by show pt ((a.re : ℝ) : ℂ) = pt a; rw [ea]⟩
      have hR := Real.exp_pos (-d)
      have hne : a.re ≠ 0 := fun z => by
        rw [z, abs_zero] at k
        linarith
      have ha : a ≠ 0 := fun z => hne (by rw [z]; rfl)
      refine disj _ (Or.inr ⟨fun z => ha (OnePoint.coe_injective z), ?_⟩) h3
      show -d < Real.log ‖a‖
      have en : ‖a‖ = |a.re| := by rw [← Real.norm_eq_abs, ← Complex.norm_real, ea]
      rw [en]
      exact (Real.lt_log_iff_exp_lt (abs_pos.2 hne)).2 k
  obtain ⟨s, hs, es⟩ := key _ hv hvh hlow
  refine ⟨s, hs, ?_⟩
  show e.turn (pt (s : ℂ)) = w
  rw [show pt (s : ℂ) = e.turn w from es, turn_turn_end]

private theorem cut_sub_simple {c : Curve} (hc : c.Simple) (e : End) (Z : Set Sph) :
    (c.cutTo e Z).trace ⊆ c.trace := by
  set a := e.outward c with ha
  have as' : a.Simple := by
    rw [ha]
    unfold End.outward
    split
    · exact hc
    · exact N14_1.simple_rev hc
  have atr : a.trace = c.trace := by
    rw [ha]
    unfold End.outward
    split
    · rfl
    · exact N14_1.trace_rev_eq c
  set b := a.rev with hb
  have bs : b.Simple := N14_1.simple_rev as'
  have τ01 : b.firstTime Z ∈ unitInterval := ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩
  have eq : c.cutTo e Z = (b.part (b.firstTime Z) 1).rev := by
    show (b.after (b.through Z)).rev = _
    rw [N14_1.after_through_simple bs Z]
  rw [eq, N14_1.trace_rev_eq, N15_1.trace_part b τ01.1 τ01.2 le_rfl, ← atr, ← N14_1.trace_rev_eq a, ← hb]
  exact image_mono (Icc_subset_Icc τ01.1 le_rfl)

private theorem closing_cl {J : Junction} {κ : Shape} {t : Side} {P : Piece} (hP : J.flank κ t = some P)
    (hB : P.X.B.valid) {c₀ c : Curve} (hc₀ : halfChord c₀) (hs₀ : c₀.Simple) (D₀ D : ℝ) :
    closing J κ c₀ D₀ D t c ⊆ closure half := by
  set a := c₀.cutTo J.e (cutOf J κ t D₀) with ha
  set f := a.rev.through (extendedLevel J.e (D₀ + P.off + 10 * J.L)) with hf
  set m := dilation (Real.exp (J.e.sign * (D - D₀))) with hm
  have hT : tailSet J κ c₀ D₀ t P = f.trace ∪ endRay J.e f.finish := rfl
  have cl : closing J κ c₀ D₀ D t c = m '' tailSet J κ c₀ D₀ t P ∪
      link P.X.B J.e (D + P.off) (m a.finish) (cutPoint J.e c) := by
    unfold closing
    rw [hP]
  have mh : ∀ y ∈ closure half, m y ∈ closure half := fun y hy =>
    map_mem_closure (N17_2Rev.continuous_dilation (Real.exp_pos _)) hy fun q hq =>
      (dilation_exp_mem_half _ _).2 hq
  have asub : a.trace ⊆ closure half := (cut_sub_simple hs₀ J.e _).trans hc₀.2.2
  have fsub : f.trace ⊆ closure half := by
    refine Subset.trans ?_ asub
    rw [hf]
    unfold Curve.through
    rw [N15_1.trace_part _ le_rfl (N2_9.firstTime_nonneg _ _) (N2_9.firstTime_le_one _ _),
      ← N14_1.trace_rev_eq a]
    exact image_mono (Icc_subset_Icc le_rfl (N2_9.firstTime_le_one _ _))
  have rsub : endRay J.e f.finish ⊆ closure half := by
    rintro _ ⟨r, rfl⟩
    have hfin : J.e.turn f.finish ∈ closure half :=
      turn_cl _ (fsub ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
    refine turn_cl _ ?_
    rcases eq_or_lt_of_le r.2.1 with h0 | h0
    · rw [← h0]
      revert hfin
      generalize J.e.turn f.finish = s
      intro hfin
      induction s using OnePoint.rec with
      | infty => exact pole_mem_closure_half
      | coe w =>
        have : dilation (0 : ℝ) (pt w) = pt 0 := by
          show pt (((0 : ℝ) : ℂ) * w) = pt 0
          rw [Complex.ofReal_zero, zero_mul]
        change dilation (0 : ℝ) (pt w) ∈ closure half
        rw [this]
        exact zero_mem_closure_half
    · rw [← Real.exp_log h0]
      exact map_mem_closure (N17_2Rev.continuous_dilation (Real.exp_pos _)) hfin fun q hq =>
        (dilation_exp_mem_half _ _).2 hq
  rw [cl, hT]
  refine union_subset ?_ ?_
  · rintro _ ⟨y, hy | hy, rfl⟩
    · exact mh _ (fsub hy)
    · exact mh _ (rsub hy)
  · rintro _ ⟨u, -, rfl⟩
    unfold linkPoint vPoint
    refine map_mem_closure (N17_2Rev.continuous_dilation (Real.exp_pos _))
      (subset_closure (hB.2.2 (mem_image_of_mem _ (vPoint_mem_frame _ _ _)))) fun q hq =>
      (dilation_exp_mem_half _ _).2 hq

variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph}
  {x₀ x : MidChord} {R : MidRec → Curve} {Φ : MidRec → SphereMap}

/-- The closings of the near end lie in the hull of that end. -/
private theorem near_closing_hull (E : MidChord.Ends J₀ J₁) (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ)
    (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (t : Side) :
    closing J₀ κ (x₀.c t) x₀.D₀ x.D₀ t ((trim J₀ J₁ κ x).2.1 t) ⊆ hull J₀ κ x.D₀ := by
  have f₀ := h.base.flanks₀ t
  have f := ok.flanks₀ t
  have hBf := flankBoxes E.ok₀ κ
  cases hfk : J₀.flank κ t with
  | none =>
    unfold closing
    rw [hfk]
    exact empty_subset _
  | some P =>
    have har : ∀ Q, J₀.flank κ t = some Q → Q.X.B.area ⊆ band 0 (J₀.L / 2) ∧ 0 ≤ Q.off := by
      intro Q hQ
      obtain ⟨-, hA', -, -, h0, -⟩ := flank_facts E.ok₀ hQ
      exact ⟨hA', h0⟩
    refine closing_hull E.ok₀ hBf har (h.simple t).1 (h.simple t).2 f₀ (hs t).1 (hs t).2 f ?_
    have hf := f
    rw [hfk] at hf
    obtain ⟨hPB, -⟩ := flank_facts E.ok₀ hfk
    obtain ⟨θ, y, hθ, -, -⟩ := used_cut hPB (hs t).1 (hs t).2 hf.1
    have e : cutOf J₀ κ t x.D₀ = P.X.gate J₀.e (x.D₀ + P.off) := by
      unfold cutOf
      rw [hfk]
    have hZ : IsClosed (cutOf J₀ κ t x.D₀) := e ▸ isClosed_gate hPB _ _
    have hne : ((x.c t).trace ∩ cutOf J₀ κ t x.D₀).Nonempty := by
      have htr : (J₀.e.outward (x.c t)).trace = (x.c t).trace := by
        unfold End.outward
        split
        · rfl
        · exact N14_1.trace_rev_eq _
      refine ⟨(J₀.e.outward (x.c t)).run θ, ?_, e ▸ hθ.hit⟩
      rw [← htr]
      exact ⟨θ, Ioo_subset_Icc_self hθ.mem, rfl⟩
    have h1 := finish_cutTo J₀.e hZ hne
    change cutPoint J₀.e ((x.c t).betweenCuts fun e => if e = J₀.e then cutOf J₀ κ t x.D₀
      else cutOf J₁ κ t x.D₁) = _
    generalize hZ' : (fun e => if e = J₀.e then cutOf J₀ κ t x.D₀ else cutOf J₁ κ t x.D₁) = Z
    have eZ : Z J₀.e = cutOf J₀ κ t x.D₀ := by
      rw [← hZ']
      simp
    rw [← eZ] at h1 ⊢
    exact cutPoint_betweenCuts J₀.e (x.c t) Z h1.2

/-- **Part C of the far side.**  A point of the set cut out, on the closed half plane and in the cap of
the far end, is joined to the far end point by a closed connected part of the set cut out, each point of
which is in the cap, or on a trimmed flank and on the piece of that flank which runs from the end. -/
theorem far_beyond_C (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hs : HalfFlanks x) {p : Sph} (hpK : p ∈ regionCut J₀ J₁ κ x₀ R x) (hpc : p ∈ closure half)
    (hpcap : p ∈ closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L))) :
    ∃ C : Set Sph, IsClosed C ∧ IsPreconnected C ∧ C ⊆ regionCut J₀ J₁ κ x₀ R x ∩ closure half ∧
      p ∈ C ∧ J₁.e.turn (pt 0) ∈ C ∧
      ∀ w ∈ C, w ∈ closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L)) ∨
        ∃ t, w ∈ ((trim J₀ J₁ κ x).2.1 t).trace ∧
          w ∈ connectedComponentIn ((x.c t).trace ∩ closure (J₁.e.near (x.D₁ - 8 * J₁.L)))
            (J₁.e.turn (pt 0)) := by
  set cap : Set Sph := closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L)) with hcap
  set W₀ := capLine J₁.e (x.D₁ - 9 / 2 * J₁.L) with hW
  have hWcap : W₀ ⊆ cap := capLine_cap _ _
  have hWK : W₀ ⊆ regionCut J₀ J₁ κ x₀ R x ∩ closure half := fun w hw =>
    ⟨Or.inl (Or.inl (Or.inl (capLine_off _ _ hw))), capLine_cl _ _ hw⟩
  have hWc : IsClosed W₀ := (capLine_compact _ _).isClosed
  have hWp : IsPreconnected W₀ := capLine_preconnected _ _
  have hend : J₁.e.turn (pt 0) ∈ W₀ := capLine_end _ _
  by_cases hph : p ∈ half
  swap
  · exact ⟨W₀, hWc, hWp, hWK, mem_capLine _ _ hpcap hpc hph, hend, fun w hw => Or.inl (hWcap hw)⟩
  have hdp := le_depth_of_mem_closure J₁.e hph hpcap
  have hL₀ := E.ok₀.pos
  have hL := E.ok₁.pos
  have hsc := E.scale
  have hap : 40 * J₀.L ≤ x.height₀ J₀ κ + x.height₁ J₁ κ := ok.apart
  have h0 : x.height₀ J₀ κ ≤ x.D₀ + J₀.L := add_le_add_right (box_off E.ok₀ κ).2 _
  have h1 : x.height₁ J₁ κ ≤ x.D₁ + J₁.L := add_le_add_right (box_off E.ok₁ κ).2 _
  have hsum : 38 * J₁.L ≤ x.D₀ + x.D₁ := by
    rw [← hsc]
    rw [← hsc] at h1
    linarith
  have hsign : J₁.e.sign = -J₀.e.sign := by
    have k := E.other
    revert k
    cases J₀.e <;> cases J₁.e <;> intro k <;> first | exact absurd rfl k | norm_num [End.sign]
  have hd0 : J₀.e.sign * level p ≤ 9 / 2 * J₁.L - x.D₁ := by
    have : J₁.e.sign * level p = -(J₀.e.sign * level p) := by rw [hsign]; ring
    linarith
  -- the closings of the far end
  have closing_case : ∀ t P, J₁.flank κ t = some P →
      let Q := closing J₁ κ (x₀.c t) x₀.D₁ x.D₁ t ((trim J₀ J₁ κ x).2.1 t)
      IsClosed (W₀ ∪ Q) ∧ IsPreconnected (W₀ ∪ Q) ∧ W₀ ∪ Q ⊆ regionCut J₀ J₁ κ x₀ R x ∩ closure half ∧
        W₀ ∪ Q ⊆ cap := by
    intro t P hP Q
    have hb := flankBoxes E.ok₁ κ
    have hPB := (flank_facts E.ok₁ hP).1
    have g := (trim_fit_parts E (x := x) (x₀ := x₀) (κ := κ) (fun t => (hs t).1) (fun t => (h.simple t).1)
      ok.flanks₀ ok.flanks₁ h.base.flanks₀ h.base.flanks₁).2.1 t
    have Qcap : Q ⊆ cap := (far_closing_hull E h ok hs t).trans (hull_cap E.ok₁ κ _)
    have Qcl : Q ⊆ closure half := closing_cl hP hPB (h.simple t).1 (h.simple t).2 _ _
    have QK : Q ⊆ regionCut J₀ J₁ κ x₀ R x := fun w hw =>
      Or.inr (mem_iUnion_of_mem t (Or.inr hw))
    refine ⟨hWc.union (isCompact_closing hb _ _ _ _ _).isClosed, ?_,
      union_subset hWK (subset_inter QK Qcl), union_subset hWcap Qcap⟩
    obtain ⟨w, hw, hwh⟩ := closing_meets_wall (c₀ := x₀.c t) (D₀ := x₀.D₁) (D := x.D₁)
      (c := (trim J₀ J₁ κ x).2.1 t) hP
    exact IsPreconnected.union w (mem_capLine _ _ (Qcap hw) (Qcl hw) hwh) hw hWp
      (closing_preconnected hb g)
  have hhull₀ : p ∉ hull J₀ κ x.D₀ := by
    refine notMem_hull E.ok₀ hph ?_
    rw [← hsc] at hd0 hsum
    linarith
  rcases hpK with ((hpK | hpK) | hpK) | hpK
  · exact absurd hph hpK
  · -- on a trimmed flank
    obtain ⟨t, ht⟩ := mem_iUnion.1 hpK
    have hpx : p ∈ (x.c t).trace := trim_flank_subset t ht
    have hpM := flank_cap E ok hs t hpx hph hpcap
    rcases hP : J₁.flank κ t with _ | P
    · exfalso
      have hfl := ok.flanks₁ t
      rw [hP] at hfl
      change (x.c t).trace ∩ _ ⊆ _ at hfl
      have hmem : p ∈ J₁.e.near (x.height₁ J₁ κ - 20 * J₁.L) :=
        (mem_near_iff J₁.e _ hph).2 (by linarith)
      have hray := hfl ⟨hpx, hmem⟩
      have hdis : Disjoint half (closure t.physicalRay) := by
        refine Disjoint.closure_right (disjoint_left.2 ?_) isOpen_half'
        rintro _ ⟨w, hw, rfl⟩ ⟨s, -, k⟩
        have e1 : (s : ℂ) = w := OnePoint.coe_injective k
        have h2 : (0 : ℝ) < w.im := hw
        rw [← e1, Complex.ofReal_im] at h2
        exact lt_irrefl _ h2
      exact disjoint_left.1 hdis hph hray
    obtain ⟨hPB, hA, -, -, hoff, -⟩ := flank_facts E.ok₁ hP
    have eZ0 : cutOf J₁ κ t x.D₁ = P.X.gate J₁.e (x.D₁ + P.off) := by
      unfold cutOf
      rw [hP]
    set q := ((x.c t).cutTo J₁.e (cutOf J₁ κ t x.D₁)).finish with hq
    have hfin := finish_cutTo J₁.e (c := x.c t) (isClosed_cutOf (flankBoxes E.ok₁ κ) t x.D₁)
      (meets_cutOf (hs t).1 (ok.flanks₁ t))
    have hqgate : q ∈ dilation (Real.exp (J₁.e.sign * (x.D₁ + P.off))) '' P.X.B.v := by
      have k := hfin.1
      rw [← hq] at k
      rw [eZ0] at k
      exact k
    have hqh : q ∈ half := by
      obtain ⟨w, hw, ew⟩ := hqgate
      rw [← ew]
      exact (dilation_exp_mem_half _ _).2 (hPB.2.2 (line_area _ hw))
    have hqcap : q ∈ cap := by
      obtain ⟨w, hw, ew⟩ := hqgate
      have hwa : w ∈ P.X.B.area := line_area _ hw
      have hwh : w ∈ half := hPB.2.2 hwa
      have hd := (depth_box J₁.e hPB (L := J₁.L) hA hwa).1
      refine subset_closure ((mem_near_iff J₁.e _ hqh).2 ?_)
      rw [← ew, depth_dil J₁.e _ hwh]
      linarith
    -- the trimmed flank carries both
    set Z : PairOfCuts := fun e => if e = J₀.e then cutOf J₀ κ t x.D₀ else cutOf J₁ κ t x.D₁ with hZ
    have htr : (trim J₀ J₁ κ x).2.1 t = (x.c t).betweenCuts Z := rfl
    have eZ : Z J₁.e = cutOf J₁ κ t x.D₁ := ite_eq_right E.other.symm
    have hqT : q ∈ ((trim J₀ J₁ κ x).2.1 t).trace := by
      rw [htr]
      have k := cut_mem_betweenCuts (x.c t) Z J₁.e (by rw [eZ]; exact hfin.2)
      rwa [eZ] at k
    have hqM := flank_cap E ok hs t (trim_flank_subset t hqT) hqh hqcap
    set M := connectedComponentIn ((x.c t).trace ∩ closure (J₁.e.near (x.D₁ - 8 * J₁.L)))
      (J₁.e.turn (pt 0)) with hM
    set run := (x.c t).run with hrun
    have pT : p ∈ ((x.c t).betweenCuts Z).trace := htr ▸ ht
    have qT : q ∈ ((x.c t).betweenCuts Z).trace := htr ▸ hqT
    rw [betweenCuts_trace] at pT qT
    set τ0 := (x.c t).firstTime {((x.c t).cutTo .bottom (Z .bottom)).finish} with hτ0
    set τ1 := (x.c t).firstTime {((x.c t).cutTo .top (Z .top)).finish} with hτ1
    have τ0I : τ0 ∈ unitInterval := N4_1.firstTime_mem _ _
    have τ1I : τ1 ∈ unitInterval := N4_1.firstTime_mem _ _
    have sub : uIcc τ0 τ1 ⊆ unitInterval := ordConnected_Icc.uIcc_subset τ0I τ1I
    obtain ⟨a, ha, ea⟩ := pT
    obtain ⟨b, hb, eb⟩ := qT
    have rc : Continuous run := N17_2Window.continuous_run (x.c t)
    set g : unitInterval → Sph := fun s => run s with hg
    have gi : Topology.IsInducing g := by
      refine ((rc.comp continuous_subtype_val).isClosedEmbedding fun s s' k => ?_).isInducing
      exact Subtype.ext ((hs t).2 s.2 s'.2 k)
    have gM : g '' (g ⁻¹' M) = M := by
      refine image_preimage_eq_of_subset fun w hw => ?_
      obtain ⟨s, hs', es⟩ := (connectedComponentIn_subset _ _ hw).1
      exact ⟨⟨s, hs'⟩, es⟩
    have pre : IsPreconnected (g ⁻¹' M) :=
      gi.isPreconnected_image.1 (gM.symm ▸ isPreconnected_connectedComponentIn)
    have oc : (Subtype.val '' (g ⁻¹' M)).OrdConnected :=
      (pre.image _ continuous_subtype_val.continuousOn).ordConnected
    have aM : a ∈ Subtype.val '' (g ⁻¹' M) :=
      ⟨⟨a, sub ha⟩, show run a ∈ M by rw [show run a = p from ea]; exact hpM, rfl⟩
    have bM : b ∈ Subtype.val '' (g ⁻¹' M) :=
      ⟨⟨b, sub hb⟩, show run b ∈ M by rw [show run b = q from eb]; exact hqM, rfl⟩
    set A := run '' uIcc a b with hA'
    have AM : ∀ w ∈ A, w ∈ M := by
      rintro _ ⟨s, hs', rfl⟩
      obtain ⟨s', k, e⟩ := oc.uIcc_subset aM bM hs'
      rw [← e]
      exact k
    have AT : A ⊆ ((trim J₀ J₁ κ x).2.1 t).trace := by
      rw [htr, betweenCuts_trace]
      exact image_mono (ordConnected_uIcc.uIcc_subset ha hb)
    have pA : p ∈ A := ⟨a, left_mem_uIcc, ea⟩
    have qA : q ∈ A := ⟨b, right_mem_uIcc, eb⟩
    obtain ⟨Cc, Cp, CK, Ccap⟩ := closing_case t P hP
    set Q := closing J₁ κ (x₀.c t) x₀.D₁ x.D₁ t ((trim J₀ J₁ κ x).2.1 t) with hQ
    have qQ : q ∈ Q := by
      have ec : cutPoint J₁.e ((trim J₀ J₁ κ x).2.1 t) = q := by
        rw [htr, cutPoint_betweenCuts J₁.e _ _ (by rw [eZ]; exact hfin.2), eZ]
      rw [hQ]
      unfold closing
      rw [hP, ec]
      exact Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, linkPoint_one hPB _ _ _ hqgate⟩
    refine ⟨W₀ ∪ Q ∪ A, Cc.union (isCompact_uIcc.image rc).isClosed, ?_, ?_, Or.inr pA,
      Or.inl (Or.inl hend), ?_⟩
    · exact IsPreconnected.union q (Or.inr qQ) qA Cp (isPreconnected_uIcc.image _ rc.continuousOn)
    · refine union_subset CK fun w hw => ⟨Or.inl (Or.inl (Or.inr (mem_iUnion_of_mem t (AT hw)))), ?_⟩
      exact (hs t).1.2.2 (trim_flank_subset t (AT hw))
    · rintro w (hw | hw)
      · exact Or.inl (Ccap hw)
      · exact Or.inr ⟨t, AT hw, AM w hw⟩
  · -- the moved box picture is not in the cap
    exfalso
    have hmid : dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) ''
          midBase (J₀.box κ).F.box (R (trim J₀ J₁ κ x)) (x.cross J₀ κ) =
        completionSet J₀ J₁ κ R x ∪
          dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' (x.cross J₀ κ).trace := image_union _ _ _
    rw [hmid] at hpK
    rcases hpK with k | k
    · have m : p ∈ J₀.e.near (x.D₀ + (J₀.box κ).off - 20 * J₀.L) := (h.done x ok hs).inWin ⟨k, hph⟩
      rw [mem_near_iff J₀.e _ hph] at m
      have := (box_off E.ok₀ κ).1
      rw [← hsc] at hd0 hsum
      linarith
    · have hP : p ∈ x.P.trace := by
        rw [cross_subset_path E.ok₀ hκ₀ ok]
        exact Or.inr k
      exact path_off E hκ₀ ok hP hph (closure_mono (near_anti' _ (by linarith)) hpcap)
  · -- on a closing
    obtain ⟨t, ht⟩ := mem_iUnion.1 hpK
    rcases ht with ht | ht
    · exact (hhull₀ (near_closing_hull E h ok hs t ht)).elim
    · change p ∈ closing J₁ κ (x₀.c t) x₀.D₁ x.D₁ t ((trim J₀ J₁ κ x).2.1 t) at ht
      rcases hP : J₁.flank κ t with _ | P
      · unfold closing at ht
        rw [hP] at ht
        exact absurd ht (notMem_empty _)
      obtain ⟨Cc, Cp, CK, Ccap⟩ := closing_case t P hP
      exact ⟨_, Cc, Cp, CK, Or.inr ht, Or.inl hend, fun w hw => Or.inl (Ccap hw)⟩

end IGBlueprint.Lib.N11_4
