import IGBlueprint.Lib.N11_4TrimSideStmt
import IGBlueprint.Lib.N11_4TrimRegion
import IGBlueprint.Lib.N11_4TrimRegionHull
import IGBlueprint.Lib.N11_4TrimFirstSep
import IGBlueprint.Lib.N11_4TrimLanding
import IGBlueprint.Lib.N30_2Trace

/-!
# Node 11.4: the chain behind a gate seen from a side

The compact connected set of `side_near`: it joins the two ends of the gate crosscut, lies in what is cut out of the half-plane by the region
of the trimmed record, and stays in the deep part.

It is made of the crossing and the completion, of radial segments on the far side of the real line, and, where the flank of the gate has a
label, of the closing at the first end and of the piece of the flank from its cut to the gate.
-/

set_option autoImplicit false
set_option linter.style.header false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Complex Metric
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

theorem turn_keeps_half (e : End) {q : Sph} (hq : q ∈ half) : e.turn q ∈ half := by
  obtain ⟨w, hw, rfl⟩ := hq
  have him : 0 < w.im := hw
  have w0 : w ≠ 0 := by
    rintro rfl
    exact lt_irrefl (0 : ℝ) him
  cases e
  · rw [show End.turn .bottom = id from if_pos rfl]
    exact ⟨w, hw, rfl⟩
  · rw [show End.turn .top = exchange from if_neg (by decide)]
    have ex : exchange (pt w) = pt (-w⁻¹) := by
      rw [N17_2Raw.exchange_pt w0]
      congr 1
      push_cast
      ring
    rw [ex]
    refine ⟨-w⁻¹, show 0 < (-w⁻¹).im from ?_, rfl⟩
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos him (Complex.normSq_pos.2 w0)

/-- A point near an end off the half plane is joined to the end point off the half plane, without leaving the window. -/
theorem ray_off_half (e : End) {d : ℝ} {p : Sph} (hp : p ∉ half) (hn : p ∈ e.near d) :
    ∃ C : Set Sph, IsCompact C ∧ IsPreconnected C ∧ p ∈ C ∧ e.turn (pt 0) ∈ C ∧ C ⊆ halfᶜ ∧ C ⊆ e.near d := by
  have hn' : low (-d) (e.turn p) := hn
  have npole : e.turn p ≠ pole := by
    rcases hn' with h0 | ⟨h1, -⟩
    · rw [h0]
      exact pt_ne_pole 0
    · exact h1
  obtain ⟨v, hv⟩ : ∃ v : ℂ, pt v = e.turn p := OnePoint.ne_infty_iff_exists.1 npole
  have dv : ∀ r : ℝ, dilation r (e.turn p) = pt ((r : ℂ) * v) := fun r => by
    rw [← hv]
    rfl
  refine ⟨range fun r : unitInterval => e.turn (dilation (r : ℝ) (e.turn p)), isCompact_range (continuous_endRay e p),
    isPreconnected_range (continuous_endRay e p), ⟨1, ?_⟩, ⟨0, ?_⟩, ?_, ?_⟩
  · show e.turn (dilation (1 : ℝ) (e.turn p)) = p
    rw [dil_one, turn_turn_end]
  · show e.turn (dilation (0 : ℝ) (e.turn p)) = e.turn (pt 0)
    rw [dv]
    simp
  · rintro _ ⟨r, rfl⟩ h
    have h' := turn_keeps_half e h
    simp only [turn_turn_end, dv] at h'
    obtain ⟨w, hw, e'⟩ := h'
    have hw' : w = ((r : ℝ) : ℂ) * v := OnePoint.coe_injective e'
    have him : 0 < w.im := hw
    rw [hw', Complex.im_ofReal_mul] at him
    have vim : 0 < v.im := pos_of_mul_pos_right him r.2.1
    have : e.turn p ∈ half := hv ▸ ⟨v, vim, rfl⟩
    have := turn_keeps_half e this
    rw [turn_turn_end] at this
    exact hp this
  · rintro _ ⟨r, rfl⟩
    show low (-d) (e.turn (e.turn (dilation (r : ℝ) (e.turn p))))
    rw [turn_turn_end, dv]
    by_cases h0 : ((r : ℝ) : ℂ) * v = 0
    · exact Or.inl (by rw [h0])
    refine Or.inr ⟨pt_ne_pole _, ?_⟩
    have v0 : v ≠ 0 := right_ne_zero_of_mul h0
    have lv : level (pt v) < -d := by
      rcases hn' with k | ⟨-, k⟩
      · rw [← hv] at k
        exact absurd (OnePoint.coe_injective k) v0
      · rwa [hv]
    refine lt_of_le_of_lt ?_ lv
    show Real.log ‖((r : ℝ) : ℂ) * v‖ ≤ Real.log ‖v‖
    refine Real.log_le_log (norm_pos_iff.2 h0) ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg r.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) r.2.2

/-- A point at a level is inside every window which ends before that level. -/
theorem mem_near_of_atLevel (e : End) {h d : ℝ} {z : Sph} (hz : z ∈ atLevel (e.sign * h)) (hd : d < h) :
    z ∈ e.near d := by
  have z0 : z ≠ pt 0 := fun k => hz.2 (Or.inl k)
  have zp : z ≠ pole := fun k => hz.1 (Or.inl k)
  have lz : level z = e.sign * h :=
    le_antisymm (not_lt.1 fun k => hz.1 (Or.inr ⟨z0, k⟩)) (not_lt.1 fun k => hz.2 (Or.inr ⟨zp, k⟩))
  obtain ⟨w, rfl⟩ : ∃ w : ℂ, pt w = z := OnePoint.ne_infty_iff_exists.1 zp
  have w0 : w ≠ 0 := fun k => z0 (by rw [k])
  show low (-d) (e.turn (pt w))
  cases e
  · rw [show End.turn .bottom = id from if_pos rfl]
    refine Or.inr ⟨zp, ?_⟩
    have : level (pt w) = (-1) * h := lz
    show level (pt w) < -d
    linarith
  · rw [show End.turn .top = exchange from if_neg (by decide)]
    have ex : exchange (pt w) = pt (-w⁻¹) := by
      rw [N17_2Raw.exchange_pt w0]
      congr 1
      push_cast
      ring
    rw [ex]
    refine Or.inr ⟨pt_ne_pole _, ?_⟩
    have l : Real.log ‖w‖ = 1 * h := lz
    show Real.log ‖-w⁻¹‖ < -d
    rw [norm_neg, norm_inv, Real.log_inv]
    linarith

/-- A run which starts at the end point and has not reached the level `A` is still inside the window at `A`. -/
theorem near_of_not_reached (e : End) {Z : Curve} (h0 : e.turn Z.start = pt 0) {A θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hno : ∀ θ' ∈ Icc 0 θ, Z.run θ' ∉ atLevel (e.sign * A)) : Z.run θ ∈ e.near A := by
  set y : ℝ → Sph := fun u => e.turn (Z.run u) with hy
  have sub : Icc (0 : ℝ) θ ⊆ unitInterval := Icc_subset_Icc le_rfl hθ.2
  have cy : ContinuousOn y (Icc 0 θ) := (continuous_turn e).comp_continuousOn ((N11_3Fin.run_cont Z).mono sub)
  have cover : y '' Icc 0 θ ⊆ {p | low (-A) p} ∪ {p | high (-A) p} := by
    rintro _ ⟨u, hu, rfl⟩
    by_contra k
    have nl : ¬ low (-A) (y u) := fun j => k (Or.inl j)
    have nh : ¬ high (-A) (y u) := fun j => k (Or.inr j)
    refine hno u hu ?_
    have z0 : y u ≠ pt 0 := fun j => nl (Or.inl j)
    have zp : y u ≠ pole := fun j => nh (Or.inl j)
    have lz : level (y u) = -A :=
      le_antisymm (not_lt.1 fun j => nh (Or.inr ⟨z0, j⟩)) (not_lt.1 fun j => nl (Or.inr ⟨zp, j⟩))
    obtain ⟨w, hw⟩ : ∃ w : ℂ, pt w = y u := OnePoint.ne_infty_iff_exists.1 zp
    have w0 : w ≠ 0 := fun j => z0 (by rw [← hw, j])
    have back : Z.run u = e.turn (pt w) := by rw [hw, hy, turn_turn_end]
    rw [back]
    have lw : Real.log ‖w‖ = -A := by
      rw [← hw] at lz
      exact lz
    cases e
    · rw [show End.turn .bottom = id from if_pos rfl, id_eq]
      have l : level (pt w) = (-1) * A := by
        show Real.log ‖w‖ = _
        linarith
      refine ⟨fun j => ?_, fun j => ?_⟩
      · rcases j with j | ⟨-, j⟩
        · exact pt_ne_pole w j
        · exact absurd j (by rw [show End.sign .bottom * A = (-1) * A from rfl, l]; exact lt_irrefl _)
      · rcases j with j | ⟨-, j⟩
        · exact w0 (OnePoint.coe_injective j)
        · exact absurd j (by rw [show End.sign .bottom * A = (-1) * A from rfl, l]; exact lt_irrefl _)
    · rw [show End.turn .top = exchange from if_neg (by decide)]
      have ex : exchange (pt w) = pt (-w⁻¹) := by
        rw [N17_2Raw.exchange_pt w0]
        congr 1
        push_cast
        ring
      rw [ex]
      have l : level (pt (-w⁻¹)) = 1 * A := by
        show Real.log ‖-w⁻¹‖ = _
        rw [norm_neg, norm_inv, Real.log_inv]
        linarith
      refine ⟨fun j => ?_, fun j => ?_⟩
      · rcases j with j | ⟨-, j⟩
        · exact pt_ne_pole _ j
        · exact absurd j (by rw [show End.sign .top * A = 1 * A from rfl, l]; exact lt_irrefl _)
      · rcases j with j | ⟨-, j⟩
        · exact neg_ne_zero.2 (inv_ne_zero w0) (OnePoint.coe_injective j)
        · exact absurd j (by rw [show End.sign .top * A = 1 * A from rfl, l]; exact lt_irrefl _)
  have dj : Disjoint {p : Sph | low (-A) p} {p : Sph | high (-A) p} := by
    refine Set.disjoint_left.2 fun p h1 h2 => ?_
    rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
    · exact pt_ne_pole 0 (h1.symm.trans h2)
    · exact h2 h1
    · exact h1 h2
    · exact lt_irrefl _ (h1'.trans h2')
  have y0 : y 0 = pt 0 := h0
  have all := (isPreconnected_Icc.image y cy).subset_left_of_subset_union (N14_1.isOpen_low _) (N14_1.isOpen_high _) dj cover
    ⟨y 0, mem_image_of_mem _ (left_mem_Icc.2 hθ.1), Or.inl y0⟩
  exact all (mem_image_of_mem _ (right_mem_Icc.2 hθ.1))

/-- Along a flank, from its end at `J` to a point before the shields, everything stays in the window below the shields. -/
theorem flank_near_up_to (J : Junction) {c : Curve} (hs : c.Simple) (hc : halfChord c) {h : ℝ} {b : Sph}
    (hb : b ∈ dilation (Real.exp (J.e.sign * h)) '' (J.nearArc h c).trace) (hbn : b ∈ J.e.near (h - 20 * J.L)) :
    ∃ e₀ : ℝ, (e₀ = 0 ∨ e₀ = 1) ∧
      ∀ β ∈ unitInterval, c.run β = b → ∀ θ ∈ uIcc e₀ β, c.run θ ∈ J.e.near (h - 20 * J.L) := by
  set m : Sph → Sph := dilation (Real.exp (-(J.e.sign * h))) with hm
  set M : Sph → Sph := dilation (Real.exp (J.e.sign * h)) with hM
  have mc : Continuous m := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have Mc : Continuous M := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have Mm : ∀ p, M (m p) = p := fun p => by
    rw [hM, hm, Real.exp_neg]
    exact N5_3Fin.dil_dil (Real.exp_pos _).ne' p
  set Z : Curve := J.e.outward (zoomEnd J.e h c) with hZ
  have zm : zoomEnd J.e h c = c.map m := rfl
  have Ztr : Z.trace = m '' c.trace := by
    rw [hZ, zm]
    unfold End.outward
    split
    · exact N30_2Trace.trace_map c mc
    · rw [N14_1.trace_rev_eq]
      exact N30_2Trace.trace_map c mc
  obtain ⟨e₀, e01, ee, Zs⟩ : ∃ e₀ : ℝ, (e₀ = 0 ∨ e₀ = 1) ∧ c.run e₀ = J.e.turn (pt 0) ∧ Z.start = m (c.run e₀) := by
    have cm : ContinuousOn (m ∘ c.run) unitInterval := mc.comp_continuousOn (N11_3Fin.run_cont c)
    by_cases hb' : J.e = .bottom
    · refine ⟨0, Or.inl rfl, ?_, ?_⟩
      · rw [hb', show End.turn .bottom = id from if_pos rfl]
        exact hc.1
      · have : Z = c.map m := by
          rw [hZ, zm]
          unfold End.outward
          rw [if_pos hb']
        rw [this]
        exact N27_4.start_map_eq (K := univ) isCompact_univ (subset_univ _) mc.continuousOn
    · have ht : J.e = .top := by
        cases k : J.e
        · exact absurd k hb'
        · rfl
      refine ⟨1, Or.inr rfl, ?_, ?_⟩
      · rw [ht, show End.turn .top = exchange from if_neg (by decide)]
        have ex0 : exchange (pt 0) = pole := by
          show dilation (-1) (invert (pt 0)) = pole
          simp [invert, dilation, pt, pole]
          rfl
        rw [ex0]
        exact hc.2.1
      · have : Z = (c.map m).rev := by
          rw [hZ, zm]
          unfold End.outward
          rw [if_neg hb']
        rw [this, (rev_ends _).1]
        exact N27_5.finish_ofFun' cm
  have Zs' : Z.start = J.e.turn (pt 0) := by rw [Zs, ee, hm, dil_pt0_turn]
  have h0 : J.e.turn Z.start = pt 0 := by rw [Zs', turn_turn_zero]
  set τ := Z.firstTime (extendedLevel J.e (-(20 * J.L))) with hτ
  have τm : τ ∈ Icc (0 : ℝ) 1 := N4_1.firstTime_mem _ _
  have arc : (J.nearArc h c).trace = Z.run '' Icc 0 τ := by
    change (Z.part 0 τ).trace = _
    exact part_trace_eq Z ⟨le_rfl, zero_le_one⟩ τm τm.1
  set Q : Set ℝ := {θ | θ ∈ Icc 0 τ ∧ Z.run θ ∈ J.e.near (-(20 * J.L))} with hQ
  have early : ∀ θ ∈ Ico 0 τ, θ ∈ Q := by
    intro θ hθ
    have θI : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1, hθ.2.le.trans τm.2⟩
    refine ⟨⟨hθ.1, hθ.2.le⟩, near_of_not_reached J.e h0 θI fun θ' hθ' k => ?_⟩
    have : τ ≤ θ' := N15_3G1Cut.firstTime_le ⟨hθ'.1, hθ'.2.trans θI.2⟩ k
    exact absurd (this.trans hθ'.2) (not_le.2 hθ.2)
  have Qord : Q.OrdConnected := by
    refine ⟨fun u hu v hv w hw => ?_⟩
    rcases lt_or_ge w τ with k | k
    · exact early w ⟨hu.1.1.trans hw.1, k⟩
    · have : w = v := le_antisymm hw.2 (hv.1.2.trans k)
      exact this ▸ hv
  have QI : Q ⊆ unitInterval := fun θ hθ => ⟨hθ.1.1, hθ.1.2.trans τm.2⟩
  set N : Set Sph := (fun θ => M (Z.run θ)) '' Q with hN
  have Npc : IsPreconnected N :=
    (isPreconnected_iff_ordConnected.2 Qord).image _ (Mc.comp_continuousOn ((N11_3Fin.run_cont Z).mono QI))
  have Nsub : N ⊆ c.trace := by
    rintro _ ⟨θ, hθ, rfl⟩
    have : Z.run θ ∈ m '' c.trace := Ztr ▸ ⟨θ, QI hθ, rfl⟩
    obtain ⟨p, hp, e⟩ := this
    show M (Z.run θ) ∈ c.trace
    rwa [← e, Mm]
  have Nnear : N ⊆ J.e.near (h - 20 * J.L) := by
    rintro _ ⟨θ, hθ, rfl⟩
    have k := image_dil_near J.e (-(20 * J.L)) h (mem_image_of_mem _ hθ.2)
    rwa [show -(20 * J.L) + h = h - 20 * J.L by ring] at k
  have N0 : c.run e₀ ∈ N := by
    have k : (0 : ℝ) ∈ Q := by
      refine ⟨⟨le_rfl, τm.1⟩, ?_⟩
      change Z.start ∈ _
      rw [Zs']
      exact turn_pt0_near _ _
    refine ⟨0, k, ?_⟩
    show M Z.start = c.run e₀
    rw [Zs, Mm]
  have Nb : b ∈ N := by
    obtain ⟨q, hq, e⟩ := hb
    rw [arc] at hq
    obtain ⟨θ, hθ, eθ⟩ := hq
    refine ⟨θ, ⟨hθ, ?_⟩, by show M (Z.run θ) = b; rw [eθ, e]⟩
    have eq : q = m b := by
      rw [← e, hm]
      exact (dil_cancel' _ _).symm
    have k := image_dil_near J.e (h - 20 * J.L) (-h) (mem_image_of_mem _ hbn)
    rw [show J.e.sign * -h = -(J.e.sign * h) by ring, show h - 20 * J.L + -h = -(20 * J.L) by ring] at k
    rw [eθ, eq]
    exact k
  refine ⟨e₀, e01, fun β hβ eβ θ hθ => Nnear ?_⟩
  -- the parameters of `N` form an interval, since the flank is an arc
  let f : unitInterval → Sph := fun u => c.run u
  have fc : Continuous f := continuous_run_unit c
  have finj : Function.Injective f := fun u v k => Subtype.ext (hs u.2 v.2 k)
  have fe := (fc.isClosedEmbedding finj).isEmbedding.isInducing
  have Nr : N ⊆ range f := fun p hp => by
    obtain ⟨u, hu, e⟩ := Nsub hp
    exact ⟨⟨u, hu⟩, e⟩
  have pc : IsPreconnected (f ⁻¹' N) := by
    refine fe.isPreconnected_image.1 ?_
    rwa [image_preimage_eq_of_subset Nr]
  have pc' := (pc.image _ continuous_subtype_val.continuousOn).ordConnected
  have e₀I : e₀ ∈ unitInterval := by
    rcases e01 with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have m0 : e₀ ∈ Subtype.val '' (f ⁻¹' N) := ⟨⟨e₀, e₀I⟩, N0, rfl⟩
  have mβ : β ∈ Subtype.val '' (f ⁻¹' N) := ⟨⟨β, hβ⟩, show c.run β ∈ N from eβ ▸ Nb, rfl⟩
  obtain ⟨u, hu, e⟩ := pc'.uIcc_subset m0 mβ hθ
  exact e ▸ hu

/-- A cut of a flank at an end is deep in the window of that end. -/
theorem cutOf_near {J : Junction} (hJ : J.OK) {κ : Shape} {t : Side} {D : ℝ} {p : Sph} (hp : p ∈ cutOf J κ t D) :
    p ∈ J.e.near (D - 12 * J.L) := by
  have hL := hJ.pos
  unfold cutOf at hp
  cases e : J.flank κ t with
  | none =>
    rw [e] at hp
    have : D ≤ J.deep D := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL.le)
    exact mem_near_of_atLevel J.e hp (by linarith)
  | some P =>
    rw [e] at hp
    obtain ⟨hB, hA, -, -, h0, -⟩ := flank_facts hJ e
    obtain ⟨q, ⟨z, hz, rfl⟩, rfl⟩ := hp
    have hqa : P.X.B.F z ∈ P.X.B.area := ⟨z, hz.1, rfl⟩
    have hq : P.X.B.F z ∈ J.e.near (-J.L) := by
      refine (mem_near_iff _ _ (hB.2.2 hqa)).2 ?_
      have := (depth_box J.e hB hA hqa).1
      linarith
    have k := image_dil_near J.e (-J.L) (D + P.off) (mem_image_of_mem _ hq)
    exact near_anti J.e (by linarith) k

variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {x₀ x : MidChord}
  {R : MidRec → Curve} {Φ : MidRec → SphereMap} {s : Side} {i : Fin 2} {g : Gate} {y e₁ e₂ : ℝ}

/-- The two ends of the gate crosscut are joined by a compact connected set off the region, short of the far end. -/
theorem side_chain (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hκ₁ : J₁.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x)
    (hg : GateNear J₀ J₁ κ phys x) (sg : SideGate J₀ J₁ κ phys Φ x s i g y e₁ e₂) :
    ∃ S : Set Sph, IsCompact S ∧ IsPreconnected S ∧
      phys (x.key J₀ J₁ κ) i ⟨0, 0⟩ ∈ S ∧ phys (x.key J₀ J₁ κ) i ⟨0, 1⟩ ∈ S ∧
      S ⊆ regionCut J₀ J₁ κ x₀ R x ∧ S ⊆ J₀.e.near (x.D₀ + (J₀.box κ).off - 20 * J₀.L) := by
  have hL := E.ok₀.pos
  have es := E.scale
  have off0 := (box_off E.ok₀ κ).1
  have off1 := (box_off E.ok₀ κ).2
  set H := x.height₀ J₀ κ with hH
  have hHD : H = x.D₀ + (J₀.box κ).off := rfl
  rw [← hHD]
  set M : Sph → Sph := dilation (Real.exp (J₀.e.sign * H)) with hM
  have Mc : Continuous M := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have Mh : ∀ p, M p ∈ half ↔ p ∈ half := fun p => dilation_exp_mem_half _ p
  have done := h.done x ok hs
  have fit := done.fit
  set Rc := R (trim J₀ J₁ κ x) with hRc
  -- the piece made of the completion and the crossing
  obtain ⟨-, -, -, -, -, hv, -, -⟩ := box_facts E.ok₀ hκ₀
  have hB : (J₀.box κ).F.box.valid := hv.1
  obtain ⟨-, hA⟩ : True ∧ (J₀.box κ).F.box.area ⊆ band 0 (J₀.L / 2) := by
    obtain ⟨-, -, hbox, -, hA, -, -, -⟩ := box_facts E.ok₀ hκ₀
    exact ⟨trivial, hbox ▸ hA⟩
  set A : Set Sph := M '' midBase (J₀.box κ).F.box Rc (x.cross J₀ κ) with hAdef
  have hang := (hangs_midBase hB fit.first fit.joinR fit.joinx).dilate (Real.exp_pos (J₀.e.sign * H))
  have Ac : IsCompact A := hang.compact
  have Ap : IsPreconnected A := hang.connected.isPreconnected
  have area_near : (J₀.box κ).F.box.area ⊆ J₀.e.near (-(5 * J₀.L)) := by
    intro p hp
    refine (mem_near_iff _ _ (hB.2.2 hp)).2 ?_
    have := (depth_box J₀.e hB hA hp).1
    linarith
  have base_near : midBase (J₀.box κ).F.box Rc (x.cross J₀ κ) ⊆ J₀.e.near (-(5 * J₀.L)) := by
    refine union_subset (union_subset done.near (Subset.trans ?_ area_near)) (Subset.trans ?_ area_near)
    · rintro _ ⟨u, -, rfl⟩
      exact ⟨_, ⟨show (0 : ℝ) ∈ Icc (-4 : ℝ) 5 by norm_num,
        abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩, rfl⟩
    · exact (cross_crosses E.ok₀ hκ₀ ok).2.2.2.trans (image_mono fun z hz => hz.1.1)
  have An : A ⊆ J₀.e.near (H - 20 * J₀.L) := by
    refine (image_mono base_near).trans ((image_dil_near J₀.e _ H).trans (near_anti J₀.e ?_))
    linarith
  have Ar : A ⊆ regionCut J₀ J₁ κ x₀ R x := fun p hp => Or.inl (Or.inr hp)
  have offr : halfᶜ ⊆ regionCut J₀ J₁ κ x₀ R x := fun p hp => Or.inl (Or.inl (Or.inl hp))
  have RA : M Rc.start ∈ A := mem_image_of_mem _ (Or.inl (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩))
  obtain ⟨C₀, C₀c, C₀p, C₀m, C₀e, C₀h, C₀n⟩ := ray_off_half J₀.e (d := H - 20 * J₀.L) (p := M Rc.start)
    (fun k => fit.first ((Mh _).1 k)) (An RA)
  -- the two ends of the gate
  have y01 := sg.end01
  have rails : ∀ u : ℝ, (u = 0 ∨ u = 1) → (⟨0, u⟩ : ℂ) ∈ withRails := by
    rintro u (rfl | rfl)
    · exact ⟨by norm_num, show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩⟩
    · exact ⟨by norm_num, show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩⟩
  have y01' : 1 - y = 0 ∨ 1 - y = 1 := by
    rcases y01 with rfl | rfl
    · exact Or.inr (by norm_num)
    · exact Or.inl (by norm_num)
  set a := phys (x.key J₀ J₁ κ) i ⟨0, y⟩ with ha
  set b := phys (x.key J₀ J₁ κ) i ⟨0, 1 - y⟩ with hbdef
  suffices core : ∃ S : Set Sph, IsCompact S ∧ IsPreconnected S ∧ a ∈ S ∧ b ∈ S ∧
      S ⊆ regionCut J₀ J₁ κ x₀ R x ∧ S ⊆ J₀.e.near (H - 20 * J₀.L) by
    obtain ⟨S, Sc, Sp, Sa, Sb, Sr, Sn⟩ := core
    refine ⟨S, Sc, Sp, ?_, ?_, Sr, Sn⟩
    · rcases y01 with k | k
      · rw [ha, k] at Sa
        exact Sa
      · rw [hbdef, k, sub_self] at Sb
        exact Sb
    · rcases y01 with k | k
      · rw [hbdef, k, sub_zero] at Sb
        exact Sb
      · rw [ha, k] at Sa
        exact Sa
  have aA : a ∈ A := by
    have k : a ∈ M '' (x.cross J₀ κ).trace := sg.moved
    exact image_mono subset_union_right k
  obtain ⟨t, bt⟩ := sg.flank
  have bim : b ∈ phys (x.key J₀ J₁ κ) i '' withRails := mem_image_of_mem _ (rails _ y01')
  have bc : b ∈ (x.c t).trace := trim_flank_subset t bt
  have blow : b ∈ J₀.e.near (x.D₀ - 14 * J₀.L) := hg.low i bim
  have bn : b ∈ J₀.e.near (H - 20 * J₀.L) := near_anti J₀.e (by linarith) blow
  have flr : ((trim J₀ J₁ κ x).2.1 t).trace ⊆ regionCut J₀ J₁ κ x₀ R x := fun p hp =>
    Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨t, hp⟩)))
  have AC : IsPreconnected (A ∪ C₀) := Ap.union (M Rc.start) RA C₀m C₀p
  cases e : J₀.flank κ t with
  | none =>
    have f := ok.flanks₀ t
    rw [e] at f
    have boff : b ∉ half := by
      have hsub : closure t.physicalRay ⊆ halfᶜ := by
        refine closure_minimal ?_ N17_2Far.isOpen_half.isClosed_compl
        rintro _ ⟨u, -, rfl⟩ ⟨w, hw, e'⟩
        obtain rfl := OnePoint.coe_injective e'
        exact lt_irrefl _ (show ((u : ℂ)).im > 0 from hw)
      exact hsub (f ⟨bc, bn⟩)
    obtain ⟨C₁, C₁c, C₁p, C₁m, C₁e, C₁h, C₁n⟩ := ray_off_half J₀.e boff bn
    refine ⟨A ∪ C₀ ∪ C₁, (Ac.union C₀c).union C₁c, AC.union (J₀.e.turn (pt 0)) (Or.inr C₀e) C₁e C₁p,
      Or.inl (Or.inl aA), Or.inr C₁m, ?_, ?_⟩
    · exact union_subset (union_subset Ar (C₀h.trans offr)) (C₁h.trans offr)
    · exact union_subset (union_subset An C₀n) C₁n
  | some P =>
    set c := x.c t with hc
    set ct := (trim J₀ J₁ κ x).2.1 t with hct
    have gates := fit.gates₀ t
    set F : Set Sph := closing J₀ κ (x₀.c t) x₀.D₀ x.D₀ t ct with hF
    have Fp : IsPreconnected F := closing_preconnected (flankBoxes E.ok₀ κ) gates
    have Fc : IsCompact F := by
      rw [hF]
      unfold closing
      rw [e]
      dsimp only
      refine (IsCompact.image ?_ (N17_2Rev.continuous_dilation (Real.exp_pos _))).union
        (isCompact_Icc.image (continuous_linkPoint (flankBoxes E.ok₀ κ t P e) _ _ _ _))
      unfold tailSet endRay
      exact (isCompact_trace _).union (isCompact_range (continuous_endRay _ _))
    have cutF : cutPoint J₀.e ct ∈ F := by
      rw [hF]
      unfold closing
      rw [e]
      exact Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, linkPoint_one (flankBoxes E.ok₀ κ t P e) _ _ _ (gates P e).2⟩
    -- the cuts of the flank
    set gc : PairOfCuts := fun e' => if e' = J₀.e then cutOf J₀ κ t x.D₀ else cutOf J₁ κ t x.D₁ with hgc
    have ctc : ct = c.betweenCuts gc := rfl
    have g0 : gc J₀.e = cutOf J₀ κ t x.D₀ := if_pos rfl
    have g1 : gc J₁.e = cutOf J₁ κ t x.D₁ := if_neg (Ne.symm E.other)
    have cut0 := finish_cutTo J₀.e (c := c) (Z := gc J₀.e) (g0 ▸ isClosed_cutOf (flankBoxes E.ok₀ κ) t x.D₀)
      (g0 ▸ meets_cutOf (hs t).1 (ok.flanks₀ t))
    have cut1 := finish_cutTo J₁.e (c := c) (Z := gc J₁.e) (g1 ▸ isClosed_cutOf (flankBoxes E.ok₁ κ) t x.D₁)
      (g1 ▸ meets_cutOf (hs t).1 (ok.flanks₁ t))
    have cp : cutPoint J₀.e ct = (c.cutTo J₀.e (gc J₀.e)).finish := by
      rw [ctc]
      exact cutPoint_betweenCuts J₀.e c gc cut0.2
    have cp' : cutPoint J₀.e ct = (c.cutTo J₀.e (cutOf J₀ κ t x.D₀)).finish := by rw [cp, g0]
    -- the closing is deep, and it has a point off the half plane
    have Fn : F ⊆ J₀.e.near (H - 20 * J₀.L) := by
      have har : ∀ Q, J₀.flank κ t = some Q → Q.X.B.area ⊆ band 0 (J₀.L / 2) ∧ 0 ≤ Q.off := by
        intro Q hQ
        obtain ⟨-, hA', -, -, h0, -⟩ := flank_facts E.ok₀ hQ
        exact ⟨hA', h0⟩
      have sub : F ⊆ hull J₀ κ x.D₀ :=
        closing_hull E.ok₀ (flankBoxes E.ok₀ κ) har (h.simple t).1 (h.simple t).2 (h.base.flanks₀ t)
          (hs t).1 (hs t).2 (ok.flanks₀ t) cp'
      refine sub.trans ((hull_subset_closure_near E.ok₀ κ x.D₀).trans (closure_near_sub J₀.e ?_))
      linarith
    have Fr : F ⊆ regionCut J₀ J₁ κ x₀ R x := by
      intro p hp
      refine Or.inr (mem_iUnion.2 ⟨t, Or.inl ?_⟩)
      exact hp
    obtain ⟨z, zF, zh⟩ := closing_meets_wall (J := J₀) (κ := κ) (c₀ := x₀.c t) (D₀ := x₀.D₀) (D := x.D₀) (t := t)
      (c := ct) e
    obtain ⟨C₁, C₁c, C₁p, C₁m, C₁e, C₁h, C₁n⟩ := ray_off_half J₀.e zh (Fn zF)
    -- the piece of the flank from its cut to the gate
    have early : b ∈ dilation (Real.exp (J₀.e.sign * J₀.deep x.D₀)) '' (J₀.nearArc (J₀.deep x.D₀) c).trace :=
      hg.early i t ⟨bim, bc⟩
    have dp : J₀.deep x.D₀ - 20 * J₀.L ≤ x.D₀ - 14 * J₀.L ∧ H - 20 * J₀.L ≤ J₀.deep x.D₀ - 20 * J₀.L := by
      have hm : ((max J₀.a J₀.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le E.ok₀.small.1 E.ok₀.small.2.1
      have o : (J₀.box κ).off ≤ ((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L := by
        have ha' : (J₀.a : ℝ) ≤ ((max J₀.a J₀.b : ℕ) : ℝ) := by exact_mod_cast le_max_left J₀.a J₀.b
        cases κ with
        | walk s => exact le_rfl
        | free => exact mul_le_mul_of_nonneg_right ha' hL.le
        | redraw => exact mul_le_mul_of_nonneg_right ha' hL.le
      have m1 := mul_le_of_le_one_left hL.le hm
      unfold Junction.deep
      constructor <;> linarith
    obtain ⟨e₀, e01, near0⟩ := flank_near_up_to J₀ (hs t).2 (hs t).1 early (near_anti J₀.e dp.1 blow)
    have bt' : b ∈ (c.betweenCuts gc).trace := ctc ▸ bt
    rw [betweenCuts_trace] at bt'
    obtain ⟨β, hβ, eβ⟩ := bt'
    have κI : ∀ e' : End, c.firstTime {(c.cutTo e' (gc e')).finish} ∈ Icc (0 : ℝ) 1 := fun e' => N4_1.firstTime_mem _ _
    set κ₀ := c.firstTime {(c.cutTo J₀.e (gc J₀.e)).finish} with hκ₀'
    set κ₁ := c.firstTime {(c.cutTo J₁.e (gc J₁.e)).finish} with hκ₁'
    have both : uIcc (c.firstTime {(c.cutTo .bottom (gc .bottom)).finish})
        (c.firstTime {(c.cutTo .top (gc .top)).finish}) = uIcc κ₀ κ₁ := by
      have o := E.other
      rw [hκ₀', hκ₁']
      cases k0 : J₀.e <;> cases k1 : J₁.e <;> rw [k0, k1] at o
      all_goals first
        | exact absurd rfl o
        | rfl
        | exact uIcc_comm _ _
    rw [both] at hβ
    have κ₀I : κ₀ ∈ Icc (0 : ℝ) 1 := κI J₀.e
    have κ₁I : κ₁ ∈ Icc (0 : ℝ) 1 := κI J₁.e
    have II : uIcc κ₀ κ₁ ⊆ Icc (0 : ℝ) 1 := ordConnected_Icc.uIcc_subset κ₀I κ₁I
    have βI : β ∈ Icc (0 : ℝ) 1 := II hβ
    have deep := near0 β βI eβ
    have run0 : c.run κ₀ = (c.cutTo J₀.e (gc J₀.e)).finish :=
      run_firstTime_closed isClosed_singleton ⟨_, cut0.2, rfl⟩
    have run1 : c.run κ₁ = (c.cutTo J₁.e (gc J₁.e)).finish :=
      run_firstTime_closed isClosed_singleton ⟨_, cut1.2, rfl⟩
    -- the cut at the far end is not between the first end and the gate
    have far : κ₁ ∉ uIcc e₀ β := by
      intro k
      have h1 : c.run κ₁ ∈ J₁.e.near (x.D₁ - 12 * J₁.L) := by
        rw [run1]
        exact cutOf_near E.ok₁ (κ := κ) (t := t)
          ((congrArg (fun S => (c.cutTo J₁.e (gc J₁.e)).finish ∈ S) g1).mp cut1.1)
      have h2 : c.run κ₁ ∈ J₀.e.near (H - 20 * J₀.L) := near_anti J₀.e dp.2 (deep κ₁ k)
      have apart := ok.apart
      have hh₁ : x.height₁ J₁ κ = x.D₁ + (J₁.box κ).off := rfl
      have off1' := (box_off E.ok₁ κ).2
      have sum : 0 ≤ (H - 20 * J₀.L) + (x.D₁ - 12 * J₁.L) := by
        rw [← hH] at apart
        linarith
      have opp : ∀ (d d' : ℝ) (p : Sph), 0 ≤ d + d' → p ∈ End.bottom.near d → p ∈ End.top.near d' → False := by
        intro d d' p hd p1 p2
        have q1 : low (-d) p := by
          have q : low (-d) (End.turn .bottom p) := p1
          rwa [show End.turn .bottom = id from if_pos rfl] at q
        have q2 : low (-d') (exchange p) := by
          have q : low (-d') (End.turn .top p) := p2
          rwa [show End.turn .top = exchange from if_neg (by decide)] at q
        have ex0 : exchange (pt 0) = pole := by
          show dilation (-1) (invert (pt 0)) = pole
          simp [invert, dilation, pt, pole]
          rfl
        have npole : ∀ v : ℝ, ¬ low v pole := by
          intro v k
          rcases k with k | ⟨k, -⟩
          · exact pt_ne_pole 0 k.symm
          · exact k rfl
        rcases q1 with rfl | ⟨pp, lp⟩
        · rw [ex0] at q2
          exact npole _ q2
        obtain ⟨w, rfl⟩ : ∃ w : ℂ, pt w = p := OnePoint.ne_infty_iff_exists.1 pp
        by_cases w0 : w = 0
        · rw [w0, ex0] at q2
          exact npole _ q2
        have ex : exchange (pt w) = pt (-w⁻¹) := by
          rw [N17_2Raw.exchange_pt w0]
          congr 1
          push_cast
          ring
        rw [ex] at q2
        rcases q2 with k | ⟨-, l2⟩
        · exact neg_ne_zero.2 (inv_ne_zero w0) (OnePoint.coe_injective k)
        have l1 : Real.log ‖w‖ < -d := lp
        have l2' : Real.log ‖-w⁻¹‖ < -d' := l2
        rw [norm_neg, norm_inv, Real.log_inv] at l2'
        linarith
      have o := E.other
      cases k0 : J₀.e <;> cases k1 : J₁.e <;> rw [k0, k1] at o
      · exact o rfl
      · rw [k0] at h2
        rw [k1] at h1
        exact opp _ _ _ sum h2 h1
      · rw [k0] at h2
        rw [k1] at h1
        exact opp _ _ _ (by linarith) h1 h2
      · exact o rfl
    have κ₀m : κ₀ ∈ uIcc e₀ β := by
      rcases e01 with rfl | rfl
      · rw [uIcc_of_le βI.1] at far ⊢
        have h1 : β < κ₁ := by
          by_contra k
          exact far ⟨κ₁I.1, not_lt.1 k⟩
        refine ⟨κ₀I.1, ?_⟩
        rcases mem_uIcc.1 hβ with ⟨k, -⟩ | ⟨k, -⟩
        · exact k
        · exact absurd h1 (not_lt.2 k)
      · rw [uIcc_of_ge βI.2] at far ⊢
        have h1 : κ₁ < β := by
          by_contra k
          exact far ⟨not_lt.1 k, κ₁I.2⟩
        refine ⟨?_, κ₀I.2⟩
        rcases mem_uIcc.1 hβ with ⟨-, k⟩ | ⟨-, k⟩
        · exact absurd h1 (not_lt.2 k)
        · exact k
    set T : Set Sph := c.run '' uIcc κ₀ β with hT
    have TI : uIcc κ₀ β ⊆ Icc (0 : ℝ) 1 := ordConnected_Icc.uIcc_subset κ₀I βI
    have Tc : IsCompact T := isCompact_uIcc.image_of_continuousOn ((N11_3Fin.run_cont c).mono TI)
    have Tp : IsPreconnected T := isPreconnected_uIcc.image _ ((N11_3Fin.run_cont c).mono TI)
    have Tn : T ⊆ J₀.e.near (H - 20 * J₀.L) := by
      rintro _ ⟨θ, hθ, rfl⟩
      exact near_anti J₀.e dp.2 (deep θ (ordConnected_uIcc.uIcc_subset κ₀m right_mem_uIcc hθ))
    have Tr : T ⊆ regionCut J₀ J₁ κ x₀ R x := by
      refine Subset.trans ?_ flr
      rw [ctc, betweenCuts_trace, both]
      exact image_mono (ordConnected_uIcc.uIcc_subset left_mem_uIcc hβ)
    have Tcut : cutPoint J₀.e ct ∈ T := by
      rw [cp, ← run0]
      exact mem_image_of_mem _ left_mem_uIcc
    have Tb : b ∈ T := eβ ▸ mem_image_of_mem _ right_mem_uIcc
    have P1 : IsPreconnected (A ∪ C₀ ∪ C₁) := AC.union (J₀.e.turn (pt 0)) (Or.inr C₀e) C₁e C₁p
    have P2 : IsPreconnected (A ∪ C₀ ∪ C₁ ∪ F) := P1.union z (Or.inr C₁m) zF Fp
    have P3 : IsPreconnected (A ∪ C₀ ∪ C₁ ∪ F ∪ T) := P2.union (cutPoint J₀.e ct) (Or.inr cutF) Tcut Tp
    refine ⟨A ∪ C₀ ∪ C₁ ∪ F ∪ T, (((Ac.union C₀c).union C₁c).union Fc).union Tc, P3,
      Or.inl (Or.inl (Or.inl (Or.inl aA))), Or.inr Tb, ?_, ?_⟩
    · exact union_subset (union_subset (union_subset (union_subset Ar (C₀h.trans offr)) (C₁h.trans offr)) Fr) Tr
    · exact union_subset (union_subset (union_subset (union_subset An C₀n) C₁n) Fn) Tn

end IGBlueprint.Lib.N11_4
