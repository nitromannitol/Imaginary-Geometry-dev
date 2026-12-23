import IGBlueprint.Lib.N64_2FinRef
import IGBlueprint.Lib.N63_6FinRoom
import IGBlueprint.Lib.N47_2FinLawMix
import IGBlueprint.Lib.N47_2FinTipAsm
import IGBlueprint.Lib.N47_2FinLawOut
import IGBlueprint.Lib.N47_2FinLawRstAsm
import IGBlueprint.Lib.N43_3FinSliCrv

/-!
# Node 64.2: the two walks of the frame of a target

`base K v`: the data at the tip for a slit of length zero: they agree with the outward data of `v` off a finite set, so the walks, the law and the
inner word are the same (`base_wks`, `base_law`, `base_inner`, `base_permits`). So the lemmas of 47.2 for `tipB` apply.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2FinLaw

variable {K : ℝ} {v : Word}

/-- The data at the tip of a slit of length zero. -/
def base (K : ℝ) (v : Word) : Word × ℝ := ((v.outerSteps K).word (dual K) 0 0, 0)

theorem base_value (hK : 4 < K) {y : ℝ} (h0 : y ≠ 0) (hy : y ∉ (v.outerSteps K).changes) :
    (tipB K (base K v)).value y = (v.outerSteps K).value y := by
  have hb := outerSteps_valid K v
  have h2 := N5_2Fin.lim_eq_of_notMem hb hy
  have h1 : y ∉ ((v.outerSteps K).word (dual K) 0 0).marks := by
    rw [N5_2Fin.word_marks hb]
    rintro (h | h)
    · exact h0 h
    · rw [add_zero] at h
      exact h (h2.1.trans h2.2.symm)
  show ((v.outerSteps K).word (dual K) 0 0).heights (dual K) y + -0 * chi (dual K) = _
  rw [N5_2Fin.word_heights (dual_flowing hK).1 hb 0 0 h1, add_zero, h2.2]; ring

theorem base_off (hK : 4 < K) : ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, (tipB K (base K v)).value y = (v.outerSteps K).value y :=
  ⟨{0} ∪ (v.outerSteps K).changes, (finite_singleton _).union (Finset.finite_toSet _), fun _ hy =>
    base_value hK (fun h => hy (Or.inl h)) fun h => hy (Or.inr h)⟩

theorem base_wks (hK : 4 < K) : wks K (tipB K (base K v)) = wks K (v.outerSteps K) := by
  obtain ⟨S, hS, h⟩ := base_off (v := v) hK
  have h1 := N63_6Fin.word_congr_ae (tipSteps_valid _ _) (outerSteps_valid K v) hS h (dual K)
  have h2 : ∀ g, Outward.initial (dual K) (tipB K (base K v)) g = Outward.initial (dual K) (v.outerSteps K) g := fun g => by
    unfold Outward.initial SwitchState.start; rw [h1]
  have h3 : ∀ u g, Outward.result (dual K) (tipB K (base K v)) u g = Outward.result (dual K) (v.outerSteps K) u g := fun u g => by
    unfold Outward.result Outward.count Outward.atStage; rw [h2]
  funext g
  unfold wks Wal.wk
  rw [h3, h3]

theorem base_law (hK : 4 < K) : (tipB K (base K v)).law = (v.outerSteps K).law := by
  obtain ⟨S, hS, h⟩ := base_off (v := v) hK
  exact law_congr (tipSteps_valid _ _) (outerSteps_valid K v) hS h

theorem base_inner (hK : 4 < K) : (tipB K (base K v)).innerWord K = (v.outerSteps K).innerWord K := by
  obtain ⟨S, hS, h⟩ := base_off (v := v) hK
  rw [Wal.inner_eq, Wal.inner_eq]
  refine N63_6Fin.word_congr_ae (N19_1Cor.retS_valid (tipSteps_valid _ _)) (N19_1Cor.retS_valid (outerSteps_valid K v))
    (S := (fun y : ℝ => -y⁻¹) ⁻¹' S) (hS.preimage fun a _ b _ e => inv_injective (neg_injective e)) (fun y hy => ?_) K
  have h1 := h _ hy
  show -(tipB K (base K v)).value (-y⁻¹) + _ + _ = -(v.outerSteps K).value (-y⁻¹) + _ + _
  rw [h1]

theorem base_permits (hK : 4 < K) (hv : v.legal) : (tipB K (base K v)).permits (dual K) tipPlan := by
  obtain ⟨S, hS, h⟩ := base_off (v := v) hK
  have h1 : (v.outerSteps K).permits (dual K) tipPlan := by
    have := outer_permits hK hv (x₀ := 0) (Or.inl rfl) (u := tipPlan) fun i hi => by
      obtain ⟨s, rfl⟩ := mem_tipPlan hi; exact abs_θ s
    rwa [N47_2FinTip.moved_zero] at this
  intro i hi s x hx hxc
  -- a point near `x` with the same value where the data agree
  have h2 := tipSteps_valid (k := dual K) (base K v).1 (base K v).2 x hxc
  have hfin : (S ∪ (v.outerSteps K).changes).Finite := hS.union (Finset.finite_toSet _)
  have h3 : ∀ᶠ y in 𝓝[≠] x, y ∉ S ∪ ((v.outerSteps K).changes : Set ℝ) := by
    have h4 : ((S ∪ ((v.outerSteps K).changes : Set ℝ)) \ {x})ᶜ ∈ 𝓝 x := (hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h4, self_mem_nhdsWithin] with z hz hzx hzm
    exact hz ⟨hzm, hzx⟩
  have hsr : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  obtain ⟨y, ⟨⟨h5, h6⟩, h7⟩⟩ := ((h3.and (nhdsWithin_le_nhds h2)).and (nhdsWithin_le_nhds (hsr.mem_nhds hx))).exists
  have h8 := h1 i hi s y h7 fun h => h5 (Or.inr h)
  have h9 : (tipB K (base K v)).value x = (v.outerSteps K).value y := by
    rw [← h y fun h => h5 (Or.inl h)]; exact h6.symm
  unfold Steps.reading at h8 ⊢
  rw [h9]; exact h8

/-! ### A walk enters the open half-plane -/

local notation "I" => unitInterval

/-- A half-chord which stays on the boundary contains one of the two rays. -/
theorem ray_sub {c : Curve} (hc : halfChord c) (hn : ∀ r ∈ I, c.run r ∉ half) {y₁ y₂ : ℝ} (h1 : 0 < y₁) (h2 : y₂ < 0) :
    realPt y₁ ∈ c.trace ∨ realPt y₂ ∈ c.trace := by
  by_contra h
  push Not at h
  have hp : IsPreconnected c.trace := isPreconnected_Icc.image _ (N17_2Window.continuous_run c).continuousOn
  have hcase : ∀ p ∈ c.trace, p = pole ∨ ∃ x : ℝ, p = realPt x := by
    rintro _ ⟨r, hr, rfl⟩
    exact (N7_3Fin.closed_cases (hc.2.2 ⟨r, hr, rfl⟩)).resolve_left (hn r hr)
  have hU : IsOpen (pt '' {z : ℂ | z.re ∈ Ioo y₂ y₁}) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_Ioo.preimage Complex.continuous_re)
  have hK : IsCompact (realPt '' Icc y₂ y₁) := isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  obtain ⟨p, hp, h3, h4⟩ := hp _ _ hU hK.isClosed.isOpen_compl (fun p hp => by
      rcases hcase p hp with rfl | ⟨x, rfl⟩
      · exact Or.inr fun ⟨x, _, e⟩ => OnePoint.coe_ne_infty _ e
      · by_cases hx : x ∈ Icc y₂ y₁
        · refine Or.inl ⟨(x : ℂ), ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, rfl⟩
          · rintro e; exact h.2 (e ▸ hp)
          · rintro e; exact h.1 (e ▸ hp)
        · exact Or.inr fun ⟨x', h3, e⟩ => hx (N7_3Fin.realPt_inj e ▸ h3))
    ⟨pt 0, hc.1 ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ⟨0, by simpa using ⟨h2, h1⟩, rfl⟩⟩
    ⟨pole, hc.2.1 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, fun ⟨x, _, e⟩ => OnePoint.coe_ne_infty _ e⟩
  rcases hcase p hp with rfl | ⟨x, rfl⟩
  · obtain ⟨z, -, e⟩ := h3; exact OnePoint.coe_ne_infty _ e
  · obtain ⟨z, hz, e⟩ := h3
    have : z = (x : ℂ) := OnePoint.coe_injective e
    subst this
    exact h4 ⟨x, ⟨by simpa using hz.1.le, by simpa using hz.2.le⟩, rfl⟩

/-- **If the chord misses a boundary point, one of the walks enters the open half-plane.** -/
theorem into_of {L R T : Curve} (hT : Wal.Tri L R T) {z : ℝ} (hz : z ≠ 0) (hm : realPt z ∉ T.trace) : Into L R := by
  by_contra hn
  unfold Into at hn
  push Not at hn
  have hon : ∀ {c : Curve}, halfChord c → (∀ r ∈ Ioo (0 : ℝ) 1, c.run r ∉ half) → ∀ r ∈ I, c.run r ∉ half := fun {c} hc h r hr => by
    rcases eq_or_lt_of_le hr.1 with e | h0
    · rw [← e]; show c.start ∉ half; rw [hc.1, ← N7_3Fin.realPt_zero]; exact N7_3Fin.realPt_not_half 0
    rcases eq_or_lt_of_le hr.2 with e | h1
    · rw [e]; show c.finish ∉ half; rw [hc.2.1]; exact N17_2Comp.pole_not_mem_half
    · exact h r ⟨h0, h1⟩
  have hL := fun y₁ y₂ => ray_sub hT.hL (hon hT.hL hn.1) (y₁ := y₁) (y₂ := y₂)
  have hR := fun y₁ y₂ => ray_sub hT.hR (hon hT.hR hn.2) (y₁ := y₁) (y₂ := y₂)
  have hTs : (T.map exchange).trace = exchange '' T.trace := by
    obtain ⟨σ, hσ⟩ := exists_seen (c := T) N17_2Rev.continuous_exchange.continuousOn N7_1C.exchange_injective.injOn
    exact hσ.trace
  have he : exchange (realPt z) = realPt (-z⁻¹) := by
    show exchange (pt (z : ℂ)) = _
    rw [N59_2Fin.exchange_of_ne (by exact_mod_cast hz)]
    show pt _ = pt _
    push_cast; rfl
  have hoff : realPt (-z⁻¹) ∉ (T.map exchange).trace := by
    rw [hTs]
    rintro ⟨p, hp, e⟩
    rw [← he] at e
    exact hm (N7_1C.exchange_injective e ▸ hp)
  have hyL : realPt (-z⁻¹) ∉ L.trace := fun h => hoff (hT.backL.1 h)
  have hyR : realPt (-z⁻¹) ∉ R.trace := fun h => hoff (hT.backR.1 h)
  have hy0 : -z⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hz)
  rcases lt_or_gt_of_ne hy0 with h | h
  · refine hT.noArc (linePiece 1 2) (N43_3Fin.line_facts (by norm_num)).1 ?_
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨x, hx, e⟩ : ∃ x : ℝ, 0 < x ∧ (linePiece 1 2).run r = realPt x := by
      obtain ⟨x, hx, e⟩ := (N5_2.trace_ofFun (f := fun t : ℝ => realPt (1 + t * (2 - 1)))
        ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp (by fun_prop)).continuousOn).subset ⟨r, hr, rfl⟩
      exact ⟨_, by have := hx.1; linarith, e.symm⟩
    rw [e]
    exact ⟨(hL _ _ hx h).resolve_right hyL, (hR _ _ hx h).resolve_right hyR⟩
  · refine hT.noArc (linePiece (-2) (-1)) (N43_3Fin.line_facts (by norm_num)).1 ?_
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨x, hx, e⟩ : ∃ x : ℝ, x < 0 ∧ (linePiece (-2) (-1)).run r = realPt x := by
      obtain ⟨x, hx, e⟩ := (N5_2.trace_ofFun (f := fun t : ℝ => realPt (-2 + t * (-1 - -2)))
        ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp (by fun_prop)).continuousOn).subset ⟨r, hr, rfl⟩
      exact ⟨_, by have := hx.2; linarith, e.symm⟩
    rw [e]
    exact ⟨(hL _ _ h hx).resolve_left hyL, (hR _ _ h hx).resolve_left hyR⟩

/-! ### The fields -/

/-- The outward field of the frame. -/
def outF (K : ℝ) (e : Sph) (g : HField) : HField := centeredOut (dual K) (if e = pole then g else targetField K (value e).re g)

variable {w : Word} {e : Sph}

theorem outF_eq (g : HField) : outF K e g = centeredOut (dual K) (TargetFrame.mk K w e g).h := rfl

theorem in_out (g : HField) : signedIn (dual K) (outF K e g) = (TargetFrame.mk K w e g).h := by
  rw [N42_3Fin.signedIn_eq]; exact ret_out (dual K) _

theorem walks_eq (g : HField) (s : Side) : (TargetFrame.mk K w e g).walks s = s.select (wks K ((wordAt K w e).outerSteps K) (outF K e g)).1
    (wks K ((wordAt K w e).outerSteps K) (outF K e g)).2 := by
  cases s <;> rfl

/-- **The law of the outward field.** -/
theorem out_law (hK : 0 < K) (hw : w.ordered) (he : e ∈ frontier half) (h0 : e ≠ pt 0) :
    Measurable (outF K e) ∧ (w.field K).map (outF K e) = ((wordAt K w e).outerSteps K).law := by
  obtain ⟨h1, h2⟩ := slit_law (K := K) hK hw ⟨e, 0, []⟩ he h0
  have e1 : slitField ⟨e, 0, []⟩ K = outF K e := funext fun g => N47_2FinTip.pull_zero _
  rw [e1] at h1 h2
  exact ⟨h1, h2.trans (congrArg Steps.law (N47_2FinTip.moved_zero _))⟩

theorem word_legal' (hK : 4 < K) (hw : w.branching K) (he : e ∈ frontier half) (h0 : e ≠ pt 0) : (wordAt K w e).legal :=
  word_legal (d := ⟨e, 0, []⟩) hK hw he h0

/-- The field of the frame has the law of its word. -/
theorem frame_law (hK : 0 < K) (hw : w.ordered) (he : e ∈ frontier half) (h0 : e ≠ pt 0) :
    HasLawOn (w.field K) (fun g => (TargetFrame.mk K w e g).h) ((wordAt K w e).field K) := by
  obtain ⟨h1, h2⟩ := out_law (K := K) hK hw he h0
  have h3 := N47_2FinLaw.meas_signed (dual K)
  have e1 : (fun g => (TargetFrame.mk K w e g).h) = signedIn (dual K) ∘ outF K e := funext fun g => (in_out g).symm
  have h4 := N7_1F.isProb_word K (wordAt K w e)
  have h5 := law_of_gff N19_1Cor.outS_valid (out_gff K (wordAt K w e))
  rw [outS_eq] at h5
  have h6 : Measurable (centeredOut (dual K)) := (out_gff K w).1
  rw [e1]
  refine ⟨(h3.comp h1).aemeasurable, ?_⟩
  rw [← Measure.map_map h3 h1, h2, ← h5, Measure.map_map h3 h6]
  have e2 : signedIn (dual K) ∘ centeredOut (dual K) = id := funext fun g => by
    show signedIn _ _ = g
    rw [N42_3Fin.signedIn_eq]; exact ret_out (dual K) g
  rw [e2, Measure.map_id]

end IGBlueprint.Lib.N64_2Fin
