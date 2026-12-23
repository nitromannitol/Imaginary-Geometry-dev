import IGBlueprint.Lib.N11_4CardMCut
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N17_2Rev

/-!
# Node 11.4: the two restore identities of `Copy.measurable`

At an end where the label is tested, `margins` keeps the initial part of the curve up to the last
visit of its gate on the near side of level zero. At an end where a walk is cut at the level circle,
`uninterrupted` puts that initial part on the wall ray. So in every case the two cut parts of a
curve do not meet, and `restore_simple` applies.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory OnePoint

namespace IGBlueprint.Lib.N11_4

local notation "I" => unitInterval

/-! ## The two ends in one picture -/

theorem dil_pt (a : ℝ) (z : ℂ) : dilation a (pt z) = pt ((a : ℂ) * z) := rfl

theorem dil_pole (a : ℝ) : dilation a pole = pole := rfl

theorem dil_dil (a b : ℝ) (z : Sph) : dilation a (dilation b z) = dilation (a * b) z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change pt ((a : ℂ) * ((b : ℂ) * z)) = pt (((a * b : ℝ) : ℂ) * z)
    rw [Complex.ofReal_mul, mul_assoc]

theorem dil_one (z : Sph) : dilation 1 z = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change pt (((1 : ℝ) : ℂ) * z) = pt z
    rw [Complex.ofReal_one, one_mul]

theorem dil_cancel (t : ℝ) (z : Sph) : dilation (Real.exp t) (dilation (Real.exp (-t)) z) = z := by
  rw [dil_dil, ← Real.exp_add, add_neg_cancel, Real.exp_zero, dil_one]

theorem dil_cancel' (t : ℝ) (z : Sph) : dilation (Real.exp (-t)) (dilation (Real.exp t) z) = z := by
  rw [dil_dil, ← Real.exp_add, neg_add_cancel, Real.exp_zero, dil_one]

theorem level_dil (t : ℝ) {z : ℂ} (hz : z ≠ 0) :
    level (pt ((Real.exp t : ℂ) * z)) = level (pt z) + t := by
  change Real.log ‖(Real.exp t : ℂ) * z‖ = Real.log ‖z‖ + t
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le,
    Real.log_mul (Real.exp_ne_zero t) (norm_ne_zero_iff.2 hz), Real.log_exp, add_comm]

theorem low_dil (t h : ℝ) (z : Sph) : low h (dilation (Real.exp t) z) ↔ low (h - t) z := by
  induction z using OnePoint.rec with
  | infty =>
    rw [show dilation (Real.exp t) (∞ : Sph) = pole from rfl]
    constructor <;> rintro (e | ⟨e, -⟩)
    · exact absurd e.symm (pt_ne_pole 0)
    · exact absurd rfl e
    · exact absurd e.symm (pt_ne_pole 0)
    · exact absurd rfl e
  | coe z =>
    change low h (pt ((Real.exp t : ℂ) * z)) ↔ low (h - t) (pt z)
    by_cases hz : z = 0
    · subst hz
      rw [mul_zero]
      exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
    have hw : (Real.exp t : ℂ) * z ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero t)) hz
    have l := level_dil t hz
    constructor <;> rintro (e | ⟨-, e⟩)
    · exact absurd (pt_inj e) hw
    · exact Or.inr ⟨pt_ne_pole z, by linarith⟩
    · exact absurd (pt_inj e) hz
    · exact Or.inr ⟨pt_ne_pole _, by linarith⟩

theorem exch_zero : exchange (pt 0) = pole := N17_2Ends.exchange_pt_zero

theorem exch_pole : exchange pole = pt 0 := by
  rw [← exch_zero, N3_2.exchange_exchange]

theorem exch_pt {z : ℂ} (hz : z ≠ 0) : exchange (pt z) = pt (-z⁻¹) := by
  rw [N17_2Raw.exchange_pt hz]
  simp

theorem turn_bottom : End.bottom.turn = id := if_pos rfl

theorem turn_top : End.top.turn = exchange := if_neg (by decide)

theorem turn_inj (e : End) : Function.Injective e.turn := by
  cases e
  · rw [turn_bottom]; exact Function.injective_id
  · rw [turn_top]
    exact fun x y h => by rw [← N3_2.exchange_exchange x, h, N3_2.exchange_exchange]

theorem turn_cont (e : End) : Continuous e.turn := by
  cases e
  · rw [turn_bottom]; exact continuous_id
  · rw [turn_top]; exact N17_2Rev.continuous_exchange

theorem turn_dil (e : End) (d : ℝ) (q : Sph) :
    e.turn (dilation (Real.exp (e.sign * d)) q) = dilation (Real.exp (-d)) (e.turn q) := by
  cases e
  · simp [turn_bottom, End.sign]
  · have es : End.top.sign * d = d := one_mul d
    rw [turn_top, es]
    induction q using OnePoint.rec with
    | infty =>
      show exchange (dilation _ pole) = dilation _ (exchange pole)
      rw [dil_pole, exch_pole, dil_pt, mul_zero]
    | coe z =>
      show exchange (dilation _ (pt z)) = dilation _ (exchange (pt z))
      by_cases hz : z = 0
      · subst hz
        rw [dil_pt, mul_zero, exch_zero, dil_pole]
      have h := Complex.ofReal_ne_zero.2 (Real.exp_ne_zero d)
      rw [dil_pt, exch_pt (mul_ne_zero h hz), exch_pt hz, dil_pt, Real.exp_neg,
        Complex.ofReal_inv, mul_inv, mul_neg]

theorem level_exch {z : ℂ} (hz : z ≠ 0) : level (pt (-z⁻¹)) = -level (pt z) := by
  change Real.log ‖-z⁻¹‖ = -Real.log ‖z‖
  rw [norm_neg, norm_inv, Real.log_inv]

/-- Points on both near sides of level zero do not exist. -/
theorem not_low_low {z : Sph} (h : low 0 z) (h' : low 0 (exchange z)) : False := by
  induction z using OnePoint.rec with
  | infty =>
    rcases h with e | ⟨e, -⟩
    · exact pt_ne_pole 0 e.symm
    · exact e rfl
  | coe z =>
    change low 0 (pt z) at h
    change low 0 (exchange (pt z)) at h'
    by_cases hz : z = 0
    · subst hz
      rw [exch_zero] at h'
      rcases h' with e | ⟨e, -⟩
      · exact pt_ne_pole 0 e.symm
      · exact e rfl
    rcases h with e | ⟨-, h⟩
    · exact hz (pt_inj e)
    rw [exch_pt hz] at h'
    rcases h' with e | ⟨-, h'⟩
    · exact neg_ne_zero.2 (inv_ne_zero hz) (pt_inj e)
    rw [level_exch hz] at h'
    linarith

/-! ## Curves from zero to infinity -/

/-- The curve as seen from the end `e`. -/
theorem outward_facts {x : Curve} (hx : x.Simple) (hc : halfChord x) (e : End) :
    (e.outward x).Simple ∧ e.turn ((e.outward x).run 0) = pt 0 ∧
      e.turn ((e.outward x).run 1) = pole := by
  have h0 : x.run 0 = pt 0 := hc.1
  have h1 : x.run 1 = pole := hc.2.1
  cases e
  · rw [turn_bottom]
    exact ⟨hx, h0, h1⟩
  · obtain ⟨ψ, hψ, hs, hrun⟩ := rev_clock hx
    have e0 : End.top.outward x = x.rev := if_neg (by decide)
    rw [e0, turn_top]
    refine ⟨hs, ?_, ?_⟩
    · rw [hrun 0 unitInterval.zero_mem, hψ.zero, sub_zero, h1, exch_pole]
    · rw [hrun 1 unitInterval.one_mem, hψ.one, sub_self, h0, exch_zero]

/-- The turned curve. -/
def turned (e : End) (x : Curve) (u : ℝ) : Sph := e.turn ((e.outward x).run u)

theorem turned_inj {x : Curve} (hx : x.Simple) (hc : halfChord x) (e : End) :
    InjOn (turned e x) I := fun _ hu _ hv h =>
  (outward_facts hx hc e).1 hu hv (turn_inj e h)

theorem sep_of_low {x : Curve} (θ : End → ℝ)
    (h : ∀ e, ∀ u ∈ Icc 0 (θ e), low 0 (turned e x u)) :
    ∀ u ∈ Icc 0 (θ .bottom), ∀ v ∈ Icc 0 (θ .top), x.run u ≠ x.rev.run v := by
  intro u hu v hv he
  have a : low 0 (x.run u) := by
    have := h .bottom u hu
    rwa [turned, turn_bottom] at this
  have b : low 0 (exchange (x.rev.run v)) := by
    have := h .top v hv
    rwa [turned, turn_top, show End.top.outward x = x.rev from if_neg (by decide)] at this
  exact not_low_low a (he ▸ b)

/-! ## The sets at which curves are cut -/

theorem line_compact {B : EndBox} (hB : B.valid) : IsCompact B.v := by
  have hf : IsCompact EndBox.frame := by
    have e : EndBox.frame = Icc (-4 : ℝ) 5 ×ℂ Icc (-4) 4 := by
      ext z
      rw [EndBox.frame, Complex.mem_reProdIm, mem_setOf_eq, abs_le]
      rfl
    rw [e]
    exact isCompact_Icc.reProdIm isCompact_Icc
  have h : IsCompact {z ∈ EndBox.frame | z.re = 0} :=
    hf.inter_right (isClosed_eq Complex.continuous_re continuous_const)
  exact h.image_of_continuousOn (hB.1.mono fun z hz => hz.1)

theorem line_area (B : EndBox) : B.v ⊆ B.area := image_mono fun _ hz => hz.1

theorem gate_closed {A : ArcLabel} (hB : A.B.valid) (e : End) (d : ℝ) : IsClosed (A.gate e d) :=
  ((line_compact hB).image (N17_2Rev.continuous_dilation (Real.exp_pos _))).isClosed

theorem half_not_zero : pt 0 ∉ half := by
  rintro ⟨z, hz, e⟩
  have : z = 0 := pt_inj e
  rw [this] at hz
  exact lt_irrefl (0 : ℝ) hz

theorem half_not_pole : pole ∉ half := by
  rintro ⟨z, -, e⟩
  exact pt_ne_pole z e

/-- A point of the gate is far out on the side of its end. -/
theorem gate_low {A : ArcLabel} {L d : ℝ} (hB : A.B.valid) (ha : A.B.area ⊆ band 0 (L / 2))
    (hL : 0 < L) (e : End) {z : Sph} (hz : z ∈ A.gate e d) : low (L - d) (e.turn z) := by
  obtain ⟨q, hq, rfl⟩ := hz
  have hqh : q ∈ half := hB.2.2 (line_area _ hq)
  have hb := ha (line_area _ hq)
  obtain ⟨w, -, rfl⟩ := hqh
  change pt w ∈ band 0 (L / 2) at hb
  change pt w ∈ A.B.v at hq
  have hw : w ≠ 0 := fun e0 => half_not_zero (e0 ▸ hB.2.2 (line_area _ hq))
  have h1 : ¬ (0 + L / 2) < level (pt w) := fun h =>
    hb.1 (Or.inr ⟨fun h0 => hw (pt_inj h0), h⟩)
  have h2 : ¬ level (pt w) < 0 - L / 2 := fun h => hb.2 (Or.inr ⟨pt_ne_pole w, h⟩)
  change low (L - d) (e.turn (dilation (Real.exp (e.sign * d)) (pt w)))
  rw [turn_dil, low_dil]
  have h1' := not_lt.1 h1
  have h2' := not_lt.1 h2
  cases e
  · rw [turn_bottom]
    exact Or.inr ⟨pt_ne_pole w, by change level (pt w) < L - d - -d; linarith⟩
  · rw [turn_top, exch_pt hw]
    refine Or.inr ⟨pt_ne_pole _, ?_⟩
    rw [level_exch hw]
    linarith

theorem circle_closed (h : ℝ) : IsClosed (atLevel h) := by
  have e : atLevel h = pt '' Metric.sphere (0 : ℂ) (Real.exp h) := by
    ext z
    induction z using OnePoint.rec with
    | infty =>
      constructor
      · intro hz
        exact absurd (Or.inl rfl) hz.1
      · rintro ⟨w, -, hw⟩
        exact absurd hw (pt_ne_pole w)
    | coe w =>
      change (pt w ∈ atLevel h) ↔ pt w ∈ pt '' Metric.sphere (0 : ℂ) (Real.exp h)
      rw [pt_inj.mem_set_image, mem_sphere_zero_iff_norm]
      constructor
      · intro hz
        have hw : w ≠ 0 := fun e0 => hz.2 (Or.inl (by rw [e0]))
        have h1 : level (pt w) ≤ h := not_lt.1 fun c =>
          hz.1 (Or.inr ⟨fun h0 => hw (pt_inj h0), c⟩)
        have h2 : h ≤ level (pt w) := not_lt.1 fun c => hz.2 (Or.inr ⟨pt_ne_pole w, c⟩)
        have := le_antisymm h1 h2
        rw [← this]
        exact (Real.exp_log (norm_pos_iff.2 hw)).symm
      · intro hz
        have hw : w ≠ 0 := norm_pos_iff.1 (hz ▸ Real.exp_pos h)
        have l : level (pt w) = h := by
          change Real.log ‖w‖ = h
          rw [hz, Real.log_exp]
        refine ⟨fun c => ?_, fun c => ?_⟩
        · rcases c with c | ⟨-, c⟩
          · exact pt_ne_pole w c
          · linarith
        · rcases c with c | ⟨-, c⟩
          · exact hw (pt_inj c)
          · linarith
  rw [e]
  exact ((isCompact_sphere _ _).image OnePoint.continuous_coe).isClosed

theorem circle_turn (e : End) (d : ℝ) (z : Sph) :
    z ∈ extendedLevel e d ↔ e.turn z ∈ atLevel (-d) := by
  cases e
  · rw [turn_bottom, extendedLevel, show End.bottom.sign * d = -d by simp [End.sign]]
    rfl
  · rw [turn_top, extendedLevel, show End.top.sign * d = d from one_mul d]
    induction z using OnePoint.rec with
    | infty =>
      change (pole ∈ atLevel d) ↔ exchange pole ∈ atLevel (-d)
      rw [exch_pole]
      exact ⟨fun h => absurd (Or.inl rfl) h.1, fun h => absurd (Or.inl rfl) h.2⟩
    | coe w =>
      change (pt w ∈ atLevel d) ↔ exchange (pt w) ∈ atLevel (-d)
      by_cases hw : w = 0
      · subst hw
        rw [exch_zero]
        exact ⟨fun h => absurd (Or.inl rfl) h.2, fun h => absurd (Or.inl rfl) h.1⟩
      rw [exch_pt hw]
      have hw' : -w⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hw)
      have l := level_exch hw
      have key : ∀ (y : ℂ) (t : ℝ), y ≠ 0 → (pt y ∈ atLevel t ↔ level (pt y) = t) := by
        intro y t hy
        constructor
        · intro h
          have h1 : level (pt y) ≤ t := not_lt.1 fun c =>
            h.1 (Or.inr ⟨fun h0 => hy (pt_inj h0), c⟩)
          have h2 : t ≤ level (pt y) := not_lt.1 fun c => h.2 (Or.inr ⟨pt_ne_pole y, c⟩)
          exact le_antisymm h1 h2
        · intro h
          refine ⟨fun c => ?_, fun c => ?_⟩
          · rcases c with c | ⟨-, c⟩
            · exact pt_ne_pole y c
            · linarith
          · rcases c with c | ⟨-, c⟩
            · exact hy (pt_inj c)
            · linarith
      rw [key w d hw, key _ (-d) hw', l, neg_inj]

/-- A curve from zero to infinity meets every level circle. -/
theorem meets_circle {a : Curve} {e : End} (h0 : e.turn (a.run 0) = pt 0)
    (h1 : e.turn (a.run 1) = pole) (d : ℝ) : ∃ u ∈ I, a.run u ∈ extendedLevel e d := by
  by_contra hn
  push Not at hn
  have hp : IsPreconnected ((fun u => e.turn (a.run u)) '' I) :=
    isPreconnected_Icc.image _ ((turn_cont e).comp (run_cont a)).continuousOn
  set U : Set Sph := pt '' Metric.ball (0 : ℂ) (Real.exp (-d)) with hU
  set V : Set Sph := (pt '' Metric.closedBall (0 : ℂ) (Real.exp (-d)))ᶜ with hV
  have oU : IsOpen U := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have oV : IsOpen V :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hd : Disjoint U V := disjoint_compl_right.mono_left
    (image_mono Metric.ball_subset_closedBall)
  have hsub : (fun u => e.turn (a.run u)) '' I ⊆ U ∪ V := by
    rintro _ ⟨u, hu, rfl⟩
    have hz := hn u hu
    rw [circle_turn] at hz
    change e.turn (a.run u) ∈ U ∪ V
    induction h : e.turn (a.run u) using OnePoint.rec with
    | infty =>
      refine Or.inr fun hm => ?_
      obtain ⟨w, -, hw⟩ := hm
      exact pt_ne_pole w hw
    | coe w =>
      rcases lt_trichotomy ‖w‖ (Real.exp (-d)) with c | c | c
      · exact Or.inl ⟨w, mem_ball_zero_iff.2 c, rfl⟩
      · exfalso
        apply hz
        rw [h]
        have hw : w ≠ 0 := norm_pos_iff.1 (c ▸ Real.exp_pos _)
        have l : level (pt w) = -d := by
          change Real.log ‖w‖ = -d
          rw [c, Real.log_exp]
        change pt w ∈ atLevel (-d)
        refine ⟨fun k => ?_, fun k => ?_⟩
        · rcases k with k | ⟨-, k⟩
          · exact pt_ne_pole w k
          · linarith
        · rcases k with k | ⟨-, k⟩
          · exact hw (pt_inj k)
          · linarith
      · refine Or.inr fun hm => ?_
        obtain ⟨v, hv, ev⟩ := hm
        rw [pt_inj (show pt v = pt w from ev), mem_closedBall_zero_iff] at hv
        exact absurd c (not_lt.2 hv)
  have m0 : pt 0 ∈ (fun u => e.turn (a.run u)) '' I := ⟨0, unitInterval.zero_mem, h0⟩
  have m1 : pole ∈ (fun u => e.turn (a.run u)) '' I := ⟨1, unitInterval.one_mem, h1⟩
  rcases hp.subset_or_subset oU oV hd hsub with h | h
  · obtain ⟨w, -, hw⟩ := h m1
    exact pt_ne_pole w hw
  · exact h m0 ⟨0, Metric.mem_closedBall_self (Real.exp_pos _).le, rfl⟩

/-! ## The initial part on a wall ray -/

theorem closure_ray (s : Side) :
    closure s.physicalRay ⊆ insert pole (pt '' (Complex.ofReal '' {x | 0 ≤ s.sign * x})) := by
  refine closure_minimal ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_insert_of_mem _ ⟨(x : ℂ), ⟨x, le_of_lt (show 0 < s.sign * x from hx), rfl⟩, rfl⟩
  · refine (OnePoint.isClosed_iff_of_mem (mem_insert _ _)).2 ?_
    have e : ((↑) : ℂ → Sph) ⁻¹' insert pole (pt '' (Complex.ofReal '' {x | 0 ≤ s.sign * x})) =
        Complex.ofReal '' {x | 0 ≤ s.sign * x} := by
      ext z
      constructor
      · rintro (h | ⟨w, hw, h⟩)
        · exact absurd h (pt_ne_pole z)
        · exact pt_inj h ▸ hw
      · exact fun h => mem_insert_of_mem _ ⟨z, h, rfl⟩
    change IsClosed (((↑) : ℂ → Sph) ⁻¹' insert pole (pt '' (Complex.ofReal '' {x | 0 ≤ s.sign * x})))
    rw [e]
    exact Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _
      (isClosed_le continuous_const (continuous_const.mul continuous_id))

/-- A simple path from zero along a real ray stays below the level of its end. -/
theorem ray_low {p : ℝ → Sph} {θ σ h h' : ℝ} (hθ : 0 < θ) (hσ : σ = 1 ∨ σ = -1)
    (hc : ContinuousOn p (Icc 0 θ)) (hi : InjOn p (Icc 0 θ)) (h0 : p 0 = pt 0)
    (hr : ∀ u ∈ Icc 0 θ, ∃ x : ℝ, p u = pt x ∧ 0 ≤ σ * x) (he : p θ ∈ atLevel h)
    (hh : h < h') : ∀ u ∈ Icc 0 θ, low h' (p u) := by
  have hf : ∀ u ∈ Icc 0 θ, p u = pt ((value (p u)).re) ∧ 0 ≤ σ * (value (p u)).re := by
    intro u hu
    obtain ⟨x, hx, hs⟩ := hr u hu
    have : (value (p u)).re = x := by rw [hx]; rfl
    rw [this]
    exact ⟨hx, hs⟩
  set g : ℝ → ℝ := fun u => σ * (value (p u)).re with hg
  have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have gc : ContinuousOn g (Icc 0 θ) := by
    refine continuousOn_const.mul (Complex.continuous_re.comp_continuousOn fun u hu => ?_)
    have v : ContinuousAt value (p u) := by
      rw [(hf u hu).1]
      exact OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 continuousAt_id
    exact v.comp_continuousWithinAt (hc u hu)
  have gi : InjOn g (Icc 0 θ) := by
    intro u hu v hv e
    have := mul_left_cancel₀ hσ0 e
    apply hi hu hv
    rw [(hf u hu).1, (hf v hv).1, this]
  have g0 : g 0 = 0 := by simp [g, h0, pt, value]
  have m0 : (0 : ℝ) ∈ Icc 0 θ := ⟨le_rfl, hθ.le⟩
  have mθ : θ ∈ Icc 0 θ := ⟨hθ.le, le_rfl⟩
  have mono : StrictMonoOn g (Icc 0 θ) :=
    gc.strictMonoOn_of_injOn_Icc hθ.le (by rw [g0]; exact (hf θ mθ).2) gi
  intro u hu
  have habs : ∀ v ∈ Icc 0 θ, ‖((value (p v)).re : ℂ)‖ = g v := by
    intro v hv
    have hn := (hf v hv).2
    rw [Complex.norm_real, Real.norm_eq_abs]
    change |(value (p v)).re| = σ * (value (p v)).re
    rw [← abs_of_nonneg hn, abs_mul]
    rcases hσ with h | h <;> rw [h] <;> simp
  have hθne : ((value (p θ)).re : ℂ) ≠ 0 := fun e => he.2 (Or.inl (by rw [(hf θ mθ).1, e]))
  have lθ : Real.log (g θ) = h := by
    have h1 : level (p θ) ≤ h := not_lt.1 fun c => he.1 (Or.inr
      ⟨fun k => he.2 (Or.inl k), c⟩)
    have h2 : h ≤ level (p θ) := not_lt.1 fun c => he.2 (Or.inr
      ⟨fun k => he.1 (Or.inl k), c⟩)
    rw [← habs θ mθ]
    have := le_antisymm h1 h2
    rwa [(hf θ mθ).1] at this
  rw [(hf u hu).1]
  by_cases hz : ((value (p u)).re : ℂ) = 0
  · exact Or.inl (by rw [hz])
  refine Or.inr ⟨pt_ne_pole _, ?_⟩
  change Real.log ‖((value (p u)).re : ℂ)‖ < h'
  rw [habs u hu]
  have gpos : 0 < g u := habs u hu ▸ norm_pos_iff.2 hz
  exact lt_of_le_of_lt (lθ ▸ Real.log_le_log gpos (mono.monotoneOn hu mθ hu.2)) hh

/-- A point of a turned curve before the end, on the closed wall ray. -/
theorem turned_ray {x : Curve} (hx : x.Simple) (hc : halfChord x) (e : End) (s : Side) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ u ∈ I, u < 1 → (e.outward x).run u ∈ closure s.physicalRay →
      ∃ y : ℝ, turned e x u = pt y ∧ 0 ≤ σ * y := by
  have hne : ∀ u ∈ I, u < 1 → turned e x u ≠ pole := fun u hu h1 he =>
    h1.ne (turned_inj hx hc e hu unitInterval.one_mem (he.trans (outward_facts hx hc e).2.2.symm))
  have hs : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]
  cases e
  · refine ⟨s.sign, hs, fun u hu h1 hm => ?_⟩
    have n := hne u hu h1
    have tu : turned .bottom x u = (End.bottom.outward x).run u := by rw [turned, turn_bottom]; rfl
    rcases closure_ray s hm with h | ⟨_, ⟨y, hy, rfl⟩, h⟩
    · exact absurd (tu.trans h) n
    · exact ⟨y, tu.trans h.symm, hy⟩
  · refine ⟨-s.sign, by rcases hs with h | h <;> rw [h] <;> norm_num, fun u hu h1 hm => ?_⟩
    have n := hne u hu h1
    have tu : turned .top x u = exchange ((End.top.outward x).run u) := by rw [turned, turn_top]
    rcases closure_ray s hm with h | ⟨_, ⟨y, hy, rfl⟩, h⟩
    · exact ⟨0, by rw [tu, h, exch_pole, Complex.ofReal_zero], by rw [mul_zero]⟩
    · by_cases hy0 : y = 0
      · refine absurd ?_ n
        rw [tu, ← h, hy0, Complex.ofReal_zero, exch_zero]
      refine ⟨-y⁻¹, ?_, ?_⟩
      · rw [tu, ← h, exch_pt (Complex.ofReal_ne_zero.2 hy0)]
        push_cast
        rfl
      · have : -s.sign * -y⁻¹ = (s.sign * y) * (y⁻¹ * y⁻¹) := by field_simp
        rw [this]
        exact mul_nonneg hy (mul_self_nonneg _)

/-- A simple curve whose initial part up to the circle lies on the wall ray. -/
theorem ray_part {x : Curve} (hx : x.Simple) (hc : halfChord x) (e : End) (s : Side) {d θ : ℝ}
    (hd : 0 < d) (hθ : θ ∈ Ioo (0 : ℝ) 1) (hit : (e.outward x).run θ ∈ extendedLevel e d)
    (hr : ∀ u ∈ Icc 0 θ, (e.outward x).run u ∈ closure s.physicalRay) :
    ∀ u ∈ Icc 0 θ, low 0 (turned e x u) := by
  obtain ⟨σ, hσ, hy⟩ := turned_ray hx hc e s
  have sub : Icc 0 θ ⊆ I := Icc_subset_Icc_right hθ.2.le
  refine ray_low (h := -d) hθ.1 hσ
    ((turn_cont e).comp (run_cont _)).continuousOn ((turned_inj hx hc e).mono sub)
    (outward_facts hx hc e).2.1
    (fun u hu => hy u (sub hu) (hu.2.trans_lt hθ.2) (hr u hu)) ((circle_turn e d _).1 hit)
    (neg_lt_zero.2 hd)

/-! ## The cut at a gate -/

/-- A box which the curve passes is left for the last time at its `v` side. -/
theorem passes_last {B : EndBox} (hB : B.valid) {a : Curve} (ha : a.Simple) (h0 : a.run 0 ∉ half)
    (h1 : a.run 1 ∉ half) (hp : B.passes a) :
    ∃ l, LastIn a B.v l ∧ (B.toV a).trace = a.run '' Icc 0 l := by
  have vh : B.v ⊆ half := (line_area B).trans hB.2.2
  have wh : B.w ⊆ half := (image_mono fun _ hz => hz.1 : B.w ⊆ B.area).trans hB.2.2
  obtain ⟨-, hac, hcen, hdis⟩ := hp
  set σ := a.firstTime B.w with hσ
  have htw : B.toW a = a.part 0 σ := rfl
  have hex : ∃ u ∈ I, a.run u ∈ B.w := by
    by_contra hn
    have hσ1 : σ = 1 := by
      have : {t | t ∈ I ∧ a.run t ∈ B.w} = ∅ :=
        eq_empty_of_forall_notMem fun t ht => hn ⟨t, ht.1, ht.2⟩
      show sInf (insert 1 {t | t ∈ I ∧ a.run t ∈ B.w}) = 1
      rw [this, insert_empty_eq, csInf_singleton]
    have hf : B.fromW a = a.part 1 1 := by
      show a.after (B.toW a) = _
      rw [htw, hσ1, after_of_simple ha unitInterval.one_mem]
    have := hcen.1
    rw [hf, N1_1J.part_start] at this
    exact h1 (wh this)
  obtain ⟨u0, hu0, hw0⟩ := hex
  have hne : {t | t ∈ I ∧ a.run t ∈ B.w}.Nonempty := ⟨u0, hu0, hw0⟩
  have hcl : IsClosed B.w := by
    have hf : IsCompact EndBox.frame := by
      have e : EndBox.frame = Icc (-4 : ℝ) 5 ×ℂ Icc (-4) 4 := by
        ext z
        rw [EndBox.frame, Complex.mem_reProdIm, mem_setOf_eq, abs_le]
        rfl
      rw [e]
      exact isCompact_Icc.reProdIm isCompact_Icc
    have h : IsCompact {z ∈ EndBox.frame | z.re = 2} :=
      hf.inter_right (isClosed_eq Complex.continuous_re continuous_const)
    exact (h.image_of_continuousOn (hB.1.mono fun z hz => hz.1)).isClosed
  have hσm : σ ∈ I ∧ a.run σ ∈ B.w := by
    have c : IsCompact (I ∩ a.run ⁻¹' B.w) :=
      isCompact_Icc.inter_right (hcl.preimage (run_cont a))
    have m := c.sInf_mem hne
    have e : σ = sInf (I ∩ a.run ⁻¹' B.w) := by
      show sInf (insert 1 (I ∩ a.run ⁻¹' B.w)) = _
      rw [csInf_insert c.bddBelow hne]
      exact inf_eq_right.2 m.1.2
    rw [e]
    exact m
  have σ0 : 0 < σ := lt_of_le_of_ne hσm.1.1 fun e =>
    h0 (wh (e ▸ hσm.2))
  have σ1 : σ < 1 := lt_of_le_of_ne hσm.1.2 fun e =>
    h1 (wh (e ▸ hσm.2))
  have hf : B.fromW a = a.part σ 1 := by
    show a.after (B.toW a) = _
    rw [htw, after_of_simple ha hσm.1]
  have out : ∀ u ∈ Icc σ 1, a.run u ∉ B.v := by
    intro u hu hv
    rw [hf] at hdis
    refine hdis.le_bot ⟨?_, hv⟩
    rw [N15_1.trace_part a σ0.le σ1.le le_rfl]
    exact ⟨u, hu, rfl⟩
  obtain ⟨α, hα, a0, a1⟩ := along_part ha unitInterval.zero_mem hσm.1 σ0
  set b := a.part 0 σ with hb
  have hbs : b.Simple := by
    intro u hu v hv e
    rw [hα.run u hu, hα.run v hv] at e
    exact hα.mono.injOn hu hv (ha (hα.maps u hu) (hα.maps v hv) e)
  have b0 : b.run 0 = a.run 0 := by rw [hα.run 0 unitInterval.zero_mem, a0]
  have b1 : b.run 1 = a.run σ := by rw [hα.run 1 unitInterval.one_mem, a1]
  have hbv : b.run 1 ∉ B.v := by
    rw [b1]
    exact out σ ⟨le_rfl, σ1.le⟩
  have hex' : ∃ u ∈ I, b.run u ∈ B.v := by
    by_contra hn
    obtain ⟨ψ, hψ, hbr, hrun⟩ := rev_clock hbs
    have hτ : b.rev.firstTime B.v = 1 := by
      have : {t | t ∈ I ∧ b.rev.run t ∈ B.v} = ∅ := eq_empty_of_forall_notMem fun t ht =>
        hn ⟨1 - ψ t, symm_mem (hψ.maps ht.1), hrun t ht.1 ▸ ht.2⟩
      show sInf (insert 1 {t | t ∈ I ∧ b.rev.run t ∈ B.v}) = 1
      rw [this, insert_empty_eq, csInf_singleton]
    have hcr : B.crossing a = (b.rev.part 0 1).rev := by
      show ((B.toW a).rev.through B.v).rev = _
      rw [htw, Curve.through, hτ]
    have := hac.2.1
    rw [hcr, N1_1.part_zero_one, rev_rev', Curve.start, b0] at this
    exact h0 (vh this)
  have hb0 : b.run 0 ∉ B.v := by rw [b0]; exact fun h => h0 (vh h)
  obtain ⟨θ, hθ⟩ := exists_lastIn (line_compact hB).isClosed hex' hb0 hbv
  have htv : B.toV a = b.part 0 θ := by
    show ((B.toW a).rev.after (B.crossing a).rev).rev = _
    rw [show B.crossing a = ((B.toW a).rev.through B.v).rev from rfl, rev_rev', htw]
    exact cut_eq hbs hθ
  have θI : θ ∈ I := Ioo_subset_Icc_self hθ.mem
  set l := α θ with hl
  have lm : l ∈ I := hα.maps θ θI
  have lσ : l < σ := a1 ▸ hα.mono θI unitInterval.one_mem hθ.mem.2
  have l0 : 0 < l := a0 ▸ hα.mono unitInterval.zero_mem θI hθ.mem.1
  have surj : ∀ u ∈ Icc 0 σ, ∃ w ∈ I, α w = u := by
    intro u hu
    have := intermediate_value_Icc zero_le_one hα.cont
    rw [a0, a1] at this
    exact this hu
  refine ⟨l, ⟨⟨l0, lσ.trans σ1⟩, ?_, ?_⟩, ?_⟩
  · rw [← hα.run θ θI]
    exact hθ.hit
  · intro u hu hv
    rcases lt_or_ge u σ with c | c
    · obtain ⟨w, hw, rfl⟩ := surj u ⟨(l0.trans hu.1).le, c.le⟩
      rw [← hα.run w hw] at hv
      exact hθ.out w ⟨(hα.mono.lt_iff_lt θI hw).1 hu.1, hw.2⟩ hv
    · exact out u ⟨c, hu.2⟩ hv
  · rw [htv, N15_1.trace_part b le_rfl θI.1 θI.2]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have wI : w ∈ I := ⟨hw.1, hw.2.trans θI.2⟩
      refine ⟨α w, ⟨(hα.maps w wI).1, hα.mono.monotoneOn wI θI hw.2⟩, (hα.run w wI).symm⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨w, hw, rfl⟩ := surj u ⟨hu.1, hu.2.trans lσ.le⟩
      exact ⟨w, ⟨hw.1, (hα.mono.le_iff_le hw θI).1 hu.2⟩, hα.run w hw⟩

/-- A map of the closed half plane which fixes its two ends keeps simple half chords, up to the
clock. -/
theorem map_clock {a : Curve} (ha : a.Simple) {δ : SphereMap} (δc : Continuous δ)
    (δi : Function.Injective δ) : ∃ κ, N29_7Fin.Clock κ ∧ (a.map δ).Simple ∧
      ∀ u ∈ I, (a.map δ).run u = δ (a.run (κ u)) := by
  have hF : ContinuousOn (fun u => δ (a.run u)) I := (δc.comp (run_cont a)).continuousOn
  have hFi : InjOn (fun u => δ (a.run u)) I := fun u hu v hv h => ha hu hv (δi h)
  obtain ⟨κ, hκ, hrun⟩ := N29_7Fin.run_ofFun hF hFi
  have hrun' : ∀ u ∈ I, (a.map δ).run u = δ (a.run (κ u)) := hrun
  refine ⟨κ, hκ, fun u hu v hv h => ?_, hrun'⟩
  rw [hrun' u hu, hrun' v hv] at h
  exact hκ.mono.injOn hu hv (ha (hκ.maps hu) (hκ.maps hv) (δi h))

theorem dil_half {t : ℝ} {z : Sph} (hz : z ∈ half) : dilation (Real.exp t) z ∈ half := by
  obtain ⟨w, hw, rfl⟩ := hz
  refine ⟨(Real.exp t : ℂ) * w, ?_, rfl⟩
  show 0 < ((Real.exp t : ℂ) * w).im
  rw [Complex.im_ofReal_mul]
  exact mul_pos (Real.exp_pos t) hw

/-- Under a fitting label the curve is cut at its last visit of the gate, before level zero. -/
theorem gate_cut {A : ArcLabel} {e : End} {L n d : ℝ} {extra : Bool} (hB : A.B.valid)
    (hm : A.margins e L n extra) (hLd : L < d) {x : Curve} (hx : x.Simple) (hc : halfChord x)
    (hf : A.fits e d extra x) :
    ∃ θ, LastIn (e.outward x) (A.gate e d) θ ∧ ∀ u ∈ Icc 0 θ, low 0 (turned e x u) := by
  set δ : SphereMap := dilation (Real.exp (-(e.sign * d))) with hδ
  have δc : Continuous δ := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have back : ∀ z, dilation (Real.exp (e.sign * d)) (δ z) = z := fun z => dil_cancel _ z
  have δi : Function.Injective δ := fun p q h => by rw [← back p, ← back q, h]
  have δ0 : δ (pt 0) = pt 0 := by rw [hδ, dil_pt, mul_zero]
  have δp : δ pole = pole := rfl
  have δhalf : ∀ z ∈ half, δ z ∈ half := fun z hz => dil_half hz
  -- the rescaled curve is again a simple half chord
  obtain ⟨κ0, hκ0, cs, crun⟩ := map_clock hx δc δi
  have h0 : x.run 0 = pt 0 := hc.1
  have h1 : x.run 1 = pole := hc.2.1
  have chc : halfChord (x.map δ) := by
    refine ⟨?_, ?_, ?_⟩
    · show (x.map δ).run 0 = pt 0
      rw [crun 0 unitInterval.zero_mem, hκ0.zero, h0, δ0]
    · show (x.map δ).run 1 = pole
      rw [crun 1 unitInterval.one_mem, hκ0.one, h1, δp]
    · rintro _ ⟨u, hu, rfl⟩
      rw [crun u hu]
      have m : x.run (κ0 u) ∈ closure half := hc.2.2 ⟨κ0 u, hκ0.maps hu, rfl⟩
      have sub : δ '' half ⊆ half := by
        rintro _ ⟨z, hz, rfl⟩
        exact δhalf z hz
      exact closure_mono sub (image_closure_subset_closure_image δc (mem_image_of_mem δ m))
  set a := e.outward x with ha
  obtain ⟨as_, a0, a1⟩ := outward_facts hx hc e
  obtain ⟨κ, hκ, as', hrun⟩ := map_clock as_ δc δi
  set a' := a.map δ with ha'
  have eo : e.outward (zoomEnd e d x) = a' := by
    show e.outward (x.map δ) = (e.outward x).map δ
    cases e
    · rfl
    · have r : ∀ c : Curve, End.top.outward c = c.rev := fun c => if_neg (by decide)
      rw [r, r]
      exact N3_2.rev_map isCompact_univ (subset_univ _) δc.continuousOn
  have endout : ∀ t ∈ I, e.turn (a.run t) = pt 0 ∨ e.turn (a.run t) = pole → δ (a.run t) ∉ half := by
    intro t _ h
    have : a.run t = pt 0 ∨ a.run t = pole := by
      cases e
      · rwa [turn_bottom] at h
      · rw [turn_top] at h
        rcases h with h | h
        · exact Or.inr (by rw [← N3_2.exchange_exchange (a.run t), h, exch_zero])
        · exact Or.inl (by rw [← N3_2.exchange_exchange (a.run t), h, exch_pole])
    rcases this with h | h <;> rw [h]
    · rw [δ0]; exact half_not_zero
    · rw [δp]; exact half_not_pole
  have n0 : a'.run 0 ∉ half := by
    rw [hrun 0 unitInterval.zero_mem, hκ.zero]
    exact endout 0 unitInterval.zero_mem (Or.inl a0)
  have n1 : a'.run 1 ∉ half := by
    rw [hrun 1 unitInterval.one_mem, hκ.one]
    exact endout 1 unitInterval.one_mem (Or.inr a1)
  have hp : A.B.passes a' := eo ▸ hf.1
  obtain ⟨l, hl, htr⟩ := passes_last hB as' n0 n1 hp
  have hmar := (hm (x.map δ) chc cs hf).1
  change (A.B.toV (e.outward (zoomEnd e d x))).trace ⊆ e.near (-L) at hmar
  rw [eo, htr] at hmar
  have lI : l ∈ I := Ioo_subset_Icc_self hl.mem
  have surj : ∀ u ∈ I, ∃ w ∈ I, κ w = u := by
    intro u hu
    have := intermediate_value_Icc zero_le_one hκ.cont
    rw [hκ.zero, hκ.one] at this
    exact this hu
  refine ⟨κ l, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact hκ.zero ▸ hκ.mono unitInterval.zero_mem lI hl.mem.1
  · exact hκ.one ▸ hκ.mono lI unitInterval.one_mem hl.mem.2
  · refine ⟨δ (a.run (κ l)), ?_, back _⟩
    rw [← hrun l lI]
    exact hl.hit
  · rintro u hu ⟨q, hq, e1⟩
    have uI : u ∈ I := ⟨(hκ.maps lI).1.trans hu.1.le, hu.2⟩
    obtain ⟨w, hw, rfl⟩ := surj u uI
    refine hl.out w ⟨(hκ.mono.lt_iff_lt lI hw).1 hu.1, hw.2⟩ ?_
    have : q = δ (a.run (κ w)) := by rw [← e1]; exact (dil_cancel' _ q).symm
    rw [hrun w hw, ← this]
    exact hq
  · intro u hu
    have uI : u ∈ I := ⟨hu.1, hu.2.trans (hκ.maps lI).2⟩
    obtain ⟨w, hw, rfl⟩ := surj u uI
    have m : a'.run w ∈ e.near (-L) :=
      hmar ⟨w, ⟨hw.1, (hκ.mono.le_iff_le hw lI).1 hu.2⟩, rfl⟩
    change low (- -L) (e.turn (a'.run w)) at m
    have e2 : turned e x (κ w) = dilation (Real.exp (-d)) (e.turn (a'.run w)) := by
      rw [← turn_dil, hrun w hw, back]
      rfl
    rw [e2, low_dil]
    rcases m with m | ⟨mn, m⟩
    · exact Or.inl m
    · exact Or.inr ⟨mn, by linarith⟩

/-! ## The walk arcs -/

theorem prefix_trace {a : Curve} {p : ℝ} (hp : p ∈ I) : (a.part 0 p).trace = a.run '' Icc 0 p := by
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨p * s, ⟨mul_nonneg hp.1 hs.1, mul_le_of_le_one_right hp.1 hs.2⟩,
      (N1_1.part_run a hp hs).symm⟩
  · rintro ⟨w, hw, rfl⟩
    rcases eq_or_lt_of_le hp.1 with h | h
    · have w0 : w = 0 := le_antisymm (h ▸ hw.2) hw.1
      exact ⟨0, unitInterval.zero_mem, by rw [N1_1.part_run a hp unitInterval.zero_mem, mul_zero, w0]⟩
    · have m : w / p ∈ I := ⟨div_nonneg hw.1 h.le, (div_le_one h).2 hw.2⟩
      exact ⟨w / p, m, by rw [N1_1.part_run a hp m, mul_div_cancel₀ _ h.ne']⟩

theorem mem_part_trace {c : Curve} (hc : c.Simple) {p w : ℝ} (hp : p ∈ I) (hw : w ∈ Icc p 1) :
    c.run w ∈ (c.part p 1).trace := by
  rcases eq_or_lt_of_le hp.2 with h | h
  · have w1 : w = 1 := le_antisymm hw.2 (h ▸ hw.1)
    exact ⟨1, unitInterval.one_mem, by rw [w1]; exact N1_1J.part_finish c p 1⟩
  obtain ⟨ψ, hψ, -, hrun⟩ := part_run hc hp unitInterval.one_mem h.ne
  have hd : 0 < 1 - p := sub_pos.2 h
  have := intermediate_value_Icc zero_le_one hψ.cont
  rw [hψ.zero, hψ.one] at this
  obtain ⟨u, hu, e⟩ := this ⟨div_nonneg (sub_nonneg.2 hw.1) hd.le,
    (div_le_one hd).2 (sub_le_sub_right hw.2 p)⟩
  refine ⟨u, hu, ?_⟩
  rw [hrun u hu, e, mul_div_cancel₀ _ hd.ne']
  congr 1
  ring

theorem sev_symm {Z : Region} {a b : Curve} (h : SameEndVisits Z a b) : SameEndVisits Z b a := by
  obtain ⟨c, h1, h2, h3, h4⟩ := h
  exact ⟨c, h2, h1, h4, h3⟩

/-- Two arcs with the same visits of `Z` up to the end: a visit of one is a visit of the other,
with the same past. -/
theorem same_init {Z : Region} {a b : Curve} (ha : a.Simple) (hb : b.Simple)
    (h : SameEndVisits Z a b) {θ : ℝ} (hθ : θ ∈ I) (hZ : b.run θ ∈ Z) :
    ∃ θ' ∈ I, a.run θ' = b.run θ ∧ a.run '' Icc 0 θ' = b.run '' Icc 0 θ ∧
      ∀ u ∈ Ioc θ' 1, a.run u ∈ Z → ∃ v ∈ Ioc θ 1, b.run v = a.run u := by
  obtain ⟨c, ⟨p, hp, ep⟩, ⟨q, hq, eq⟩, da, db⟩ := h
  have ta : a.after c = a.part p 1 := ep ▸ after_of_simple ha hp
  have tb : b.after c = b.part q 1 := eq ▸ after_of_simple hb hq
  have θq : θ < q := by
    by_contra k
    rw [tb] at db
    exact Set.disjoint_left.1 db (mem_part_trace hb hq ⟨not_lt.1 k, hθ.2⟩) hZ
  have q0 : 0 < q := hθ.1.trans_lt θq
  have com : ∀ s ∈ I, a.run (p * s) = b.run (q * s) := fun s hs => by
    rw [← N1_1.part_run a hp hs, ← N1_1.part_run b hq hs, ep, eq]
  have p0 : 0 < p := by
    refine lt_of_le_of_ne hp.1 fun e => q0.ne ?_
    have h1 := com 1 unitInterval.one_mem
    have h0 := com 0 unitInterval.zero_mem
    rw [← e, zero_mul, mul_one] at h1
    rw [← e, zero_mul, mul_zero] at h0
    exact hb unitInterval.zero_mem hq (h0.symm.trans h1)
  have key : ∀ v ∈ Icc 0 q, a.run (p * (v / q)) = b.run v := fun v hv => by
    rw [com (v / q) ⟨div_nonneg hv.1 q0.le, (div_le_one q0).2 hv.2⟩, mul_div_cancel₀ _ q0.ne']
  have θ1 : θ / q ≤ 1 := (div_le_one q0).2 θq.le
  have θ'I : p * (θ / q) ∈ I :=
    ⟨mul_nonneg hp.1 (div_nonneg hθ.1 q0.le), mul_le_one₀ hp.2 (div_nonneg hθ.1 q0.le) θ1⟩
  refine ⟨p * (θ / q), θ'I, key θ ⟨hθ.1, θq.le⟩, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h1 : u / p ≤ θ / q := by rw [div_le_iff₀ p0, mul_comm]; exact hu.2
      refine ⟨q * (u / p), ⟨mul_nonneg hq.1 (div_nonneg hu.1 p0.le), ?_⟩, ?_⟩
      · calc q * (u / p) ≤ q * (θ / q) := mul_le_mul_of_nonneg_left h1 hq.1
          _ = θ := mul_div_cancel₀ _ q0.ne'
      · rw [← com (u / p) ⟨div_nonneg hu.1 p0.le, h1.trans θ1⟩, mul_div_cancel₀ _ p0.ne']
    · rintro ⟨v, hv, rfl⟩
      exact ⟨p * (v / q), ⟨mul_nonneg hp.1 (div_nonneg hv.1 q0.le),
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hv.2 q0.le) hp.1⟩,
        key v ⟨hv.1, hv.2.trans θq.le⟩⟩
  · intro u hu hZu
    have up : u < p := by
      by_contra k
      rw [ta] at da
      exact Set.disjoint_left.1 da (mem_part_trace ha hp ⟨not_lt.1 k, hu.2⟩) hZu
    have u0 : 0 ≤ u := θ'I.1.trans hu.1.le
    have m : u / p ∈ I := ⟨div_nonneg u0 p0.le, (div_le_one p0).2 up.le⟩
    refine ⟨q * (u / p), ⟨?_, mul_le_one₀ hq.2 m.1 m.2⟩, ?_⟩
    · have : θ / q < u / p := by rw [lt_div_iff₀ p0, mul_comm]; exact hu.1
      calc θ = q * (θ / q) := (mul_div_cancel₀ _ q0.ne').symm
        _ < q * (u / p) := mul_lt_mul_of_pos_left this q0
    · rw [← com (u / p) m, mul_div_cancel₀ _ p0.ne']

/-- The last visit of a set inside `Z` passes to an arc with the same visits of `Z`. -/
theorem last_transfer {Z C : Region} {a b : Curve} (ha : a.Simple) (hb : b.Simple)
    (h : SameEndVisits Z a b) (hCZ : C ⊆ Z) {θ : ℝ} (hl : LastIn a C θ) (b0 : b.run 0 ∉ C)
    (b1 : b.run 1 ∉ C) : ∃ θ', LastIn b C θ' ∧ b.run '' Icc 0 θ' = a.run '' Icc 0 θ := by
  obtain ⟨θ', hθ', e, img, out⟩ :=
    same_init hb ha (sev_symm h) (Ioo_subset_Icc_self hl.mem) (hCZ hl.hit)
  have hit : b.run θ' ∈ C := e ▸ hl.hit
  refine ⟨θ', ⟨⟨lt_of_le_of_ne hθ'.1 fun k => b0 (by rw [k]; exact hit),
    lt_of_le_of_ne hθ'.2 fun k => b1 (by rw [← k]; exact hit)⟩, hit, fun u hu hC => ?_⟩, img⟩
  obtain ⟨v, hv, ev⟩ := out u hu (hCZ hC)
  exact hl.out v hv (ev ▸ hC)

theorem low_mono {h h' : ℝ} {z : Sph} (hh : h ≤ h') (hz : low h z) : low h' z :=
  hz.imp id fun k => ⟨k.1, k.2.trans_le hh⟩

theorem at_low {h h' : ℝ} {z : Sph} (hh : h < h') (hz : z ∈ atLevel h) : low h' z := by
  induction z using OnePoint.rec with
  | infty => exact absurd (Or.inl rfl) hz.1
  | coe w =>
    change pt w ∈ atLevel h at hz
    change low h' (pt w)
    by_cases h0 : pt w = pt 0
    · exact Or.inl h0
    · exact Or.inr ⟨pt_ne_pole w, (not_lt.1 fun c => hz.1 (Or.inr ⟨h0, c⟩)).trans_lt hh⟩

theorem circle_end {a : Curve} {e : End} (h0 : e.turn (a.run 0) = pt 0)
    (h1 : e.turn (a.run 1) = pole) (d : ℝ) :
    a.run 0 ∉ extendedLevel e d ∧ a.run 1 ∉ extendedLevel e d := by
  constructor
  · rw [circle_turn, h0]; exact fun h => h.2 (Or.inl rfl)
  · rw [circle_turn, h1]; exact fun h => h.1 (Or.inl rfl)

theorem circle_sub {L d : ℝ} (hL : 0 < L) (e : End) : extendedLevel e d ⊆ e.near (d - 40 * L) :=
  fun z hz => at_low (by linarith) ((circle_turn e d z).1 hz)

theorem gate_sub {A : ArcLabel} {L d : ℝ} (hB : A.B.valid) (ha : A.B.area ⊆ band 0 (L / 2))
    (hL : 0 < L) (e : End) : A.gate e d ⊆ e.near (d - 40 * L) :=
  fun _ hz => low_mono (by linarith) (gate_low hB ha hL e hz)

theorem end_not_half (e : End) {z : Sph} (h : e.turn z = pt 0 ∨ e.turn z = pole) : z ∉ half := by
  have : z = pt 0 ∨ z = pole := by
    cases e
    · rwa [turn_bottom] at h
    · rw [turn_top] at h
      rcases h with h | h
      · exact Or.inr (by rw [← N3_2.exchange_exchange z, h, exch_zero])
      · exact Or.inl (by rw [← N3_2.exchange_exchange z, h, exch_pole])
  rcases this with h | h <;> rw [h]
  · exact half_not_zero
  · exact half_not_pole

theorem gate_in_half {A : ArcLabel} (hB : A.B.valid) (e : End) (d : ℝ) : A.gate e d ⊆ half := by
  rintro _ ⟨q, hq, rfl⟩
  exact dil_half (hB.2.2 (line_area _ hq))

/-- Each walk arc is cut where the record says, before level zero. -/
theorem walk_cut {A : Labels} {p : Profile} {e : End} {L d : ℝ} (hL : 0 < L) (hd : 40 * L < d)
    (j : Fin A.w) (hv : ∀ s, e.wallValue (p.wall s) ≠ 0 → (A.edge j s).valid e L 12 false)
    {w : Walks} (hw : w.proper) (hok : A.shieldOK p e L j d w) (s : Side) (i : Bool) :
    (e.activePart (p.wall s) i → ∃ θ, LastIn (e.outward (walkArc w s i)) ((A.edge j s).gate e d) θ ∧
      ∀ u ∈ Icc 0 θ, low 0 (turned e (walkArc w s i) u)) ∧
    (¬ e.activePart (p.wall s) i → ∃ θ, LastIn (e.outward (walkArc w s i)) (extendedLevel e d) θ ∧
      ∀ u ∈ Icc 0 θ, low 0 (turned e (walkArc w s i) u)) := by
  have hLd : L < d := by linarith
  have d0 : 0 < d := by linarith
  have ha := hw.2 s true
  have hb := hw.2 s false
  obtain ⟨as_, a0, a1⟩ := outward_facts ha.1 ha.2 e
  obtain ⟨bs, b0, b1⟩ := outward_facts hb.1 hb.2 e
  obtain ⟨un1, un2, un3, -⟩ := hok.1 s
  have shield : e.wallValue (p.wall s) ≠ 0 →
      ∃ θ, LastIn (e.outward (walkArc w s false)) ((A.edge j s).gate e d) θ ∧
        ∀ u ∈ Icc 0 θ, low 0 (turned e (walkArc w s false) u) := fun h =>
    gate_cut (hv s h).1 (hv s h).2.2.2.2.2.1 hLd hb.1 hb.2 (hok.2 s h)
  have circ : e.wallValue (p.wall s) ≤ 0 →
      ∃ θ, LastIn (e.outward (walkArc w s true)) (extendedLevel e d) θ ∧
        ∀ u ∈ Icc 0 θ, low 0 (turned e (walkArc w s true) u) := by
    intro hu
    obtain ⟨-, c, ⟨p', hp', ec⟩, hct, hdis⟩ := un2 hu
    have ends := circle_end a0 a1 d
    obtain ⟨θ, hθ⟩ := exists_lastIn (Z := extendedLevel e d) (circle_closed _)
      (meets_circle a0 a1 d) ends.1 ends.2
    refine ⟨θ, hθ, ray_part ha.1 ha.2 e s d0 hθ.mem hθ.hit fun u hu => hct ?_⟩
    rw [← ec, prefix_trace hp']
    refine ⟨u, ⟨hu.1, hu.2.trans (le_of_lt ?_)⟩, rfl⟩
    by_contra k
    rw [← ec, after_of_simple as_ hp'] at hdis
    exact Set.disjoint_left.1 hdis (mem_part_trace as_ hp' ⟨not_lt.1 k, hθ.mem.2.le⟩)
      (circle_sub hL e hθ.hit)
  cases i
  · constructor
    · exact fun h => shield h
    · intro h
      have h0 : e.wallValue (p.wall s) = 0 := not_not.1 h
      obtain ⟨θ, hθ, hlow⟩ := circ h0.le
      have ends := circle_end b0 b1 d
      obtain ⟨θ', hθ', img⟩ := last_transfer as_ bs (un3 h0) (circle_sub hL e) hθ ends.1 ends.2
      refine ⟨θ', hθ', fun u hu => ?_⟩
      have m : (e.outward (walkArc w s false)).run u ∈
          (e.outward (walkArc w s true)).run '' Icc 0 θ := img ▸ mem_image_of_mem _ hu
      obtain ⟨v, hv', ev⟩ := m
      unfold turned
      rw [← ev]
      exact hlow v hv'
  · constructor
    · intro h
      have h0 : 0 < e.wallValue (p.wall s) := h
      obtain ⟨θ, hθ, hlow⟩ := shield h0.ne'
      have hB := hv s h0.ne'
      have n0 : (e.outward (walkArc w s true)).run 0 ∉ (A.edge j s).gate e d := fun k =>
        end_not_half e (Or.inl a0) (gate_in_half hB.1 e d k)
      have n1 : (e.outward (walkArc w s true)).run 1 ∉ (A.edge j s).gate e d := fun k =>
        end_not_half e (Or.inr a1) (gate_in_half hB.1 e d k)
      obtain ⟨θ', hθ', img⟩ := last_transfer bs as_ (sev_symm (un1 h0))
        (gate_sub hB.1 hB.2.1 hL e) hθ n0 n1
      refine ⟨θ', hθ', fun u hu => ?_⟩
      have m : (e.outward (walkArc w s true)).run u ∈
          (e.outward (walkArc w s false)).run '' Icc 0 θ := img ▸ mem_image_of_mem _ hu
      obtain ⟨v, hv', ev⟩ := m
      unfold turned
      rw [← ev]
      exact hlow v hv'
    · exact fun h => circ (not_lt.1 h)

/-! ## The two restoration clauses of `card_M` -/

theorem walk_all (f : Side → Bool → Curve) (s : Side) (i : Bool) :
    walkArc (allWalks f) s i = f s i := by
  cases s <;> cases i <;> simp [walkArc, allWalks, WalkSide, Side.select, shield, rev_rev']

theorem all_walk (w : Walks) : allWalks (walkArc w) = w := by
  simp [walkArc, allWalks, WalkSide, Side.select, shield, rev_rev']

theorem height_ge {A : Scheme} (C : Copy A) {L : ℝ} (hL : 0 < L) (D : ℝ) (out : Bool) (e : End) :
    D ≤ C.height L D out e := by
  unfold Copy.height
  refine le_add_of_nonneg_right (mul_nonneg ?_ hL.le)
  split_ifs <;> positivity

theorem restore_middle {p : Profile} {A : Scheme} {L D : ℝ} (hL : 0 < L)
    (hA : ∀ e, (A e).valid p e L) (C : Copy A) (hD : 40 * L < D) (out : Bool) :
    ∀ x ∈ C.mTest L D out false,
      restoreCurve (C.middle L D out x) (C.missing L D out x) = x := by
  rintro x ⟨hx, hfit⟩
  have h : ∀ e, ∃ θ, LastIn (e.outward x) (C.mCut L D out e) θ ∧
      ∀ u ∈ Icc 0 θ, low 0 (turned e x u) := by
    intro e
    have v : (C.label out e).valid e L 8 true := (hA e).1 _
    have hLd : L < C.height L D out e := by
      have := height_ge C hL D out e
      linarith
    exact gate_cut v.1 v.2.2.2.2.2.1 hLd hx.2.1 hx.1 (hfit e)
  choose θ hθ using h
  exact restore_simple hx.2.1 _ θ (fun e => (hθ e).1) (sep_of_low θ fun e => (hθ e).2)

theorem restore_walks {p : Profile} {A : Scheme} {L D : ℝ} (hL : 0 < L)
    (hA : ∀ e, (A e).valid p e L) (C : Copy A) (hD : 40 * L < D) :
    ∀ w ∈ C.wTest p L D,
      restoreWalks (w.record (C.wCut p L D)) (w.ends (C.wCut p L D)) = w := by
  rintro w ⟨hw, hok⟩
  have key : ∀ s i, restoreCurve ((walkArc w s i).betweenCuts (C.wCut p L D s i))
      ((walkArc w s i).ends (C.wCut p L D s i)) = walkArc w s i := by
    intro s i
    have h : ∀ e, ∃ θ, LastIn (e.outward (walkArc w s i)) (C.wCut p L D s i e) θ ∧
        ∀ u ∈ Icc 0 θ, low 0 (turned e (walkArc w s i) u) := by
      intro e
      have hd : 40 * L < C.shieldHeight L D e :=
        hD.trans_le ((height_ge C hL D false e).trans (le_max_left _ _))
      have hc := walk_cut (A := A e) hL hd (C.h e) (fun s h => (hA e).2.1 (C.h e) s h) hw (hok e) s i
      unfold Copy.wCut Copy.edges
      dsimp only
      split_ifs with k
      · exact hc.1 k
      · exact hc.2 k
    choose θ hθ using h
    exact restore_simple (hw.2 s i).1 _ θ (fun e => (hθ e).1) (sep_of_low θ fun e => (hθ e).2)
  unfold restoreWalks Walks.record Walks.ends
  simp only [walk_all]
  have e : (fun s i => restoreCurve ((walkArc w s i).betweenCuts (C.wCut p L D s i))
      ((walkArc w s i).ends (C.wCut p L D s i))) = walkArc w := funext₂ key
  rw [e]
  exact all_walk w

end IGBlueprint.Lib.N11_4
