import IGBlueprint.Lib.N11_4TrimChoiceConn
import IGBlueprint.Lib.N11_4TrimRegion
import IGBlueprint.Lib.N6_5FinTwo

/-! # Node 11.4: the two cuts of a flank are met in order

A flank is cut at both ends.  Seen from the first end, the last visit of the first cut comes before every point of
the part cut off at the second end.  Hence the trimmed flank lies beyond the first cut. -/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real unitInterval

noncomputable section

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F
open IGBlueprint.Lib.N11_4BorelChart

namespace Choice

/-- A point short of the level `d`, other than the two ends, is not in the closure of the points beyond it. -/
private theorem off_closure_near (e : End) {d : ℝ} {p : Sph} (h0 : p ≠ pt 0) (hp : p ≠ pole)
    (h : e.sign * level p < d) : p ∉ closure (e.near d) := by
  obtain ⟨a, rfl⟩ : ∃ a : ℂ, p = pt a := by
    induction hcc : p using OnePoint.rec with
    | infty => exact absurd hcc hp
    | coe a => exact ⟨a, rfl⟩
  have ha : a ≠ 0 := fun k => h0 (by rw [k])
  have hW : IsOpen (e.turn ⁻¹' {q | high (-d) q}) := by
    refine (N14_1.isOpen_high _).preimage ?_
    cases e
    · exact continuous_id
    · exact N17_2Rev.continuous_exchange
  have hmem : (pt a : Sph) ∈ e.turn ⁻¹' {q | high (-d) q} := by
    cases e
    · refine Or.inr ⟨h0, ?_⟩
      simp only [End.sign] at h
      show -d < level (pt a)
      linarith
    · have hex : End.turn .top (pt a) = pt (-a⁻¹) := by
        show exchange (pt a) = _
        exact N6_3.exchange_pt ha
      have hle : level (pt (-a⁻¹)) = -level (pt a) := by
        show Real.log ‖-a⁻¹‖ = -Real.log ‖a‖
        rw [norm_neg, norm_inv, Real.log_inv]
      show high (-d) (End.turn .top (pt a))
      rw [hex]
      refine Or.inr ⟨fun k => neg_ne_zero.2 (inv_ne_zero ha) (OnePoint.coe_injective k), ?_⟩
      rw [hle]
      simp only [End.sign] at h
      linarith
  intro hcl
  obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.1 hcl _ hW hmem
  have h1 : high (-d) (e.turn q) := hq1
  have h2 : low (-d) (e.turn q) := hq2
  rcases h1 with h1 | ⟨h10, h1⟩ <;> rcases h2 with h2 | ⟨h2p, h2⟩
  · rw [h1] at h2
    exact OnePoint.infty_ne_coe 0 h2
  · exact h2p h1
  · exact h10 h2
  · exact lt_irrefl _ (h1.trans h2)

/-- The level of a finite point other than `0` under a dilation by a level. -/
private theorem level_dil_pt (s : ℝ) {a : ℂ} (ha : a ≠ 0) :
    level (dilation (Real.exp s) (pt a)) = level (pt a) + s := by
  show Real.log ‖(Real.exp s : ℂ) * a‖ = Real.log ‖a‖ + s
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 ha), Real.log_exp]
  ring

private theorem sign_sq (e : End) : e.sign * e.sign = 1 := by
  cases e <;> simp [End.sign]

/-- A point of the closed half plane or of a box, short of the level `D`, is off the hull. -/
private theorem off_hull {J : Junction} (hJ : J.OK) {κ : Shape} {D : ℝ} {p : Sph} (h0 : p ≠ pt 0)
    (hp : p ≠ pole) (h : J.e.sign * level p < D - 5 * J.L) : p ∉ hull J κ D := by
  have hL := hJ.pos
  rintro (hc | hb)
  · exact off_closure_near J.e h0 hp (by linarith) hc
  obtain ⟨t, ht⟩ := mem_iUnion.1 hb
  unfold behind at ht
  cases hfl : J.flank κ t with
  | none =>
    rw [hfl] at ht
    have : D ≤ J.deep D := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL.le)
    exact off_closure_near J.e h0 hp (by linarith) ht.2
  | some P =>
    rw [hfl] at ht
    obtain ⟨q, hq, e⟩ := ht
    obtain ⟨hB, hA, hbv, ⟨n, hT⟩, hoff, -⟩ := IGBlueprint.Lib.N11_4.flank_facts hJ hfl
    obtain ⟨a, rfl⟩ : ∃ a : ℂ, q = pt a := by
      induction hcc : q using OnePoint.rec with
      | infty =>
        rw [hcc] at e
        exact absurd e.symm hp
      | coe a => exact ⟨a, rfl⟩
    have ha : a ≠ 0 := by
      intro k
      apply h0
      rw [← e, k]
      show (((Real.exp (J.e.sign * (D + P.off)) : ℂ) * 0 : ℂ) : Sph) = pt 0
      rw [mul_zero]
      rfl
    have hdep : J.e.sign * level (pt a) < -(5 * J.L) := by
      have h1 : J.e.sign * level p = J.e.sign * level (pt a) + (D + P.off) := by
        rw [← e, level_dil_pt _ ha, mul_add, ← mul_assoc, sign_sq, one_mul]
      linarith
    have hq0 : (pt a : Sph) ≠ pt 0 := fun k => ha (OnePoint.coe_injective k)
    have hqp : (pt a : Sph) ≠ pole := OnePoint.coe_ne_infty a
    rcases hq with ⟨z, hz, ez⟩ | hq
    · have hqa : (pt a : Sph) ∈ P.X.B.area := ⟨z, hz.1, ez⟩
      have := (depth_box J.e hB hA hqa).1
      linarith
    · refine off_closure_near J.e hq0 hqp hdep (closure_minimal ?_ isClosed_closure hq)
      refine iUnion₂_subset fun r hr s hs => subset_closure ?_
      obtain ⟨i, hi, hsi⟩ := mem_patch hbv hr.2.2.2.1 hs
      have h4 := hT.banks i hi ⟨hsi, hr.1 hs⟩
      have h5 : low (-(-(4 * J.L))) (J.e.turn s) := h4
      show low (-(-(5 * J.L))) (J.e.turn s)
      rcases h5 with h5 | ⟨h5, h6⟩
      · exact Or.inl h5
      · exact Or.inr ⟨h5, by linarith⟩

private theorem off_le {J : Junction} (hJ : J.OK) (κ : Shape) : (J.box κ).off ≤ J.L := by
  refine (off_box_le hJ κ).trans ?_
  have h1 : ((max J.a J.b : ℕ) : ℝ) ≤ 1 := by
    exact_mod_cast max_le hJ.small.1 hJ.small.2.1
  calc ((max J.a J.b : ℕ) : ℝ) * J.L ≤ 1 * J.L := mul_le_mul_of_nonneg_right h1 hJ.pos.le
    _ = J.L := one_mul _

/-- A point of a cut is not an end and is nearly as deep as the base height. -/
private theorem cut_point {J : Junction} (hJ : J.OK) {κ : Shape} {D : ℝ} {t : Side} {q : Sph}
    (hq : q ∈ cutOf J κ t D) : q ≠ pt 0 ∧ q ≠ pole ∧ D - J.L / 2 ≤ J.e.sign * level q := by
  have hL := hJ.pos
  unfold cutOf at hq
  cases hfl : J.flank κ t with
  | none =>
    rw [hfl] at hq
    obtain ⟨w, ew, hw⟩ := of_mem_level hq
    have w0 : w ≠ 0 := fun k => by
      rw [k, norm_zero] at hw
      exact (Real.exp_pos _).ne hw
    have eq : q = J.e.turn (pt w) := by
      rw [← ew]
      cases J.e
      · rfl
      · exact (N3_2.exchange_exchange q).symm
    have lw : level (pt w) = -J.deep D := by
      show Real.log ‖w‖ = _
      rw [hw, Real.log_exp]
    have hD : D ≤ J.deep D := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL.le)
    rw [eq]
    cases J.e
    · refine ⟨fun k => w0 (OnePoint.coe_injective k), OnePoint.coe_ne_infty w, ?_⟩
      show D - J.L / 2 ≤ End.sign .bottom * level (pt w)
      rw [lw]
      simp only [End.sign]
      linarith
    · have hex : End.turn .top (pt w) = pt (-w⁻¹) := by
        show exchange (pt w) = _
        exact N6_3.exchange_pt w0
      have hle : level (pt (-w⁻¹)) = -level (pt w) := by
        show Real.log ‖-w⁻¹‖ = -Real.log ‖w‖
        rw [norm_neg, norm_inv, Real.log_inv]
      rw [hex]
      refine ⟨fun k => neg_ne_zero.2 (inv_ne_zero w0) (OnePoint.coe_injective k),
        OnePoint.coe_ne_infty _, ?_⟩
      rw [hle, lw]
      simp only [End.sign]
      linarith
  | some P =>
    rw [hfl] at hq
    obtain ⟨y, hy, rfl⟩ := hq
    obtain ⟨hB, hA, -, -, hoff, -⟩ := IGBlueprint.Lib.N11_4.flank_facts hJ hfl
    have hyA : y ∈ P.X.B.area := by
      obtain ⟨z, hz, ez⟩ := hy
      exact ⟨z, hz.1, ez⟩
    have hyh : y ∈ half := hB.2.2 hyA
    obtain ⟨a, rfl⟩ : ∃ a : ℂ, y = pt a := by
      induction hcc : y using OnePoint.rec with
      | infty =>
        rw [hcc] at hyh
        exact absurd hyh N15_3Acc.pole_mem_compl_half
      | coe a => exact ⟨a, rfl⟩
    have ha : a ≠ 0 := fun k => by
      rw [k] at hyh
      exact N15_6P.realPt_not_half 0 hyh
    refine ⟨?_, OnePoint.coe_ne_infty _, ?_⟩
    · intro k
      have k' : (Real.exp (J.e.sign * (D + P.off)) : ℂ) * a = 0 := OnePoint.coe_injective k
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') ha k'
    · rw [level_dil_pt _ ha, mul_add, ← mul_assoc, sign_sq, one_mul]
      have := (depth_box J.e hB hA hyA).1
      linarith

/-- **The trimmed flank lies beyond the first cut.** -/
theorem trim_flank_beyond {J₀ J₁ : Junction} (E : MidChord.Ends J₀ J₁) {κ : Shape} {x : MidChord}
    (ap : 40 * J₀.L ≤ x.height₀ J₀ κ + x.height₁ J₁ κ) (hs : HalfFlanks x)
    (f₀ : ∀ t, J₀.flankOK (J₀.flank κ t) t x.D₀ (x.height₀ J₀ κ) (x.c t))
    (f₁ : ∀ t, J₁.flankOK (J₁.flank κ t) t x.D₁ (x.height₁ J₁ κ) (x.c t)) (t : Side) :
    ((trim J₀ J₁ κ x).2.1 t).trace ⊆ beyond J₀ κ x t := by
  have b₀ := flankBoxes E.ok₀ κ
  have b₁ := flankBoxes E.ok₁ κ
  have hL := E.ok₀.pos
  set c : Curve := x.c t with hcdef
  have hc : halfChord c := (hs t).1
  have hcs : c.Simple := (hs t).2
  set Z₀ := cutOf J₀ κ t x.D₀ with hZ₀
  set Z₁ := cutOf J₁ κ t x.D₁ with hZ₁
  obtain ⟨ha, a0, a1⟩ := outward_facts hcs hc J₀.e
  set a := J₀.e.outward c with had
  have Zc : IsClosed Z₀ := isClosed_cutOf b₀ t x.D₀
  have meets : ∃ u ∈ unitInterval, a.run u ∈ Z₀ := by
    obtain ⟨q, hq, hqZ⟩ := meets_cutOf (hc) (f₀ t)
    have tr : a.trace = c.trace := by
      rw [had]
      unfold End.outward
      split
      · rfl
      · exact N14_1.trace_rev_eq _
    rw [← tr] at hq
    obtain ⟨u, hu, rfl⟩ := hq
    exact ⟨u, hu, hqZ⟩
  have off : ∀ z : Sph, (J₀.e.turn z = pt 0 ∨ J₀.e.turn z = pole) → z ∉ Z₀ := by
    intro z hz hm
    obtain ⟨h0, hp, -⟩ := cut_point E.ok₀ hm
    obtain ⟨w, rfl⟩ : ∃ w : ℂ, z = pt w := by
      induction hcc : z using OnePoint.rec with
      | infty => exact absurd hcc hp
      | coe w => exact ⟨w, rfl⟩
    have w0 : w ≠ 0 := fun k => h0 (by rw [k])
    have : J₀.e.turn (pt w) ≠ pt 0 ∧ J₀.e.turn (pt w) ≠ pole := by
      cases J₀.e
      · exact ⟨h0, hp⟩
      · have hex : End.turn .top (pt w) = pt (-w⁻¹) := by
          show exchange (pt w) = _
          exact N6_3.exchange_pt w0
        rw [hex]
        exact ⟨fun k => neg_ne_zero.2 (inv_ne_zero w0) (OnePoint.coe_injective k),
          OnePoint.coe_ne_infty _⟩
    rcases hz with hz | hz
    · exact this.1 hz
    · exact this.2 hz
  obtain ⟨θ, hθ⟩ := exists_lastIn Zc meets (off _ (Or.inl a0)) (off _ (Or.inr a1))
  have cut₀ := cutTo_of_last hcs J₀.e Zc hθ
  rw [← had] at cut₀
  have θI : θ ∈ unitInterval := Ioo_subset_Icc_self hθ.mem
  -- the first cut point is off the part cut off at the second end
  set q₀ : Sph := a.run θ with hq₀
  obtain ⟨q00, q0p, q0d⟩ := cut_point E.ok₀ (show q₀ ∈ cutOf J₀ κ t x.D₀ from hθ.hit)
  have hmax : (J₁.box κ).off ≤ ((max J₁.a J₁.b : ℕ) : ℝ) * J₁.L := by
    have ham : (J₁.a : ℝ) ≤ ((max J₁.a J₁.b : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    cases κ with
    | walk s => exact le_rfl
    | redraw => exact mul_le_mul_of_nonneg_right ham E.ok₁.pos.le
    | free => exact mul_le_mul_of_nonneg_right ham E.ok₁.pos.le
  have tail₁ : (c.cutTo J₁.e Z₁).trace ⊆ hull J₁ κ x.D₁ :=
    tail_hull E.ok₁ b₁ (h := x.height₁ J₁ κ) (add_le_add le_rfl hmax) hc hcs (f₁ t)
  have sgn : J₁.e.sign = -J₀.e.sign := by
    have ne : J₁.e ≠ J₀.e := E.other.symm
    cases h0 : J₀.e <;> cases h1 : J₁.e <;> simp_all [End.sign]
  have q0far : q₀ ∉ hull J₁ κ x.D₁ := by
    refine off_hull E.ok₁ q00 q0p ?_
    have h0 : x.height₀ J₀ κ = x.D₀ + (J₀.box κ).off := rfl
    have h1 : x.height₁ J₁ κ = x.D₁ + (J₁.box κ).off := rfl
    have e0 := off_le E.ok₀ κ
    have e1 := off_le E.ok₁ κ
    have sc := E.scale
    rw [sgn, neg_mul]
    linarith
  -- the second cut point comes later
  have ends : (J₀.e = .bottom ∧ J₁.e = .top) ∨ (J₀.e = .top ∧ J₁.e = .bottom) := by
    have ne : J₁.e ≠ J₀.e := E.other.symm
    cases h0 : J₀.e <;> cases h1 : J₁.e <;> simp_all
  have tr₁ := trace_cutTo_simple hcs J₁.e Z₁
  set b := (J₁.e.outward c).rev with hbd
  have hb : ∀ u ∈ unitInterval, b.run u = a.run u := by
    intro u hu
    have hu' : 1 - u ∈ unitInterval := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [hbd, had]
    rcases ends with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
    · show (c.rev.rev).run u = c.run u
      rw [N14_1.rev_rev_curve]
    · rfl
  set τ := b.firstTime Z₁ with hτ
  have τI : τ ∈ unitInterval := N15_3G1Cut.firstTime_mem _ _
  have tr₁' : (c.cutTo J₁.e Z₁).trace = a.run '' Icc τ 1 := by
    rw [tr₁]
    exact image_congr fun u hu => hb u ⟨τI.1.trans hu.1, hu.2⟩
  have θτ : θ < τ := by
    by_contra hcon
    refine q0far (tail₁ ?_)
    rw [tr₁']
    exact ⟨θ, ⟨not_lt.1 hcon, θI.2⟩, rfl⟩
  have fin₁ := finish_cutTo J₁.e (isClosed_cutOf b₁ t x.D₁) (meets_cutOf hc (f₁ t))
  have q1mem : (c.cutTo J₁.e Z₁).finish ∈ (c.cutTo J₁.e Z₁).trace :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  rw [tr₁'] at q1mem
  obtain ⟨v1, hv1, ev1⟩ := q1mem
  have θlt : θ < v1 := θτ.trans_le hv1.1
  have v1I : v1 ∈ unitInterval := ⟨τI.1.trans hv1.1, hv1.2⟩
  -- the trimmed flank is the part between the two cut points
  have times : ∀ u ∈ unitInterval, c.run (c.firstTime {c.run u}) = c.run u ∧
      c.firstTime {c.run u} = u := by
    intro u hu
    have h1 : c.run (c.firstTime {c.run u}) = c.run u :=
      run_firstTime_closed isClosed_singleton ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨h1, hcs (N15_3G1Cut.firstTime_mem _ _) hu h1⟩
  have main : ((trim J₀ J₁ κ x).2.1 t).trace ⊆ a.run '' Icc θ 1 := by
    set g : PairOfCuts := fun e => if e = J₀.e then Z₀ else Z₁ with hg
    have htr : (trim J₀ J₁ κ x).2.1 t = c.betweenCuts g := rfl
    have g0 : g J₀.e = Z₀ := if_pos rfl
    have g1 : g J₁.e = Z₁ := if_neg E.other.symm
    rw [htr]
    show (c.part (c.firstTime {(c.cutTo .bottom (g .bottom)).finish})
      (c.firstTime {(c.cutTo .top (g .top)).finish})).trace ⊆ _
    cases h0 : J₀.e with
    | bottom =>
      have h1 : J₁.e = .top := by
        rcases ends with ⟨-, k⟩ | ⟨k, -⟩
        · exact k
        · exact absurd (h0.symm.trans k) (by decide)
      have ac : a = c := by
        rw [had, h0]
        rfl
      rw [h0] at g0 cut₀
      rw [h1] at g1 fin₁ ev1
      rw [g0, g1, cut₀.1, ← ev1, hq₀, ac, (times θ θI).2, (times v1 v1I).2,
        N15_1.trace_part c θI.1 θlt.le v1I.2]
      exact image_mono (Icc_subset_Icc le_rfl v1I.2)
    | top =>
      have h1 : J₁.e = .bottom := by
        rcases ends with ⟨k, -⟩ | ⟨-, k⟩
        · exact absurd (h0.symm.trans k) (by decide)
        · exact k
      have ac : a = c.rev := by
        rw [had, h0]
        rfl
      -- the reversed curve runs through `c` backwards, by a change of clock
      obtain ⟨φ, P⟩ := N6_5Fin.par_rev hcs
      rw [← ac] at P
      obtain ⟨t₀, t0I, e0⟩ := P.surj θ θI
      obtain ⟨t₁, t1I, e1⟩ := P.surj v1 v1I
      have t01 : t₀ < t₁ := (P.mono.lt_iff_lt t0I t1I).1 (by rw [e0, e1]; exact θlt)
      have flip : ∀ u ∈ unitInterval, 1 - u ∈ unitInterval := fun u hu =>
        ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have r0 : a.run θ = c.run (1 - t₀) := by rw [← e0]; exact P.run _ t0I
      have r1 : a.run v1 = c.run (1 - t₁) := by rw [← e1]; exact P.run _ t1I
      rw [h0] at g0 cut₀
      rw [h1] at g1 ev1
      rw [g0, g1, cut₀.1, ← ev1, hq₀, r0, r1, (times _ (flip _ t0I)).2, (times _ (flip _ t1I)).2,
        N15_1.trace_part c (flip _ t1I).1 (by linarith : 1 - t₁ ≤ 1 - t₀) (flip _ t0I).2]
      rintro _ ⟨u, hu, rfl⟩
      have uI : u ∈ unitInterval := ⟨(flip _ t1I).1.trans hu.1, hu.2.trans (flip _ t0I).2⟩
      have u' : 1 - u ∈ unitInterval := flip u uI
      have m0 : θ ≤ φ (1 - u) := by
        rw [← e0]
        exact P.mono.monotoneOn t0I u' (by linarith [hu.2])
      refine ⟨φ (1 - u), ⟨m0, (P.mem _ u').2⟩, ?_⟩
      rw [P.run _ u', sub_sub_cancel]

  refine main.trans ?_
  have θ1 : θ < 1 := hθ.mem.2
  have h2 : a.run '' Ioc θ 1 ⊆ c.trace \ (c.cutTo J₀.e Z₀).trace := by
    rintro _ ⟨u, hu, rfl⟩
    have uI : u ∈ unitInterval := ⟨θI.1.trans hu.1.le, hu.2⟩
    have tr : a.trace = c.trace := by
      rw [had]
      unfold End.outward
      split
      · rfl
      · exact N14_1.trace_rev_eq _
    refine ⟨tr ▸ ⟨u, uI, rfl⟩, fun k => ?_⟩
    obtain ⟨v, hv, ev⟩ := cut₀.2 k
    have : v = u := ha ⟨hv.1, hv.2.trans θI.2⟩ uI ev
    exact absurd (this ▸ hv.2) (not_le.2 hu.1)
  show a.run '' Icc θ 1 ⊆ closure (c.trace \ (c.cutTo J₀.e Z₀).trace)
  rw [← closure_Ioc θ1.ne]
  exact (image_closure_subset_closure_image (N17_2Window.continuous_run a)).trans (closure_mono h2)

end Choice

end IGBlueprint.Lib.N11_4
