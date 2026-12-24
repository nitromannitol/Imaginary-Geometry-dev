import IGBlueprint.Lib.N11_4TrimGeomParts
import IGBlueprint.Lib.N11_4TrimRegion
import IGBlueprint.Lib.N11_4PathJan
import IGBlueprint.Lib.N11_4CutGeom
import IGBlueprint.Lib.N11_4TrimRoomMeas
import IGBlueprint.Lib.N1_1Access

/-! # Node 11.4, `Room` for the shape `.redraw`: the crossed box, the flanks and the closings

For the trim of a record: the flanks and their closings miss both mid boxes (`boxOff`, `baseFlank`), the
base point is off the crossed box and beyond the reach of the alternative chord (`baseBox`, `baseNear`),
and the region of the base point reaches the crossed box (`meetsBox`).

The last one: the two mid boxes are joined off the two whole flanks by the region of the chord.  The
closings are added one end at a time, by Janiszewski's theorem in the half plane.  For this the two mid
boxes of the end are joined off the closings of that end by `LabelRoom`, the labelled flank beyond the last
time at which it is near the side `v` of its box, and the half annulus far from the end. -/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

noncomputable section

open MeasureTheory Set Filter Topology Complex Metric
open scoped unitInterval

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F

namespace Meets

/-! ### Points of the half plane -/

theorem turn_mem_half (e : End) {p : Sph} (hp : p ∈ half) : e.turn p ∈ half := by
  cases e
  · rw [turn_bottom]; exact hp
  · rw [turn_top]; exact N17_2Raw.mapsTo_exchange_half hp

theorem turn_turn (e : End) (p : Sph) : e.turn (e.turn p) = p := by
  cases e
  · rw [turn_bottom]; rfl
  · rw [turn_top]; exact N3_2.exchange_exchange p

theorem level_turn (e : End) {p : Sph} (hp : p ∈ half) : level (e.turn p) = -(e.sign * level p) := by
  obtain ⟨w, hw, hwe⟩ := turn_mem_half e hp
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact lt_irrefl (0 : ℝ) hw
  have key : ∀ d, level (e.turn p) < -d ↔ d < e.sign * level p := by
    intro d
    rw [← mem_near_iff e d hp]
    show _ ↔ low (-d) (e.turn p)
    constructor
    · intro h
      exact Or.inr ⟨hwe ▸ pt_ne_pole w, h⟩
    · rintro (h | ⟨-, h⟩)
      · exact absurd (OnePoint.coe_injective (hwe.trans h)) hw0
      · exact h
  apply le_antisymm
  · by_contra hc
    push Not at hc
    have := (key (-(level (e.turn p)))).2 (by linarith)
    rw [neg_neg] at this
    exact lt_irrefl _ this
  · by_contra hc
    push Not at hc
    exact lt_irrefl _ ((key (e.sign * level p)).1 hc)

theorem closure_near_sub (e : End) {d d' : ℝ} (h : d' < d) : closure (e.near d) ⊆ e.near d' := by
  have hK : IsClosed (pt '' closedBall (0 : ℂ) (Real.exp (-d))) :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have hsub : e.near d ⊆ e.turn ⁻¹' (pt '' closedBall (0 : ℂ) (Real.exp (-d))) := by
    rintro q (h0 | ⟨hne, hl⟩)
    · exact ⟨0, mem_closedBall_self (Real.exp_pos _).le, h0.symm⟩
    · have : ∃ w, e.turn q = pt w := by
        revert hne
        induction e.turn q using OnePoint.rec with
        | infty => exact fun k => absurd rfl k
        | coe w => exact fun _ => ⟨w, rfl⟩
      obtain ⟨w, hw⟩ := this
      refine ⟨w, ?_, hw.symm⟩
      rw [mem_closedBall_zero_iff]
      by_cases hw0 : w = 0
      · rw [hw0, norm_zero]; exact (Real.exp_pos _).le
      rw [hw] at hl
      change Real.log ‖w‖ < -d at hl
      exact ((Real.log_lt_iff_lt_exp (norm_pos_iff.2 hw0)).1 hl).le
  intro q hq
  obtain ⟨w, hw, hwq⟩ := closure_minimal hsub (hK.preimage (turn_cont e)) hq
  rw [mem_closedBall_zero_iff] at hw
  show low (-d') (e.turn q)
  by_cases hw0 : w = 0
  · exact Or.inl (by rw [← hwq, hw0])
  refine Or.inr ⟨hwq ▸ pt_ne_pole w, ?_⟩
  rw [← hwq]
  change Real.log ‖w‖ < -d'
  have := (Real.log_le_iff_le_exp (norm_pos_iff.2 hw0)).2 hw
  linarith

theorem sign_other {e e' : End} (h : e ≠ e') : e'.sign = -e.sign := by
  cases e <;> cases e' <;> first | exact absurd rfl h | simp [End.sign]

/-- The part of the half plane which is not deeper than `d` towards the end `e` is connected. -/
theorem far_joined (e : End) (d : ℝ) {p q : Sph} (hp : p ∈ half) (hq : q ∈ half)
    (hpd : e.sign * level p < d) (hqd : e.sign * level q < d) :
    JoinedIn {r | r ∈ half ∧ e.sign * level r < d} p q := by
  set S : Set ℂ := {z | -d < z.re} ∩ ({z | 0 < z.im} ∩ {z | z.im < Real.pi}) with hS
  have conv : Convex ℝ S :=
    (convex_halfSpace_re_gt _).inter ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
  set g : ℂ → Sph := fun z => e.turn (pt (Complex.exp z)) with hg
  have gc : Continuous g := (turn_cont e).comp (OnePoint.continuous_coe.comp Complex.continuous_exp)
  have pre : ∀ r : Sph, r ∈ half → e.sign * level r < d → ∃ z ∈ S, g z = r := by
    intro r hr hrd
    obtain ⟨w, hw, hwe⟩ := turn_mem_half e hr
    change 0 < w.im at hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact lt_irrefl (0 : ℝ) hw
    have hlev : level (e.turn r) = Real.log ‖w‖ := by rw [← hwe]; rfl
    rw [level_turn e hr] at hlev
    refine ⟨Complex.log w, ⟨?_, ?_, ?_⟩, ?_⟩
    · show -d < (Complex.log w).re
      rw [Complex.log_re, ← hlev]
      linarith
    · show 0 < (Complex.log w).im
      rw [Complex.log_im]
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hw.le) fun k => ?_
      exact hw.ne' (Complex.arg_eq_zero_iff.1 k.symm).2
    · show (Complex.log w).im < Real.pi
      rw [Complex.log_im]
      exact Complex.arg_lt_pi_iff.2 (Or.inr hw.ne')
    · show e.turn (pt (Complex.exp (Complex.log w))) = r
      rw [Complex.exp_log hw0, hwe, turn_turn]
  obtain ⟨a, ha, ea⟩ := pre p hp hpd
  obtain ⟨b, hb, eb⟩ := pre q hq hqd
  have j := ((conv.isPathConnected ⟨a, ha⟩).image gc).joinedIn _ (mem_image_of_mem g ha) _
    (mem_image_of_mem g hb)
  rw [ea, eb] at j
  refine j.mono ?_
  rintro _ ⟨z, ⟨z1, z2, z3⟩, rfl⟩
  have hz : pt (Complex.exp z) ∈ half := by
    refine ⟨_, ?_, rfl⟩
    show 0 < (Complex.exp z).im
    rw [Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi z2 z3)
  have hh := turn_mem_half e hz
  refine ⟨hh, ?_⟩
  have h1 := level_turn e hh
  rw [turn_turn] at h1
  have h2 : level (pt (Complex.exp z)) = z.re := by
    show Real.log ‖Complex.exp z‖ = z.re
    rw [Complex.norm_exp, Real.log_exp]
  have z1' : -d < z.re := z1
  show e.sign * level (e.turn (pt (Complex.exp z))) < d
  linarith

/-! ### Ways -/

theorem image_joined {F : ℂ → Sph} (hF : ContinuousOn F EndBox.frame) {S : Set ℂ} (hS : Convex ℝ S)
    (hsub : S ⊆ EndBox.frame) {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) : JoinedIn (F '' S) (F a) (F b) :=
  ((hS.isPathConnected ⟨a, ha⟩).image' (hF.mono hsub)).joinedIn _ (mem_image_of_mem _ ha) _
    (mem_image_of_mem _ hb)

theorem convex_frame : Convex ℝ EndBox.frame := by
  have e : EndBox.frame = ({z : ℂ | -4 ≤ z.re} ∩ {z | z.re ≤ 5}) ∩ ({z | -4 ≤ z.im} ∩ {z | z.im ≤ 4}) := by
    ext z
    simp only [EndBox.frame, mem_setOf_eq, mem_inter_iff, mem_Icc, abs_le]
  rw [e]
  exact ((convex_halfSpace_re_ge _).inter (convex_halfSpace_re_le _)).inter
    ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _))

theorem closure_half_upper : closure half ⊆ pt '' {z : ℂ | 0 ≤ z.im} ∪ {pole} := by
  refine closure_minimal ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact Or.inl ⟨z, le_of_lt (show 0 < z.im from hz), rfl⟩
  · refine (OnePoint.isClosed_iff_of_mem (Or.inr rfl)).2 ?_
    have e : ((↑) : ℂ → Sph) ⁻¹' (pt '' {z : ℂ | 0 ≤ z.im} ∪ {pole}) = {z : ℂ | 0 ≤ z.im} := by
      ext z
      constructor
      · rintro (⟨w, hw, k⟩ | k)
        · exact OnePoint.coe_injective k ▸ hw
        · exact absurd k (OnePoint.coe_ne_infty z)
      · exact fun h => Or.inl ⟨z, h, rfl⟩
    rw [e]
    exact isClosed_le continuous_const Complex.continuous_im

/-- A way along an arc of the closed half plane can be pushed off the boundary. -/
theorem push_joined {a : Curve} {u u' : ℝ} (hu0 : 0 ≤ u) (h : u ≤ u') (hu1 : u' ≤ 1) {O Od : Set Sph}
    (hO : IsOpen O) (hOd : IsOpen Od)
    (hsub : ∀ v ∈ Icc u u', a.run v ∈ O ∧ a.run v ∈ closure half ∧ a.run v ≠ pole)
    (hstart : a.run u ∈ half) (hend : a.run u' ∈ Od) :
    ∃ p ∈ Od, p ∈ half ∧ JoinedIn (O ∩ half) (a.run u) p := by
  have sub : Icc u u' ⊆ unitInterval := Icc_subset_Icc hu0 hu1
  have hpt : ∀ v ∈ Icc u u', ∃ w : ℂ, 0 ≤ w.im ∧ a.run v = pt w := by
    intro v hv
    rcases closure_half_upper (hsub v hv).2.1 with ⟨w, hw, e⟩ | k
    · exact ⟨w, hw, e.symm⟩
    · exact absurd k (hsub v hv).2.2
  set w : ℝ → ℂ := fun v => value (a.run v) with hwd
  have hw : ∀ v ∈ Icc u u', a.run v = pt (w v) ∧ 0 ≤ (w v).im := by
    intro v hv
    obtain ⟨z, hz, e⟩ := hpt v hv
    have : w v = z := by rw [hwd]; dsimp only; rw [e]; rfl
    exact ⟨this ▸ e, this ▸ hz⟩
  have wc : ContinuousOn w (Icc u u') := by
    intro v hv
    have hne := (hsub v hv).2.2
    have hva : ContinuousAt value (a.run v) := by
      revert hne
      induction a.run v using OnePoint.rec with
      | infty => exact fun k => absurd rfl k
      | coe z => exact fun _ => N1_1.continuousAt_value _
    have hc : ContinuousWithinAt a.run (Icc u u') v := ((N1_2.continuousOn_run a).mono sub) v hv
    exact ContinuousAt.comp_continuousWithinAt (f := a.run) (x := v) hva hc
  have hK : IsCompact (w '' Icc u u') := isCompact_Icc.image_of_continuousOn wc
  have hKV : w '' Icc u u' ⊆ pt ⁻¹' O := by
    rintro _ ⟨v, hv, rfl⟩
    show pt (w v) ∈ O
    rw [← (hw v hv).1]
    exact (hsub v hv).1
  obtain ⟨ε, hε, hth⟩ := hK.exists_thickening_subset_open (hO.preimage OnePoint.continuous_coe) hKV
  have uI : u ∈ Icc u u' := ⟨le_rfl, h⟩
  have u'I : u' ∈ Icc u u' := ⟨h, le_rfl⟩
  have hend' : w u' ∈ pt ⁻¹' Od := by
    show pt (w u') ∈ Od
    rw [← (hw u' u'I).1]
    exact hend
  obtain ⟨ε', hε', hb⟩ := Metric.isOpen_iff.1 (hOd.preimage OnePoint.continuous_coe) _ hend'
  set δ : ℝ := min ε ε' / 2 with hδ
  have δ0 : 0 < δ := half_pos (lt_min hε hε')
  have δε : δ < ε := (half_lt_self (lt_min hε hε')).trans_le (min_le_left _ _)
  have δε' : δ < ε' := (half_lt_self (lt_min hε hε')).trans_le (min_le_right _ _)
  have dn : ∀ (z : ℂ) (s : ℝ), 0 ≤ s → dist (z + (s : ℂ) * Complex.I) z = s := by
    intro z s hs
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hs]
  have inO : ∀ v ∈ Icc u u', ∀ s ∈ Icc 0 δ, pt (w v + (s : ℂ) * Complex.I) ∈ O := by
    intro v hv s hs
    refine hth (mem_thickening_iff.2 ⟨w v, mem_image_of_mem _ hv, ?_⟩)
    rw [dn _ _ hs.1]
    exact hs.2.trans_lt δε
  have him : ∀ (z : ℂ) (s : ℝ), (z + (s : ℂ) * Complex.I).im = z.im + s := by
    intro z s
    simp
  have hu_half : 0 < (w u).im := by
    have := hstart
    rw [(hw u uI).1] at this
    exact N1_1.pt_mem_half_iff.1 this
  refine ⟨pt (w u' + (δ : ℂ) * Complex.I), ?_, ?_, ?_⟩
  · refine hb (mem_ball.2 ?_)
    rw [dn _ _ δ0.le]
    exact δε'
  · refine N1_1.pt_mem_half_iff.2 ?_
    rw [him]
    linarith [(hw u' u'I).2]
  have j1 : JoinedIn (O ∩ half) (a.run u) (pt (w u + (δ : ℂ) * Complex.I)) := by
    set g : ℝ → Sph := fun s => pt (w u + (s : ℂ) * Complex.I) with hg
    have gc : Continuous g := OnePoint.continuous_coe.comp (by fun_prop)
    have j := (((convex_Icc (0 : ℝ) δ).isPathConnected ⟨0, ⟨le_rfl, δ0.le⟩⟩).image gc).joinedIn
      _ (mem_image_of_mem g ⟨le_rfl, δ0.le⟩) _ (mem_image_of_mem g ⟨δ0.le, le_rfl⟩)
    have e0 : g 0 = a.run u := by
      rw [hg, (hw u uI).1]
      simp
    rw [e0] at j
    refine j.mono ?_
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨inO u uI s hs, N1_1.pt_mem_half_iff.2 ?_⟩
    rw [him]
    linarith [hs.1]
  have j2 : JoinedIn (O ∩ half) (pt (w u + (δ : ℂ) * Complex.I)) (pt (w u' + (δ : ℂ) * Complex.I)) := by
    set g : ℝ → Sph := fun v => pt (w v + (δ : ℂ) * Complex.I) with hg
    have gc : ContinuousOn g (Icc u u') :=
      OnePoint.continuous_coe.comp_continuousOn (wc.add continuousOn_const)
    have j := (((convex_Icc u u').isPathConnected ⟨u, uI⟩).image' gc).joinedIn
      _ (mem_image_of_mem g uI) _ (mem_image_of_mem g u'I)
    refine j.mono ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨inO v hv δ ⟨δ0.le, le_rfl⟩, N1_1.pt_mem_half_iff.2 ?_⟩
    rw [him]
    linarith [(hw v hv).2]
  exact j1.trans j2

/-! ### An arc which uses a label, up to the last time near the side `v` -/

/-- The part of the frame up to the middle of the box. -/
def rear : Set ℂ := {z | z ∈ EndBox.frame ∧ z.re ≤ 1 / 2 ∧ |z.im| ≤ 2}

/-- The part of the frame between the middle of the box and the side `w`. -/
def front : Set ℂ := {z | z ∈ EndBox.frame ∧ 1 / 2 < z.re ∧ z.re < 2 ∧ |z.im| ≤ 2}

/-- The times of an arc which passes the box: `v` is met last at `α`, `w` first at `τ`, and `θ` is the last
time before which the arc is near `v`. -/
structure Arm (B : EndBox) (a : Curve) (α τ θ : ℝ) : Prop where
  α0 : 0 < α
  αθ : α ≤ θ
  θτ : θ < τ
  τ1 : τ < 1
  atv : a.run α ∈ B.v
  atw : a.run τ ∈ B.w
  lastv : ∀ u ∈ unitInterval, α < u → a.run u ∉ B.v
  first : ∀ u ∈ unitInterval, u < τ → a.run u ∉ B.w
  toV : (B.toV a).trace = a.run '' Icc 0 α
  cross : a.run '' Icc α τ ⊆ B.F '' {z | z ∈ EndBox.strip ∧ z.re ∈ Icc (0 : ℝ) 2}
  ext : Disjoint (a.run '' Icc 0 α) (B.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2})
  last : ∀ u ∈ unitInterval, a.run u ∈ B.F '' rear → u ≤ θ
  end_ : θ ≤ α ∨ a.run θ ∈ B.F '' rear

theorem rear_sub : rear ⊆ EndBox.frame := fun _ h => h.1

theorem isClosed_rear {B : EndBox} (hB : B.valid) : IsClosed (B.F '' rear) := by
  have hc : IsCompact rear := by
    refine (Choice.isCompact_frame).of_isClosed_subset ?_ rear_sub
    have e : rear = EndBox.frame ∩ ({z : ℂ | z.re ≤ 1 / 2} ∩ {z | |z.im| ≤ 2}) := rfl
    rw [e]
    exact Choice.isCompact_frame.isClosed.inter ((isClosed_le Complex.continuous_re continuous_const).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
  exact (hc.image_of_continuousOn (hB.1.mono rear_sub)).isClosed

theorem exists_arm {B : EndBox} (hB : B.valid) {a : Curve} (has : a.Simple) (hp : B.passes a)
    (h0 : a.run 0 ∉ half) (h1 : a.run 1 ∉ half) : ∃ α τ θ, Arm B a α τ θ := by
  have hline : ∀ x : ℝ, B.line x ⊆ half := by
    intro x
    refine Subset.trans ?_ hB.2.2
    exact image_mono fun z hz => hz.1
  have n0 : a.run 0 ∉ B.v ∧ a.run 0 ∉ B.w := ⟨fun k => h0 (hline _ k), fun k => h0 (hline _ k)⟩
  have n1 : a.run 1 ∉ B.v ∧ a.run 1 ∉ B.w := ⟨fun k => h1 (hline _ k), fun k => h1 (hline _ k)⟩
  obtain ⟨α, τ, α0, ατ, τ1, hv, hw, hlv, hτ, htoV, hcr⟩ := N11_4Cut.passes_times hB has hp n0 n1
  have τI : τ ∈ unitInterval := ⟨α0.le.trans ατ.le, τ1.le⟩
  obtain ⟨hext, hac, hcen, -⟩ := hp
  have first : ∀ u ∈ unitInterval, u < τ → a.run u ∉ B.w := by
    intro u hu hlt k
    have : a.firstTime B.w ≤ u := by
      refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨hu, k⟩)
      rintro x (rfl | hx)
      exacts [zero_le_one, hx.1.1]
    exact absurd (hτ ▸ this) (not_le.2 hlt)
  have cross : a.run '' Icc α τ ⊆ B.F '' {z | z ∈ EndBox.strip ∧ z.re ∈ Icc (0 : ℝ) 2} := by
    rw [← hcr]
    exact hac.2.2.2.1
  have trF : (B.fromW a).trace = a.run '' Icc τ 1 := by
    show (a.after (a.through B.w)).trace = _
    rw [N14_1.after_through_simple has B.w, ← hτ]
    exact N15_1.trace_part a τI.1 τI.2 le_rfl
  have ext : Disjoint (a.run '' Icc 0 α) (B.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2}) := by
    rw [← htoV]
    exact hext.2
  set S : Set ℝ := Icc 0 α ∪ (unitInterval ∩ a.run ⁻¹' (B.F '' rear)) with hS
  have hSc : IsCompact S :=
    isCompact_Icc.union (isCompact_Icc.inter_right ((isClosed_rear hB).preimage (run_cont a)))
  have hSn : S.Nonempty := ⟨0, Or.inl ⟨le_rfl, α0.le⟩⟩
  have hθ := hSc.sSup_mem hSn
  set θ := sSup S with hθd
  have αθ : α ≤ θ := le_csSup hSc.bddAbove (Or.inl ⟨α0.le, le_rfl⟩)
  have lt : ∀ u ∈ S, u < τ := by
    rintro u (hu | ⟨huI, hur⟩)
    · exact hu.2.trans_lt ατ
    by_contra hc
    push Not at hc
    obtain ⟨z, hz, ez⟩ := hur
    rcases hc.lt_or_eq with h | h
    · have hmem : a.run u ∈ (B.fromW a).trace := by
        rw [trF]
        exact mem_image_of_mem _ ⟨h.le, huI.2⟩
      exact Set.disjoint_left.1 hcen.2 hmem
        ⟨z, ⟨hz.1, hz.2.1.trans (by norm_num), hz.2.2⟩, ez⟩
    · rw [← h] at ez
      obtain ⟨z', ⟨hz'f, hz'r⟩, ez'⟩ := hw
      have : z = z' := hB.2.1 hz.1 hz'f (ez.trans ez'.symm)
      have h2 := hz.2.1
      rw [this, hz'r] at h2
      norm_num at h2
  refine ⟨α, τ, θ, α0, αθ, lt θ hθ, τ1, hv, hw, hlv, first, htoV, cross, ext, ?_, ?_⟩
  · intro u hu hur
    exact le_csSup hSc.bddAbove (Or.inr ⟨hu, hur⟩)
  · rcases hθ with h | ⟨-, h⟩
    exacts [Or.inl h.2, Or.inr h]

/-- From the side of the box just beyond `v` one reaches the arc after the time `θ`, inside the box, without
meeting the arc up to the time `θ`. -/
theorem Arm.hook {B : EndBox} (hB : B.valid) {a : Curve} {α τ θ : ℝ} (A : Arm B a α τ θ)
    {r : ℝ} (hr : r ∈ Ioo (1 / 2 : ℝ) (3 / 2)) {y₀ : ℝ} (hy₀ : |y₀| = 2) :
    ∃ u ∈ Ioo θ τ, JoinedIn (B.F '' front \ a.run '' Icc 0 θ) (B.F ⟨r, y₀⟩) (a.run u) := by
  have τI : τ ∈ unitInterval := ⟨A.α0.le.trans (A.αθ.trans A.θτ.le), A.τ1.le⟩
  set G : Sph → ℂ := Function.invFunOn B.F EndBox.frame with hG
  have Gc : ContinuousOn G (B.F '' EndBox.frame) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    have hK : IsCompact (B.F '' (C ∩ EndBox.frame)) :=
      (Choice.isCompact_frame.inter_left hC).image_of_continuousOn (hB.1.mono inter_subset_right)
    refine ⟨_, hK.isClosed, ?_⟩
    ext p
    constructor
    · rintro ⟨h1, z, hz, rfl⟩
      have e : G (B.F z) = z := hB.2.1.leftInvOn_invFunOn hz
      have h1' : z ∈ C := e ▸ h1
      exact ⟨⟨z, ⟨h1', hz⟩, rfl⟩, z, hz, rfl⟩
    · rintro ⟨⟨z, ⟨hzC, hz⟩, rfl⟩, h2⟩
      refine ⟨?_, h2⟩
      show G (B.F z) ∈ C
      rw [show G (B.F z) = z from hB.2.1.leftInvOn_invFunOn hz]
      exact hzC
  have mid : ∀ u ∈ Icc α τ, ∃ z, z ∈ EndBox.strip ∧ z.re ∈ Icc (0 : ℝ) 2 ∧ B.F z = a.run u ∧ G (a.run u) = z := by
    intro u hu
    obtain ⟨z, hz, ez⟩ := A.cross (mem_image_of_mem _ hu)
    refine ⟨z, hz.1, hz.2, ez, ?_⟩
    rw [← ez]
    exact hB.2.1.leftInvOn_invFunOn hz.1.1
  set g : ℝ → ℝ := fun u => (G (a.run u)).re with hg
  have gc : ContinuousOn g (Icc α τ) := by
    refine Complex.continuous_re.comp_continuousOn (Gc.comp ((N1_2.continuousOn_run a).mono
      (Icc_subset_Icc A.α0.le τI.2)) fun u hu => ?_)
    obtain ⟨z, hz, -, ez, -⟩ := mid u hu
    exact ⟨z, hz.1, ez⟩
  have atτ : g τ = 2 := by
    obtain ⟨z, ⟨hzf, hzr⟩, ez⟩ := A.atw
    have : G (a.run τ) = z := by rw [← ez]; exact hB.2.1.leftInvOn_invFunOn hzf
    rw [hg]
    dsimp only
    rw [this, hzr]
  have atθ : g θ ≤ 1 / 2 := by
    rcases A.end_ with h | ⟨z, hz, ez⟩
    · have e : θ = α := le_antisymm h A.αθ
      obtain ⟨z, ⟨hzf, hzr⟩, ez⟩ := A.atv
      have : G (a.run α) = z := by rw [← ez]; exact hB.2.1.leftInvOn_invFunOn hzf
      rw [e, hg]
      dsimp only
      rw [this, hzr]
      norm_num
    · have : G (a.run θ) = z := by rw [← ez]; exact hB.2.1.leftInvOn_invFunOn hz.1
      rw [hg]
      dsimp only
      rw [this]
      exact hz.2.1
  have lt2 : ∀ u ∈ Icc α θ, g u < 2 := by
    intro u hu
    have hu' : u ∈ Icc α τ := ⟨hu.1, hu.2.trans A.θτ.le⟩
    obtain ⟨z, hz, hzr, ez, eg⟩ := mid u hu'
    rw [hg]
    dsimp only
    rw [eg]
    refine lt_of_le_of_ne hzr.2 fun k => ?_
    exact A.first u ⟨A.α0.le.trans hu.1, hu'.2.trans τI.2⟩ (hu.2.trans_lt A.θτ) ⟨z, ⟨hz.1, k⟩, ez⟩
  obtain ⟨u₁, hu₁, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 A.αθ)
    (gc.mono (Icc_subset_Icc le_rfl A.θτ.le))
  set s : ℝ := (max (g u₁) (1 / 2) + 2) / 2 with hs
  have m2 : max (g u₁) (1 / 2) < 2 := max_lt (lt2 u₁ hu₁) (by norm_num)
  have s2 : s < 2 := by rw [hs]; linarith
  have shalf : 1 / 2 < s := by
    have := le_max_right (g u₁) (1 / 2)
    rw [hs]; linarith
  have sg : g u₁ < s := by
    have := le_max_left (g u₁) (1 / 2)
    rw [hs]; linarith
  obtain ⟨u, hu, hus⟩ := intermediate_value_Ioo A.θτ.le (gc.mono (Icc_subset_Icc A.αθ le_rfl))
    (show s ∈ Ioo (g θ) (g τ) from ⟨atθ.trans_lt shalf, atτ ▸ s2⟩)
  have huα : u ∈ Icc α τ := ⟨A.αθ.trans hu.1.le, hu.2.le⟩
  obtain ⟨z, hz, -, ez, eg⟩ := mid u huα
  have zs : z.re = s := by
    rw [← eg]
    exact hus
  refine ⟨u, hu, ?_⟩
  -- the two segments
  have zim : |z.im| < 1 := hz.2
  have off : ∀ y ∈ front, (1 ≤ |y.im| ∨ g u₁ < y.re) → B.F y ∉ a.run '' Icc 0 θ := by
    rintro y ⟨hyf, hy1, hy2, hy3⟩ hor ⟨v, hv, ev⟩
    rcases le_or_gt v α with hvα | hvα
    · exact Set.disjoint_left.1 A.ext (ev ▸ mem_image_of_mem _ ⟨hv.1, hvα⟩)
        ⟨y, ⟨hyf, hy1.le, hy3⟩, rfl⟩
    · obtain ⟨y', hy', -, ey', eg'⟩ := mid v ⟨hvα.le, hv.2.trans A.θτ.le⟩
      have : y' = y := hB.2.1 hy'.1 hyf (ey'.trans ev)
      have h3 : g v ≤ g u₁ := hmax ⟨hvα.le, hv.2⟩
      have h4 : g v = y.re := by rw [hg]; dsimp only; rw [eg', this]
      rcases hor with h | h
      · have := hy'.2
        rw [‹y' = y›] at this
        exact absurd this (not_lt.2 h)
      · linarith
  have rs : |r| ≤ 4 := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have fr : ∀ y : ℂ, 1 / 2 < y.re → y.re < 2 → |y.im| ≤ 2 → y ∈ front := by
    intro y h1 h2 h3
    exact ⟨⟨⟨by linarith, by linarith⟩, h3.trans (by norm_num)⟩, h1, h2, h3⟩
  have j1 : JoinedIn (B.F '' front \ a.run '' Icc 0 θ) (B.F ⟨r, y₀⟩) (B.F ⟨s, y₀⟩) := by
    set S : Set ℂ := segment ℝ (⟨r, y₀⟩ : ℂ) ⟨s, y₀⟩ with hSd
    have sub : ∀ y ∈ S, y ∈ front ∧ y.im = y₀ := by
      rintro y ⟨c, d, hc, hd, hcd, rfl⟩
      have hre : (c • (⟨r, y₀⟩ : ℂ) + d • ⟨s, y₀⟩).re = c * r + d * s := by simp
      have him : (c • (⟨r, y₀⟩ : ℂ) + d • ⟨s, y₀⟩).im = y₀ := by
        have : (c • (⟨r, y₀⟩ : ℂ) + d • ⟨s, y₀⟩).im = c * y₀ + d * y₀ := by simp
        rw [this, ← add_mul, hcd, one_mul]
      have h1 : (c • (⟨r, y₀⟩ : ℂ) + d • ⟨s, y₀⟩).re ∈ Ioo (1 / 2 : ℝ) 2 := by
        rw [hre]
        have := (convex_Ioo (1 / 2 : ℝ) 2) (show r ∈ Ioo (1 / 2 : ℝ) 2 from ⟨hr.1, hr.2.trans (by norm_num)⟩)
          (show s ∈ Ioo (1 / 2 : ℝ) 2 from ⟨shalf, s2⟩) hc hd hcd
        simpa using this
      exact ⟨fr _ h1.1 h1.2 (by rw [him, hy₀]), him⟩
    have j := image_joined (F := B.F) hB.1 (convex_segment _ _) (fun y hy => (sub y hy).1.1)
      (left_mem_segment ℝ (⟨r, y₀⟩ : ℂ) ⟨s, y₀⟩) (right_mem_segment ℝ (⟨r, y₀⟩ : ℂ) ⟨s, y₀⟩)
    refine j.mono ?_
    rintro _ ⟨y, hy, rfl⟩
    have h := sub y hy
    exact ⟨mem_image_of_mem _ h.1, off y h.1 (Or.inl (by rw [h.2, hy₀]; norm_num))⟩
  have j2 : JoinedIn (B.F '' front \ a.run '' Icc 0 θ) (B.F ⟨s, y₀⟩) (B.F z) := by
    set S : Set ℂ := segment ℝ (⟨s, y₀⟩ : ℂ) z with hSd
    have sub : ∀ y ∈ S, y ∈ front ∧ y.re = s := by
      rintro y ⟨c, d, hc, hd, hcd, rfl⟩
      have hre : (c • (⟨s, y₀⟩ : ℂ) + d • z).re = s := by
        have : (c • (⟨s, y₀⟩ : ℂ) + d • z).re = c * s + d * z.re := by simp
        rw [this, zs, ← add_mul, hcd, one_mul]
      have him : |(c • (⟨s, y₀⟩ : ℂ) + d • z).im| ≤ 2 := by
        have : (c • (⟨s, y₀⟩ : ℂ) + d • z).im = c * y₀ + d * z.im := by simp
        rw [this]
        have := (convex_Icc (-2 : ℝ) 2) (show y₀ ∈ Icc (-2 : ℝ) 2 from abs_le.1 hy₀.le)
          (show z.im ∈ Icc (-2 : ℝ) 2 from abs_le.1 (zim.le.trans (by norm_num))) hc hd hcd
        exact abs_le.2 (by simpa using this)
      exact ⟨fr _ (by rw [hre]; exact shalf) (by rw [hre]; exact s2) him, hre⟩
    have j := image_joined (F := B.F) hB.1 (convex_segment _ _) (fun y hy => (sub y hy).1.1)
      (left_mem_segment ℝ (⟨s, y₀⟩ : ℂ) z) (right_mem_segment ℝ (⟨s, y₀⟩ : ℂ) z)
    refine j.mono ?_
    rintro _ ⟨y, hy, rfl⟩
    have h := sub y hy
    exact ⟨mem_image_of_mem _ h.1, off y h.1 (Or.inr (h.2 ▸ sg))⟩
  rw [← ez]
  exact j1.trans j2

/-! ### Deepness for all points of the sphere -/

theorem near_mono (e : End) {d d' : ℝ} (h : d ≤ d') : e.near d' ⊆ e.near d := by
  intro z hz
  rcases hz with h0 | ⟨hne, hl⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hne, hl.trans_le (by linarith)⟩

theorem near_dil (e : End) (d s : ℝ) (z : Sph) :
    dilation (Real.exp (e.sign * s)) z ∈ e.near (d + s) ↔ z ∈ e.near d := by
  show low (-(d + s)) (e.turn (dilation (Real.exp (e.sign * s)) z)) ↔ low (-d) (e.turn z)
  rw [turn_dil]
  generalize e.turn z = q
  induction q using OnePoint.rec with
  | infty =>
    have h : dilation (Real.exp (-s)) pole = pole := rfl
    show low (-(d + s)) (dilation (Real.exp (-s)) pole) ↔ low (-d) pole
    rw [h]
    constructor <;> rintro (k | ⟨k, -⟩)
    exacts [absurd k (OnePoint.infty_ne_coe _), absurd rfl k, absurd k (OnePoint.infty_ne_coe _),
      absurd rfl k]
  | coe w =>
    have h : dilation (Real.exp (-s)) (pt w) = pt ((Real.exp (-s) : ℂ) * w) := N6_5.dilation_pt _ _
    change low (-(d + s)) (dilation (Real.exp (-s)) (pt w)) ↔ low (-d) (pt w)
    rw [h]
    have c0 : (Real.exp (-s) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    by_cases hw : w = 0
    · subst hw
      rw [mul_zero]
      constructor <;> exact fun _ => Or.inl rfl
    have l : level (pt ((Real.exp (-s) : ℂ) * w)) = -s + level (pt w) := by
      show Real.log ‖(Real.exp (-s) : ℂ) * w‖ = -s + Real.log ‖w‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 hw), Real.log_exp]
    constructor
    · rintro (k | ⟨-, k⟩)
      · exact absurd (OnePoint.coe_injective k) (mul_ne_zero c0 hw)
      · refine Or.inr ⟨pt_ne_pole _, ?_⟩
        rw [l] at k
        linarith
    · rintro (k | ⟨-, k⟩)
      · exact absurd (OnePoint.coe_injective k) hw
      · refine Or.inr ⟨pt_ne_pole _, ?_⟩
        rw [l]
        linarith

theorem dil_inj (s : ℝ) : Function.Injective (dilation (Real.exp s)) :=
  (N14_2.dilationHomeo (Real.exp_pos s)).injective

theorem dil_add (s t : ℝ) (z : Sph) :
    dilation (Real.exp s) (dilation (Real.exp t) z) = dilation (Real.exp (s + t)) z := by
  rw [dil_dil, ← Real.exp_add]

/-- Going down by `s` undoes going up by `s`. -/
theorem near_closure_dil (e : End) (d s : ℝ) {z : Sph}
    (h : dilation (Real.exp (e.sign * s)) z ∈ closure (e.near (d + s))) : z ∈ closure (e.near d) := by
  have c : Continuous (dilation (Real.exp (e.sign * -s))) :=
    N17_2Rev.continuous_dilation (Real.exp_pos _)
  have h1 := image_closure_subset_closure_image c (mem_image_of_mem _ h)
  rw [dil_add, show e.sign * -s + e.sign * s = 0 by ring, Real.exp_zero, N11_4.dil_one] at h1
  refine closure_mono ?_ h1
  rintro _ ⟨y, hy, rfl⟩
  have := (near_dil e (d + s) (-s) y).2 hy
  rwa [add_neg_cancel_right] at this

theorem dil_half (s : ℝ) {z : Sph} : dilation (Real.exp s) z ∈ half ↔ z ∈ half :=
  dilation_exp_mem_half _ _

theorem dil_closure_half (s : ℝ) {z : Sph} (h : z ∈ closure half) :
    dilation (Real.exp s) z ∈ closure half := by
  have c : Continuous (dilation (Real.exp s)) := N17_2Rev.continuous_dilation (Real.exp_pos _)
  refine closure_mono ?_ (image_closure_subset_closure_image c (mem_image_of_mem _ h))
  rintro _ ⟨y, hy, rfl⟩
  exact (dil_half s).2 hy

theorem turn_injective (e : End) : Function.Injective e.turn := fun a b h => by
  simpa only [turn_turn] using congrArg e.turn h

theorem image_joined_Icc {g : ℝ → Sph} {a b : ℝ} (gc : ContinuousOn g (Icc a b)) (h : a ≤ b) :
    JoinedIn (g '' Icc a b) (g a) (g b) :=
  (((convex_Icc a b).isPathConnected ⟨a, le_rfl, h⟩).image' gc).joinedIn _
    (mem_image_of_mem _ ⟨le_rfl, h⟩) _ (mem_image_of_mem _ ⟨h, le_rfl⟩)

/-! ### One end of the crossed box -/

def lab (J : Junction) (t : Side) : Prop := J.e.wallValue (J.p.wall t) ≠ 0

/-- The height of the label boxes of the flanks. -/
def top (J : Junction) : ℝ := ((max J.a J.b : ℕ) : ℝ) * J.L

/-- The mid box at the height `D`. -/
def mbox (J : Junction) (D : ℝ) : Set Sph :=
  dilation (Real.exp (J.e.sign * (D + (J.box .redraw).off))) '' (J.box .redraw).F.box.area

theorem flank_lab {J : Junction} {t : Side} (h : lab J t) : J.flank .redraw t = some (J.edgePiece t) :=
  if_pos h

theorem flank_unlab {J : Junction} {t : Side} (h : ¬ lab J t) : J.flank .redraw t = none := if_neg h

theorem nums {J : Junction} (hJ : J.OK) :
    0 < J.L ∧ 0 ≤ (J.a : ℝ) * J.L ∧ (J.a : ℝ) * J.L ≤ top J ∧ top J ≤ J.L := by
  have hL := hJ.pos
  have hmax : ((max J.a J.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le hJ.small.1 hJ.small.2.1
  have ham : (J.a : ℝ) ≤ ((max J.a J.b : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  exact ⟨hL, mul_nonneg (Nat.cast_nonneg _) hL.le, mul_le_mul_of_nonneg_right ham hL.le,
    mul_le_of_le_one_left hL.le hmax⟩

theorem box_off (J : Junction) : (J.box .redraw).off = (J.a : ℝ) * J.L := rfl

theorem mbox_facts {J : Junction} (hJ : J.OK) :
    (J.box .redraw).F.box = (J.box .redraw).X.B ∧ (J.box .redraw).X.B.valid ∧
      (J.box .redraw).X.B.area ⊆ band 0 (J.L / 2) := by
  obtain ⟨-, -, hbox, -, hA, hv, -, -⟩ := box_facts hJ (κ := .redraw) trivial
  exact ⟨hbox, hbox ▸ hv.1, hA⟩

theorem mbox_mem {J : Junction} (hJ : J.OK) {D : ℝ} {p : Sph} (hp : p ∈ mbox J D) :
    p ∈ half ∧ D - J.L / 2 ≤ J.e.sign * level p ∧ J.e.sign * level p ≤ D + 3 * J.L / 2 := by
  obtain ⟨hL, h0, h1, h2⟩ := nums hJ
  obtain ⟨hbox, hB, hA⟩ := mbox_facts hJ
  obtain ⟨z, hz, rfl⟩ := hp
  rw [hbox] at hz
  have hzh : z ∈ half := hB.2.2 hz
  have hd := depth_box J.e hB hA hz
  refine ⟨(dil_half _).2 hzh, ?_⟩
  rw [depth_dil _ _ hzh, box_off]
  constructor <;> linarith [hd.1, hd.2]

theorem mbox_joined {J : Junction} (hJ : J.OK) {D : ℝ} {p q : Sph} (hp : p ∈ mbox J D)
    (hq : q ∈ mbox J D) : JoinedIn (mbox J D) p q := by
  obtain ⟨hbox, hB, -⟩ := mbox_facts hJ
  have j : ∀ a ∈ (J.box .redraw).X.B.area, ∀ b ∈ (J.box .redraw).X.B.area,
      JoinedIn (J.box .redraw).X.B.area a b := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact image_joined hB.1 convex_frame subset_rfl ha hb
  unfold mbox at hp hq ⊢
  rw [hbox] at hp hq ⊢
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hq
  exact (j a ha b hb).map (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn

/-- What is needed of one end: the flanks `c₀` of the fixed chord at the height `D₀`, the flanks `c` of the
record at the height `D`, and the trimmed flanks `d`. -/
structure EndData (J : Junction) where
  ok : J.OK
  c₀ : Side → Curve
  c : Side → Curve
  d : Side → Curve
  D₀ : ℝ
  D : ℝ
  H₀ : ℝ
  chord₀ : ∀ t, halfChord (c₀ t) ∧ (c₀ t).Simple
  ok₀ : ∀ t, J.flankOK (J.flank .redraw t) t D₀ H₀ (c₀ t)
  chord : ∀ t, halfChord (c t) ∧ (c t).Simple
  okc : ∀ t, J.flankOK (J.flank .redraw t) t D (D + (J.box .redraw).off) (c t)
  cut : ∀ t P, J.flank .redraw t = some P →
    cutPoint J.e (d t) = ((c t).cutTo J.e (cutOf J .redraw t D)).finish
  room : J.LabelRoom .redraw

namespace EndData

variable {J : Junction}

theorem roomGoal_eq {s : Side} (h : lab J s) : J.roomGoal .redraw s
    = dilation (Real.exp (J.e.sign * top J)) ''
      ((J.A.edge J.h s).B.F '' {z | z ∈ roomStart ∧ |z.im| = 2}) := by
  unfold Junction.roomGoal
  rw [flank_lab h]
  rfl

variable (E : EndData J)

include E in
theorem edge {t : Side} (hl : lab J t) :
    (J.A.edge J.h t).B.valid ∧ (J.A.edge J.h t).B.area ⊆ band 0 (J.L / 2) ∧
      (J.A.edge J.h t).broad.valid := by
  obtain ⟨h1, h2, h3, -⟩ := flank_facts E.ok (flank_lab hl)
  exact ⟨h1, h2, h3⟩

include E in
theorem uses_at {t : Side} (hl : lab J t) {c : Curve} {D h : ℝ}
    (f : J.flankOK (J.flank .redraw t) t D h c) :
    Uses (J.A.edge J.h t) J.e (zoomEnd J.e (D + top J) c) ∧
      startIn (J.edgeK J.h t) J.e (20 * J.L) (15 * J.L)
        (centralPart (J.A.edge J.h t) J.e (zoomEnd J.e (D + top J) c)) := by
  rw [flank_lab hl] at f
  exact f

include E in
theorem edgeK_ne {t : Side} (hl : lab J t) : (J.edgeK J.h t).Nonempty := by
  obtain ⟨-, u, -, hK, -⟩ := E.uses_at hl (E.okc t)
  exact ⟨_, hK⟩

/-- The flank `t` as the label box sees it. -/
def arc (t : Side) : Curve := J.e.outward (zoomEnd J.e (E.D + top J) (E.c t))

theorem zoom_trace (D : ℝ) (c : Curve) :
    (J.e.outward (zoomEnd J.e D c)).trace = dilation (Real.exp (-(J.e.sign * D))) '' c.trace := by
  have h : (J.e.outward (zoomEnd J.e D c)).trace = (zoomEnd J.e D c).trace := by
    unfold End.outward
    split
    · rfl
    · exact N14_1.trace_rev_eq _
  rw [h]
  exact N62_6Fin.trace_map' (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn

theorem zoom_image (D : ℝ) (c : Curve) :
    dilation (Real.exp (J.e.sign * D)) '' (J.e.outward (zoomEnd J.e D c)).trace = c.trace := by
  rw [zoom_trace, image_image]
  have : ∀ z : Sph, dilation (Real.exp (J.e.sign * D)) (dilation (Real.exp (-(J.e.sign * D))) z) = z :=
    fun z => dil_cancel _ z
  simp only [this, image_id']

theorem arc_image (t : Side) :
    dilation (Real.exp (J.e.sign * (E.D + top J))) '' (E.arc t).trace = (E.c t).trace :=
  zoom_image _ _

include E in
/-- The ends of the flank are off the half plane, and it stays in the closed half plane. -/
theorem zoomed_facts {t : Side} (hl : lab J t) {c : Curve} {D h : ℝ}
    (f : J.flankOK (J.flank .redraw t) t D h c) (hc : halfChord c) :
    let a := J.e.outward (zoomEnd J.e (D + top J) c)
    a.Simple ∧ (J.A.edge J.h t).B.passes a ∧ J.e.turn (a.run 0) = pt 0 ∧ J.e.turn (a.run 1) = pole ∧
      a.trace ⊆ closure half ∧ (J.A.edge J.h t).broad.follows ((J.A.edge J.h t).B.toV a).rev := by
  intro a
  have U := (E.uses_at hl f).1
  obtain ⟨h1, h2, h3⟩ := outward_facts U.2.1 U.1 J.e
  refine ⟨h1, U.2.2.1, h2, h3, ?_, U.2.2.2.2⟩
  show (J.e.outward (zoomEnd J.e (D + top J) c)).trace ⊆ closure half
  rw [zoom_trace]
  rintro _ ⟨q, hq, rfl⟩
  exact dil_closure_half _ (hc.2.2 hq)

include E in
theorem arm_at {t : Side} (hl : lab J t) {c : Curve} {D h : ℝ}
    (f : J.flankOK (J.flank .redraw t) t D h c) (hc : halfChord c) :
    ∃ α τ θ, Arm (J.A.edge J.h t).B (J.e.outward (zoomEnd J.e (D + top J) c)) α τ θ := by
  obtain ⟨has, hp, h0, h1, -, -⟩ := E.zoomed_facts hl f hc
  have h0' : pt 0 ∉ half := fun k => lt_irrefl (0 : ℝ) (N1_1.pt_mem_half_iff.1 k)
  have h1' : (pole : Sph) ∉ half := by
    rintro ⟨w, -, k⟩
    exact pt_ne_pole w k
  refine exists_arm (E.edge hl).1 has hp (fun k => ?_) (fun k => ?_)
  · exact h0' (h0 ▸ turn_mem_half J.e k)
  · exact h1' (h1 ▸ turn_mem_half J.e k)

include E in
theorem banks {t : Side} (hl : lab J t) {k : ℕ} (hk : k < (J.A.edge J.h t).broad.n) {q : Sph}
    (hq : q ∈ (J.A.edge J.h t).broad.patch k) (hc : q ∈ closure half) : q ∈ J.e.near (-(4 * J.L)) :=
  (E.ok.models.edgeThrough J.h t hl).banks k hk ⟨hq, hc⟩

include E in
/-- The part of the last patch of the tube is far down, where a central arc does not go. -/
theorem last_patch {t : Side} (hl : lab J t) {k : ℕ} (hk : k < (J.A.edge J.h t).broad.n)
    (hk' : ¬ k + 1 < (J.A.edge J.h t).broad.n) {q : Sph}
    (hq : q ∈ (J.A.edge J.h t).broad.patch k) (hc : q ∈ closure half) : q ∈ J.e.near (5 * J.L) := by
  have h := (E.ok.models.edgeThrough J.h t hl).ends.2.2.1
  have e : (J.A.edge J.h t).broad.n - 1 = k := by omega
  rw [e] at h
  refine near_mono J.e ?_ (h ⟨hq, hc⟩)
  linarith [E.ok.pos]

include E in
/-- A central arc of the flank `s` misses the box and the tube of another flank. -/
theorem other_box {s t : Side} (hs : lab J s) (ht : lab J t) (hst : s ≠ t) {y : Curve}
    (hy : y ∈ J.edgeK J.h s) {q : Sph} (hq : q ∈ y.trace) : q ∉ (J.A.edge J.h t).B.area := by
  obtain ⟨y', hy'⟩ := E.edgeK_ne ht
  have h := (E.ok.central.shields J.i J.h J.j J.a J.b E.ok.fits s t hst hs ht y hy y' hy').2.2
  intro k
  refine Set.disjoint_left.1 h hq ⟨q, k, ?_⟩
  rw [mul_zero, Real.exp_zero]
  exact N11_4.dil_one q

include E in
theorem other_tube {s t : Side} (hs : lab J s) (ht : lab J t) (hst : s ≠ t) {y : Curve}
    (hy : y ∈ J.edgeK J.h s) {q : Sph} (hq : q ∈ y.trace) (hc : q ∈ closure half) {k : ℕ}
    (hk : k < (J.A.edge J.h t).broad.n) : q ∉ (J.A.edge J.h t).broad.patch k := by
  obtain ⟨y', hy'⟩ := E.edgeK_ne ht
  have h := (E.ok.central.shields J.i J.h J.j J.a J.b E.ok.fits s t hst hs ht y hy y' hy').2.1
  have st := (E.ok.central.edgeCompact J.h s hs).2 y hy
  intro kq
  by_cases hk' : k + 1 < (J.A.edge J.h t).broad.n
  · refine Set.disjoint_left.1 (h k (Nat.zero_le _) hk') (subset_closure ⟨q, kq, ?_⟩) hq
    rw [mul_zero, Real.exp_zero]
    exact N11_4.dil_one q
  · exact Set.disjoint_left.1 st.2.2.2.1.1 hq (subset_closure (E.last_patch ht hk hk' kq hc))

/-- After the last visit of `v` a point of the flank which is not far back is on a central arc. -/
theorem on_central {s : Side} (hs : lab J s) {α τ θ : ℝ}
    (A : Arm (J.A.edge J.h s).B (E.arc s) α τ θ) {v : ℝ} (hv : v ∈ unitInterval) (hαv : α < v)
    (hn : (E.arc s).run v ∈ J.e.near (-(15 * J.L))) :
    ∃ y ∈ J.edgeK J.h s, (E.arc s).run v ∈ y.trace := by
  have hsimp : (E.arc s).Simple := (E.zoomed_facts hs (E.okc s) (E.chord s).1).1
  have hq : (E.arc s).run v ∈ (E.arc s).trace := ⟨v, hv, rfl⟩
  have hfv : (E.arc s).run v ∈ ((J.A.edge J.h s).B.fromV (E.arc s)).trace := by
    rcases toV_fromV_cover (E.edge hs).1 (E.arc s) hq with h | h
    · rw [A.toV] at h
      obtain ⟨u, hu, e⟩ := h
      have uI : u ∈ unitInterval := ⟨hu.1, hu.2.trans (A.αθ.trans (A.θτ.trans A.τ1).le)⟩
      have := hsimp uI hv e
      exact absurd hαv (not_lt.2 (this ▸ hu.2))
    · exact h
  obtain ⟨t, ht, hK, -, haft⟩ := (E.uses_at hs (E.okc s)).2
  change _ at hfv
  obtain ⟨u, hu, e⟩ := hfv
  refine ⟨_, hK, ?_⟩
  rw [part_trace_eq _ N11_3Fin.I0 ht ht.1]
  refine ⟨u, ⟨hu.1, le_of_not_ge fun k => haft u ⟨k, hu.2⟩ ?_⟩, e⟩
  have e' : (centralPart (J.A.edge J.h s) J.e (zoomEnd J.e (E.D + top J) (E.c s))).run u
      = (E.arc s).run v := e
  rw [e']
  exact hn

/-- What a closing is made of. -/
theorem closing_sub {t : Side} (hl : lab J t) :
    ∃ a₀ : Curve, (J.A.edge J.h t).broad.follows ((J.A.edge J.h t).B.toV a₀).rev ∧
      ((J.A.edge J.h t).B.toV a₀).trace ⊆ closure half ∧
      Disjoint ((J.A.edge J.h t).B.toV a₀).trace
        ((J.A.edge J.h t).B.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2}) ∧
      closing J .redraw (E.c₀ t) E.D₀ E.D t (E.d t) ⊆
        dilation (Real.exp (J.e.sign * (E.D + top J))) ''
            (vMid (J.A.edge J.h t).B ∪ ((J.A.edge J.h t).B.toV a₀).trace) ∪
          closure (J.e.near (E.D + 8 * J.L)) := by
  have hJ := E.ok
  have hL := hJ.pos
  obtain ⟨hPB, harea, -⟩ := E.edge hl
  have hfl := flank_lab hl
  have hoff : (0 : ℝ) ≤ top J := mul_nonneg (Nat.cast_nonneg _) hL.le
  have f₀ := E.uses_at hl (E.ok₀ t)
  have f := E.uses_at hl (E.okc t)
  have hc₀ := (E.chord₀ t).1
  have hs₀ := (E.chord₀ t).2
  obtain ⟨α, τ, θ₀, A⟩ := E.arm_at hl (E.ok₀ t) hc₀
  obtain ⟨has, -, -, -, htr, hfol⟩ := E.zoomed_facts hl (E.ok₀ t) hc₀
  set a₀ := J.e.outward (zoomEnd J.e (E.D₀ + top J) (E.c₀ t)) with ha₀
  have toVsub : ((J.A.edge J.h t).B.toV a₀).trace ⊆ closure half := by
    rw [A.toV]
    refine Subset.trans (image_mono ?_) htr
    exact Icc_subset_Icc le_rfl (A.αθ.trans (A.θτ.trans A.τ1).le)
  refine ⟨a₀, hfol, toVsub, by rw [A.toV]; exact A.ext, ?_⟩
  unfold closing
  rw [hfl]
  dsimp only
  have hcut : ∀ D' : ℝ, cutOf J .redraw t D' = (J.A.edge J.h t).gate J.e (D' + top J) := fun D' => by
    unfold cutOf; rw [hfl]; rfl
  have hPoff : (J.edgePiece t).off = top J := rfl
  have hPX : (J.edgePiece t).X = J.A.edge J.h t := rfl
  rw [hcut E.D₀, hPoff, hPX]
  have hcp := E.cut t _ hfl
  rw [hcut E.D] at hcp
  set m : Sph → Sph := dilation (Real.exp (J.e.sign * (E.D - E.D₀))) with hm
  have mdil : ∀ q : Sph, m (dilation (Real.exp (J.e.sign * (E.D₀ + top J))) q)
      = dilation (Real.exp (J.e.sign * (E.D + top J))) q := fun q => by
    rw [hm, dil_dil, ← Real.exp_add, ← mul_add]
    congr 3
    ring
  have cp : ∀ (c₁ : Curve) (d : ℝ), halfChord c₁ → c₁.Simple →
      Uses (J.A.edge J.h t) J.e (zoomEnd J.e d c₁) →
      ∃ y : ℝ, |y| < 1 ∧ (c₁.cutTo J.e ((J.A.edge J.h t).gate J.e d)).finish
        = dilation (Real.exp (J.e.sign * d)) ((J.A.edge J.h t).B.F ⟨0, y⟩) := by
    intro c₁ d h1 h2 h3
    obtain ⟨θ, y, hθ, hy, e⟩ := used_cut hPB h1 h2 h3
    exact ⟨y, hy, (cutTo_of_last h2 J.e (isClosed_gate hPB _ _) hθ).1.trans e⟩
  obtain ⟨y₀, hy₀, e₀⟩ := cp (E.c₀ t) _ hc₀ hs₀ f₀.1
  obtain ⟨y₁, hy₁, e₁⟩ := cp (E.c t) _ (E.chord t).1 (E.chord t).2 f.1
  refine union_subset ?_ ?_
  swap
  -- the link along the gate
  · refine Subset.trans ?_ subset_union_left
    rw [hcp, e₁, e₀, mdil]
    have mem : ∀ y : ℝ, |y| ≤ 1 → (⟨0, y⟩ : ℂ) ∈ EndBox.frame := fun y hy =>
      ⟨⟨by norm_num, by norm_num⟩, hy.trans (by norm_num)⟩
    have hgh : ∀ y : ℝ, |y| < 1 → gateHeight (J.A.edge J.h t).B J.e (E.D + top J)
        (dilation (Real.exp (J.e.sign * (E.D + top J))) ((J.A.edge J.h t).B.F ⟨0, y⟩)) = y := by
      intro y hy
      unfold gateHeight
      rw [dil_cancel']
      have hz := mem y hy.le
      have hA : (J.A.edge J.h t).B.F ⟨0, y⟩ ∈ (J.A.edge J.h t).B.area := mem_image_of_mem _ hz
      unfold vHeight
      rw [if_pos hA, hPB.2.1.leftInvOn_invFunOn hz]
    rintro _ ⟨u, hu, rfl⟩
    unfold linkPoint
    rw [hgh _ hy₀, hgh _ hy₁]
    refine mem_image_of_mem _ (Or.inl ?_)
    unfold vPoint
    have hv : |(1 - u) * y₀ + u * y₁| ≤ 1 := by
      have a := abs_lt.1 hy₀
      have b := abs_lt.1 hy₁
      have u1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
      rw [abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left a.1.le u1,
        mul_le_mul_of_nonneg_left a.2.le u1, mul_le_mul_of_nonneg_left b.1.le hu.1,
        mul_le_mul_of_nonneg_left b.2.le hu.1]
    have hv' := abs_le.1 hv
    have clamp : max (-4) (min 4 ((1 - u) * y₀ + u * y₁)) = (1 - u) * y₀ + u * y₁ := by
      rw [min_eq_right (by linarith [hv'.2]), max_eq_right (by linarith [hv'.1])]
    rw [clamp]
    exact ⟨_, ⟨mem _ hv, rfl, hv⟩, rfl⟩
  -- the tail of the fixed flank
  set a := (E.c₀ t).cutTo J.e ((J.A.edge J.h t).gate J.e (E.D₀ + top J)) with had
  have htail : a.trace ⊆ dilation (Real.exp (J.e.sign * (E.D₀ + top J))) ''
      ((J.A.edge J.h t).B.toV a₀).trace := by
    set z := zoomEnd J.e (E.D₀ + top J) (E.c₀ t) with hz
    have hzs : z.Simple := f₀.1.2.1
    have hm1 : (0:ℝ) < Real.exp (-(J.e.sign * (E.D₀ + top J))) := Real.exp_pos _
    have eZ : dilation (Real.exp (-(J.e.sign * (E.D₀ + top J)))) ''
        (J.A.edge J.h t).gate J.e (E.D₀ + top J) = (J.A.edge J.h t).B.v := by
      show _ '' (dilation (Real.exp (J.e.sign * (E.D₀ + top J))) '' (J.A.edge J.h t).B.v) = _
      rw [image_image]
      have : ∀ q : Sph, dilation (Real.exp (-(J.e.sign * (E.D₀ + top J))))
          (dilation (Real.exp (J.e.sign * (E.D₀ + top J))) q) = q := fun q => dil_cancel' _ q
      simp only [this, image_id']
    have hvc : IsClosed (J.A.edge J.h t).B.v := by
      rw [← eZ]
      exact (N14_2.dilationHomeo hm1).isClosedMap _ (isClosed_gate hPB _ _)
    have h1 := trace_cutTo_dilation hs₀ J.e (isClosed_gate hPB J.e (E.D₀ + top J)) hm1
    rw [eZ] at h1
    change (z.cutTo J.e (J.A.edge J.h t).B.v).trace = _ at h1
    have himg : a.trace = dilation (Real.exp (J.e.sign * (E.D₀ + top J))) ''
        (z.cutTo J.e (J.A.edge J.h t).B.v).trace := by
      rw [h1, image_image]
      have : ∀ q : Sph, dilation (Real.exp (J.e.sign * (E.D₀ + top J)))
          (dilation (Real.exp (-(J.e.sign * (E.D₀ + top J)))) q) = q := fun q => dil_cancel _ q
      simp only [this, image_id']
      rfl
    have hlast : LastIn (J.e.outward z) (J.A.edge J.h t).B.v α := by
      refine ⟨⟨A.α0, (A.αθ.trans_lt A.θτ).trans A.τ1⟩, A.atv, fun u hu => ?_⟩
      exact A.lastv u ⟨A.α0.le.trans hu.1.le, hu.2⟩ hu.1
    have h2 := (cutTo_of_last hzs J.e hvc hlast).2
    rw [himg, A.toV]
    exact image_mono h2
  set d' : ℝ := E.D₀ + top J + 10 * J.L with hd'
  have hZ : IsClosed (extendedLevel J.e d') := circle_closed _
  have hfar : farTail J .redraw (E.c₀ t) E.D₀ t (J.edgePiece t) = a.rev.through (extendedLevel J.e d') := by
    unfold farTail
    rw [hcut E.D₀]
    rfl
  have arsub : a.rev.trace ⊆ a.trace := (N14_1.trace_rev_eq a).le
  have fsub : (farTail J .redraw (E.c₀ t) E.D₀ t (J.edgePiece t)).trace ⊆ a.trace := by
    rw [hfar]
    exact (N30_1Subparts.trace_part_subset le_rfl (N15_3G1Cut.firstTime_mem _ _).1
      (N15_3G1Cut.firstTime_mem _ _).2).trans arsub
  -- the tail reaches the level
  obtain ⟨ha, a0, a1⟩ := outward_facts hs₀ hc₀ J.e
  set b := J.e.outward (E.c₀ t) with hbd
  obtain ⟨θ, y, hθ, hy, eθ⟩ := used_cut hPB hc₀ hs₀ f₀.1
  rw [← hbd] at hθ eθ
  have θI : θ ∈ unitInterval := Ioo_subset_Icc_self hθ.mem
  have atr : a.trace ⊆ b.run '' Icc 0 θ :=
    (cutTo_of_last hs₀ J.e (isClosed_gate hPB _ _) hθ).2
  have hfin : a.finish = b.run θ := (cutTo_of_last hs₀ J.e (isClosed_gate hPB _ _) hθ).1
  have hstart : a.start = b.start := start_cutTo _ _ _
  have npole : pole ∉ (a.rev.map J.e.turn).trace := by
    rw [N30_2Trace.trace_map _ (turn_cont J.e)]
    rintro ⟨p, hp, k⟩
    obtain ⟨u, hu, rfl⟩ := atr (arsub hp)
    have uI : u ∈ unitInterval := ⟨hu.1, hu.2.trans θI.2⟩
    have := turned_inj hs₀ hc₀ J.e uI unitInterval.one_mem (k.trans a1.symm)
    exact (hu.2.trans_lt hθ.mem.2).ne this
  set g : ℝ → ℝ := fun s => ‖value (J.e.turn (a.rev.run s))‖ with hg
  have gc : ContinuousOn g unitInterval := by
    refine ContinuousOn.norm fun s hs => ?_
    have hne : J.e.turn (a.rev.run s) ≠ pole := by
      intro k
      refine npole ?_
      rw [N30_2Trace.trace_map _ (turn_cont J.e)]
      exact ⟨_, ⟨s, hs, rfl⟩, k⟩
    have hva : ContinuousAt value (J.e.turn (a.rev.run s)) := by
      revert hne
      induction J.e.turn (a.rev.run s) using OnePoint.rec with
      | infty => exact fun k => absurd rfl k
      | coe w => exact fun _ => N1_1.continuousAt_value _
    have hc : ContinuousWithinAt (fun s => J.e.turn (a.rev.run s)) unitInterval s :=
      ((turn_cont J.e).comp_continuousOn (N1_2.continuousOn_run a.rev)) s hs
    exact ContinuousAt.comp_continuousWithinAt (f := fun s => J.e.turn (a.rev.run s)) (x := s) hva hc
  have r1 : a.rev.run 1 = b.run 0 := by
    have : a.rev.finish = a.start := Lib.N1_1J.part_finish _ 1 0
    exact this.trans hstart
  have r0 : a.rev.run 0 = b.run θ := by
    have : a.rev.start = a.finish := Lib.N1_1J.part_start _ 1 0
    exact this.trans hfin
  have g1 : g 1 = 0 := by
    rw [hg]
    dsimp only
    rw [r1, a0]
    exact norm_zero
  have g0 : Real.exp (-d') ≤ g 0 := by
    have harea' : (J.A.edge J.h t).B.F ⟨0, y⟩ ∈ (J.A.edge J.h t).B.area :=
      mem_image_of_mem _ ⟨⟨by norm_num, by norm_num⟩, hy.le.trans (by norm_num)⟩
    obtain ⟨w, ew, hw⟩ := gate_norm hPB harea J.e (E.D₀ + top J) harea'
    rw [hg]
    dsimp only
    rw [r0, eθ, ew]
    refine le_trans (Real.exp_le_exp.2 ?_) hw
    rw [hd']
    linarith
  have hmeet : (a.rev.trace ∩ extendedLevel J.e d').Nonempty := by
    obtain ⟨s, hs, es⟩ := intermediate_value_Icc' zero_le_one gc
      (show Real.exp (-d') ∈ Icc (g 1) (g 0) from ⟨by rw [g1]; exact (Real.exp_pos _).le, g0⟩)
    refine ⟨a.rev.run s, ⟨s, hs, rfl⟩, ?_⟩
    have hne : J.e.turn (a.rev.run s) ≠ pole := by
      intro k
      refine npole ?_
      rw [N30_2Trace.trace_map _ (turn_cont J.e)]
      exact ⟨_, ⟨s, hs, rfl⟩, k⟩
    change ‖value (J.e.turn (a.rev.run s))‖ = _ at es
    have ept : ∃ w, J.e.turn (a.rev.run s) = pt w := by
      revert hne
      induction J.e.turn (a.rev.run s) using OnePoint.rec with
      | infty => exact fun k => absurd rfl k
      | coe w => exact fun _ => ⟨w, rfl⟩
    obtain ⟨w, hq⟩ := ept
    rw [hq] at es
    exact mem_level_of hq es
  have hf : (farTail J .redraw (E.c₀ t) E.D₀ t (J.edgePiece t)).finish ∈ extendedLevel J.e d' := by
    rw [hfar]
    have : (a.rev.through (extendedLevel J.e d')).finish
        = a.rev.run (a.rev.firstTime (extendedLevel J.e d')) := Lib.N1_1J.part_finish _ _ _
    rw [this]
    exact run_firstTime_closed hZ hmeet
  obtain ⟨w, ew, hw⟩ := of_mem_level hf
  unfold tailSet
  rw [image_union]
  refine union_subset ?_ ?_
  · refine Subset.trans ?_ subset_union_left
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, rfl⟩ := htail (fsub hp)
    rw [mdil]
    exact ⟨q, Or.inr hq, rfl⟩
  · rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    refine Or.inr ?_
    dsimp only
    rw [ew]
    have tt : ∀ z, J.e.turn (J.e.turn z) = z := fun z => turn_turn J.e z
    set X : Sph := m (J.e.turn (dilation (r : ℝ) (pt w))) with hX
    have eX : J.e.turn X
        = pt ((Real.exp (-(E.D - E.D₀)) : ℂ) * ((r : ℝ) * w)) := by
      rw [hX, hm, turn_dil, tt]
      rfl
    have hn : ‖(Real.exp (-(E.D - E.D₀)) : ℂ) * ((r : ℝ) * w)‖ ≤ Real.exp (-(E.D + 8 * J.L)) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg r.2.1, hw]
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.exp_pos _).le r.2.2)
        (Real.exp_pos _).le) ?_
      rw [← Real.exp_add, Real.exp_le_exp, hd']
      linarith
    have k := turn_mem_closure_near J.e (E.D + 8 * J.L) hn
    rwa [← eX, tt] at k

theorem closing_unlab {t : Side} (hl : ¬ lab J t) (c₀ c : Curve) (D₀ D : ℝ) :
    closing J .redraw c₀ D₀ D t c = ∅ := by
  unfold closing
  rw [flank_unlab hl]

include E in
/-- A point of the box of a flank, or of its tube, moved to the height of the labels, is deep. -/
theorem piece_deep {t : Side} (hl : lab J t) {q : Sph} (hc : q ∈ closure half)
    (h : q ∈ (J.A.edge J.h t).B.area ∨
      ∃ k < (J.A.edge J.h t).broad.n, q ∈ (J.A.edge J.h t).broad.patch k) :
    q ∈ J.e.near (-(4 * J.L)) := by
  rcases h with h | ⟨k, hk, h⟩
  · obtain ⟨hB, hA, -⟩ := E.edge hl
    refine (mem_near_iff _ _ (hB.2.2 h)).2 ?_
    have := (depth_box J.e hB hA h).1
    linarith [E.ok.pos]
  · exact E.banks hl hk h hc

/-- The points of a closing are on the gate or in the tube of the label, or far down. -/
theorem closing_cases {t : Side} (hl : lab J t) :
    ∃ a₀ : Curve, Disjoint ((J.A.edge J.h t).B.toV a₀).trace
        ((J.A.edge J.h t).B.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2}) ∧
      ∀ p ∈ closing J .redraw (E.c₀ t) E.D₀ E.D t (E.d t), p ∈ closure (J.e.near (E.D + 8 * J.L)) ∨
        ∃ q, p = dilation (Real.exp (J.e.sign * (E.D + top J))) q ∧ q ∈ closure half ∧
          (q ∈ vMid (J.A.edge J.h t).B ∨
            q ∈ ((J.A.edge J.h t).B.toV a₀).trace ∧
              ∃ k < (J.A.edge J.h t).broad.n, q ∈ (J.A.edge J.h t).broad.patch k) := by
  obtain ⟨a₀, hfol, hsub, hext, hcl⟩ := E.closing_sub hl
  refine ⟨a₀, hext, fun p hp => ?_⟩
  rcases hcl hp with ⟨q, hq | hq, rfl⟩ | h
  · refine Or.inr ⟨q, rfl, subset_closure ?_, Or.inl hq⟩
    obtain ⟨z, hz, rfl⟩ := hq
    exact (E.edge hl).1.2.2 (mem_image_of_mem _ hz.1)
  · refine Or.inr ⟨q, rfl, hsub hq, Or.inr ⟨hq, ?_⟩⟩
    exact mem_patch (E.edge hl).2.2 hfol (by rw [N14_1.trace_rev_eq]; exact hq)
  · exact Or.inl h

theorem closing_near (t : Side) :
    closing J .redraw (E.c₀ t) E.D₀ E.D t (E.d t) ⊆ J.e.near (E.D - 5 * J.L) := by
  by_cases hl : lab J t
  swap
  · rw [closing_unlab hl]
    exact empty_subset _
  obtain ⟨hL, -, -, htop⟩ := nums E.ok
  have htop0 : (0 : ℝ) ≤ top J := mul_nonneg (Nat.cast_nonneg _) hL.le
  obtain ⟨a₀, -, h⟩ := E.closing_cases hl
  intro p hp
  rcases h p hp with h | ⟨q, rfl, hc, hq⟩
  · exact closure_near_sub J.e (by linarith) h
  · have hn : q ∈ J.e.near (-(4 * J.L)) := by
      refine E.piece_deep hl hc (hq.imp (fun hq => ?_) fun hq => hq.2)
      obtain ⟨z, hz, rfl⟩ := hq
      exact mem_image_of_mem _ hz.1
    have := (near_dil J.e (-(4 * J.L)) (E.D + top J) q).2 hn
    exact near_mono J.e (by linarith) this

/-- A point of a flank after the time `θ` of its arm is in no closing but its own gate and tube, and there
not after that time. -/
theorem arm_closing {s t : Side} (hs : lab J s) {α τ θ : ℝ}
    (A : Arm (J.A.edge J.h s).B (E.arc s) α τ θ) {v : ℝ} (hv : v ∈ unitInterval)
    (h : dilation (Real.exp (J.e.sign * (E.D + top J))) ((E.arc s).run v)
      ∈ closing J .redraw (E.c₀ t) E.D₀ E.D t (E.d t)) : v ≤ θ := by
  by_contra hθ
  push Not at hθ
  have hαv : α < v := A.αθ.trans_lt hθ
  have ht : lab J t := by
    by_contra ht
    rw [closing_unlab ht] at h
    exact h
  obtain ⟨hL, -, -, htop⟩ := nums E.ok
  have htop0 : (0 : ℝ) ≤ top J := mul_nonneg (Nat.cast_nonneg _) hL.le
  set q := (E.arc s).run v with hqd
  have hqc : q ∈ closure half :=
    (E.zoomed_facts hs (E.okc s) (E.chord s).1).2.2.2.2.1 ⟨v, hv, rfl⟩
  have hn : q ∈ J.e.near (-(15 * J.L)) := by
    have h1 := E.closing_near t h
    have h2 : dilation (Real.exp (J.e.sign * (E.D + top J))) q
        ∈ J.e.near (-(6 * J.L) + (E.D + top J)) := near_mono J.e (by linarith) h1
    exact near_mono J.e (by linarith) ((near_dil _ _ _ _).1 h2)
  obtain ⟨y, hy, hqy⟩ := E.on_central hs A hv hαv hn
  have st := (E.ok.central.edgeCompact J.h s hs).2 y hy
  have deep : q ∉ J.e.near (5 * J.L) := fun k =>
    Set.disjoint_left.1 st.2.2.2.1.1 hqy (subset_closure k)
  obtain ⟨a₀, hext, hcl⟩ := E.closing_cases ht
  rcases hcl _ h with h | ⟨q', e, -, hq'⟩
  · have h1 := closure_near_sub J.e (d' := 6 * J.L + (E.D + top J)) (by linarith) h
    exact deep (near_mono J.e (by linarith) ((near_dil _ _ _ _).1 h1))
  obtain rfl : q = q' := dil_inj _ e
  by_cases hst : s = t
  swap
  · rcases hq' with hq' | ⟨-, k, hk, hq'⟩
    · obtain ⟨z, hz, ez⟩ := hq'
      exact E.other_box hs ht hst hy hqy ⟨z, hz.1, ez⟩
    · exact E.other_tube hs ht hst hy hqy hqc hk hq'
  subst hst
  refine absurd (A.last v hv ?_) (not_le.2 hθ)
  rw [← hqd]
  rcases hq' with ⟨z, hz, ez⟩ | ⟨htv, k, hk, hq'⟩
  · exact ⟨z, ⟨hz.1, by rw [hz.2.1]; norm_num, hz.2.2.trans (by norm_num)⟩, ez⟩
  by_cases hk' : k + 1 < (J.A.edge J.h s).broad.n
  swap
  · exact absurd (E.last_patch hs hk hk' hq' hqc) deep
  have hk0 : k = 0 := by
    by_contra hk0
    have h1 := st.2.2.1 k (Nat.one_le_iff_ne_zero.2 hk0) hk'
    refine Set.disjoint_left.1 h1 (subset_closure ⟨q, hq', ?_⟩) hqy
    rw [mul_zero, Real.exp_zero]
    exact N11_4.dil_one q
  subst hk0
  have h1 := (E.ok.models.edgeInner J.h s hs).start
  rw [(E.ok.models.edgeBox J.h s hs).outer, (E.ok.models.edgeBox J.h s hs).box] at h1
  obtain ⟨w, hw, ew⟩ := h1 (subset_closure hq')
  refine ⟨w, ⟨hw.1, le_of_lt ?_, hw.2⟩, ew⟩
  by_contra k
  push Not at k
  exact Set.disjoint_left.1 hext htv ⟨w, ⟨hw.1, k, hw.2⟩, ew⟩

/-- The same for the arm of another flank. -/
theorem arm_arm {s t : Side} (hs : lab J s) (ht : lab J t) (hst : s ≠ t) {α τ θ : ℝ}
    (A : Arm (J.A.edge J.h s).B (E.arc s) α τ θ) {v : ℝ} (hv : v ∈ unitInterval) (hθ : θ < v)
    (h : (E.arc s).run v ∈ (J.A.edge J.h t).B.area ∨
      ∃ k < (J.A.edge J.h t).broad.n, (E.arc s).run v ∈ (J.A.edge J.h t).broad.patch k) : False := by
  have hαv : α < v := A.αθ.trans_lt hθ
  have hqc : (E.arc s).run v ∈ closure half :=
    (E.zoomed_facts hs (E.okc s) (E.chord s).1).2.2.2.2.1 ⟨v, hv, rfl⟩
  have hn := near_mono J.e (show -(15 * J.L) ≤ -(4 * J.L) by linarith [E.ok.pos])
    (E.piece_deep ht hqc h)
  obtain ⟨y, hy, hqy⟩ := E.on_central hs A hv hαv hn
  rcases h with h | ⟨k, hk, h⟩
  · exact E.other_box hs ht hst hy hqy h
  · exact E.other_tube hs ht hst hy hqy hqc hk h

/-! ### The join at one end -/

theorem mbox_off (E : EndData J) {p : Sph} (hp : p ∈ mbox J E.D) (t : Side) : p ∉ (E.c t).trace := by
  intro hpt
  obtain ⟨hph, hlo, hhi⟩ := mbox_mem E.ok hp
  obtain ⟨hL, hal, haltop, htop⟩ := nums E.ok
  by_cases hl : lab J t
  swap
  · have f := E.okc t
    rw [flank_unlab hl] at f
    refine N10_9Fin.ray_not_half (f ⟨hpt, (mem_near_iff _ _ hph).2 ?_⟩) hph
    rw [box_off]
    linarith
  obtain ⟨hbox, hB, hA⟩ := mbox_facts E.ok
  have hp' := hp
  obtain ⟨z0, hz0, rfl⟩ := hp'
  rw [hbox] at hz0
  have hz0h : z0 ∈ half := hB.2.2 hz0
  rw [box_off] at *
  set z1 := dilation (Real.exp (-(J.e.sign * (E.D + top J))))
    (dilation (Real.exp (J.e.sign * (E.D + (J.a : ℝ) * J.L))) z0) with hz1
  set μ : ℝ := (J.a : ℝ) * J.L - top J with hμ
  have hz1z0 : z1 = dilation (Real.exp (J.e.sign * μ)) z0 := by
    rw [hz1, dil_add]
    congr 2
    rw [hμ]
    ring
  have hz1h : z1 ∈ half := by rw [hz1z0]; exact (dil_half _).2 hz0h
  have hz1d : J.e.sign * level z1 = J.e.sign * level z0 + μ := by
    rw [hz1z0]
    exact depth_dil _ _ hz0h
  have hz0d := depth_box J.e hB hA hz0
  have hz1f : z1 ∈ (E.arc t).trace := by
    unfold arc
    rw [zoom_trace]
    exact ⟨_, hpt, rfl⟩
  have U := E.uses_at hl (E.okc t)
  have hbv := (E.edge hl).2.2
  rcases toV_fromV_cover (E.edge hl).1 (E.arc t) hz1f with h | h
  · have hfol : (J.A.edge J.h t).broad.follows ((J.A.edge J.h t).B.toV (E.arc t)).rev := U.1.2.2.2.2
    obtain ⟨i, hi, hp⟩ := mem_patch hbv hfol (q := z1) (by rw [N14_1.trace_rev_eq]; exact h)
    have apart := (E.ok.models.apart J.i J.h J.j J.a J.b E.ok.fits t hl).1
    refine Set.disjoint_left.1 apart.right
      (show dilation (Real.exp (J.e.sign * ((J.a : ℝ) * J.L))) z0 ∈ _ from ⟨z0, hz0, rfl⟩)
      (subset_closure ?_)
    refine mem_iUnion₂.2 ⟨i, hi, z1, hp, ?_⟩
    show dilation (Real.exp (J.e.sign * top J)) z1 = _
    rw [hz1z0, dil_add]
    congr 2
    rw [hμ]
    ring
  · obtain ⟨c, hc, hcz⟩ := mem_start (g := (J.A.edge J.h t).B.fromV (E.arc t)) U.2 h hz1h
      (by rw [hz1d]; linarith [hz0d.1])
    obtain ⟨c', hc'K, -⟩ := E.room.1
    have mix := E.ok.central.mixed J.i J.h J.j J.a J.b E.ok.fits t hl c' hc'K
    refine Set.disjoint_left.1 (mix c hc).2.2.2.2.2 hcz ?_
    rw [hz1z0, hμ]
    exact ⟨z0, hz0, rfl⟩

theorem mbox_closing (E : EndData J) {p : Sph} (hp : p ∈ mbox J E.D) (t : Side) :
    p ∉ closing J .redraw (E.c₀ t) E.D₀ E.D t (E.d t) := by
  intro h
  obtain ⟨hph, hlo, hhi⟩ := mbox_mem E.ok hp
  obtain ⟨hL, hal, haltop, htop⟩ := nums E.ok
  have hl : lab J t := by
    by_contra hl
    rw [closing_unlab hl] at h
    exact h
  obtain ⟨a₀, -, hcl⟩ := E.closing_cases hl
  rcases hcl p h with h | ⟨q, e, -, -⟩
  · exact notMem_closure_near J.e hph (by linarith) h
  obtain ⟨hbox, hB, hA⟩ := mbox_facts E.ok
  obtain ⟨z0, hz0, rfl⟩ := hp
  rw [hbox] at hz0
  rw [box_off] at e
  have apart := (E.ok.models.apart J.i J.h J.j J.a J.b E.ok.fits t hl).1
  have eq : dilation (Real.exp (J.e.sign * ((J.a : ℝ) * J.L))) z0
      = dilation (Real.exp (J.e.sign * top J)) q := by
    have := congrArg (dilation (Real.exp (-(J.e.sign * E.D)))) e
    rw [dil_add, dil_add] at this
    convert this using 3 <;> ring_nf
  obtain ⟨a₁, -, -, -, hcl'⟩ := E.closing_sub hl
  have hq : q ∈ vMid (J.A.edge J.h t).B ∨
      ∃ k < (J.A.edge J.h t).broad.n, q ∈ (J.A.edge J.h t).broad.patch k := by
    obtain ⟨a₂, -, hcl''⟩ := E.closing_cases hl
    rcases hcl'' _ h with h' | ⟨q', e', -, hq'⟩
    · exact absurd h' (notMem_closure_near J.e hph (by linarith))
    obtain rfl : q = q' := by
      rw [box_off] at e'
      exact dil_inj _ (e.symm.trans e')
    exact hq'.imp id fun hq' => hq'.2
  have mid : dilation (Real.exp (J.e.sign * ((J.a : ℝ) * J.L))) z0
      ∈ boxAt J.e ((J.a : ℝ) * J.L) (J.A.mid J.i).B := ⟨z0, hz0, rfl⟩
  rcases hq with ⟨z, hz, ez⟩ | ⟨k, hk, hq⟩
  · exact Set.disjoint_left.1 apart.boxes mid (eq ▸ ⟨q, ⟨z, hz.1, ez⟩, rfl⟩)
  · exact Set.disjoint_left.1 apart.right mid
      (subset_closure (eq ▸ mem_iUnion₂.2 ⟨k, hk, q, hq, rfl⟩))

/-- The first part of the arm of a flank, at the height of the labels. -/
def stem (E : EndData J) (θ : Side → ℝ) (t : Side) : Set Sph :=
  dilation (Real.exp (J.e.sign * (E.D + top J))) '' ((E.arc t).run '' Icc 0 (θ t))

def stems (E : EndData J) (θ : Side → ℝ) : Set Sph := ⋃ t, ⋃ _ : lab J t, E.stem θ t

def closings1 (E : EndData J) : Set Sph := ⋃ t, closing J .redraw (E.c₀ t) E.D₀ E.D t (E.d t)

def Arms (E : EndData J) (α τ θ : Side → ℝ) : Prop :=
  ∀ t, lab J t → Arm (J.A.edge J.h t).B (E.arc t) (α t) (τ t) (θ t)

theorem exists_arms (E : EndData J) : ∃ α τ θ : Side → ℝ, E.Arms α τ θ := by
  have h : ∀ t, ∃ α τ θ, lab J t → Arm (J.A.edge J.h t).B (E.arc t) α τ θ := by
    intro t
    by_cases hl : lab J t
    · obtain ⟨α, τ, θ, A⟩ := E.arm_at hl (E.okc t) (E.chord t).1
      exact ⟨α, τ, θ, fun _ => A⟩
    · exact ⟨0, 0, 0, fun h => absurd h hl⟩
  choose α τ θ h using h
  exact ⟨α, τ, θ, h⟩

variable {E : EndData J} {α τ θ : Side → ℝ}

theorem Arms.sub (A : E.Arms α τ θ) {t : Side} (hl : lab J t) : Icc 0 (θ t) ⊆ unitInterval :=
  Icc_subset_Icc le_rfl ((A t hl).θτ.trans (A t hl).τ1).le

theorem stem_sub (A : E.Arms α τ θ) {t : Side} (hl : lab J t) : E.stem θ t ⊆ (E.c t).trace := by
  unfold stem
  rw [← E.arc_image t]
  exact image_mono (image_mono (A.sub hl))

/-- The points of the first part of an arm are in the box or in the tube of the label. -/
theorem stem_points (A : E.Arms α τ θ) {t : Side} (hl : lab J t) {v : ℝ} (hv : v ∈ Icc 0 (θ t)) :
    (E.arc t).run v ∈ closure half ∧ ((E.arc t).run v ∈ (J.A.edge J.h t).B.area ∨
      ∃ k < (J.A.edge J.h t).broad.n, (E.arc t).run v ∈ (J.A.edge J.h t).broad.patch k) := by
  obtain ⟨-, -, -, -, htr, hfol⟩ := E.zoomed_facts hl (E.okc t) (E.chord t).1
  refine ⟨htr ⟨v, A.sub hl hv, rfl⟩, ?_⟩
  by_cases h : v ≤ α t
  · refine Or.inr (mem_patch (E.edge hl).2.2 hfol ?_)
    rw [N14_1.trace_rev_eq]
    exact (A t hl).toV ▸ ⟨v, ⟨hv.1, h⟩, rfl⟩
  · obtain ⟨z, hz, e⟩ := (A t hl).cross ⟨v, ⟨(not_le.1 h).le, hv.2.trans (A t hl).θτ.le⟩, rfl⟩
    exact Or.inl ⟨z, hz.1.1, e⟩

theorem stem_near (A : E.Arms α τ θ) {t : Side} (hl : lab J t) :
    E.stem θ t ⊆ J.e.near (E.D - 5 * J.L) := by
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  obtain ⟨hc, h⟩ := stem_points A hl hv
  have hn := E.piece_deep hl hc h
  have := (near_dil J.e (-(4 * J.L)) (E.D + top J) _).2 hn
  obtain ⟨hL, -, -, -⟩ := nums E.ok
  have htop0 : (0 : ℝ) ≤ top J := mul_nonneg (Nat.cast_nonneg _) hL.le
  exact near_mono J.e (by linarith) this

theorem stems_near (A : E.Arms α τ θ) : E.stems θ ⊆ J.e.near (E.D - 5 * J.L) :=
  iUnion₂_subset fun _ hl => stem_near A hl

theorem isCompact_stem (A : E.Arms α τ θ) {t : Side} (hl : lab J t) : IsCompact (E.stem θ t) :=
  (isCompact_Icc.image_of_continuousOn ((N1_2.continuousOn_run _).mono (A.sub hl))).image
    (N17_2Rev.continuous_dilation (Real.exp_pos _))

theorem isClosed_stems (A : E.Arms α τ θ) : IsClosed (E.stems θ) :=
  isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun hl => (isCompact_stem A hl).isClosed

theorem isClosed_closings1 (E : EndData J) : IsClosed E.closings1 :=
  isClosed_iUnion_of_finite fun _ => (isCompact_closing (flankBoxes E.ok .redraw) _ _ _ _ _).isClosed

theorem closings1_near (E : EndData J) : E.closings1 ⊆ J.e.near (E.D - 5 * J.L) :=
  iUnion_subset fun t => E.closing_near t

/-- A point of a whole flank on a closing is on the first part of an arm. -/
theorem K1 (A : E.Arms α τ θ) {t : Side} {p : Sph} (hp : p ∈ (E.c t).trace) (hph : p ∈ half)
    (hc : p ∈ E.closings1) : p ∈ E.stems θ := by
  obtain ⟨t', hc⟩ := mem_iUnion.1 hc
  by_cases hl : lab J t
  swap
  · exfalso
    have f := E.okc t
    rw [flank_unlab hl] at f
    have h1 := E.closing_near t' hc
    obtain ⟨hL, hal, haltop, htop⟩ := nums E.ok
    refine N10_9Fin.ray_not_half (f ⟨hp, near_mono J.e ?_ h1⟩) hph
    rw [box_off]
    linarith
  rw [← E.arc_image t] at hp
  obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hp
  have := E.arm_closing hl (A t hl) hv hc
  exact mem_iUnion₂.2 ⟨t, hl, _, ⟨v, ⟨hv.1, this⟩, rfl⟩, rfl⟩

/-- A point of the flank `t` which the box frame of the label sees near the box is in what the label
occupies. -/
theorem arc_strand (E : EndData J) {t : Side} (hl : lab J t) {p q : Sph} (hph : p ∈ half)
    (hpd : -(14 * J.L) < J.e.sign * level p) (hq : q ∈ (E.arc t).trace)
    (e : dilation (Real.exp (J.e.sign * top J)) q = p) : p ∈ J.strand (J.edgePiece t) := by
  obtain ⟨hL, -, -, htop⟩ := nums E.ok
  have htop0 : (0 : ℝ) ≤ top J := mul_nonneg (Nat.cast_nonneg _) hL.le
  have U := E.uses_at hl (E.okc t)
  have hbv := (E.edge hl).2.2
  have hqh : q ∈ half := by rw [← e] at hph; exact (dil_half _).1 hph
  have hqd : J.e.sign * level p = J.e.sign * level q + top J := by rw [← e]; exact depth_dil _ _ hqh
  rcases toV_fromV_cover (E.edge hl).1 (E.arc t) hq with h | h
  · have hfol : (J.A.edge J.h t).broad.follows ((J.A.edge J.h t).B.toV (E.arc t)).rev := U.1.2.2.2.2
    obtain ⟨i, hi, hp⟩ := mem_patch hbv hfol (q := q) (by rw [N14_1.trace_rev_eq]; exact h)
    refine Or.inl (Or.inl (Or.inl (mem_iUnion₂.2 ⟨i, hi, subset_closure ?_⟩)))
    exact ⟨q, hp, e⟩
  · obtain ⟨c, hc, hcz⟩ := mem_start (g := (J.A.edge J.h t).B.fromV (E.arc t)) U.2 h hqh
      (by linarith)
    refine Or.inl (Or.inr (mem_iUnion₂.2 ⟨c, hc, ?_⟩))
    have tr : (movedTo J.e (J.edgePiece t).off c).trace
        = dilation (Real.exp (J.e.sign * top J)) '' c.trace :=
      N62_6Fin.trace_map' (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
    rw [tr]
    exact ⟨q, hcz, e⟩

/-- **The box of the end is joined to every point farther out than the box**, off the closings and the
first parts of the arms. -/
theorem join_end (A : E.Arms α τ θ) {m r : Sph} (hm : m ∈ mbox J E.D) (hr : r ∈ half)
    (hrd : J.e.sign * level r < E.D - 5 * J.L) :
    JoinedIn (halfᶜ ∪ (E.closings1 ∪ E.stems θ))ᶜ m r := by
  have hJ := E.ok
  obtain ⟨hL, hal, haltop, htop⟩ := nums hJ
  have htop0 : (0 : ℝ) ≤ top J := mul_nonneg (Nat.cast_nonneg _) hL.le
  obtain ⟨hmh, hmlo, hmhi⟩ := mbox_mem hJ hm
  -- far out there is nothing
  have far : ∀ p q : Sph, p ∈ half → q ∈ half → J.e.sign * level p < E.D - 5 * J.L →
      J.e.sign * level q < E.D - 5 * J.L → JoinedIn (halfᶜ ∪ (E.closings1 ∪ E.stems θ))ᶜ p q := by
    intro p q hp hq hpd hqd
    refine (far_joined J.e (E.D - 5 * J.L) hp hq hpd hqd).mono ?_
    rintro w ⟨hw, hwd⟩ (k | k | k)
    · exact k hw
    · exact lt_asymm hwd ((mem_near_iff _ _ hw).1 (E.closings1_near k))
    · exact lt_asymm hwd ((mem_near_iff _ _ hw).1 (stems_near A k))
  by_cases hs : ∃ s, lab J s
  swap
  · have e1 : E.closings1 = ∅ := iUnion_eq_empty.2 fun t =>
      closing_unlab (fun h => hs ⟨t, h⟩) _ _ _ _
    have e2 : E.stems θ = ∅ := iUnion_eq_empty.2 fun t =>
      iUnion_eq_empty.2 fun h => absurd ⟨t, h⟩ hs
    rw [e1, e2, union_empty, union_empty, compl_compl]
    refine (far_joined J.e (E.D + 2 * J.L) hmh hr (by linarith) (by linarith)).mono ?_
    exact fun w hw => hw.1
  obtain ⟨s, hs⟩ := hs
  obtain ⟨-, ⟨τ₀, -, hγ⟩, -⟩ := E.room
  obtain ⟨γ, t₀, ht₀, γc, γh, γ0, γt, γd, γ1, γnear, -⟩ := hγ s
  obtain ⟨hbox, hB, hA⟩ := mbox_facts hJ
  set g : ℝ → Sph := fun u => dilation (Real.exp (J.e.sign * E.D)) (γ u) with hg
  have gbox : ∀ {w : Sph}, w ∈ dilation (Real.exp (J.e.sign * (J.box .redraw).off)) ''
      ((J.box .redraw).X.B.F '' roomStart) → dilation (Real.exp (J.e.sign * E.D)) w ∈ mbox J E.D := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have zf : z ∈ EndBox.frame := by
      obtain ⟨h1, h2, h3⟩ := hz
      exact ⟨⟨by linarith, by linarith⟩, h3.trans (by norm_num)⟩
    rw [dil_add, ← mul_add]
    refine ⟨_, ?_, rfl⟩
    rw [hbox]
    exact ⟨z, zf, rfl⟩
  have mbox_Z : mbox J E.D ⊆ (halfᶜ ∪ (E.closings1 ∪ E.stems θ))ᶜ := by
    rintro p hp (k | k | k)
    · exact k (mbox_mem hJ hp).1
    · obtain ⟨t, k⟩ := mem_iUnion.1 k
      exact E.mbox_closing hp t k
    · obtain ⟨t, hl, k⟩ := mem_iUnion₂.1 k
      exact E.mbox_off hp t (stem_sub A hl k)
  have t01 : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.le, ht₀.2.le⟩
  have gt₀ : g t₀ ∈ mbox J E.D := gbox (γ0 t₀ ⟨ht₀.1.le, le_rfl⟩)
  have j1 : JoinedIn (halfᶜ ∪ (E.closings1 ∪ E.stems θ))ᶜ m (g t₀) :=
    (mbox_joined hJ hm gt₀).mono mbox_Z
  -- along the curve of the room clause
  rw [roomGoal_eq hs] at γ1
  obtain ⟨w1, ⟨z, ⟨hzs, hz2⟩, ez⟩, e1⟩ := γ1
  have zf : z ∈ EndBox.frame := by
    obtain ⟨h1, h2, h3⟩ := hzs
    exact ⟨⟨by linarith, by linarith⟩, h3.trans (by norm_num)⟩
  have eg1 : g 1 = dilation (Real.exp (J.e.sign * (E.D + top J))) ((J.A.edge J.h s).B.F z) := by
    rw [hg]
    dsimp only
    rw [← e1, ← ez]
    show dilation (Real.exp (J.e.sign * E.D)) (dilation (Real.exp (J.e.sign * top J)) _) = _
    rw [dil_add, ← mul_add]
  have gh : ∀ u ∈ Icc t₀ 1, γ u ∈ half := by
    intro u hu
    rcases hu.2.lt_or_eq with h | h
    · exact γh u ⟨ht₀.1.le.trans hu.1, h⟩
    · rw [h, ← e1, ← ez]
      exact (dil_half _).2 ((E.edge hs).1.2.2 (mem_image_of_mem _ zf))
  have gZ : ∀ u ∈ Icc t₀ 1, g u ∈ (halfᶜ ∪ (E.closings1 ∪ E.stems θ))ᶜ := by
    intro u hu
    have hγu := gh u hu
    have hmem : γ u ∈ γ '' Icc t₀ 1 := ⟨u, hu, rfl⟩
    have hnear := γnear hmem
    have hd : -(14 * J.L) < J.e.sign * level (γ u) := (mem_near_iff _ _ hγu).1 hnear.1
    have hblock : ∀ t, lab J t → γ u ∉ J.strand (J.edgePiece t) := by
      intro t hl k
      refine Set.disjoint_left.1 γd hmem (Or.inl (Or.inr (mem_iUnion.2 ⟨t, mem_iUnion₂.2 ⟨J.edgePiece t, ?_, k⟩⟩)))
      rw [flank_lab hl]
      rfl
    rintro (k | k | k)
    · exact k ((dil_half _).2 hγu)
    · obtain ⟨t, k⟩ := mem_iUnion.1 k
      have hl : lab J t := by
        by_contra hl
        rw [closing_unlab hl] at k
        exact k
      obtain ⟨a₀, -, hcl⟩ := E.closing_cases hl
      rcases hcl _ k with h | ⟨q, e, -, hq⟩
      · rw [show E.D + 8 * J.L = 8 * J.L + E.D by ring] at h
        exact hnear.2 (near_closure_dil J.e (8 * J.L) E.D h)
      have eγ : dilation (Real.exp (J.e.sign * top J)) q = γ u := by
        refine dil_inj (J.e.sign * E.D) ?_
        rw [dil_add, ← mul_add]
        exact e.symm
      refine hblock t hl ?_
      rcases hq with hq | ⟨-, i, hi, hq⟩
      · exact Or.inl (Or.inl (Or.inr ⟨q, hq, eγ⟩))
      · exact Or.inl (Or.inl (Or.inl (mem_iUnion₂.2 ⟨i, hi, subset_closure ⟨q, hq, eγ⟩⟩)))
    · obtain ⟨t, hl, q, ⟨v, hv, rfl⟩, e⟩ := mem_iUnion₂.1 k
      have eγ : dilation (Real.exp (J.e.sign * top J)) ((E.arc t).run v) = γ u := by
        refine dil_inj (J.e.sign * E.D) ?_
        rw [dil_add, ← mul_add]
        exact e
      exact hblock t hl (E.arc_strand hl hγu hd ⟨v, A.sub hl hv, rfl⟩ eγ)
  have j2 : JoinedIn (halfᶜ ∪ (E.closings1 ∪ E.stems θ))ᶜ (g t₀) (g 1) := by
    have gc : ContinuousOn g (Icc t₀ 1) :=
      (N17_2Rev.continuous_dilation (Real.exp_pos _)).comp_continuousOn
        (γc.mono (Icc_subset_Icc ht₀.1.le le_rfl))
    have := image_joined_Icc gc ht₀.2.le
    exact this.mono (by rintro _ ⟨u, hu, rfl⟩; exact gZ u hu)
  -- the hook to the arm of the flank `s`
  have zr : z.re ∈ Ioo (1 / 2 : ℝ) (3 / 2) := ⟨hzs.1, hzs.2.1⟩
  obtain ⟨u, hu, hk⟩ := (A s hs).hook (E.edge hs).1 zr hz2
  rw [Complex.eta] at hk
  have front_sub : front ⊆ EndBox.frame := fun w hw => hw.1
  have uI : u ∈ unitInterval :=
    ⟨((A s hs).α0.le.trans (A s hs).αθ).trans hu.1.le, (hu.2.trans (A s hs).τ1).le⟩
  have sep : ∀ t, lab J t → s ≠ t → ∀ w ∈ (J.A.edge J.h s).B.area,
      ¬(w ∈ (J.A.edge J.h t).B.area ∨
        ∃ k < (J.A.edge J.h t).broad.n, w ∈ (J.A.edge J.h t).broad.patch k) := by
    intro t ht hst w hw h
    have apart := (hJ.models.apart J.i J.h J.j J.a J.b hJ.fits s hs).2.2 t (Ne.symm hst) ht
    have hws : dilation (Real.exp (J.e.sign * top J)) w
        ∈ boxAt J.e (top J) (J.A.edge J.h s).B := ⟨w, hw, rfl⟩
    rcases h with h | ⟨k, hk, h⟩
    · exact Set.disjoint_left.1 apart.boxes hws ⟨w, h, rfl⟩
    · exact Set.disjoint_left.1 apart.right hws
        (subset_closure (mem_iUnion₂.2 ⟨k, hk, w, h, rfl⟩))
  have hookZ : ∀ w ∈ (J.A.edge J.h s).B.F '' front, w ∉ (E.arc s).run '' Icc 0 (θ s) →
      dilation (Real.exp (J.e.sign * (E.D + top J))) w ∈ (halfᶜ ∪ (E.closings1 ∪ E.stems θ))ᶜ := by
    rintro w hw hws (k | k | k)
    all_goals have hwa : w ∈ (J.A.edge J.h s).B.area := image_mono front_sub hw
    all_goals have hwh : w ∈ half := (E.edge hs).1.2.2 hwa
    · exact k ((dil_half _).2 hwh)
    · obtain ⟨t, k⟩ := mem_iUnion.1 k
      have ht : lab J t := by
        by_contra ht
        rw [closing_unlab ht] at k
        exact k
      have hwd := depth_box J.e (E.edge hs).1 (E.edge hs).2.1 hwa
      obtain ⟨a₀, hext, hcl⟩ := E.closing_cases ht
      rcases hcl _ k with h | ⟨q, e, -, hq⟩
      · refine notMem_closure_near J.e ((dil_half _).2 hwh) ?_ h
        rw [depth_dil _ _ hwh]
        linarith [hwd.2]
      obtain rfl : w = q := dil_inj _ e
      by_cases hst : s = t
      swap
      · refine sep t ht hst w hwa ?_
        refine hq.imp (fun hq => ?_) fun hq => hq.2
        obtain ⟨y, hy, ey⟩ := hq
        exact ⟨y, hy.1, ey⟩
      subst hst
      obtain ⟨y, hy, ey⟩ := hw
      rcases hq with ⟨y', hy', ey'⟩ | ⟨hq, -⟩
      · have := (E.edge hs).1.2.1 (front_sub hy) hy'.1 (ey.trans ey'.symm)
        have h1 := hy.2.1
        rw [this, hy'.2.1] at h1
        norm_num at h1
      · exact Set.disjoint_left.1 hext hq ⟨y, ⟨front_sub hy, hy.2.1.le, hy.2.2.2⟩, ey⟩
    · obtain ⟨t, ht, q, ⟨v, hv, rfl⟩, e⟩ := mem_iUnion₂.1 k
      have e' : (E.arc t).run v = w := dil_inj _ e
      by_cases hst : s = t
      · subst hst
        exact hws ⟨v, hv, e'⟩
      exact sep t ht hst w hwa (e' ▸ (stem_points A ht hv).2)
  have j3 : JoinedIn (halfᶜ ∪ (E.closings1 ∪ E.stems θ))ᶜ (g 1)
      (dilation (Real.exp (J.e.sign * (E.D + top J))) ((E.arc s).run u)) := by
    rw [eg1]
    refine (hk.map (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn).mono ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hookZ w hw.1 hw.2
  -- out along the arm
  obtain ⟨has, -, h0, h1, htr, -⟩ := E.zoomed_facts hs (E.okc s) (E.chord s).1
  change (E.arc s).Simple at has
  change J.e.turn ((E.arc s).run 0) = pt 0 at h0
  change J.e.turn ((E.arc s).run 1) = pole at h1
  change (E.arc s).trace ⊆ closure half at htr
  set O : Set Sph := (dilation (Real.exp (J.e.sign * (E.D + top J))) ⁻¹'
    (E.closings1 ∪ E.stems θ))ᶜ with hO
  have Oo : IsOpen O := ((E.isClosed_closings1.union (isClosed_stems A)).preimage
    (N17_2Rev.continuous_dilation (Real.exp_pos _))).isOpen_compl
  set Od : Set Sph := (closure (J.e.near (-(7 * J.L))))ᶜ with hOd
  have Odo : IsOpen Od := isClosed_closure.isOpen_compl
  have end1 : (E.arc s).run 1 ∈ Od := by
    intro k
    have := closure_near_sub J.e (d' := -(8 * J.L)) (d := -(7 * J.L)) (by linarith) k
    rcases this with k | ⟨k, -⟩
    · rw [h1] at k
      exact pt_ne_pole _ k.symm
    · exact k h1
  obtain ⟨u', hu', hu'1, hu'd⟩ : ∃ u' ∈ Icc u 1, u' < 1 ∧ (E.arc s).run u' ∈ Od := by
    have h := (N1_2.continuousOn_run (E.arc s)) 1 unitInterval.one_mem
    have := h.preimage_mem_nhdsWithin (Odo.mem_nhds end1)
    obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhdsWithin_iff.1 this
    have u1 : u < 1 := hu.2.trans (A s hs).τ1
    set u' := max u (1 - min ε 1 / 2) with hu'
    have m0 : 0 < min ε 1 := lt_min ε0 one_pos
    have u'1 : u' < 1 := max_lt u1 (by linarith)
    have u'lo : 1 - min ε 1 / 2 ≤ u' := le_max_right _ _
    refine ⟨u', ⟨le_max_left _ _, u'1.le⟩, u'1, hε ⟨?_, uI.1.trans (le_max_left _ _), u'1.le⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith [min_le_left ε 1]
  have path : ∀ v ∈ Icc u u', (E.arc s).run v ∈ O ∧ (E.arc s).run v ∈ closure half ∧
      (E.arc s).run v ≠ pole := by
    intro v hv
    have vI : v ∈ unitInterval := ⟨uI.1.trans hv.1, hv.2.trans hu'1.le⟩
    have θv : θ s < v := hu.1.trans_le hv.1
    refine ⟨?_, htr ⟨v, vI, rfl⟩, ?_⟩
    · rintro (k | k)
      · obtain ⟨t, k⟩ := mem_iUnion.1 k
        exact absurd (E.arm_closing hs (A s hs) vI k) (not_le.2 θv)
      · obtain ⟨t, ht, q, ⟨v', hv', rfl⟩, e⟩ := mem_iUnion₂.1 k
        have e' : (E.arc t).run v' = (E.arc s).run v := dil_inj _ e
        by_cases hst : s = t
        · subst hst
          have := has (A.sub hs hv') vI e'
          exact absurd (this ▸ hv'.2) (not_le.2 θv)
        exact E.arm_arm hs ht hst (A s hs) vI θv (e' ▸ (stem_points A ht hv').2)
    · intro k
      have v0 : 0 < v := (((A s hs).α0.trans_le (A s hs).αθ).trans θv)
      have : ∀ e : End, e = .bottom ∨ e = .top := fun e => by cases e <;> simp
      rcases this J.e with he | he
      · have : J.e.turn ((E.arc s).run v) = pole := by
          rw [k, he, turn_bottom]
          rfl
        have e := has vI unitInterval.one_mem
          ((turn_injective J.e) (this.trans h1.symm))
        exact (hv.2.trans_lt hu'1).ne e
      · have : J.e.turn ((E.arc s).run v) = pt 0 := by
          rw [k, he, turn_top]
          show dilation (-1) (invert pole) = pt 0
          have h : invert pole = pt 0 := rfl
          rw [h]
          exact (N6_5.dilation_pt _ _).trans (by rw [mul_zero])
        have e := has vI unitInterval.zero_mem
          ((turn_injective J.e) (this.trans h0.symm))
        exact v0.ne' e
  have uh : (E.arc s).run u ∈ half := by
    have := hk.target_mem.1
    exact (E.edge hs).1.2.2 (image_mono front_sub this)
  obtain ⟨p, hpOd, hph, hj⟩ := push_joined (a := E.arc s) (u := u) (u' := u') uI.1 hu'.1 hu'1.le
    Oo Odo path uh hu'd
  have j4 : JoinedIn (halfᶜ ∪ (E.closings1 ∪ E.stems θ))ᶜ
      (dilation (Real.exp (J.e.sign * (E.D + top J))) ((E.arc s).run u))
      (dilation (Real.exp (J.e.sign * (E.D + top J))) p) := by
    refine (hj.map (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn).mono ?_
    rintro _ ⟨w, ⟨hwO, hwh⟩, rfl⟩ (k | k)
    · exact k ((dil_half _).2 hwh)
    · exact hwO k
  have pd : J.e.sign * level p ≤ -(7 * J.L) := by
    by_contra k
    exact hpOd (subset_closure ((mem_near_iff _ _ hph).2 (not_le.1 k)))
  have j5 := far (dilation (Real.exp (J.e.sign * (E.D + top J))) p) r ((dil_half _).2 hph) hr
    (by rw [depth_dil _ _ hph]; linarith) hrd
  exact j1.trans (j2.trans (j3.trans (j4.trans j5)))

end EndData

/-! ### The two ends -/

theorem stem_union {J : Junction} (E : EndData J) {α τ θ : Side → ℝ} (A : E.Arms α τ θ) :
    IsPreconnected (N11_4Path.upper ∩ halfᶜ ∪ E.stems θ) := by
  have e : N11_4Path.upper ∩ halfᶜ ∪ E.stems θ
      = ⋃ t : Side, N11_4Path.upper ∩ halfᶜ ∪ ⋃ _ : lab J t, E.stem θ t := by
    rw [← union_iUnion]
    rfl
  rw [e]
  have pl : (pole : Sph) ∈ N11_4Path.upper ∩ halfᶜ :=
    ⟨Or.inr rfl, N11_4Path.pole_notMem_half⟩
  refine isPreconnected_iUnion ⟨pole, mem_iInter.2 fun _ => Or.inl pl⟩ fun t => ?_
  by_cases hl : lab J t
  swap
  · rw [iUnion_eq_empty.2 (fun h => absurd h hl), union_empty]
    exact N11_4Path.isPreconnected_boundary
  have e1 : (⋃ _ : lab J t, E.stem θ t) = E.stem θ t := iSup_pos hl
  rw [e1]
  have c : ContinuousOn (fun v => dilation (Real.exp (J.e.sign * (E.D + top J))) ((E.arc t).run v))
      (Icc 0 (θ t)) := (N17_2Rev.continuous_dilation (Real.exp_pos _)).comp_continuousOn
    ((N1_2.continuousOn_run _).mono (A.sub hl))
  have es : E.stem θ t
      = (fun v => dilation (Real.exp (J.e.sign * (E.D + top J))) ((E.arc t).run v)) '' Icc 0 (θ t) := by
    unfold EndData.stem
    rw [image_image]
  refine N11_4Path.isPreconnected_boundary_union (es ▸ isPreconnected_Icc.image _ c) ?_ ?_
  · intro p hp
    obtain ⟨-, -, -, -, -, -⟩ := E.zoomed_facts hl (E.okc t) (E.chord t).1
    exact closure_half_upper ((E.chord t).1.2.2 (EndData.stem_sub A hl hp))
  · have θ0 : (0 : ℝ) ≤ θ t := (A t hl).α0.le.trans (A t hl).αθ
    refine ⟨_, ⟨_, ⟨0, ⟨le_rfl, θ0⟩, rfl⟩, rfl⟩, fun k => ?_⟩
    have h0 : J.e.turn ((E.arc t).run 0) = pt 0 :=
      (E.zoomed_facts hl (E.okc t) (E.chord t).1).2.2.1
    have := turn_mem_half J.e ((dil_half _).1 k)
    rw [h0] at this
    exact lt_irrefl (0 : ℝ) (N1_1.pt_mem_half_iff.1 this)

theorem meets_two {J₀ J₁ : Junction} (E₀ : EndData J₀) (E₁ : EndData J₁)
    (hsign : J₁.e.sign = -J₀.e.sign) (hL : J₀.L = J₁.L)
    (hcc : E₁.c = E₀.c) (hsum : 38 * J₀.L ≤ E₀.D + E₁.D)
    {q₀ q₁ : Sph} (hq₀ : q₀ ∈ mbox J₀ E₀.D) (hq₁ : q₁ ∈ mbox J₁ E₁.D)
    (hj : JoinedIn (halfᶜ ∪ ⋃ t, (E₀.c t).trace)ᶜ q₀ q₁) :
    JoinedIn (halfᶜ ∪ (⋃ t, (E₀.c t).trace) ∪ E₀.closings1 ∪ E₁.closings1)ᶜ q₀ q₁ := by
  obtain ⟨α₀, τ₀, θ₀, A₀⟩ := E₀.exists_arms
  obtain ⟨α₁, τ₁, θ₁, A₁⟩ := E₁.exists_arms
  obtain ⟨hL0, -, -, -⟩ := nums E₀.ok
  obtain ⟨h0h, h0lo, h0hi⟩ := mbox_mem E₀.ok hq₀
  obtain ⟨h1h, h1lo, h1hi⟩ := mbox_mem E₁.ok hq₁
  rw [← hL] at h1lo h1hi
  have flip : ∀ p : Sph, J₁.e.sign * level p = -(J₀.e.sign * level p) := fun p => by
    rw [hsign, neg_mul]
  set C : Set Sph := ⋃ t, (E₀.c t).trace with hC
  have Cc : IsClosed C := isClosed_iUnion_of_finite fun t =>
    (isCompact_trace (E₀.c t)).isClosed
  have hh : IsClosed (halfᶜ : Set Sph) := N1_1.isOpen_half.isClosed_compl
  have Cu : C ⊆ N11_4Path.upper := iUnion_subset fun t =>
    Subset.trans (E₀.chord t).1.2.2 closure_half_upper
  have st0 : E₀.stems θ₀ ⊆ C := iUnion₂_subset fun t hl =>
    (EndData.stem_sub A₀ hl).trans (subset_iUnion (fun t => (E₀.c t).trace) t)
  have st1 : E₁.stems θ₁ ⊆ C := iUnion₂_subset fun t hl => by
    refine (EndData.stem_sub A₁ hl).trans ?_
    rw [hcc]
    exact subset_iUnion (fun t => (E₀.c t).trace) t
  -- first end
  have step1 : JoinedIn ((halfᶜ ∪ C) ∪ (halfᶜ ∪ (E₀.closings1 ∪ E₀.stems θ₀)))ᶜ q₀ q₁ := by
    refine N11_4Path.half_janiszewski (hh.union Cc)
      (hh.union (E₀.isClosed_closings1.union (EndData.isClosed_stems A₀))) subset_union_left
      subset_union_left ?_ hj ?_
    · have e : (halfᶜ ∪ C) ∩ (halfᶜ ∪ (E₀.closings1 ∪ E₀.stems θ₀)) ∩ N11_4Path.upper
          = N11_4Path.upper ∩ halfᶜ ∪ E₀.stems θ₀ := by
        refine Subset.antisymm ?_ ?_
        · rintro p ⟨⟨h1, h2⟩, h3⟩
          by_cases hp : p ∈ half
          swap
          · exact Or.inl ⟨h3, hp⟩
          have h1' : p ∈ C := h1.resolve_left fun k => k hp
          have h2' := h2.resolve_left fun k => k hp
          rcases h2' with h2' | h2'
          · obtain ⟨t, h1'⟩ := mem_iUnion.1 h1'
            exact Or.inr (EndData.K1 A₀ h1' hp h2')
          · exact Or.inr h2'
        · rintro p (⟨h1, h2⟩ | h)
          · exact ⟨⟨Or.inl h2, Or.inl h2⟩, h1⟩
          · exact ⟨⟨Or.inr (st0 h), Or.inr (Or.inr h)⟩, Cu (st0 h)⟩
      rw [e]
      exact stem_union E₀ A₀
    · exact EndData.join_end A₀ hq₀ h1h (by
        have := flip q₁
        linarith)
  have step1' : JoinedIn (halfᶜ ∪ C ∪ E₀.closings1)ᶜ q₀ q₁ := by
    refine step1.mono (compl_subset_compl.2 ?_)
    exact union_subset subset_union_left
      (subset_union_right.trans (union_subset_union_right _ (subset_union_left.trans subset_union_right)))
  have step2 : JoinedIn ((halfᶜ ∪ C ∪ E₀.closings1) ∪ (halfᶜ ∪ (E₁.closings1 ∪ E₁.stems θ₁)))ᶜ q₀ q₁ := by
    refine N11_4Path.half_janiszewski ((hh.union Cc).union E₀.isClosed_closings1)
      (hh.union (E₁.isClosed_closings1.union (EndData.isClosed_stems A₁)))
      (subset_union_left.trans subset_union_left) subset_union_left ?_ step1' ?_
    · have e : (halfᶜ ∪ C ∪ E₀.closings1) ∩ (halfᶜ ∪ (E₁.closings1 ∪ E₁.stems θ₁))
          ∩ N11_4Path.upper = N11_4Path.upper ∩ halfᶜ ∪ E₁.stems θ₁ := by
        refine Subset.antisymm ?_ ?_
        · rintro p ⟨⟨h1, h2⟩, h3⟩
          by_cases hp : p ∈ half
          swap
          · exact Or.inl ⟨h3, hp⟩
          have h2' := h2.resolve_left fun k => k hp
          rcases h2' with h2' | h2'
          swap
          · exact Or.inr h2'
          rcases h1 with (h1 | h1) | h1
          · exact absurd hp h1
          · obtain ⟨t, h1⟩ := mem_iUnion.1 h1
            rw [← hcc] at h1
            exact Or.inr (EndData.K1 A₁ h1 hp h2')
          · have a := (mem_near_iff _ _ hp).1 (E₀.closings1_near h1)
            have b := (mem_near_iff _ _ hp).1 (E₁.closings1_near h2')
            have := flip p
            rw [← hL] at b
            linarith
        · rintro p (⟨h1, h2⟩ | h)
          · exact ⟨⟨Or.inl (Or.inl h2), Or.inl h2⟩, h1⟩
          · exact ⟨⟨Or.inl (Or.inr (st1 h)), Or.inr (Or.inr h)⟩, Cu (st1 h)⟩
      rw [e]
      exact stem_union E₁ A₁
    · refine (EndData.join_end A₁ hq₁ h0h (by
        have := flip q₀
        rw [← hL]
        linarith)).symm
  refine step2.mono (compl_subset_compl.2 ?_)
  exact union_subset subset_union_left
    ((subset_union_left.trans subset_union_right).trans subset_union_right)

end Meets
/-! ### The fields of `Room` on the trimmed records -/

namespace Meets

variable {J₀ J₁ : Junction} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {S : Set MidRec}
  {x₀ x : MidChord}

/-- A trimmed flank is cut at the cut of each end. -/
theorem trim_cut (J₀ J₁ : Junction) {J : Junction} (hJ : J.OK) (x : MidChord) (t : Side) {D H : ℝ}
    (hc : halfChord (x.c t)) (hsi : (x.c t).Simple) (f : J.flankOK (J.flank .redraw t) t D H (x.c t))
    (hcut : cutOf J .redraw t D
      = (fun e => if e = J₀.e then cutOf J₀ .redraw t x.D₀ else cutOf J₁ .redraw t x.D₁) J.e)
    (P : Piece) (hfk : J.flank .redraw t = some P) :
    cutPoint J.e ((trim J₀ J₁ .redraw x).2.1 t) = ((x.c t).cutTo J.e (cutOf J .redraw t D)).finish := by
  have hf := f
  rw [hfk] at hf
  obtain ⟨hPB, -⟩ := flank_facts hJ hfk
  obtain ⟨θ, y, hθ, -, -⟩ := used_cut hPB hc hsi hf.1
  have e : cutOf J .redraw t D = P.X.gate J.e (D + P.off) := by
    unfold cutOf
    rw [hfk]
  have hZ : IsClosed (cutOf J .redraw t D) := e ▸ isClosed_gate hPB _ _
  have hne : ((x.c t).trace ∩ cutOf J .redraw t D).Nonempty := by
    have htr : (J.e.outward (x.c t)).trace = (x.c t).trace := by
      unfold End.outward
      split
      · rfl
      · exact N14_1.trace_rev_eq _
    refine ⟨(J.e.outward (x.c t)).run θ, ?_, e ▸ hθ.hit⟩
    rw [← htr]
    exact ⟨θ, Ioo_subset_Icc_self hθ.mem, rfl⟩
  have h1 := finish_cutTo J.e hZ hne
  change cutPoint J.e ((x.c t).betweenCuts fun e => if e = J₀.e then cutOf J₀ .redraw t x.D₀
    else cutOf J₁ .redraw t x.D₁) = _
  rw [hcut] at h1 ⊢
  exact cutPoint_betweenCuts J.e (x.c t) _ h1.2

def end₀ (st : Choice.Setting J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W S x₀)
    (hx : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) : EndData J₀ where
  ok := st.ends.ok₀
  c₀ := x₀.c
  c := x.c
  d := (trim J₀ J₁ .redraw x).2.1
  D₀ := x₀.D₀
  D := x.D₀
  H₀ := x₀.height₀ J₀ .redraw
  chord₀ := st.simple
  ok₀ := st.base.flanks₀
  chord := hs
  okc := hx.flanks₀
  cut := fun t P h => trim_cut J₀ J₁ st.ends.ok₀ x t (hs t).1 (hs t).2 (hx.flanks₀ t) (by simp) P h
  room := st.room₀

def end₁ (st : Choice.Setting J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W S x₀)
    (hx : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) : EndData J₁ where
  ok := st.ends.ok₁
  c₀ := x₀.c
  c := x.c
  d := (trim J₀ J₁ .redraw x).2.1
  D₀ := x₀.D₁
  D := x.D₁
  H₀ := x₀.height₁ J₁ .redraw
  chord₀ := st.simple
  ok₀ := st.base.flanks₁
  chord := hs
  okc := hx.flanks₁
  cut := fun t P h => trim_cut J₀ J₁ st.ends.ok₁ x t (hs t).1 (hs t).2 (hx.flanks₁ t)
    (by simp [Ne.symm st.ends.other]) P h
  room := st.room₁

theorem ends_sum (st : Choice.Setting J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W S x₀)
    (hx : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) : 38 * J₀.L ≤ x.D₀ + x.D₁ := by
  have h := hx.apart
  unfold MidChord.height₀ MidChord.height₁ at h
  rw [box_off, box_off] at h
  obtain ⟨-, -, a, b⟩ := nums st.ends.ok₀
  obtain ⟨-, -, c, d⟩ := nums st.ends.ok₁
  have e := st.ends.scale
  linarith

theorem ends_flip (st : Choice.Setting J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W S x₀) (p : Sph) :
    J₁.e.sign * level p = -(J₀.e.sign * level p) := by
  rw [sign_other st.ends.other, neg_mul]

/-- The mid box of the first end misses every flank with its closings. -/
theorem flank_box₀ (st : Choice.Setting J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W S x₀)
    (hx : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (t : Side) {p : Sph}
    (hp : p ∈ flankSet J₀ J₁ .redraw x₀ (trim J₀ J₁ .redraw x) t) (hb : p ∈ mbox J₀ x.D₀) : False := by
  obtain ⟨h0h, h0lo, h0hi⟩ := mbox_mem st.ends.ok₀ hb
  rcases hp with (hp | hp) | hp
  · exact (end₀ st hx hs).mbox_off hb t (trim_flank_subset t hp)
  · exact (end₀ st hx hs).mbox_closing hb t hp
  · have a := (mem_near_iff _ _ h0h).1 ((end₁ st hx hs).closing_near t hp)
    change x.D₁ - 5 * J₁.L < J₁.e.sign * level p at a
    have f := ends_flip st p
    have := ends_sum st hx
    have := st.ends.scale
    have := st.ends.ok₀.pos
    linarith

theorem flank_box₁ (st : Choice.Setting J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W S x₀)
    (hx : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (t : Side) {p : Sph}
    (hp : p ∈ flankSet J₀ J₁ .redraw x₀ (trim J₀ J₁ .redraw x) t) (hb : p ∈ mbox J₁ x.D₁) : False := by
  obtain ⟨h1h, h1lo, h1hi⟩ := mbox_mem st.ends.ok₁ hb
  rcases hp with (hp | hp) | hp
  · exact (end₁ st hx hs).mbox_off hb t (trim_flank_subset t hp)
  swap
  · exact (end₁ st hx hs).mbox_closing hb t hp
  · have a := (mem_near_iff _ _ h1h).1 ((end₀ st hx hs).closing_near t hp)
    change x.D₀ - 5 * J₀.L < J₀.e.sign * level p at a
    have f := ends_flip st p
    have := ends_sum st hx
    have := st.ends.scale
    have := st.ends.ok₀.pos
    linarith

/-- The base point is in the mid box of the other end. -/
theorem base_mem (st : Choice.Setting J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W S x₀) :
    ∃ b ∈ mbox J₁ x.D₁, dilation (Real.exp (midS J₁ .redraw (trim J₀ J₁ .redraw x))) b
      = pt (midBasePoint J₁ .redraw) := by
  obtain ⟨hbox, hB, -⟩ := mbox_facts st.ends.ok₁
  have h1 : (1 : ℂ) ∈ EndBox.frame := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have h1a : (J₁.box .redraw).F.box.F 1 ∈ (J₁.box .redraw).F.box.area := mem_image_of_mem _ h1
  have hF : (J₁.box .redraw).F.box.F 1 ∈ half := by
    rw [hbox]
    exact hB.2.2 (mem_image_of_mem _ h1)
  refine ⟨_, ⟨_, h1a, rfl⟩, ?_⟩
  show dilation (Real.exp (-(J₁.e.sign * (x.D₁ + (J₁.box .redraw).off))))
    (dilation (Real.exp (J₁.e.sign * (x.D₁ + (J₁.box .redraw).off))) _) = _
  rw [dil_cancel']
  unfold midBasePoint
  obtain ⟨w, -, e⟩ := hF
  rw [← e]
  rfl

/-- The box as it is seen is the mid box of the first end, moved. -/
theorem seen_box (p : Sph) :
    dilation (Real.exp (midT J₀ J₁ .redraw (trim J₀ J₁ .redraw x))) p
      = dilation (Real.exp (midS J₁ .redraw (trim J₀ J₁ .redraw x)))
          (dilation (Real.exp (J₀.e.sign * (x.D₀ + (J₀.box .redraw).off))) p) := by
  rw [dil_add, add_comm]
  rfl

end Meets

namespace Choice

open Meets

/-- **`Room.boxOff` on the trimmed records.** -/
theorem roomBoxOff : Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ x₀ =>
    ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      ∀ t, Disjoint (seenFlank J₀ J₁ x₀ (trim J₀ J₁ .redraw x) t)
        (seenBox J₀ J₁ (trim J₀ J₁ .redraw x)) := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st _ _ _ x hx hs t
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
  rw [seen_box] at e
  refine flank_box₀ st hx hs t hp ?_
  rw [← dil_inj _ e]
  exact ⟨q, hq, rfl⟩

/-- **`Room.baseFlank` on the trimmed records.** -/
theorem roomBaseFlank : Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ x₀ =>
    ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      ∀ t, pt (midBasePoint J₁ .redraw) ∉ seenFlank J₀ J₁ x₀ (trim J₀ J₁ .redraw x) t := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st _ _ _ x hx hs t h
  obtain ⟨b, hb, eb⟩ := base_mem (x := x) st
  rw [← eb] at h
  obtain ⟨p, hp, e⟩ := h
  obtain rfl := dil_inj _ e
  exact flank_box₁ st hx hs t hp hb

/-- **`Room.baseBox` on the trimmed records.** -/
theorem roomBaseBox : Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ _ =>
    ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      pt (midBasePoint J₁ .redraw) ∉ seenBox J₀ J₁ (trim J₀ J₁ .redraw x) := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st _ _ _ x hx _ h
  obtain ⟨b, hb, eb⟩ := base_mem (x := x) st
  rw [← eb] at h
  obtain ⟨p, hp, e⟩ := h
  rw [seen_box] at e
  have hb0 : b ∈ mbox J₀ x.D₀ := by
    rw [← dil_inj _ e]
    exact ⟨p, hp, rfl⟩
  have a := (mbox_mem st.ends.ok₀ hb0).2.1
  have c := (mbox_mem st.ends.ok₁ hb).2.1
  have f := ends_flip st b
  have := ends_sum st hx
  have := st.ends.scale
  have := st.ends.ok₀.pos
  linarith

/-- **`Room.baseNear` on the trimmed records.** -/
theorem roomBaseNear : Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ _ =>
    ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      pt (midBasePoint J₁ .redraw) ∉
        dilation (Real.exp (midT J₀ J₁ .redraw (trim J₀ J₁ .redraw x))) ''
          J₀.e.near (-(5 * J₀.L)) := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st _ _ _ x hx _ h
  obtain ⟨b, hb, eb⟩ := base_mem (x := x) st
  rw [← eb] at h
  obtain ⟨p, hp, e⟩ := h
  rw [seen_box] at e
  have hbn : b ∈ J₀.e.near (-(5 * J₀.L) + (x.D₀ + (J₀.box .redraw).off)) := by
    rw [← dil_inj _ e]
    exact (near_dil _ _ _ _).2 hp
  obtain ⟨hbh, c, -⟩ := mbox_mem st.ends.ok₁ hb
  have a := (mem_near_iff _ _ hbh).1 hbn
  rw [box_off] at a
  have f := ends_flip st b
  have := ends_sum st hx
  have := st.ends.scale
  obtain ⟨hL, ha, -, -⟩ := nums st.ends.ok₀
  linarith

/-- **`Room.meetsBox` on the trimmed records.** -/
theorem roomMeetsBox : Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ x₀ =>
    ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      (seenBox J₀ J₁ (trim J₀ J₁ .redraw x) ∩ bare J₀ J₁ x₀ (trim J₀ J₁ .redraw x)).Nonempty := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st _ _ _ x hx hs
  set E₀ := end₀ st hx hs with hE₀
  set E₁ := end₁ st hx hs with hE₁
  have sum := ends_sum st hx
  have scale := st.ends.scale
  have hL := st.ends.ok₀.pos
  set C : Set Sph := ⋃ t, (x.c t).trace with hC
  -- a point of each box in the region of the chord
  have meet : ∀ (e : End) (h : ℝ) (A : Set Sph),
      ((zoomData e h x.d).region ∩ A).Nonempty →
        ∃ q, q ∈ x.d.region ∧ q ∈ dilation (Real.exp (e.sign * h)) '' A := by
    rintro e h A ⟨w, ⟨y, hy, rfl⟩, hw⟩
    refine ⟨x.d.f y, ⟨y, hy, rfl⟩, _, hw, ?_⟩
    exact dil_cancel _ _
  obtain ⟨q₀, hr₀, hq₀⟩ := meet _ _ _ hx.meets₀
  obtain ⟨q₁, hr₁, hq₁⟩ := meet _ _ _ hx.meets₁
  change q₀ ∈ mbox J₀ E₀.D at hq₀
  change q₁ ∈ mbox J₁ E₁.D at hq₁
  -- the region of the chord joins them off the flanks
  have jA : JoinedIn (halfᶜ ∪ C)ᶜ q₀ q₁ := by
    obtain ⟨z, -, er⟩ := hx.region
    set U : Set Sph := half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace) with hU
    have Uo : IsOpen U := N1_1.isOpen_half.sdiff
      ((isClosed_iUnion_of_finite fun t => (isCompact_trace (x.c t)).isClosed).union
        (isCompact_trace x.P).isClosed)
    set V : Set ℂ := pt ⁻¹' x.d.region with hV
    have regU : x.d.region ⊆ U := er ▸ connectedComponentIn_subset _ _
    have im : pt '' V = x.d.region := by
      refine Subset.antisymm (image_preimage_subset _ _) fun p hp => ?_
      obtain ⟨w, -, rfl⟩ := (regU hp).1
      exact ⟨w, hp, rfl⟩
    have Vo : IsOpen V := by
      refine Metric.isOpen_iff.2 fun v hv => ?_
      have Uv : IsOpen (pt ⁻¹' U) := Uo.preimage OnePoint.continuous_coe
      obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 Uv v (regU hv)
      refine ⟨ε, ε0, fun w hw => ?_⟩
      have pc : IsPreconnected (pt '' ball v ε) :=
        (convex_ball v ε).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
      have sub := pc.subset_connectedComponentIn (x := pt v)
        (mem_image_of_mem _ (mem_ball_self ε0)) (image_subset_iff.2 hε)
      have hv' : pt v ∈ connectedComponentIn U z := er ▸ hv
      rw [← connectedComponentIn_eq hv', ← er] at sub
      exact sub (mem_image_of_mem _ hw)
    have Vc : IsPreconnected V := by
      refine (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 ?_
      show IsPreconnected (pt '' V)
      rw [im, er]
      exact isPreconnected_connectedComponentIn
    obtain ⟨a₀, ha₀, e₀⟩ : q₀ ∈ pt '' V := im.symm ▸ hr₀
    obtain ⟨a₁, ha₁, e₁⟩ : q₁ ∈ pt '' V := im.symm ▸ hr₁
    have Vp : IsPathConnected V := Vo.isConnected_iff_isPathConnected.1 ⟨⟨a₀, ha₀⟩, Vc⟩
    have j := (Vp.joinedIn a₀ ha₀ a₁ ha₁).map OnePoint.continuous_coe.continuousOn
    change JoinedIn (pt '' V) (pt a₀) (pt a₁) at j
    rw [e₀, e₁, im] at j
    refine j.mono fun p hp => ?_
    have := regU hp
    rintro (k | k)
    · exact k this.1
    · exact this.2 (Or.inl k)
  have big := meets_two E₀ E₁ (sign_other st.ends.other) scale rfl sum hq₀ hq₁ jA
  set F : Set Sph := (halfᶜ ∪ C ∪ E₀.closings1 ∪ E₁.closings1)ᶜ with hF
  obtain ⟨b, hb, eb⟩ := base_mem (x := x) st
  have box₁ : mbox J₁ x.D₁ ⊆ F := by
    rintro p hp (((k | k) | k) | k)
    · exact k (mbox_mem st.ends.ok₁ hp).1
    · obtain ⟨t, k⟩ := mem_iUnion.1 k
      exact E₁.mbox_off hp t k
    · obtain ⟨hph, hlo, -⟩ := mbox_mem st.ends.ok₁ hp
      have a := (mem_near_iff _ _ hph).1 (E₀.closings1_near k)
      change x.D₀ - 5 * J₀.L < J₀.e.sign * level p at a
      have f := ends_flip st p
      linarith
    · obtain ⟨t, k⟩ := mem_iUnion.1 k
      exact E₁.mbox_closing hp t k
  have path : JoinedIn F b q₀ := ((mbox_joined st.ends.ok₁ hb hq₁).mono box₁).trans big.symm
  set s := midS J₁ .redraw (trim J₀ J₁ .redraw x) with hs'
  have path' : JoinedIn (halfᶜ ∪ ⋃ t, seenFlank J₀ J₁ x₀ (trim J₀ J₁ .redraw x) t)ᶜ
      (dilation (Real.exp s) b) (dilation (Real.exp s) q₀) := by
    refine (path.map (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn).mono ?_
    rintro _ ⟨w, hw, rfl⟩ (k | k)
    · exact hw (Or.inl (Or.inl (Or.inl fun h => k ((Meets.dil_half _).2 h))))
    obtain ⟨t, p, hp, e⟩ := mem_iUnion.1 k
    obtain rfl := dil_inj _ e
    rcases hp with (hp | hp) | hp
    · exact hw (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨t, trim_flank_subset t hp⟩))))
    · exact hw (Or.inl (Or.inr (mem_iUnion.2 ⟨t, hp⟩)))
    · exact hw (Or.inr (mem_iUnion.2 ⟨t, hp⟩))
  refine ⟨dilation (Real.exp s) q₀, ?_, ?_⟩
  · obtain ⟨p, hp, e⟩ := hq₀
    refine ⟨p, hp, ?_⟩
    rw [seen_box, ← e]
    rfl
  show _ ∈ connectedComponentIn _ (pt (midBasePoint J₁ .redraw))
  rw [← eb]
  exact (isPreconnected_range path'.somePath.continuous).subset_connectedComponentIn
    ⟨0, path'.somePath.source⟩ (range_subset_iff.2 path'.somePath_mem) ⟨1, path'.somePath.target⟩

end Choice

end IGBlueprint.Lib.N11_4
