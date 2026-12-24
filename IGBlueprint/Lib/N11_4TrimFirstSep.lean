import IGBlueprint.Lib.N11_4TrimFirstTop
import IGBlueprint.Lib.N11_4TrimCommonChart
import IGBlueprint.Lib.N11_4TrimRegion
import IGBlueprint.Lib.N11_4TrimHang
import IGBlueprint.Lib.N11_4Stop
import IGBlueprint.Lib.N11_4CupMass
import IGBlueprint.Lib.N17_1FinCut
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N11_4CardMRestore
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N11_4GateMarkov

/-!
# The first part off a cap at the other end (node 11.4)

What is behind the cuts lies in the cap `closure (near (D₁ - 9/2 L))`, the path so far does not
reach the cap `closure (near (D₁ - 8 L))`, a flank which enters the first cap is joined to the other
end inside the second, and hence the part of the first part off the second cap lies in the part cut
off by the first cap.
-/

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Complex Metric
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-! ## Levels near an end -/

theorem isOpen_half' : IsOpen half :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_im)

theorem near_anti' (e : End) {d d' : ℝ} (h : d ≤ d') : e.near d' ⊆ e.near d := by
  intro z hz
  rcases hz with h0 | ⟨hp, hl⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hp, lt_of_lt_of_le hl (by linarith)⟩

theorem dil_near (e : End) (m d : ℝ) {z : Sph} (hz : z ∈ e.near d) :
    dilation (Real.exp (e.sign * m)) z ∈ e.near (d + m) := by
  have hr := Real.exp_pos (e.sign * m)
  have hlog : ∀ w : ℂ, w ≠ 0 →
      Real.log ‖((Real.exp (e.sign * m) : ℝ) : ℂ) * w‖ = e.sign * m + Real.log ‖w‖ := by
    intro w hw
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Real.log_mul hr.ne' (norm_ne_zero_iff.2 hw), Real.log_exp]
  induction z using OnePoint.rec with
  | infty =>
    have : dilation (Real.exp (e.sign * m)) (OnePoint.infty : Sph) = OnePoint.infty := rfl
    rw [this]
    cases e
    · rcases (show low (-d) (pole : Sph) from hz) with h | ⟨h, -⟩
      · exact absurd h (OnePoint.infty_ne_coe _)
      · exact absurd rfl h
    · show low (-(d + m)) (exchange pole)
      have : exchange pole = pt 0 := by
        show dilation (-1) (pt 0) = pt 0
        show pt (((-1 : ℝ) : ℂ) * 0) = pt 0
        rw [mul_zero]
      rw [this]; exact Or.inl rfl
  | coe w =>
    have hdz : dilation (Real.exp (e.sign * m)) (pt w) = pt (((Real.exp (e.sign * m) : ℝ) : ℂ) * w) :=
      rfl
    change dilation (Real.exp (e.sign * m)) (pt w) ∈ e.near (d + m)
    change pt w ∈ e.near d at hz
    rw [hdz]
    by_cases hw : w = 0
    · subst hw
      rw [mul_zero]
      cases e
      · exact Or.inl rfl
      · have h : exchange (pt 0) = pole := by
          show dilation (-1) (invert (pt 0)) = pole
          have h' : invert (pt 0) = pole := if_pos rfl
          rw [h']; rfl
        change low (-d) (exchange (pt 0)) at hz
        rw [h] at hz
        rcases hz with k | ⟨k, -⟩
        · exact absurd k (OnePoint.infty_ne_coe _)
        · exact absurd rfl k
    have hw' : ((Real.exp (e.sign * m) : ℝ) : ℂ) * w ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') hw
    cases e
    · change low (-d) (pt w) at hz
      show low (-(d + m)) (pt _)
      rcases hz with h | ⟨-, hl⟩
      · exact absurd (OnePoint.coe_injective h) hw
      refine Or.inr ⟨OnePoint.coe_ne_infty _, ?_⟩
      have hl' : Real.log ‖w‖ < -d := hl
      show Real.log ‖((Real.exp (End.bottom.sign * m) : ℝ) : ℂ) * w‖ < -(d + m)
      rw [hlog w hw]
      show (-1) * m + Real.log ‖w‖ < -(d + m)
      linarith
    · have hex : ∀ v : ℂ, v ≠ 0 → exchange (pt v) = pt (-v⁻¹) := by
        intro v hv
        have h1 : invert (pt v) = pt v⁻¹ := if_neg hv
        show dilation (-1) (invert (pt v)) = _
        rw [h1]
        show pt (((-1 : ℝ) : ℂ) * v⁻¹) = _
        push_cast; ring_nf
      have hlv : ∀ v : ℂ, Real.log ‖-v⁻¹‖ = -Real.log ‖v‖ := fun v => by
        rw [norm_neg, norm_inv, Real.log_inv]
      change low (-d) (exchange (pt w)) at hz
      show low (-(d + m)) (exchange (pt _))
      rw [hex w hw] at hz
      rw [hex _ hw']
      rcases hz with h | ⟨-, hl⟩
      · exact absurd (OnePoint.coe_injective h) (neg_ne_zero.2 (inv_ne_zero hw))
      refine Or.inr ⟨OnePoint.coe_ne_infty _, ?_⟩
      have hl' : Real.log ‖-w⁻¹‖ < -d := hl
      show Real.log ‖-(((Real.exp (End.top.sign * m) : ℝ) : ℂ) * w)⁻¹‖ < -(d + m)
      rw [hlv, hlog w hw]
      rw [hlv] at hl'
      show -((1 : ℝ) * m + Real.log ‖w‖) < -(d + m)
      linarith

theorem dil_closure_near (e : End) (m d : ℝ) :
    dilation (Real.exp (e.sign * m)) '' closure (e.near d) ⊆ closure (e.near (d + m)) :=
  (image_closure_subset_closure_image (N17_2Rev.continuous_dilation (Real.exp_pos _))).trans
    (closure_mono (image_subset_iff.2 fun _ hz => dil_near e m d hz))

theorem mem_closure_near' (e : End) {d : ℝ} {z : Sph} (hz : z ∈ half) (h : d ≤ e.sign * level z) :
    z ∈ closure (e.near d) := by
  obtain ⟨w, hw, rfl⟩ := hz
  have hlim : Tendsto (fun n : ℕ => dilation (Real.exp (e.sign * (1 / ((n : ℝ) + 1)))) (pt w))
      atTop (𝓝 (pt w)) := by
    have h1 : Tendsto (fun n : ℕ => ((Real.exp (e.sign * (1 / ((n : ℝ) + 1))) : ℝ) : ℂ) * w) atTop
        (𝓝 (((Real.exp (e.sign * 0) : ℝ) : ℂ) * w)) := by
      refine Tendsto.mul ((Complex.continuous_ofReal.tendsto _).comp
        ((Real.continuous_exp.tendsto _).comp ?_)) tendsto_const_nhds
      exact tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    rw [mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul] at h1
    exact (OnePoint.continuous_coe.tendsto w).comp h1
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  have hzh : pt w ∈ half := ⟨w, hw, rfl⟩
  refine (mem_near_iff e _ ((dilation_exp_mem_half _ _).2 hzh)).2 ?_
  rw [depth_dil e _ hzh]
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem le_depth_of_mem_closure (e : End) {d : ℝ} {p : Sph} (hp : p ∈ half)
    (h : p ∈ closure (e.near d)) : d ≤ e.sign * level p :=
  le_of_not_gt fun k => notMem_closure_near e hp k h

theorem closure_near_sub (e : End) {d d' : ℝ} (h : d' < d) : closure (e.near d) ⊆ e.near d' := by
  have key : ∀ (f : Sph → ℝ) (p : Sph), True := fun _ _ => trivial
  intro p hp
  have hturn : Continuous e.turn := continuous_turn e
  have h1 : e.turn p ∈ closure (e.turn '' e.near d) :=
    image_closure_subset_closure_image hturn ⟨p, hp, rfl⟩
  have h2 : e.turn '' e.near d ⊆ pt '' closedBall 0 (Real.exp (-d)) := by
    rintro _ ⟨z, hz, rfl⟩
    change low (-d) (e.turn z) at hz
    rcases hz with h0 | ⟨hpole, hl⟩
    · exact ⟨0, mem_closedBall_self (Real.exp_pos _).le, h0.symm⟩
    · revert hpole hl
      generalize e.turn z = q
      intro hpole hl
      induction q using OnePoint.rec with
      | infty => exact absurd rfl hpole
      | coe v =>
        refine ⟨v, ?_, rfl⟩
        rw [mem_closedBall_zero_iff]
        by_cases hv : v = 0
        · rw [hv, norm_zero]; exact (Real.exp_pos _).le
        have : Real.log ‖v‖ < -d := hl
        exact ((Real.log_lt_iff_lt_exp (norm_pos_iff.2 hv)).1 this).le
  have h3 : e.turn p ∈ pt '' closedBall 0 (Real.exp (-d)) :=
    (((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.closure_subset_iff.2 h2) h1
  obtain ⟨v, hv, hvp⟩ := h3
  change low (-d') (e.turn p)
  rw [← hvp]
  by_cases h0 : v = 0
  · exact Or.inl (by rw [h0])
  refine Or.inr ⟨OnePoint.coe_ne_infty _, ?_⟩
  change Real.log ‖v‖ < -d'
  have := (Real.log_le_log (norm_pos_iff.2 h0) (mem_closedBall_zero_iff.1 hv))
  rw [Real.log_exp] at this
  linarith

theorem half_off_cap (e : End) (d : ℝ) : IsPreconnected (half \ closure (e.near d)) := by
  have h : half \ closure (e.near d) =
      (fun p : ℝ × ℝ => pt ((Real.exp (e.sign * p.1) : ℂ) * Complex.exp (p.2 * I))) ''
        (Iio d ×ˢ Ioo 0 Real.pi) := by
    have hss : e.sign * e.sign = 1 := by cases e <;> norm_num [End.sign]
    have hval : ∀ s θ : ℝ, θ ∈ Ioo 0 Real.pi →
        pt ((Real.exp (e.sign * s) : ℂ) * Complex.exp (θ * I)) ∈ half ∧
          e.sign * level (pt ((Real.exp (e.sign * s) : ℂ) * Complex.exp (θ * I))) = s := by
      intro s θ hθ
      refine ⟨⟨_, ?_, rfl⟩, ?_⟩
      · show 0 < ((Real.exp (e.sign * s) : ℂ) * Complex.exp (θ * I)).im
        rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_mem_Ioo hθ)
      · show e.sign * Real.log ‖(Real.exp (e.sign * s) : ℂ) * Complex.exp (θ * I)‖ = s
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          Complex.norm_exp_ofReal_mul_I, mul_one, Real.log_exp, ← mul_assoc, hss, one_mul]
    ext p
    constructor
    · rintro ⟨hp, hcap⟩
      have hlt : e.sign * level p < d :=
        lt_of_not_ge fun k => hcap (mem_closure_near' e hp k)
      obtain ⟨w, hw, rfl⟩ := hp
      have hw' : 0 < w.im := hw
      have hw0 : w ≠ 0 := fun k => by rw [k] at hw'; simp at hw'
      refine ⟨(e.sign * level (pt w), w.arg), ⟨hlt, ?_, ?_⟩, ?_⟩
      · exact lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hw'.le)
          (fun k => hw'.ne' (Complex.arg_eq_zero_iff.1 k.symm).2)
      · exact lt_of_le_of_ne (Complex.arg_le_pi w)
          (fun k => hw'.ne' (Complex.arg_eq_pi_iff.1 k).2)
      · show pt _ = pt w
        congr 1
        have : e.sign * (e.sign * level (pt w)) = Real.log ‖w‖ := by
          rw [← mul_assoc, hss, one_mul]; rfl
        rw [this, Real.exp_log (norm_pos_iff.2 hw0), Complex.norm_mul_exp_arg_mul_I]
    · rintro ⟨⟨s, θ⟩, ⟨hs, hθ⟩, rfl⟩
      obtain ⟨h1, h2⟩ := hval s θ hθ
      exact ⟨h1, notMem_closure_near e h1 (by rw [h2]; exact hs)⟩
  rw [h]
  refine (isPreconnected_Iio.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
  exact OnePoint.continuous_coe.comp (by fun_prop)

variable {J₀ J₁ J : Junction} {κ : Shape} {x : MidChord} {r₀ r₁ : Side → ℝ}
  {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

theorem box_off (hJ : J.OK) (κ : Shape) : 0 ≤ (J.box κ).off ∧ (J.box κ).off ≤ J.L := by
  have hL := hJ.pos.le
  have ha := hJ.small.1
  have hb := hJ.small.2.1
  have hm : 0 ≤ (J.midPiece).off ∧ (J.midPiece).off ≤ J.L := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hL, ?_⟩
    exact mul_le_of_le_one_left hL (by exact_mod_cast ha)
  have he : ∀ s, 0 ≤ (J.edgePiece s).off ∧ (J.edgePiece s).off ≤ J.L := fun s => by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hL, ?_⟩
    exact mul_le_of_le_one_left hL (by exact_mod_cast max_le ha hb)
  cases κ with
  | redraw => exact hm
  | free => exact hm
  | walk s => exact he s

theorem deep_ge (hJ : J.OK) (D : ℝ) : D ≤ J.deep D :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hJ.pos.le)

/-! ## What is behind the cuts lies in the cap -/

theorem hull_cap (hJ : J.OK) (κ : Shape) (D : ℝ) :
    hull J κ D ⊆ closure (J.e.near (D - 9 / 2 * J.L)) := by
  have hL := hJ.pos
  refine union_subset (closure_mono (near_anti' _ (by linarith))) (iUnion_subset fun t => ?_)
  unfold behind
  split
  · rename_i P hP
    obtain ⟨hB, hA, hbv, ⟨n, hT⟩, hoff, -⟩ := flank_facts hJ hP
    rw [image_union]
    refine union_subset ?_ ?_
    · rintro _ ⟨q, ⟨z, hz, rfl⟩, rfl⟩
      have hq : P.X.B.F z ∈ P.X.B.area := mem_image_of_mem _ hz.1
      have hqh : P.X.B.F z ∈ half := hB.2.2 hq
      have hd := (depth_box J.e hB hA hq).1
      refine mem_closure_near' _ ((dilation_exp_mem_half _ _).2 hqh) ?_
      rw [depth_dil J.e _ hqh]
      linarith
    · have hsub : closure (⋃ r ∈ {r | Way P.X J.e r}, r.trace) ⊆ closure (J.e.near (-(4 * J.L))) := by
        refine closure_minimal (iUnion₂_subset fun r hr q hq => ?_) isClosed_closure
        obtain ⟨i, hi, hqi⟩ := mem_patch hbv hr.2.2.2.1 hq
        exact subset_closure (hT.banks i hi ⟨hqi, hr.1 hq⟩)
      refine (image_mono hsub).trans ((dil_closure_near J.e _ _).trans
        (closure_mono (near_anti' _ (by linarith))))
  · exact fun p hp => closure_mono (near_anti' _ (by have := deep_ge hJ D; linarith)) hp.2

/-! ## The path so far does not reach the second cap -/

theorem path_depth (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ)
    (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) {q : Sph} (hq : q ∈ x.P.trace) (hqh : q ∈ half) :
    J₁.e.sign * level q < x.D₁ - 8 * J₁.L := by
  have hJ := E.ok₀
  obtain ⟨-, -, hbox, houter, hA, hv, hbv, -⟩ := box_facts hJ hκ₀
  obtain ⟨⟨n, -, hT⟩, -⟩ := box_facts hJ hκ₀
  have hE : (J₀.box κ).F.box.valid := hv.1
  have hsign : J₁.e.sign = -J₀.e.sign := by
    have h := E.other
    revert h
    cases J₀.e <;> cases J₁.e <;> intro h <;> first | exact absurd rfl h | norm_num [End.sign]
  set h₀ := x.height₀ J₀ κ with hh₀
  have key : h₀ - 4 * J₀.L < J₀.e.sign * level q := by
    rw [cross_subset_path hJ hκ₀ ok] at hq
    have step : ∀ p : Sph, dilation (Real.exp (J₀.e.sign * h₀)) p = q →
        -(4 * J₀.L) < J₀.e.sign * level p → h₀ - 4 * J₀.L < J₀.e.sign * level q := by
      intro p hp hd
      have hph : p ∈ half := (dilation_exp_mem_half _ _).1 (hp ▸ hqh)
      rw [← hp, depth_dil J₀.e _ hph]
      linarith
    rcases hq with ⟨p, hp, hpq⟩ | ⟨p, hp, hpq⟩
    · have hph : p ∈ half := (dilation_exp_mem_half _ _).1 (hpq ▸ hqh)
      have hfol := ok.front.2.2.2.1
      rw [← N14_1.trace_rev_eq] at hp
      rw [houter] at hfol
      obtain ⟨i, hi, hpi⟩ := mem_patch hbv hfol hp
      exact step p hpq ((mem_near_iff J₀.e _ hph).1 (hT.banks i hi ⟨hpi, subset_closure hph⟩))
    · have harea : p ∈ (J₀.box κ).F.box.area := by
        obtain ⟨z, hz, e⟩ := (cross_crosses hJ hκ₀ ok).2.2.2 hp
        exact ⟨z, hz.1.1, e⟩
      have hd := (depth_box J₀.e (B := (J₀.box κ).F.box) hE (L := J₀.L) (hbox ▸ hA) harea).1
      have hL := hJ.pos
      exact step p hpq (by linarith)
  have hap : 40 * J₀.L ≤ x.height₀ J₀ κ + x.height₁ J₁ κ := ok.apart
  have h1 : x.height₁ J₁ κ ≤ x.D₁ + J₁.L := add_le_add_right (box_off E.ok₁ κ).2 _
  have hsc := E.scale
  have hL := E.ok₁.pos
  have : J₁.e.sign * level q = -(J₀.e.sign * level q) := by rw [hsign]; ring
  rw [this, ← hsc]
  rw [← hsc] at h1 hL
  linarith

theorem path_off (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ)
    (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) {q : Sph} (hq : q ∈ x.P.trace) (hqh : q ∈ half) :
    q ∉ closure (J₁.e.near (x.D₁ - 8 * J₁.L)) :=
  notMem_closure_near _ hqh (path_depth E hκ₀ ok hq hqh)

/-! ## A flank which enters the first cap -/

theorem flank_staged (hJ : J.OK) {κ : Shape} {t : Side} {P : Piece} (h : J.flank κ t = some P) :
    ∀ c ∈ P.K, Staged J.e J.L c := by
  cases κ with
  | redraw =>
    change (if J.e.wallValue (J.p.wall t) ≠ 0 then some (J.edgePiece t) else none) = some P at h
    split_ifs at h with hw
    obtain rfl := Option.some.inj h
    exact fun c hc => ((hJ.central.edgeCompact J.h t hw).2 c hc).2.2.2.1
  | free => exact absurd h (by simp [Junction.flank])
  | walk s =>
    change (if t = s then none else some J.midPiece) = some P at h
    split_ifs at h with hw
    obtain rfl := Option.some.inj h
    exact fun c hc => ((hJ.central.midCompact J.i).2 c hc).2.2.2.2.1

theorem pole_off : (pole : Sph) ∉ half := by
  rintro ⟨w, -, h⟩
  exact OnePoint.coe_ne_infty w h

theorem zero_off : pt 0 ∉ half := by
  rintro ⟨w, hw, h⟩
  have : w = 0 := OnePoint.coe_injective h
  subst this
  exact lt_irrefl (0 : ℝ) (show (0 : ℝ) < 0 from hw)

theorem turn_pt0_off (e : End) : e.turn (pt 0) ∉ half := by
  cases e
  · exact zero_off
  · show dilation (-1) (invert (pt 0)) ∉ half
    have h : invert (pt 0) = pole := if_pos rfl
    rw [h]
    exact pole_off

theorem turn_pole_off (e : End) : e.turn pole ∉ half := by
  cases e
  · exact pole_off
  · have : exchange pole = pt 0 := by
      show dilation (-1) (pt 0) = pt 0
      show pt (((-1 : ℝ) : ℂ) * 0) = pt 0
      rw [mul_zero]
    show exchange pole ∉ half
    rw [this]
    exact zero_off

theorem turn_pt0_near (e : End) (d : ℝ) : e.turn (pt 0) ∈ e.near d :=
  Or.inl (turn_turn_zero e)

/-- In the coordinates of the label, the initial part of a flank up to a point which is not far
behind the box stays within `8 L`. -/
theorem staged_initial {X : ArcLabel} {K : Set Curve} {e : End} {L : ℝ} (hL : 0 < L)
    (hbv : X.broad.valid) (hBv : X.B.valid) {n : ℝ} (hT : Through X.broad e L n)
    (hK : ∀ c ∈ K, Staged e L c) {c' : Curve} (hu : Uses X e c')
    (hs : startIn K e (20 * L) (15 * L) (centralPart X e c'))
    {v : ℝ} (hv : v ∈ unitInterval) (hdeep : (e.outward c').run v ∈ e.near (-(6 * L))) :
    ∀ u ∈ Icc 0 v, (e.outward c').run u ∈ e.near (-(8 * L)) := by
  obtain ⟨hhc, hcs, huse⟩ := hu
  set a := e.outward c' with ha
  have hpass : X.B.passes a := huse.1
  have hfol : X.broad.follows (X.B.toV a).rev := huse.2.2
  obtain ⟨has, hrun0, hrun1⟩ := outward_facts hcs hhc e
  rw [← ha] at has hrun0 hrun1
  have atr : a.trace = c'.trace := by
    rw [ha]
    unfold End.outward
    split_ifs
    · rfl
    · exact N14_1.trace_rev_eq c'
  have ahalf : a.trace ⊆ closure half := atr ▸ hhc.2.2
  have vh : X.B.v ⊆ half := (line_area _).trans hBv.2.2
  have a1 : a.run 1 = e.turn pole := by rw [← hrun1, turn_turn_end]
  -- the central part, in the clock of `a`
  have hst := (stop_tip hBv hpass).2.2
  set τ := a.rev.firstTime X.B.v with hτ
  have τI : τ ∈ unitInterval := N4_1.firstTime_mem _ _
  set Y := a.rev.part 0 τ with hY
  have hCY : X.B.fromV a = Y.rev := hst.symm
  have has' : a.rev.Simple := N14_1.simple_rev has
  have arev0 : a.rev.run 0 = a.run 1 := by
    obtain ⟨ψ, hψ, -, hr⟩ := rev_clock has
    rw [hr 0 unitInterval.zero_mem, hψ.zero, sub_zero]
  have hτ0 : (0 : ℝ) ≠ τ := by
    intro h
    have h1 := (stop_tip hBv hpass).1
    rw [hCY] at h1
    have h2 : Y.rev.start ∈ Y.trace := by
      rw [← N14_1.trace_rev_eq Y]
      exact ⟨0, unitInterval.zero_mem, rfl⟩
    obtain ⟨s, hs1, hs2⟩ := h2
    rw [hY, N17_1Fin.part_run a.rev τI hs1, ← h, zero_mul, arev0, a1] at hs2
    rw [hY, ← h] at h1
    rw [← hs2] at h1
    exact turn_pole_off e (vh h1)
  obtain ⟨-, -, hYs, -⟩ := IGBlueprint.Lib.N11_4.part_run (d := a.rev) has' unitInterval.zero_mem τI hτ0
  rw [← hY] at hYs
  obtain ⟨ψ, hψ, -, hrY⟩ := rev_clock (a := Y) hYs
  obtain ⟨ψ', hψ', -, hra⟩ := rev_clock has
  set φ : ℝ → ℝ := fun s => 1 - ψ' (τ * (1 - ψ s)) with hφ
  have hin : ∀ s ∈ unitInterval, 1 - ψ s ∈ unitInterval := fun s hs' => by
    have := hψ.maps hs'
    exact ⟨sub_nonneg.2 this.2, sub_le_self _ this.1⟩
  have hmul : ∀ s ∈ unitInterval, τ * (1 - ψ s) ∈ unitInterval := fun s hs' =>
    ⟨mul_nonneg τI.1 (hin s hs').1, mul_le_one₀ τI.2 (hin s hs').1 (hin s hs').2⟩
  have τpos : 0 < τ := lt_of_le_of_ne τI.1 hτ0
  have crun : ∀ s ∈ unitInterval, (X.B.fromV a).run s = a.run (φ s) := by
    intro s hs'
    rw [hCY, hrY s hs', hY, N17_1Fin.part_run a.rev τI (hin s hs'), hra _ (hmul s hs')]
  have φmono : StrictMonoOn φ unitInterval := by
    intro s hs' s' hs'' h
    have h1 : τ * (1 - ψ s') < τ * (1 - ψ s) :=
      mul_lt_mul_of_pos_left (sub_lt_sub_left (hψ.mono hs' hs'' h) 1) τpos
    exact sub_lt_sub_left (hψ'.mono (hmul s' hs'') (hmul s hs') h1) 1
  have φcont : ContinuousOn φ unitInterval :=
    continuousOn_const.sub (hψ'.cont.comp (continuousOn_const.mul (continuousOn_const.sub hψ.cont))
      fun s hs' => hmul s hs')
  have φ1 : φ 1 = 1 := by simp [hφ, hψ.one, hψ'.zero]
  have φI : ∀ s ∈ unitInterval, φ s ∈ unitInterval := fun s hs' => by
    have := hψ'.maps (hmul s hs')
    exact ⟨sub_nonneg.2 this.2, sub_le_self _ this.1⟩
  have surj : ∀ u ∈ Icc (φ 0) 1, ∃ w ∈ unitInterval, φ w = u := by
    intro u hu'
    rw [← φ1] at hu'
    exact intermediate_value_Icc zero_le_one φcont hu'
  -- the head follows the broad tube
  have head : ∀ u ∈ unitInterval, u < φ 0 → a.run u ∈ e.near (-(8 * L)) := by
    intro u huI hlt
    have hmem : a.run u ∈ a.trace := ⟨u, huI, rfl⟩
    have hnot : a.run u ∉ (X.B.fromV a).trace := by
      rintro ⟨w, hw, h⟩
      rw [crun w hw] at h
      have := has (φI w hw) huI h
      exact absurd hlt (not_lt.2 (this ▸ φmono.monotoneOn unitInterval.zero_mem hw hw.1))
    have hV : a.run u ∈ (X.B.toV a).rev.trace := by
      rw [N14_1.trace_rev_eq]
      exact (toV_fromV_cover hBv a hmem).resolve_right hnot
    obtain ⟨i, hi, hpi⟩ := mem_patch hbv hfol hV
    exact near_anti' e (by linarith) (hT.banks i hi ⟨hpi, ahalf hmem⟩)
  intro u hu'
  have huI : u ∈ unitInterval := ⟨hu'.1, hu'.2.trans hv.2⟩
  by_cases hlt : u < φ 0
  · exact head u huI hlt
  have hul : φ 0 ≤ u := le_of_not_gt hlt
  obtain ⟨v', hv', hφv⟩ := surj v ⟨hul.trans hu'.2, hv.2⟩
  obtain ⟨w, hw, hφw⟩ := surj u ⟨hul, huI.2⟩
  have hwv : w ≤ v' := (φmono.le_iff_le hw hv').1 (by rw [hφw, hφv]; exact hu'.2)
  obtain ⟨t, ht, htK, -, haft⟩ := hs
  change (X.B.fromV a).part 0 t ∈ K at htK
  change ∀ s ∈ Icc t 1, (X.B.fromV a).run s ∉ e.near (-(15 * L)) at haft
  have hcv : (X.B.fromV a).run v' = a.run v := by rw [crun v' hv', hφv]
  have hv't : v' < t := by
    by_contra h
    refine haft v' ⟨le_of_not_gt h, hv'.2⟩ ?_
    rw [hcv]
    exact near_anti' e (by linarith) hdeep
  have t0 : 0 < t := lt_of_le_of_lt hv'.1 hv't
  have hwt : w / t ∈ unitInterval :=
    ⟨div_nonneg hw.1 t0.le, (div_le_one t0).2 (hwv.trans hv't.le)⟩
  have hvt : v' / t ∈ unitInterval := ⟨div_nonneg hv'.1 t0.le, (div_le_one t0).2 hv't.le⟩
  have hM : ∀ s ∈ unitInterval, ((X.B.fromV a).part 0 t).run s = (X.B.fromV a).run (t * s) :=
    fun s hs' => N17_1Fin.part_run _ ht hs'
  by_contra hfar
  have key := (hK _ htK).2 _ hwt _ hvt (div_le_div_of_nonneg_right hwv t0.le)
  refine key ?_ ?_
  · rw [hM _ hwt, mul_div_cancel₀ _ t0.ne', crun w hw, hφw]
    exact hfar
  · rw [hM _ hvt, mul_div_cancel₀ _ t0.ne', hcv]
    exact hdeep

theorem em_dm (s m : ℝ) (q : Sph) :
    dilation (Real.exp (s * m)) (dilation (Real.exp (s * -m)) q) = q := by
  rw [mul_neg, Real.exp_neg]
  exact N5_3Fin.dil_dil (Real.exp_pos _).ne' q

theorem dil_pt0_turn (e : End) (t : ℝ) : dilation t (e.turn (pt 0)) = e.turn (pt 0) := by
  have h0 : dilation t (pt 0) = pt 0 := by
    show pt ((t : ℂ) * 0) = pt 0
    rw [mul_zero]
  cases e
  · exact h0
  · have h : exchange (pt 0) = pole := by
      show dilation (-1) (invert (pt 0)) = pole
      have h' : invert (pt 0) = pole := if_pos rfl
      rw [h']; rfl
    show dilation t (exchange (pt 0)) = exchange (pt 0)
    rw [h]; rfl

/-- A flank which enters the first cap is joined to the other end inside the second. -/
theorem flank_cap (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hs : HalfFlanks x) (t : Side) {p : Sph} (hp : p ∈ (x.c t).trace) (hph : p ∈ half)
    (hcap : p ∈ closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L))) :
    p ∈ connectedComponentIn ((x.c t).trace ∩ closure (J₁.e.near (x.D₁ - 8 * J₁.L)))
      (J₁.e.turn (pt 0)) := by
  have hJ := E.ok₁
  have hL := hJ.pos
  have hd := le_depth_of_mem_closure J₁.e hph hcap
  have hfl := ok.flanks₁ t
  rcases hP : J₁.flank κ t with _ | P
  · rw [hP] at hfl
    change (x.c t).trace ∩ _ ⊆ _ at hfl
    exfalso
    have h1 : x.height₁ J₁ κ ≤ x.D₁ + J₁.L := add_le_add_right (box_off hJ κ).2 _
    have hmem : p ∈ J₁.e.near (x.height₁ J₁ κ - 20 * J₁.L) :=
      (mem_near_iff J₁.e _ hph).2 (by linarith)
    have hray := hfl ⟨hp, hmem⟩
    have hdis : Disjoint half (closure t.physicalRay) := by
      refine Disjoint.closure_right (disjoint_left.2 ?_) isOpen_half'
      rintro _ ⟨w, hw, rfl⟩ ⟨s, -, h⟩
      have e1 : (s : ℂ) = w := OnePoint.coe_injective h
      have h2 : (0 : ℝ) < w.im := hw
      rw [← e1, Complex.ofReal_im] at h2
      exact lt_irrefl _ h2
    exact disjoint_left.1 hdis hph hray
  · rw [hP] at hfl
    change Uses _ _ _ ∧ startIn _ _ _ _ _ at hfl
    obtain ⟨hB, hA, hbv, ⟨n, hT⟩, hoff, -⟩ := flank_facts hJ hP
    obtain ⟨hu, hst⟩ := hfl
    set e := J₁.e with he
    set m := x.D₁ + P.off with hm
    set Dm := dilation (Real.exp (e.sign * -m)) with hDm
    set Em := dilation (Real.exp (e.sign * m)) with hEm
    have hz : zoomEnd e m (x.c t) = (x.c t).map Dm := by
      show (x.c t).map (dilation (Real.exp (-(e.sign * m)))) = _
      rw [hDm, mul_neg]
    rw [hz] at hu hst
    set c' := (x.c t).map Dm with hc'
    have hDc : Continuous Dm := N17_2Rev.continuous_dilation (Real.exp_pos _)
    have hEc : Continuous Em := N17_2Rev.continuous_dilation (Real.exp_pos _)
    have atr : (e.outward c').trace = Dm '' (x.c t).trace := by
      have h1 : (e.outward c').trace = c'.trace := by
        unfold End.outward
        split_ifs
        · rfl
        · exact N14_1.trace_rev_eq c'
      rw [h1, hc']
      exact N30_2Trace.trace_map _ hDc
    set a := e.outward c' with ha
    have hpa : Dm p ∈ a.trace := by rw [atr]; exact mem_image_of_mem _ hp
    obtain ⟨v, hv, hav⟩ := hpa
    have hdeep : a.run v ∈ e.near (-(6 * J₁.L)) := by
      rw [hav]
      refine (mem_near_iff e _ ((dilation_exp_mem_half _ _).2 hph)).2 ?_
      rw [depth_dil e _ hph]
      have := (flank_facts hJ hP).2.2.2.2.2
      linarith
    have key := staged_initial hL hbv hB hT (flank_staged hJ hP) hu hst hv hdeep
    obtain ⟨-, hrun0, -⟩ := outward_facts hu.2.1 hu.1 e
    rw [← ha] at hrun0
    have a0 : a.run 0 = e.turn (pt 0) := by rw [← hrun0, turn_turn_end]
    have hEa0 : Em (a.run 0) = e.turn (pt 0) := by rw [a0]; exact dil_pt0_turn e _
    set C := Em '' (a.run '' Icc 0 v) with hC
    have hCpre : IsPreconnected C :=
      (isPreconnected_Icc.image _ (N17_2Window.continuous_run a).continuousOn).image _
        hEc.continuousOn
    have h0C : e.turn (pt 0) ∈ C := ⟨_, ⟨0, ⟨le_rfl, hv.1⟩, rfl⟩, hEa0⟩
    have hpC : p ∈ C := ⟨_, ⟨v, ⟨hv.1, le_rfl⟩, rfl⟩, by rw [hav, hEm, hDm, em_dm]⟩
    have hCsub : C ⊆ (x.c t).trace ∩ closure (e.near (x.D₁ - 8 * J₁.L)) := by
      rintro _ ⟨r, ⟨u, hu', rfl⟩, rfl⟩
      constructor
      · have : a.run u ∈ a.trace := ⟨u, ⟨hu'.1, hu'.2.trans hv.2⟩, rfl⟩
        rw [atr] at this
        obtain ⟨q, hq, h⟩ := this
        rw [← h, hEm, hDm, em_dm]
        exact hq
      · refine subset_closure (near_anti' e ?_ (dil_near e m _ (key u hu')))
        have := hoff
        linarith
    exact hCpre.subset_connectedComponentIn h0C hCsub hpC

/-! ## The rim of the region -/

/-- A component of a closed set is closed. -/
theorem isClosed_cc {X : Type*} [TopologicalSpace X] {F : Set X} (hF : IsClosed F) (x : X) :
    IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · exact isClosed_of_closure_subset
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx))
        (closure_minimal (connectedComponentIn_subset _ _) hF))
  · rw [connectedComponentIn_eq_empty hx]; exact isClosed_empty

/-- The boundary circle of the half plane, parametrized. -/
noncomputable def lineLoop (t : unitInterval) : Sph :=
  N7_4.cayley (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * I))

theorem continuous_lineLoop : Continuous lineLoop := by
  refine N7_4.continuousOn_cayley.comp_continuous (by fun_prop) fun t => ?_
  rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]

theorem range_lineLoop : range lineLoop = closure half \ half := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    set w := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * I) with hw
    have hn : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    refine ⟨N7_4.cayley_mapsTo_closure (mem_closedBall_zero_iff.2 hn.le), fun h => ?_⟩
    have := norm_diskOf_lt h
    change ‖diskOf (N7_4.cayley w)‖ < 1 at this
    rw [diskOf_cayley, hn] at this
    exact lt_irrefl _ this
  · rintro ⟨hp, hph⟩
    set w := diskOf p with hw
    have hn : ‖w‖ = 1 := le_antisymm (norm_diskOf_le hp) (one_le_norm_diskOf hp hph)
    have he : Complex.exp ((w.arg : ℂ) * I) = w := by
      have := Complex.norm_mul_exp_arg_mul_I w
      rwa [hn, Complex.ofReal_one, one_mul] at this
    have hpi := Real.pi_pos
    have h1 := Complex.neg_pi_lt_arg w
    have h2 := Complex.arg_le_pi w
    obtain ⟨s, hs, hse⟩ : ∃ s ∈ Icc (0 : ℝ) 1, Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * I) = w := by
      by_cases h : 0 ≤ w.arg
      · refine ⟨w.arg / (2 * Real.pi), ⟨div_nonneg h (by positivity),
          (div_le_one (by positivity)).2 (by linarith)⟩, ?_⟩
        rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0), he]
      · have h' := not_le.1 h
        refine ⟨(w.arg + 2 * Real.pi) / (2 * Real.pi), ⟨div_nonneg (by linarith) (by positivity),
          (div_le_one (by positivity)).2 (by linarith)⟩, ?_⟩
        rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
        push_cast
        rw [add_mul, Complex.exp_add, he, Complex.exp_two_pi_mul_I, mul_one]
    refine ⟨⟨s, hs⟩, ?_⟩
    show N7_4.cayley (Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * I)) = p
    rw [hse, hw, cayley_diskOf hp]

/-- The boundary values of the chart. -/
noncomputable def rim (d : ChordData) (t : unitInterval) : Sph := d.f (lineLoop t)

theorem lineLoop_mem (t : unitInterval) : lineLoop t ∈ closure half \ half :=
  range_lineLoop ▸ mem_range_self t

theorem continuous_rim {d : ChordData} (hd : d.good) : Continuous (rim d) := by
  have hc : ContinuousOn d.f (closure half) := hd.2.1.2
  exact hc.comp_continuous continuous_lineLoop fun t => (lineLoop_mem t).1

theorem rim_facts {d : ChordData} (hd : d.good) (hg : d.goal ∉ half) :
    range (rim d) ⊆ closure half ∧ Disjoint (range (rim d)) d.region ∧
      closure d.region ⊆ d.region ∪ range (rim d) ∧ range (rim d) ⊆ closure d.region ∧
      d.goal ∈ range (rim d) := by
  have hE := hd.2.1
  have hV : d.region ⊆ half := hd.2.2
  have himg : d.f '' half = d.region := hE.1.2.2.1.image_eq
  have hcl : d.f '' closure half ⊆ closure d.region := by
    rw [← himg]; exact hE.2.image_closure
  have hpole : (pole : Sph) ∈ closure half \ half := ⟨N17_2Chart.pole_mem, pole_off⟩
  have hgoal : d.goal ∈ range (rim d) := by
    obtain ⟨t, ht⟩ := range_lineLoop ▸ hpole
    exact ⟨t, congrArg d.f ht⟩
  have hbd : ∀ q ∈ closure half \ half, d.f q ∉ d.region := by
    intro q hq h
    by_cases hqp : q = pole
    · subst hqp
      exact hg (hV h)
    · exact IGBlueprint.Lib.N11_4Gate.boundary_off hd hq.1 hq.2 hqp h
  refine ⟨?_, disjoint_left.2 ?_, ?_, ?_, hgoal⟩
  · rintro _ ⟨t, rfl⟩
    exact closure_mono hV (hcl (mem_image_of_mem _ (lineLoop_mem t).1))
  · rintro _ ⟨t, rfl⟩ h
    exact hbd _ (lineLoop_mem t) h
  · have h2 : closure d.region ⊆ d.f '' closure half := by
      refine closure_minimal ?_ (isClosed_closure.isCompact.image_of_continuousOn hE.2).isClosed
      rw [← himg]; exact image_mono subset_closure
    intro p hp
    obtain ⟨q, hq, rfl⟩ := h2 hp
    by_cases h : q ∈ half
    · exact Or.inl (himg ▸ mem_image_of_mem _ h)
    · obtain ⟨t, ht⟩ := range_lineLoop ▸ (show q ∈ closure half \ half from ⟨hq, h⟩)
      exact Or.inr ⟨t, congrArg d.f ht⟩
  · rintro _ ⟨t, rfl⟩
    exact hcl (mem_image_of_mem _ (lineLoop_mem t).1)

/-! ## The part of the first part off the second cap -/

theorem transverse_compact : IsCompact transverse := by
  have : transverse = (fun s : ℝ => (s : ℂ) * I) '' Icc 0 1 := by
    ext z
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      exact ⟨z.im, h1, Complex.ext (by simp [h2]) (by simp)⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show |((s : ℂ) * I).re| < 4
        simp
      · show ((s : ℂ) * I).im ∈ Icc (0 : ℝ) 1
        simpa using hs
      · show ((s : ℂ) * I).re = 0
        simp
  rw [this]
  exact isCompact_Icc.image (by fun_prop)

variable {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph}

theorem capPart_sub_firstPart (E : MidChord.Ends J₀ J₁) :
    capPart J₀ J₁ κ phys x ⊆ firstPart J₀ J₁ κ phys x :=
  connectedComponentIn_mono _ (diff_subset_diff_right
    (union_subset_union_right _ (hull_cap E.ok₁ κ x.D₁)))

theorem firstPart_far (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ)
    (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (g : TrimGateAt J₀ J₁ κ phys W x)
    {v : Sph} (hv : v ∈ firstPart J₀ J₁ κ phys x)
    (hv8 : v ∉ closure (J₁.e.near (x.D₁ - 8 * J₁.L))) : v ∈ capPart J₀ J₁ κ phys x := by
  have hL := E.ok₁.pos
  set u := basePt J₀ J₁ κ phys x with hu0
  set G := ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse with hG
  set F := ⋃ t, (x.c t).trace with hF
  set P := x.P.trace with hP
  set K := closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L)) with hK
  set N := closure (J₁.e.near (x.D₁ - 8 * J₁.L)) with hN
  set o := J₁.e.turn (pt 0) with ho
  set T := ⋃ t, connectedComponentIn ((x.c t).trace ∩ N) o with hT
  have hcurve : ∀ c : Curve, IsCompact c.trace := fun c =>
    isCompact_Icc.image (N17_2Window.continuous_run c)
  have hFcl : IsClosed F := isClosed_iUnion_of_finite fun t => (hcurve _).isClosed
  have hPcl : IsClosed P := (hcurve _).isClosed
  have hGcl : IsClosed G := isClosed_iUnion_of_finite fun i =>
    (transverse_compact.image_of_continuousOn
      ((g.clear i).cont.mono fun _ hz => hz.1)).isClosed
  have hTcl : IsClosed T := isClosed_iUnion_of_finite fun t =>
    isClosed_cc ((hcurve _).isClosed.inter isClosed_closure) _
  have hKN : K ⊆ N := closure_mono (near_anti' _ (by linarith))
  have hKw : K ⊆ window J₁ x.D₁ := closure_near_sub _ (by linarith)
  have hNw : N ⊆ window J₁ x.D₁ := closure_near_sub _ (by linarith)
  have hTN : T ⊆ N := iUnion_subset fun t =>
    (connectedComponentIn_subset _ _).trans inter_subset_right
  have hGw : Disjoint G (window J₁ x.D₁) :=
    disjoint_iUnion_left.2 fun i => (g.away i).mono_left (image_mono fun _ hz => hz.1)
  have huF : u ∈ firstPart J₀ J₁ κ phys x := g.first 0
  have huw : u ∉ window J₁ x.D₁ := by
    refine disjoint_left.1 (g.away 0) ⟨⟨-2, 1 / 2⟩, ⟨?_, ?_⟩, rfl⟩
    · show |(-2 : ℝ)| < 4
      norm_num
    · show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1
      norm_num
  have hreg : IsPreconnected x.d.region ∧ x.d.region ⊆ half \ (F ∪ P) ∧ IsOpen x.d.region ∧
      closure x.d.region ∩ (half \ (F ∪ P)) ⊆ x.d.region := by
    obtain ⟨z, -, h⟩ := ok.region
    have hopen : IsOpen (half \ (F ∪ P)) := isOpen_half'.sdiff (hFcl.union hPcl)
    refine ⟨h ▸ isPreconnected_connectedComponentIn, h ▸ connectedComponentIn_subset _ _,
      h ▸ hopen.connectedComponentIn, ?_⟩
    rintro p ⟨hp, hpA⟩
    obtain ⟨q, hqp, hqR⟩ := mem_closure_iff.1 hp _ (hopen.connectedComponentIn (x := p))
      (mem_connectedComponentIn hpA)
    rw [h] at hqR ⊢
    rw [connectedComponentIn_eq hqR, ← connectedComponentIn_eq hqp]
    exact mem_connectedComponentIn hpA
  obtain ⟨hRpre, hRsub, hRopen, hRcl⟩ := hreg
  have hgoaloff : x.d.goal ∉ half := by
    rw [ok.goal]; exact turn_pt0_off _
  obtain ⟨hΓh, hΓR, hRΓ, hΓcl, hgoal⟩ := rim_facts ok.good hgoaloff
  set Γ := range (rim x.d) with hΓ
  have hΓpre : IsPreconnected Γ := by
    have := (isPreconnected_univ (α := unitInterval)).image _ (continuous_rim ok.good).continuousOn
    rwa [image_univ] at this
  have hΓclosed : IsClosed Γ := (isCompact_range (continuous_rim ok.good)).isClosed
  have hΓFP : ∀ p ∈ Γ, p ∈ half → p ∈ F ∪ P := by
    intro p hp hph
    by_contra h
    exact disjoint_left.1 hΓR hp (hRcl ⟨hΓcl hp, hph, h⟩)
  have hfirst : firstPart J₀ J₁ κ phys x ⊆ x.d.region \ (G ∪ hull J₁ κ x.D₁) :=
    connectedComponentIn_subset _ _
  have huR : u ∈ x.d.region := (hfirst huF).1
  have hvR : v ∈ x.d.region := (hfirst hv).1
  have huG : u ∉ G := fun h => (hfirst huF).2 (Or.inl h)
  have huh := (hRsub huR).1
  have huFP := (hRsub huR).2
  have huN : u ∉ N := fun h => huw (hNw h)
  -- the path so far and the flanks behind the caps
  have step1 : v ∈ connectedComponentIn (half \ ((K ∪ T) ∪ (F ∪ P))) u := by
    refine janis_half (isClosed_closure.union hTcl) (hFcl.union hPcl) ?_
      ⟨huh, fun h => h.elim (fun k => huN (k.elim (fun a => hKN a) (fun a => hTN a))) huFP⟩ ?_ ?_
    · rintro p ⟨⟨h1, h2⟩, hph⟩
      have hpN : p ∈ N := h1.elim (fun a => hKN a) (fun a => hTN a)
      have hpF : p ∈ F := h2.resolve_right fun k => path_off E hκ₀ ok k hph hpN
      have : ∃ t, p ∈ connectedComponentIn ((x.c t).trace ∩ N) o := by
        rcases h1 with h1 | h1
        · obtain ⟨t, ht⟩ := mem_iUnion.1 hpF
          exact ⟨t, flank_cap E ok hs t ht hph h1⟩
        · exact mem_iUnion.1 h1
      obtain ⟨t, ht⟩ := this
      have ho' : o ∈ (x.c t).trace ∩ N := by
        refine ⟨?_, subset_closure (turn_pt0_near _ _)⟩
        rw [ho]
        have hc := (hs t).1
        cases J₁.e
        · exact ⟨0, unitInterval.zero_mem, hc.1⟩
        · show exchange (pt 0) ∈ (x.c t).trace
          have : exchange (pt 0) = pole := by
            show dilation (-1) (invert (pt 0)) = pole
            have h : invert (pt 0) = pole := if_pos rfl
            rw [h]; rfl
          rw [this]
          exact ⟨1, unitInterval.one_mem, hc.2.1⟩
      have hsubF : connectedComponentIn ((x.c t).trace ∩ N) o ⊆ F :=
        (connectedComponentIn_subset _ _).trans
          (inter_subset_left.trans (subset_iUnion (fun t => (x.c t).trace) t))
      refine ⟨_, isPreconnected_connectedComponentIn, ht, fun q hq =>
        ⟨Or.inr (mem_iUnion.2 ⟨t, hq⟩), Or.inl (hsubF hq)⟩,
        (connectedComponentIn_subset _ _).trans (inter_subset_left.trans (hs t).1.2.2),
        o, mem_connectedComponentIn ho', turn_pt0_off _⟩
    · have hN' : half \ N ⊆ half \ (K ∪ T) :=
        diff_subset_diff_right (union_subset hKN hTN)
      exact (half_off_cap _ _).subset_connectedComponentIn (x := u) ⟨huh, huN⟩ hN'
        ⟨(hRsub hvR).1, hv8⟩
    · exact hRpre.subset_connectedComponentIn huR hRsub hvR
  have huΓ : u ∉ Γ := fun h => disjoint_left.1 hΓR h huR
  have huK : u ∉ K := fun h => huN (hKN h)
  have huΓΓ : u ∈ half \ ((Γ ∪ K) ∪ (Γ ∪ G)) :=
    ⟨huh, fun h => h.elim (fun k => k.elim huΓ huK) fun k => k.elim huΓ huG⟩
  have step2 : v ∈ connectedComponentIn (half \ ((Γ ∪ K) ∪ (Γ ∪ G))) u := by
    refine janis_half (hΓclosed.union isClosed_closure) (hΓclosed.union hGcl) ?_ huΓΓ ?_ ?_
    · rintro p ⟨⟨h1, h2⟩, -⟩
      have hpΓ : p ∈ Γ := by
        rcases h1 with h1 | h1
        · exact h1
        rcases h2 with h2 | h2
        · exact h2
        exact absurd (hKw h1) (disjoint_left.1 hGw h2)
      exact ⟨Γ, hΓpre, hpΓ, subset_inter subset_union_left subset_union_left, hΓh, x.d.goal, hgoal, hgoaloff⟩
    · refine connectedComponentIn_mono u ?_ step1
      intro q hq
      refine ⟨hq.1, fun h => ?_⟩
      rcases h with h | h
      · exact hq.2 (Or.inr (hΓFP q h hq.1))
      · exact hq.2 (Or.inl (Or.inl h))
    · have hfs : firstPart J₀ J₁ κ phys x ⊆ half \ (Γ ∪ G) := fun q hq =>
        ⟨(hRsub (hfirst hq).1).1, fun h => h.elim
          (fun k => disjoint_left.1 hΓR k (hfirst hq).1) fun k => (hfirst hq).2 (Or.inl k)⟩
      exact (show IsPreconnected (firstPart J₀ J₁ κ phys x) from
        isPreconnected_connectedComponentIn).subset_connectedComponentIn huF hfs hv
  set Q := connectedComponentIn (half \ ((Γ ∪ K) ∪ (Γ ∪ G))) u with hQ
  have huQ : u ∈ Q := mem_connectedComponentIn huΓΓ
  have hQpre : IsPreconnected Q := isPreconnected_connectedComponentIn
  have hQR : Q ⊆ x.d.region := by
    refine hQpre.subset_left_of_subset_union hRopen isClosed_closure.isOpen_compl
      (disjoint_compl_right_iff_subset.2 subset_closure) (fun q hq => ?_) ⟨u, huQ, huR⟩
    by_cases h : q ∈ closure x.d.region
    · rcases hRΓ h with h' | h'
      · exact Or.inl h'
      · exact absurd h' fun k => (connectedComponentIn_subset _ _ hq).2 (Or.inl (Or.inl k))
    · exact Or.inr h
  have hQc : Q ⊆ x.d.region \ (G ∪ K) := fun q hq =>
    ⟨hQR hq, fun k => k.elim
      (fun a => (connectedComponentIn_subset _ _ hq).2 (Or.inr (Or.inr a)))
      fun a => (connectedComponentIn_subset _ _ hq).2 (Or.inl (Or.inr a))⟩
  exact hQpre.subset_connectedComponentIn huQ hQc step2

end IGBlueprint.Lib.N11_4
