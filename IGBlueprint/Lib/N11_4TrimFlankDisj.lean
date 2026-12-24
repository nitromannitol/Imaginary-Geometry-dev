import IGBlueprint.Lib.N11_4TrimFirstSep
import IGBlueprint.Lib.N11_4TrimNoReturn
import IGBlueprint.Lib.ChartChoice

/-!
# The two flanks share no point near the far end (node 11.4)

A point of the cap `closure (near (D₁ - 8 L))` other than the far end does not lie on both flanks:
the two banks of the chart of the chord would both pass through it, while the path so far together
with what is outside `half`, the point removed, reaches the tip and the far end.
-/

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Complex Metric
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

variable {J₀ J₁ : Junction} {κ : Shape} {x : MidChord} {r₀ r₁ : Side → ℝ}
  {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- A continuum on an arc and a closed set off the initial part of the arc, which meets the initial
part and the rest, passes through the joining point. -/
theorem mem_of_passes {a : Curve} (has : a.Simple) {τ : ℝ} (hτ : τ ∈ unitInterval)
    {K P : Set Sph} (hK : IsPreconnected K) (hP : IsClosed P) (hsub : K ⊆ a.trace ∪ P)
    (hdis : Disjoint P (a.run '' Icc 0 τ)) (h1 : (K ∩ a.run '' Icc 0 τ).Nonempty)
    (h2 : (K ∩ (a.run '' Icc τ 1 ∪ P)).Nonempty) : a.run τ ∈ K := by
  have hc : ∀ l r : ℝ, IsClosed (a.run '' Icc l r) := fun l r =>
    (isCompact_Icc.image (N17_2Window.continuous_run a)).isClosed
  have hcov : K ⊆ a.run '' Icc 0 τ ∪ (a.run '' Icc τ 1 ∪ P) := by
    intro z hz
    rcases hsub hz with ⟨s, hs, rfl⟩ | h
    · rcases le_total s τ with h | h
      · exact Or.inl ⟨s, ⟨hs.1, h⟩, rfl⟩
      · exact Or.inr (Or.inl ⟨s, ⟨h, hs.2⟩, rfl⟩)
    · exact Or.inr (Or.inr h)
  obtain ⟨z, hzK, ⟨s, hs, hsz⟩, hz2⟩ :=
    isPreconnected_closed_iff.1 hK _ _ (hc 0 τ) ((hc τ 1).union hP) hcov h1 h2
  rcases hz2 with ⟨s', hs', hs'z⟩ | hzP
  · have : s = s' := has ⟨hs.1, hs.2.trans hτ.2⟩ ⟨hτ.1.trans hs'.1, hs'.2⟩ (hsz.trans hs'z.symm)
    have : s = τ := le_antisymm hs.2 (this ▸ hs'.1)
    rwa [← this, hsz]
  · exact absurd ⟨s, hs, hsz⟩ (disjoint_left.1 hdis hzP)

theorem mem_near_pt (e : End) (d : ℝ) {w : ℂ} (hw : w ≠ 0) :
    pt w ∈ e.near d ↔ d < e.sign * Real.log ‖w‖ := by
  change low (-d) (e.turn (pt w)) ↔ _
  have h0 : ∀ v : ℂ, v ≠ 0 → (low (-d) (pt v) ↔ Real.log ‖v‖ < -d) := by
    intro v hv
    constructor
    · rintro (h | ⟨-, h⟩)
      · exact absurd (OnePoint.coe_injective h) hv
      · exact h
    · exact fun h => Or.inr ⟨OnePoint.coe_ne_infty _, h⟩
  cases e
  · have hs : End.bottom.sign = -1 := rfl
    rw [hs]
    change low (-d) (pt w) ↔ _
    rw [h0 w hw]
    constructor <;> intro h <;> linarith
  · have hs : End.top.sign = 1 := rfl
    rw [hs]
    change low (-d) (exchange (pt w)) ↔ _
    rw [N6_3.exchange_pt hw, h0 _ (neg_ne_zero.2 (inv_ne_zero hw)), norm_neg, norm_inv,
      Real.log_inv]
    constructor <;> intro h <;> linarith

theorem closure_ray_sub (s : Side) : closure s.physicalRay ⊆
    insert pole (pt '' {ζ : ℂ | ζ.im = 0 ∧ 0 ≤ s.sign * ζ.re}) := by
  refine closure_minimal ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    refine Or.inr ⟨(v : ℂ), ⟨Complex.ofReal_im v, ?_⟩, rfl⟩
    rw [Complex.ofReal_re]
    exact le_of_lt hv
  · have hC : IsClosed {ζ : ℂ | ζ.im = 0 ∧ 0 ≤ s.sign * ζ.re} :=
      (isClosed_eq Complex.continuous_im continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re))
    refine (OnePoint.isClosed_iff_of_mem (mem_insert _ _)).2 ?_
    have : ((↑) : ℂ → Sph) ⁻¹' insert pole (pt '' {ζ : ℂ | ζ.im = 0 ∧ 0 ≤ s.sign * ζ.re}) =
        {ζ : ℂ | ζ.im = 0 ∧ 0 ≤ s.sign * ζ.re} := by
      ext ζ
      constructor
      · rintro (h | ⟨y, hy, h⟩)
        · exact absurd h (OnePoint.coe_ne_infty ζ)
        · exact OnePoint.coe_injective h ▸ hy
      · exact fun h => Or.inr ⟨ζ, h, rfl⟩
    exact (congrArg IsClosed this).mpr hC

private theorem near_disj {e₀ e₁ : End} (he : e₀ ≠ e₁) {d₀ d₁ : ℝ} (hd : 0 ≤ d₀ + d₁) :
    Disjoint (e₀.near d₀) (e₁.near d₁) := by
  have key : ∀ (c₀ c₁ : ℝ), 0 ≤ c₀ + c₁ → ∀ z : Sph, low (-c₀) z → ¬ low (-c₁) (exchange z) := by
    intro c₀ c₁ hc z h0 h1
    induction z using OnePoint.rec with
    | infty =>
      rcases h0 with h0 | ⟨h0, -⟩
      · exact OnePoint.infty_ne_coe _ h0
      · exact h0 rfl
    | coe w =>
      by_cases hw : w = 0
      · subst hw
        rw [show (OnePoint.some (0:ℂ) : Sph) = pt 0 from rfl,
          show exchange (pt 0) = pole from N17_2Ends.exchange_pt_zero] at h1
        rcases h1 with h1 | ⟨h1, -⟩
        · exact OnePoint.infty_ne_coe _ h1
        · exact h1 rfl
      · change low (-c₀) (pt w) at h0
        change low (-c₁) (exchange (pt w)) at h1
        rw [N6_3.exchange_pt hw] at h1
        have nz : ∀ v : ℂ, v ≠ 0 → (pt v : Sph) ≠ pt 0 := fun v hv e => hv (OnePoint.coe_injective e)
        rcases h0 with h0 | ⟨-, h0⟩
        · exact nz w hw h0
        rcases h1 with h1 | ⟨-, h1⟩
        · exact nz _ (neg_ne_zero.2 (inv_ne_zero hw)) h1
        have l0 : level (pt w) = Real.log ‖w‖ := rfl
        have l1 : level (pt (-w⁻¹)) = -Real.log ‖w‖ := by
          show Real.log ‖-w⁻¹‖ = _
          rw [norm_neg, norm_inv, Real.log_inv]
        rw [l0] at h0
        rw [l1] at h1
        linarith
  rw [Set.disjoint_left]
  intro z h0 h1
  cases e₀ <;> cases e₁
  · exact absurd rfl he
  · exact key d₀ d₁ hd z h0 h1
  · exact key d₁ d₀ (by linarith) z h1 h0
  · exact absurd rfl he

private theorem turn_other {e₀ e₁ : End} (he : e₀ ≠ e₁) : e₀.turn (pt 0) = e₁.turn pole := by
  have h1 : exchange (pt 0) = pole := N17_2Ends.exchange_pt_zero
  have h2 : exchange pole = pt 0 := by
    show pt (((-1 : ℝ) : ℂ) * 0) = pt 0
    rw [mul_zero]
  cases e₀ <;> cases e₁
  · exact absurd rfl he
  · exact h2.symm
  · exact h1
  · exact absurd rfl he

private theorem outward_trace (e : End) (c : Curve) : (e.outward c).trace = c.trace := by
  unfold End.outward
  split_ifs
  · rfl
  · exact N14_1.trace_rev_eq c

/-- The path so far stays near the first end, on the line too. -/
theorem path_near (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ)
    (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) :
    x.P.trace ⊆ J₀.e.near (x.height₀ J₀ κ - 4 * J₀.L) := by
  intro q hq
  have hqc : q ∈ closure half := ok.path_half hq
  have hJ := E.ok₀
  have hL := hJ.pos
  obtain ⟨-, -, hbox, houter, hA, hv, hbv, -⟩ := box_facts hJ hκ₀
  obtain ⟨⟨n, -, hT⟩, -⟩ := box_facts hJ hκ₀
  have hE : (J₀.box κ).F.box.valid := hv.1
  set h₀ := x.height₀ J₀ κ with hh₀
  rw [cross_subset_path hJ hκ₀ ok] at hq
  have step : ∀ p : Sph, dilation (Real.exp (J₀.e.sign * h₀)) p = q →
      p ∈ J₀.e.near (-(4 * J₀.L)) → q ∈ J₀.e.near (h₀ - 4 * J₀.L) := by
    intro p hp hd
    have := dil_near J₀.e h₀ _ hd
    rw [hp] at this
    exact near_anti' _ (by linarith) this
  rcases hq with ⟨p, hp, hpq⟩ | ⟨p, hp, hpq⟩
  · have hpc : p ∈ closure half := by
      have h1 : dilation (Real.exp (J₀.e.sign * -h₀)) '' closure half ⊆ closure half :=
        (image_closure_subset_closure_image (N17_2Rev.continuous_dilation (Real.exp_pos _))).trans
          (closure_mono (image_subset_iff.2 fun z hz => (dilation_exp_mem_half _ _).2 hz))
      refine h1 ⟨q, hqc, ?_⟩
      rw [← hpq]
      have := em_dm J₀.e.sign (-h₀) p
      rwa [neg_neg] at this
    have hfol := ok.front.2.2.2.1
    rw [← N14_1.trace_rev_eq] at hp
    rw [houter] at hfol
    obtain ⟨i, hi, hpi⟩ := mem_patch hbv hfol hp
    exact step p hpq (hT.banks i hi ⟨hpi, hpc⟩)
  · have harea : p ∈ (J₀.box κ).F.box.area := by
      obtain ⟨z, hz, e⟩ := (cross_crosses hJ hκ₀ ok).2.2.2 hp
      exact ⟨z, hz.1.1, e⟩
    have hph : p ∈ half := hE.2.2 harea
    have hd := (depth_box J₀.e (B := (J₀.box κ).F.box) hv.1 (L := J₀.L) (hbox ▸ hA) harea).1
    exact step p hpq ((mem_near_iff J₀.e _ hph).2 (by linarith))

/-- A point of a flank near the first end is visited, from the first end, before any point of the
flank near the far end. -/
theorem flank_before (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hs : HalfFlanks x) (t : Side) {τ u : ℝ} (hτ : τ ∈ unitInterval) (hu : u ∈ unitInterval)
    (huτ : u ≤ τ)
    (hq : (J₁.e.outward (x.c t)).run τ ∈ J₁.e.near (x.D₁ - 9 * J₁.L))
    (hp : (J₁.e.outward (x.c t)).run u ∈ J₀.e.near (x.height₀ J₀ κ - 4 * J₀.L)) : False := by
  have hJ := E.ok₀
  have hL := hJ.pos
  have hsc := E.scale
  have hap : 40 * J₀.L ≤ x.height₀ J₀ κ + x.height₁ J₁ κ := ok.apart
  have hh1 : x.height₁ J₁ κ ≤ x.D₁ + J₁.L := add_le_add_right (box_off E.ok₁ κ).2 _
  have hh0 : x.height₀ J₀ κ ≤ x.D₀ + J₀.L := add_le_add_right (box_off hJ κ).2 _
  have hh0' : x.D₀ ≤ x.height₀ J₀ κ := le_add_of_nonneg_right (box_off hJ κ).1
  obtain ⟨hchord, hsimp⟩ := hs t
  obtain ⟨has, ha0, ha1⟩ := outward_facts hsimp hchord J₁.e
  set a := J₁.e.outward (x.c t) with ha
  have atr : a.trace = (x.c t).trace := outward_trace _ _
  have a0 : a.run 0 = J₁.e.turn (pt 0) := by rw [← ha0, turn_turn_end]
  have a1 : a.run 1 = J₀.e.turn (pt 0) := by
    rw [turn_other E.other, ← ha1, turn_turn_end]
  set p := a.run u with hpdef
  have huI : u ∈ Icc (0 : ℝ) τ := ⟨hu.1, huτ⟩
  -- a continuum of the flank from the first end to `p`, off the far end
  have finish : ∀ K : Set Sph, IsPreconnected K → K ⊆ (x.c t).trace → p ∈ K →
      J₀.e.turn (pt 0) ∈ K → ∀ d : ℝ, 0 ≤ d + (x.D₁ - 9 * J₁.L) → K ⊆ J₀.e.near d → False := by
    intro K hK hsub hpK h0K d hd hKd
    have := mem_of_passes has hτ (K := K) (P := ∅) hK isClosed_empty
      (by rw [union_empty, atr]; exact hsub) (empty_disjoint _) ⟨p, hpK, u, huI, rfl⟩
      ⟨_, h0K, Or.inl ⟨1, ⟨hτ.2, le_rfl⟩, a1⟩⟩
    exact disjoint_left.1 (near_disj E.other hd) (hKd this) hq
  have hfl := ok.flanks₀ t
  rcases hP : J₀.flank κ t with _ | P
  · rw [hP] at hfl
    change (x.c t).trace ∩ _ ⊆ _ at hfl
    set e := J₀.e with he
    set d := x.height₀ J₀ κ - 10 * J₀.L with hd
    have hpc : p ∈ (x.c t).trace := atr ▸ ⟨u, hu, rfl⟩
    have hsub20 : ∀ z ∈ (x.c t).trace, z ∈ e.near d → z ∈ closure t.physicalRay := fun z hz h =>
      hfl ⟨hz, near_anti' e (by linarith) h⟩
    set F1 := closure t.physicalRay ∩ closure (e.near d) with hF1
    set F2 := (e.near d)ᶜ with hF2
    have c1 : IsClosed F1 := isClosed_closure.inter isClosed_closure
    have c2 : IsClosed F2 := (isOpen_endNear e d).isClosed_compl
    have hcov : (x.c t).trace ⊆ F1 ∪ F2 := by
      intro z hz
      by_cases h : z ∈ e.near d
      · exact Or.inl ⟨hsub20 z hz h, subset_closure h⟩
      · exact Or.inr h
    have hpn : p ∈ e.near d := near_anti' e (by linarith) hp
    have hpF : p ∈ F1 := ⟨hsub20 p hpc hpn, subset_closure hpn⟩
    -- the far end is not near the first end
    have hfar : J₁.e.turn (pt 0) ∉ closure (e.near d) := by
      intro h
      have h1 := closure_near_sub e (show d - 1 < d by linarith) h
      change low _ (e.turn _) at h1
      rw [turn_other E.other.symm, turn_turn_end] at h1
      rcases h1 with h1 | ⟨h1, -⟩
      · exact OnePoint.infty_ne_coe _ h1
      · exact h1 rfl
    have hends : ∀ z : Sph, z = pt 0 ∨ z = pole → z = e.turn (pt 0) ∨ z = J₁.e.turn (pt 0) := by
      intro z hz'
      rw [turn_other E.other.symm, ← he]
      have h1 : exchange (pt 0) = pole := N17_2Ends.exchange_pt_zero
      have h2 : exchange pole = pt 0 := by
        show pt (((-1 : ℝ) : ℂ) * 0) = pt 0
        rw [mul_zero]
      clear_value e
      cases e
      · exact hz'
      · show z = exchange (pt 0) ∨ z = exchange pole
        rw [h1, h2]
        exact hz'.symm
    have hss : e.sign * e.sign = 1 := by cases e <;> norm_num [End.sign]
    have htt : t.sign * t.sign = 1 := by cases t <;> norm_num [Side.sign]
    -- the point of the ray at the depth `d`
    set w : ℂ := ((t.sign * Real.exp (e.sign * d) : ℝ) : ℂ) with hw
    have hw0 : w ≠ 0 := by
      rw [hw, Complex.ofReal_ne_zero]
      refine mul_ne_zero (fun h => ?_) (Real.exp_pos _).ne'
      rw [h, mul_zero] at htt
      exact zero_ne_one htt
    have hwlog : e.sign * Real.log ‖w‖ = d := by
      have : ‖w‖ = Real.exp (e.sign * d) := by
        rw [hw, Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.abs_exp]
        have : |t.sign| = 1 := by cases t <;> norm_num [Side.sign]
        rw [this, one_mul]
      rw [this, Real.log_exp, ← mul_assoc, hss, one_mul]
    have hzn : pt w ∉ e.near d := by
      rw [mem_near_pt e d hw0, hwlog]
      exact lt_irrefl d
    have hF12 : ∀ z ∈ F1, z ∈ F2 → z = pt w := by
      intro z hz1 hz2
      have hnot : ¬ (z = pt 0 ∨ z = pole) := by
        intro h
        rcases hends z h with h | h
        · exact hz2 (h ▸ turn_pt0_near e d)
        · exact hfar (h ▸ hz1.2)
      rcases closure_ray_sub t hz1.1 with h | ⟨ζ, ⟨him, hre⟩, rfl⟩
      · exact absurd (Or.inr h) hnot
      have hζ : ζ ≠ 0 := fun h => hnot (Or.inl (by rw [h]))
      have hle : e.sign * Real.log ‖ζ‖ ≤ d := le_of_not_gt fun h =>
        hz2 ((mem_near_pt e d hζ).2 h)
      have hge : d ≤ e.sign * Real.log ‖ζ‖ := by
        by_contra h
        have h' := lt_of_not_ge h
        have hm := closure_near_sub e
          (show (e.sign * Real.log ‖ζ‖ + d) / 2 < d by linarith) hz1.2
        have := (mem_near_pt e _ hζ).1 hm
        linarith
      have hlog : Real.log ‖ζ‖ = e.sign * d := by
        rw [← le_antisymm hle hge, ← mul_assoc, hss, one_mul]
      have hnorm : ‖ζ‖ = Real.exp (e.sign * d) := by
        rw [← hlog, Real.exp_log (norm_pos_iff.2 hζ)]
      have hζr : ζ = (ζ.re : ℂ) := Complex.ext (by simp) (by simp [him])
      have habs : |ζ.re| = Real.exp (e.sign * d) := by
        rw [← hnorm, ← Real.norm_eq_abs, ← Complex.norm_real, ← hζr]
      have hre' : ζ.re = t.sign * Real.exp (e.sign * d) := by
        have h1 : |t.sign * ζ.re| = t.sign * ζ.re := abs_of_nonneg hre
        have h2 : |t.sign| = 1 := by cases t <;> norm_num [Side.sign]
        rw [abs_mul, h2, one_mul, habs] at h1
        rw [h1, ← mul_assoc, htt, one_mul]
      show pt ζ = pt w
      rw [hζr, hre', hw]
    have hfar2 : J₁.e.turn (pt 0) ∈ F2 := fun h => hfar (subset_closure h)
    have hArc : ∀ l r : ℝ, IsPreconnected (a.run '' Icc l r) := fun l r =>
      isPreconnected_Icc.image _ (N17_2Window.continuous_run a).continuousOn
    have harc : ∀ l r : ℝ, 0 ≤ l → r ≤ 1 → a.run '' Icc l r ⊆ F1 ∪ F2 := by
      rintro l r hl hr _ ⟨s, hs', rfl⟩
      exact hcov (atr ▸ ⟨s, ⟨hl.trans hs'.1, hs'.2.trans hr⟩, rfl⟩)
    obtain ⟨z, ⟨r, hr, hrz⟩, hz1, hz2⟩ := isPreconnected_closed_iff.1 (hArc 0 u) _ _ c1 c2
      (harc 0 u le_rfl hu.2) ⟨p, ⟨u, ⟨hu.1, le_rfl⟩, rfl⟩, hpF⟩
      ⟨_, ⟨0, ⟨le_rfl, hu.1⟩, a0⟩, hfar2⟩
    have hzw := hF12 z hz1 hz2
    have hru : r ≠ u := by
      intro h
      rw [h, ← hpdef] at hrz
      exact hzn (by rw [← hzw, ← hrz]; exact hpn)
    have hK : a.run '' Icc u 1 ⊆ closure (e.near d) := by
      intro y hy
      rcases harc u 1 hu.1 le_rfl hy with h | h
      · exact h.2
      obtain ⟨z', ⟨r', hr', hrz'⟩, hz1', hz2'⟩ := isPreconnected_closed_iff.1 (hArc u 1) _ _ c1 c2
        (harc u 1 hu.1 le_rfl) ⟨p, ⟨u, ⟨le_rfl, hu.2⟩, rfl⟩, hpF⟩ ⟨y, hy, h⟩
      have hzw' := hF12 z' hz1' hz2'
      have : r' = r := has ⟨hu.1.trans hr'.1, hr'.2⟩ ⟨hr.1, hr.2.trans hu.2⟩
        (by rw [hrz', hrz, hzw, hzw'])
      exact absurd (le_antisymm hr.2 (this ▸ hr'.1)) hru
    refine finish _ (hArc u 1) (image_subset_iff.2 fun s hs' => atr ▸ ⟨s, ⟨hu.1.trans hs'.1, hs'.2⟩, rfl⟩)
      ⟨u, ⟨le_rfl, hu.2⟩, rfl⟩ ⟨1, ⟨hu.2, le_rfl⟩, a1⟩ (x.height₀ J₀ κ - 11 * J₀.L) ?_
      (hK.trans (closure_near_sub e (by linarith)))
    rw [← hsc]
    rw [← hsc] at hh1
    linarith
  · rw [hP] at hfl
    change Uses _ _ _ ∧ startIn _ _ _ _ _ at hfl
    obtain ⟨hB, hA, hbv, ⟨n, hT⟩, hoff, hoffL⟩ := flank_facts hJ hP
    obtain ⟨huse, hst⟩ := hfl
    set e := J₀.e with he
    set m := x.D₀ + P.off with hm
    set Dm := dilation (Real.exp (e.sign * -m)) with hDm
    set Em := dilation (Real.exp (e.sign * m)) with hEm
    have hz : zoomEnd e m (x.c t) = (x.c t).map Dm := by
      show (x.c t).map (dilation (Real.exp (-(e.sign * m)))) = _
      rw [hDm, mul_neg]
    rw [hz] at huse hst
    set c' := (x.c t).map Dm with hc'
    have hDc : Continuous Dm := N17_2Rev.continuous_dilation (Real.exp_pos _)
    have hEc : Continuous Em := N17_2Rev.continuous_dilation (Real.exp_pos _)
    have btr : (e.outward c').trace = Dm '' (x.c t).trace := by
      rw [outward_trace, hc']
      exact N30_2Trace.trace_map _ hDc
    set b := e.outward c' with hb
    have hpb : Dm p ∈ b.trace := by
      rw [btr]; exact mem_image_of_mem _ (atr ▸ ⟨u, hu, rfl⟩)
    obtain ⟨v, hv, hbv'⟩ := hpb
    have hdeep : b.run v ∈ e.near (-(6 * J₀.L)) := by
      rw [hbv']
      have := dil_near e (-m) _ hp
      exact near_anti' e (by linarith) this
    have key := staged_initial hL hbv hB hT (flank_staged hJ hP) huse hst hv hdeep
    obtain ⟨-, hrun0, -⟩ := outward_facts huse.2.1 huse.1 e
    rw [← hb] at hrun0
    have b0 : b.run 0 = e.turn (pt 0) := by rw [← hrun0, turn_turn_end]
    have hEb0 : Em (b.run 0) = e.turn (pt 0) := by rw [b0]; exact dil_pt0_turn e _
    refine finish (Em '' (b.run '' Icc 0 v))
      ((isPreconnected_Icc.image _ (N17_2Window.continuous_run b).continuousOn).image _
        hEc.continuousOn) ?_ ⟨_, ⟨v, ⟨hv.1, le_rfl⟩, rfl⟩, by rw [hbv', hEm, hDm, em_dm]⟩
      ⟨_, ⟨0, ⟨le_rfl, hv.1⟩, rfl⟩, hEb0⟩ (m - 8 * J₀.L) ?_ ?_
    · rintro _ ⟨y, ⟨s, hs', rfl⟩, rfl⟩
      have : b.run s ∈ b.trace := ⟨s, ⟨hs'.1, hs'.2.trans hv.2⟩, rfl⟩
      rw [btr] at this
      obtain ⟨y, hy, h⟩ := this
      rw [← h, hEm, hDm, em_dm]
      exact hy
    · rw [← hsc]
      rw [← hsc] at hh1
      linarith
    · rintro _ ⟨y, ⟨s, hs', rfl⟩, rfl⟩
      exact near_anti' e (by linarith) (dil_near e m _ (key s hs'))

/-- **The two flanks share no point near the far end**, apart from the far end itself. -/
theorem flank_disjoint (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ)
    (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) {q : Sph}
    (hq : ∀ t, q ∈ (x.c t).trace) (hcap : q ∈ closure (J₁.e.near (x.D₁ - 8 * J₁.L)))
    (hne : q ≠ J₁.e.turn (pt 0)) : False := by
  have hL := E.ok₁.pos
  have hq9 : q ∈ J₁.e.near (x.D₁ - 9 * J₁.L) := closure_near_sub _ (by linarith) hcap
  have hext : Extended x.d.f half x.d.region := ok.good.2.1
  have hreg : x.d.region ⊆ half := ok.good.2.2
  have hfc : ContinuousOn x.d.f (closure half) := hext.2
  have htip : x.d.f (pt 0) = x.P.finish := ok.tip
  have hgoal : x.d.f pole = J₁.e.turn (pt 0) := ok.goal
  have hPc : IsClosed x.P.trace := (isCompact_trace x.P).isClosed
  have htipP : x.P.finish ∈ x.P.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hBfact : ∀ s : Side, IsPreconnected (x.d.f '' closure s.physicalRay) ∧
      x.d.f '' closure s.physicalRay ⊆ (x.c (departSide J₀.e s)).trace ∪ x.P.trace := by
    intro s
    have hray : closure s.physicalRay ⊆ closure half := by
      refine closure_minimal ?_ isClosed_closure
      rintro _ ⟨v, -, rfl⟩
      refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨(v : ℂ), ?_, rfl⟩
      rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im]
      exact (Complex.ofReal_im v).ge
    refine ⟨?_, (hfc.mono hray).image_closure.trans (closure_minimal (ok.banks s)
      ((isCompact_trace _).isClosed.union hPc))⟩
    have : IsPreconnected s.physicalRay := by
      have hr : IsPreconnected s.ray := by
        cases s
        · have : Side.left.ray = Iio (0 : ℝ) := by
            ext v; simp [Side.ray, Side.sign]
          rw [this]; exact isPreconnected_Iio
        · have : Side.right.ray = Ioi (0 : ℝ) := by
            ext v; simp [Side.ray, Side.sign]
          rw [this]; exact isPreconnected_Ioi
      exact hr.image _ (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
    exact this.closure.image _ (hfc.mono hray)
  -- on each flank, the path does not meet the part from the far end to `q`
  have hoff : ∀ t, ∀ τ ∈ unitInterval, (J₁.e.outward (x.c t)).run τ = q →
      Disjoint x.P.trace ((J₁.e.outward (x.c t)).run '' Icc 0 τ) := by
    intro t τ hτ hτq
    refine disjoint_left.2 fun z hzP ⟨u, hu, huz⟩ => ?_
    exact flank_before E ok hs t hτ ⟨hu.1, hu.2.trans hτ.2⟩ hu.2 (hτq.symm ▸ hq9)
      (huz.symm ▸ path_near E hκ₀ ok hzP)
  have hqP : q ∉ x.P.trace := by
    intro h
    have : q ∈ (J₁.e.outward (x.c .left)).trace := by rw [outward_trace]; exact hq _
    obtain ⟨τ, hτ, hτq⟩ := this
    exact disjoint_left.1 (hoff _ τ hτ hτq) h ⟨τ, ⟨hτ.1, le_rfl⟩, hτq⟩
  -- so both banks of the chart pass through `q`
  have hbank : ∀ s : Side, ∃ v : ℝ, 0 < s.sign * v ∧ x.d.f (realPt v) = q := by
    intro s
    set t := departSide J₀.e s with ht
    obtain ⟨hchord, hsimp⟩ := hs t
    obtain ⟨has, ha0, -⟩ := outward_facts hsimp hchord J₁.e
    have a0 : (J₁.e.outward (x.c t)).run 0 = J₁.e.turn (pt 0) := by rw [← ha0, turn_turn_end]
    obtain ⟨τ, hτ, hτq⟩ : q ∈ (J₁.e.outward (x.c t)).trace := by
      rw [outward_trace]; exact hq _
    obtain ⟨hBp, hBsub0⟩ := hBfact s
    set B := x.d.f '' closure s.physicalRay with hB
    have hBsub : B ⊆ (J₁.e.outward (x.c t)).trace ∪ x.P.trace := by rw [outward_trace]; exact hBsub0
    have h0ray : pt 0 ∈ closure s.physicalRay ∧ pole ∈ closure s.physicalRay :=
      ⟨ChartChoice.zero_mem_closure_ray s, ChartChoice.pole_mem_closure_ray s⟩
    have hqB : q ∈ B := by
      rw [← hτq]
      refine mem_of_passes has hτ hBp hPc hBsub (hoff t τ hτ hτq)
        ⟨_, ⟨pole, h0ray.2, hgoal⟩, 0, ⟨le_rfl, hτ.1⟩, a0⟩
        ⟨_, ⟨pt 0, h0ray.1, htip⟩, Or.inr htipP⟩
    obtain ⟨y, hy, hyq⟩ := hqB
    have hy0 : y ≠ pt 0 := fun h => hqP (by rw [← hyq, h, htip]; exact htipP)
    have hy1 : y ≠ pole := fun h => hne (by rw [← hyq, h, hgoal])
    have hyR : y ∈ s.physicalRay := by
      rcases closure_ray_sub s hy with h | ⟨ζ, ⟨him, hre⟩, rfl⟩
      · exact absurd h hy1
      have hζ : ζ ≠ 0 := fun h => hy0 (by rw [h])
      have hζr : ζ = (ζ.re : ℂ) := Complex.ext (by simp) (by simp [him])
      refine ⟨ζ.re, lt_of_le_of_ne hre (fun h => ?_), by rw [realPt, ← hζr]⟩
      have hs0 : s.sign ≠ 0 := by cases s <;> norm_num [Side.sign]
      have : ζ.re = 0 := (mul_eq_zero.1 h.symm).resolve_left hs0
      exact hζ (by rw [hζr, this, Complex.ofReal_zero])
    obtain ⟨v, hv, rfl⟩ := hyR
    exact ⟨v, hv, hyq⟩
  obtain ⟨u, hu, huq⟩ := hbank .left
  obtain ⟨v, hv, hvq⟩ := hbank .right
  have hu0 : u < 0 := by simpa [Side.sign] using hu
  have hv0 : 0 < v := by simpa [Side.sign] using hv
  -- what is outside `half`, the point `q` removed
  set low' : Set Sph := pt '' {z : ℂ | z.im < 0} with hlow
  have hqcl : q ∈ closure half := (hs .left).1.2.2 (hq _)
  have hlowp : IsPreconnected low' :=
    ((convex_halfSpace_im_lt 0).isPreconnected).image _ OnePoint.continuous_coe.continuousOn
  have hlowh : Disjoint low' half := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    have : w = z := OnePoint.coe_injective h
    subst this
    exact lt_asymm (show 0 < w.im from hw) hz
  have hlowo : IsOpen low' :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
  have hlowsub : low' ⊆ halfᶜ \ {q} := by
    intro z hz
    refine ⟨disjoint_left.1 hlowh hz, fun h => ?_⟩
    rw [mem_singleton_iff] at h
    exact disjoint_left.1 (Disjoint.closure_right hlowh hlowo) (h ▸ hz) hqcl
  have hcl : halfᶜ \ {q} ⊆ closure low' := by
    rintro z ⟨hz, -⟩
    induction z using OnePoint.rec with
    | infty =>
      have h1 : Tendsto (fun n : ℕ => -(((n : ℝ) + 1 : ℝ) : ℂ) * I) atTop (cocompact ℂ) := by
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        have : (fun n : ℕ => ‖-(((n : ℝ) + 1 : ℝ) : ℂ) * I‖) = fun n : ℕ => (n : ℝ) + 1 := by
          funext n
          rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_of_nonneg (by positivity)]
        rw [this]
        exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      rw [← coclosedCompact_eq_cocompact] at h1
      refine mem_closure_of_tendsto (OnePoint.tendsto_coe_infty.comp h1)
        (Eventually.of_forall fun n => ?_)
      refine ⟨_, ?_, rfl⟩
      show (-(((n : ℝ) + 1 : ℝ) : ℂ) * I).im < 0
      rw [neg_mul, Complex.neg_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, neg_lt_zero]
      positivity
    | coe ζ =>
      refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨ζ, ?_, rfl⟩
      rw [Complex.closure_setOfPred_im_lt]
      exact le_of_not_gt fun h : 0 < ζ.im => hz ⟨ζ, h, rfl⟩
  have hOp : IsPreconnected (halfᶜ \ {q}) := hlowp.subset_closure hlowsub hcl
  -- the path meets a flank beyond `q`, and that flank runs on to the other end
  set t := departSide J₀.e .left with ht
  set a := J₁.e.outward (x.c t) with hadef
  obtain ⟨has, ha0, ha1⟩ := outward_facts (hs t).2 (hs t).1 J₁.e
  rw [← hadef] at has ha0 ha1
  have a0 : a.run 0 = J₁.e.turn (pt 0) := by rw [← ha0, turn_turn_end]
  have a1 : a.run 1 = J₀.e.turn (pt 0) := by rw [turn_other E.other, ← ha1, turn_turn_end]
  have hatr : a.trace = (x.c t).trace := by rw [hadef, outward_trace]
  obtain ⟨τ, hτ, hτq⟩ : q ∈ a.trace := by rw [hatr]; exact hq t
  obtain ⟨m, hmP, τm, hτm, hmq⟩ : (x.P.trace ∩ a.trace).Nonempty := by
    have h0r : pt 0 ∈ closure (Side.left).physicalRay ∧ pole ∈ closure (Side.left).physicalRay :=
      ⟨ChartChoice.zero_mem_closure_ray _, ChartChoice.pole_mem_closure_ray _⟩
    obtain ⟨hBp, hBsub⟩ := hBfact .left
    rw [← hatr] at hBsub
    obtain ⟨z, -, hz⟩ := isPreconnected_closed_iff.1 hBp x.P.trace a.trace hPc (isCompact_trace _).isClosed
      (by rw [union_comm]; exact hBsub)
      ⟨_, ⟨pt 0, h0r.1, htip⟩, htipP⟩
      ⟨_, ⟨pole, h0r.2, hgoal⟩, 0, ⟨le_rfl, zero_le_one⟩, a0⟩
    exact ⟨z, hz⟩
  have hττ : τ < τm := by
    by_contra h
    exact flank_before E ok hs t hτ hτm (not_lt.1 h) (hτq.symm ▸ hq9)
      (show a.run τm ∈ _ from hmq.symm ▸ path_near E hκ₀ ok hmP)
  set F := a.run '' Icc τm 1 with hF
  set A := x.P.trace ∪ F ∪ halfᶜ \ {q} with hAdef
  have hqF : q ∉ F := by
    rintro ⟨v, hv, hvq⟩
    have := has ⟨hτm.1.trans hv.1, hv.2⟩ hτ (hvq.trans hτq.symm)
    exact absurd (this ▸ hv.1) (not_le.2 hττ)
  have h1F : a.run 1 ∈ halfᶜ \ {q} :=
    ⟨by rw [a1]; exact turn_pt0_off _, fun h => hqF ⟨1, ⟨hτm.2, le_rfl⟩, h⟩⟩
  have hAp : IsPreconnected A := by
    have hPp : IsPreconnected x.P.trace :=
      isPreconnected_Icc.image _ (N17_2Window.continuous_run x.P).continuousOn
    have hFp : IsPreconnected F :=
      isPreconnected_Icc.image _ (N17_2Window.continuous_run a).continuousOn
    have hPF : IsPreconnected (x.P.trace ∪ F) :=
      IsPreconnected.union m hmP ⟨τm, ⟨le_rfl, hτm.2⟩, hmq⟩ hPp hFp
    exact IsPreconnected.union (a.run 1) (Or.inr ⟨1, ⟨hτm.2, le_rfl⟩, rfl⟩) h1F hPF hOp
  have hAV : Disjoint A x.d.region := by
    refine disjoint_left.2 fun z hz hzV => ?_
    rcases hz with (h | h) | h
    · obtain ⟨y, hy, hyc⟩ := ok.region
      rw [hyc] at hzV
      exact connectedComponentIn_subset _ _ hzV |>.2 (Or.inr h)
    · obtain ⟨y, hy, hyc⟩ := ok.region
      rw [hyc] at hzV
      have : z ∈ (x.c t).trace := by
        rw [← hatr]
        obtain ⟨v, hv, rfl⟩ := h
        exact ⟨v, ⟨hτm.1.trans hv.1, hv.2⟩, rfl⟩
      exact connectedComponentIn_subset _ _ hzV |>.2 (Or.inl (mem_iUnion.2 ⟨t, this⟩))
    · exact h.1 (hreg hzV)
  refine chart_no_return hext (u := u) (w := 0) (v := v) hu0 hv0 (huq.trans hvq.symm) hAp
    hAV ?_ ?_ ?_
  · have : realPt 0 = pt 0 := by simp [realPt]
    rw [this, htip]
    exact Or.inl (Or.inl htipP)
  · rw [hgoal]
    exact Or.inr ⟨turn_pt0_off _, fun h => hne (mem_singleton_iff.1 h).symm⟩
  · rw [huq]
    rintro ((h | h) | h)
    · exact hqP h
    · exact hqF h
    · exact h.2 rfl

end IGBlueprint.Lib.N11_4
