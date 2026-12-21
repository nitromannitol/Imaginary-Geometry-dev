import IGBlueprint.Lib.N15_6S
import IGBlueprint.Lib.N15_5PlaneArms
import IGBlueprint.Lib.N17_2Rev

/-!
# Node 15.8 (board-only exploratory draft): `stripMirror`, `reflectArms`, `incoming`, and eligibility

Board-only draft (zero worktree edits, no ownership claimed) collecting the exact deterministic
geometry and word/boundary-data identities needed for `IGBlueprint.n15_8`:
1. `stripMirror` (`translate (-1) ∘ antiExchange ∘ translate 1`) is a continuous involution of
   `Sph` preserving `half` and `closure half`, fixing `pt 0`, swapping `realPt (-1)` and `pole`,
   and preserving `realPt '' Iio (-1)`.
2. `reflectArms` is a measurable involution of `Arms`.
3. For `landed a`, `p = incident a (-1)` satisfies `p.eligible (outgoing k) a`, `p.side = .left`,
   `p.first = 0`, `p.last = 1`, `p.entry = pt 0`, `p.exit = a.finish`, and `0 < oldEnd a`.
4. `incoming k a` is ordered and legal for `narrow K` and `0 < oldEnd a`, and its heights match
   the pulled-back pocket heights of `outgoing k` under `x ↦ -x⁻¹` plus `2 * chi k * x.arg`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N15_8

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_5 IGBlueprint.Lib.N3_2

/-! ### Elementary properties of `antiExchange` and `stripMirror` -/

theorem antiExchange_invol (z : Sph) : antiExchange (antiExchange z) = z := by
  unfold antiExchange
  induction z using OnePoint.rec with
  | infty =>
    simp [mirror, exchange, dilation, invert, atInfinity, pt, pole]
  | coe w =>
    by_cases hw : w = 0
    · subst hw
      simp [mirror, exchange, dilation, invert, atInfinity, pt, pole]
    · have hne : (conj w)⁻¹ ≠ 0 := inv_ne_zero (star_ne_zero.2 hw)
      have h1 : antiExchange (pt w) = pt (conj w)⁻¹ := by
        simp [antiExchange, mirror, exchange, dilation, invert, atInfinity, pt, hw]
      rw [h1]
      simp [antiExchange, mirror, exchange, dilation, invert, atInfinity, pt, hne]

theorem stripMirror_invol (z : Sph) : stripMirror (stripMirror z) = z := by
  unfold stripMirror
  have htr : ∀ (a b : ℂ) (x : Sph), translate a (translate b x) = translate (a + b) x := by
    intro a b x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe w => show pt ((w + b) + a) = pt (w + (a + b)); congr 1; ring
  have htr0 : ∀ x : Sph, translate 0 x = x := by
    intro x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe w => show pt (w + 0) = pt w; simp
  simp only [Function.comp_apply]
  rw [htr 1 (-1), add_neg_cancel, htr0, antiExchange_invol, htr (-1) 1, neg_add_cancel, htr0]

theorem stripMirror_zero : stripMirror (pt 0) = pt 0 := by
  simp [stripMirror, translate, antiExchange, mirror, exchange, dilation, invert, atInfinity, pt]

theorem stripMirror_neg_one : stripMirror (realPt (-1)) = pole := by
  simp [stripMirror, translate, antiExchange, mirror, exchange, dilation, invert, atInfinity,
    realPt, pt, pole]

theorem stripMirror_pole : stripMirror pole = realPt (-1) := by
  rw [← stripMirror_neg_one, stripMirror_invol]

theorem stripMirror_pt_of_ne_neg_one {w : ℂ} (hw : w ≠ -1) :
    stripMirror (pt w) = pt ((conj (w + 1))⁻¹ - 1) := by
  have h1 : w + 1 ≠ 0 := by intro h; apply hw; linear_combination h
  simp [stripMirror, translate, antiExchange, mirror, exchange, dilation, invert, atInfinity,
    pt, h1, sub_eq_add_neg]

theorem stripMirror_half : MapsTo stripMirror half half := by
  rintro _ ⟨w, hw, rfl⟩
  have hne : w ≠ -1 := fun h => by subst h; simp [H, QuantumZipper.H] at hw
  rw [stripMirror_pt_of_ne_neg_one hne]
  refine ⟨(conj (w + 1))⁻¹ - 1, ?_, rfl⟩
  show 0 < ((conj (w + 1))⁻¹ - 1).im
  have hpos : 0 < (w + 1).im := by simpa using hw
  have hns : 0 < Complex.normSq (conj (w + 1)) := Complex.normSq_pos.2 (star_ne_zero.2 fun h => by
    have := congrArg Complex.im h; simp at this; linarith)
  simp only [Complex.sub_im, Complex.one_im, sub_zero, Complex.inv_im, Complex.conj_im, neg_neg]
  exact div_pos hpos hns

theorem stripMirror_real_lt_neg_one {x : ℝ} (hx : x < -1) :
    stripMirror (realPt x) = realPt ((x + 1)⁻¹ - 1) ∧ (x + 1)⁻¹ - 1 < -1 := by
  have hne : (x : ℂ) ≠ -1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have h1 : x + 1 < 0 := by linarith
  constructor
  · unfold realPt
    rw [stripMirror_pt_of_ne_neg_one hne]
    congr 1
    push_cast
    simp
  · linarith [inv_lt_zero.2 h1]

theorem continuous_stripMirror : Continuous stripMirror :=
  (N17_2Rev.continuous_translate (-1)).comp
    ((N1_1.continuous_mirror.comp N17_2Rev.continuous_exchange).comp
      (N17_2Rev.continuous_translate 1))

theorem stripMirror_mapsTo_closure_half : MapsTo stripMirror (closure half) (closure half) := by
  have h := stripMirror_half.closure_of_continuousOn continuous_stripMirror.continuousOn
  rwa [closure_closure] at h

theorem measurable_map_stripMirror : Measurable (fun c : Curve => c.map stripMirror) :=
  (N17_2Chart.continuous_mapCurve continuous_stripMirror).measurable

theorem measurable_reflectArms : Measurable reflectArms :=
  (measurable_map_stripMirror.comp (N17_2Rev.continuous_rev.measurable.comp measurable_snd)).prodMk
    (measurable_map_stripMirror.comp (N17_2Rev.continuous_rev.measurable.comp measurable_fst))

theorem map_stripMirror_invol (c : Curve) : (c.map stripMirror).map stripMirror = c := by
  rw [N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _)
    continuous_stripMirror.continuousOn (mapsTo_univ _ _) continuous_stripMirror.continuousOn]
  have hid : stripMirror ∘ stripMirror = id := funext stripMirror_invol
  rw [hid, N1_1.map_id]

theorem rev_map_stripMirror (c : Curve) :
    (c.rev.map stripMirror).rev = c.map stripMirror := by
  have h := N17_2Rev.rev_map isCompact_univ (subset_univ c.trace) continuous_stripMirror.continuousOn
  rw [← h, N17_2Rev.rev_rev]

theorem reflectArms_invol (z : Arms) : reflectArms (reflectArms z) = z := by
  rcases z with ⟨a, b⟩
  simp only [reflectArms, rev_map_stripMirror, map_stripMirror_invol]

/-! ### `incoming k c` word properties and `landed` eligibility -/

theorem incoming_ordered {k : ℝ} {c : Curve} (hpos : 0 < oldEnd c) :
    (incoming k c).ordered := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j _
    fin_cases i; fin_cases j; exact le_rfl
  · intro i
    fin_cases i; simp [Word.xL, incoming]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [Word.xR, incoming] at hij ⊢
    linarith
  · intro i
    fin_cases i <;> simp [Word.xR, incoming]
    exact hpos.le

theorem incoming_cum_left (k : ℝ) (c : Curve) {r : ℝ} (hr : 0 ≤ r) :
    (incoming k c).cum .left r = k - 4 := by
  simp [Word.cum, Word.atSide, incoming, hr]

theorem incoming_cum_right {k : ℝ} {c : Curve} (hpos : 0 < oldEnd c) {r : ℝ} (hr : 0 ≤ r) :
    (incoming k c).cum .right r = if r < oldEnd c then 0 else -k / 2 := by
  simp only [Word.cum, Word.atSide, incoming, List.length_cons, List.length_nil,
    Fin.sum_univ_two, List.get_eq_getElem, Fin.val_zero, Fin.val_one,
    List.getElem_cons_zero, List.getElem_cons_succ, abs_zero, abs_of_pos hpos,
    if_pos hr, zero_add]
  by_cases h : r < oldEnd c
  · rw [if_pos h, if_neg (not_le.2 h)]
  · rw [if_neg h, if_pos (not_lt.1 h)]

theorem incoming_legal {K : ℝ} (hK : narrow K) {c : Curve} (hpos : 0 < oldEnd c) :
    (incoming (dual K) c).legal := by
  refine ⟨incoming_ordered hpos, fun s r hr => ?_⟩
  cases s with
  | left =>
    rw [incoming_cum_left _ _ hr]
    exact neg_two_lt_m hK
  | right =>
    rw [incoming_cum_right hpos hr]
    split_ifs
    · norm_num
    · linarith [dual_lt_four hK]

/-- For a landed outgoing curve `a`, the incident left pocket `incident a (-1)` is eligible for
`outgoing k` (even though `outgoing k` is not legal at `-1`). -/
theorem landed_incident_eligible {k : ℝ} {a : Curve} (ha : landed a) :
    (incident a (-1)).eligible (outgoing k) a := by
  obtain ⟨has, ha0, ⟨yfin, hyfin, hafin⟩, haIco, hp, hplast⟩ := ha
  refine ⟨hp, Or.inr (Or.inr ?_)⟩
  have hexit : (incident a (-1)).exit = realPt yfin := by
    unfold Pocket.exit
    rw [hp.2.2.2.2.1.1.2.2, hplast]
    exact hafin
  have hyfin_re : (value (incident a (-1)).exit).re = yfin := by
    rw [hexit]; simp [realPt, value, pt]
  have hmarks : (outgoing k).marks = {0, -1} := by
    show InteractingSLE.forceJumpSet _ _ = _
    unfold InteractingSLE.forceJumpSet
    ext x
    simp only [mem_insert_iff, mem_union, mem_range, mem_singleton_iff, outgoing, Word.xL, Word.xR]
    constructor
    · rintro (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Or.inl rfl
      · fin_cases i <;> simp
      · fin_cases i; simp
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨1, rfl⟩)
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · rw [hexit]; exact OnePoint.coe_ne_infty _
  · rw [hyfin_re, hmarks]
    rintro (rfl | rfl) <;> linarith [show yfin < -1 from hyfin]
  · have hrt := haIco ⟨t, ht, rfl⟩
    refine ⟨?_, fun x hx hrx => ?_⟩
    · intro heq
      rw [hexit] at heq
      rcases hrt with ⟨z, hzH, hz⟩ | ⟨u, hu0, hu⟩
      · have : z = (yfin : ℂ) := OnePoint.coe_injective (hz.trans heq)
        rw [this, Complex.ofReal_im] at hzH; exact lt_irrefl 0 hzH
      · have : u = yfin := N4_5D.realPt_inj (hu.trans heq)
        linarith [show 0 ≤ u from hu0, show yfin < -1 from hyfin]
    · have hL : N15_6P.Land a yfin := ⟨has, ha0, hafin.symm, hyfin, haIco⟩
      have hspec : N9_8.ispec a (-1) (incident a (-1)) := N9_8.incident_spec hL.exists_ispec
      have hside : (incident a (-1)).side = .left := N9_8.side_left hspec
      rw [hside] at hx
      have hxneg : x < 0 := by simpa [Side.ray, Side.sign] using hx
      exfalso
      rcases hrt with ⟨z, hzH, hz⟩ | ⟨u, hu0, hu⟩
      · have : z = (x : ℂ) := OnePoint.coe_injective (hz.trans hrx)
        rw [this, Complex.ofReal_im] at hzH; exact lt_irrefl 0 hzH
      · have : u = x := N4_5D.realPt_inj (hu.trans hrx)
        linarith [show 0 ≤ u from hu0]

/-- Exact algebraic height match for `n15_8`: for `landed a`, the boundary values of
`p = incident a (-1)` for `outgoing k` pulled back by `x ↦ -x⁻¹` plus `2 * chi k * x.arg`
equal `(incoming k a).heights k` off `{0, oldEnd a}`. -/
theorem incoming_heights_algebra {K : ℝ} (hK : narrow K) :
    let k := dual K
    -lam k + 2 * (π * chi k) = -(π / √k) * (1 + (k - 4)) ∧
    -(π / √k) * (1 + (avoid k + -k / 2)) = (π / √k) * (1 + 0) ∧
    -(π / √k) * (1 + avoid k) = (π / √k) * (1 + (0 + -k / 2)) := by
  intro k
  have hk : 0 < k := (flowing_dual hK).1
  have hsq : √k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  have hchi : π * chi k = (2 - k / 2) * (π / √k) := by
    unfold chi
    have hsq2 : √k * √k = k := Real.mul_self_sqrt hk.le
    field_simp [hsq]
    nlinarith [hsq2]
  have hlam : lam k = π / √k := by simp [lam, sleLambda]
  refine ⟨?_, ?_, ?_⟩
  · rw [hlam, hchi]; ring
  · unfold avoid; ring
  · unfold avoid; ring

end IGBlueprint.Lib.N15_8
