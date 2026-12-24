import IGBlueprint.Lib.N50_2FinGbb

/-!
# Node 72.6, the cells: a simple curve from zero to infinity runs outward on the real line

`br_real`: the angle along a walk, seen from a real point of the walk to a later one, has no extra turns. `runs_out`: of two real points of the walk the later one, if it is
positive, is on the right of the first; if it is negative, on the left.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real Classical

namespace IGBlueprint.Lib.N72_6Fin.Cel

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (br ar0 Path01 br_argOf br_cont br_far br_zero ar0_argOf ar0_mem ar0_cont ar0_pos ar0_neg argMul walk_sec)

variable {W : ℝ → ℂ} {t v x b : ℝ}

theorem small_turn {a c : ℝ} {n : ℤ} (h : a = n * fullTurn) (ha : |a| < c) (hc : c ≤ fullTurn) : a = 0 := by
  have hF : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  rw [h, abs_mul, abs_of_pos hF] at ha
  have h1 : |(n : ℝ)| < 1 := by by_contra h2; nlinarith [not_lt.1 h2]
  have h2 : |n| < 1 := by exact_mod_cast h1
  rw [h, Int.abs_lt_one_iff.1 h2]; simp

theorem br_real (hW : Path01 W) (h0 : W 0 = 0) (hinf : Tendsto W (𝓝[<] (1 : ℝ)) (cobounded ℂ)) (ht : 0 ≤ t) (htv : t < v) (hv : v < 1) (e : W t = x) :
    br W t (W v) = ar0 (W v - x) := by
  have ht1 : t < 1 := htv.trans hv
  have hne : ∀ r ∈ Ioo t 1, ∀ s ∈ Icc 0 t, W s ≠ W r := fun r hr => hW.ne hr.1 hr.2 ht
  have him : ∀ r ∈ Ioo t 1, 0 ≤ (W r).im := fun r hr => hW.up r ⟨ht.trans hr.1.le, hr.2⟩
  have hc : ContinuousOn (fun r => br W t (W r) - ar0 (W r - x)) (Ioo t 1) := fun r hr => by
    have c0 : ContinuousWithinAt W (Ioo t 1) r := (hW.cont r ⟨ht.trans hr.1.le, hr.2⟩).mono fun s hs => ⟨ht.trans hs.1.le, hs.2⟩
    have c1 := (br_cont ht (hW.seg ht1) hW.zero (him r hr) (hne r hr)).comp_continuousWithinAt (f := W) c0
    have c2 : ContinuousAt ar0 (W r - x) := ar0_cont (by simpa using him r hr) (sub_ne_zero.2 fun h => hne r hr t ⟨ht, le_rfl⟩ (e.trans h.symm))
    exact c1.sub (c2.comp_continuousWithinAt (f := fun r => W r - (x : ℂ)) (c0.sub continuousWithinAt_const))
  have hj : ∀ r ∈ Ioo t 1, ∃ j : ℤ, br W t (W r) - ar0 (W r - x) = j * fullTurn := fun r hr => by
    have k1 := br_argOf ht (hW.seg ht1) (hne r hr)
    rw [e] at k1
    exact N27_1Fin.argOf_diff k1 (ar0_argOf k1.1)
  obtain ⟨r, hr1, hr⟩ := ((hinf.eventually (br_far ht (hW.seg ht1) one_pos)).and (show ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo t 1 from Ioo_mem_nhdsLT ht1)).exists
  have h1 : br W t (W r) - ar0 (W r - x) = 0 := by
    obtain ⟨j, h2⟩ := hj r hr
    refine small_turn h2 (c := 1 + π) ?_ (by unfold fullTurn; linarith [Real.pi_gt_three])
    have h3 := ar0_mem (w := W r - x) (by simpa using him r hr)
    have h4 := ar0_mem (w := W r - W 0) (by rw [h0, sub_zero]; exact him r hr)
    rw [abs_lt] at hr1 ⊢
    constructor <;> linarith [hr1.1, hr1.2, h3.1, h3.2, h4.1, h4.2]
  have := N29_1.connected_turn_constant isPreconnected_Ioo hc hj ⟨htv, hv⟩ hr
  linarith

theorem arg_flip {w : ℂ} (h : w ≠ 0) : ArgOf (ar0 w + π) (-w) := by
  have h1 : ArgOf π (-1 : ℂ) := ⟨by simp, by unfold cis; simp⟩
  have := argMul (ar0_argOf h) h1
  rwa [mul_neg_one] at this

/-- **A walk from zero to infinity runs outward on the real line.** -/
theorem runs_out (hW : Path01 W) (h0 : W 0 = 0) (hinf : Tendsto W (𝓝[<] (1 : ℝ)) (cobounded ℂ)) (ht : 0 ≤ t) (htv : t < v) (hv : v < 1)
    (e : W t = x) (e' : W v = b) : (0 < b → x < b) ∧ (b < 0 → b < x) := by
  obtain ⟨a, ha, hab⟩ := walk_sec hW
  have ht1 : t < 1 := htv.trans hv
  have hvI : v ∈ Ico (0 : ℝ) 1 := ⟨ht.trans htv.le, hv⟩
  have hne : ∀ r ∈ Icc 0 t, W r - b ≠ 0 := fun r hr => sub_ne_zero.2 (e' ▸ hW.ne htv hv ht r hr)
  have hI : ∀ r ∈ Icc 0 t, r ∈ Ico (0 : ℝ) 1 := fun r hr => ⟨hr.1, hr.2.trans_lt ht1⟩
  have hc : ContinuousOn (fun r => a r v - (ar0 (W r - b) + π)) (Icc 0 t) := fun r hr => by
    have c0 : ContinuousWithinAt W (Icc 0 t) r := (hW.cont r (hI r hr)).mono hI
    have c1 : ContinuousWithinAt (fun r => a r v) (Icc 0 t) r :=
      ContinuousWithinAt.comp (f := fun r => (r, v)) (g := Function.uncurry a) (t := secantDomain (Ico 0 1)) (ha.1 (r, v) ⟨hI r hr, hvI, hr.2.trans_lt htv⟩)
        (by fun_prop) fun s hs => ⟨hI s hs, hvI, hs.2.trans_lt htv⟩
    have c2 : ContinuousAt ar0 (W r - b) := ar0_cont (by simpa using hW.up r (hI r hr)) (hne r hr)
    exact c1.sub ((c2.comp_continuousWithinAt (f := fun r => W r - (b : ℂ)) (c0.sub continuousWithinAt_const)).add continuousWithinAt_const)
  have hj : ∀ r ∈ Icc 0 t, ∃ j : ℤ, a r v - (ar0 (W r - b) + π) = j * fullTurn := fun r hr => by
    have k1 := ha.2 (r, v) ⟨hI r hr, hvI, hr.2.trans_lt htv⟩
    have k2 := arg_flip (hne r hr)
    rw [neg_sub, ← e'] at k2
    exact N27_1Fin.argOf_diff k1 (by rw [← e']; exact k2)
  have key := N29_1.connected_turn_constant isPreconnected_Icc hc hj (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩) (show (0 : ℝ) ∈ Icc 0 t from ⟨le_rfl, ht⟩)
  rw [hab t v ht htv hv, hab 0 v le_rfl (ht.trans_lt htv) hv, br_real hW h0 hinf ht htv hv e, br_zero, h0, e, e', sub_zero, zero_sub,
    ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_neg] at key
  have hxb : x ≠ b := fun h => hne t ⟨ht, le_rfl⟩ (by rw [e, h, sub_self])
  have hp := Real.pi_pos
  constructor
  · intro hb
    by_contra h
    have h1 : b < x := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hxb)
    rw [ar0_neg (sub_neg.2 h1), ar0_pos (sub_pos.2 h1), ar0_pos hb, ar0_neg (neg_neg_of_pos hb)] at key
    linarith
  · intro hb
    by_contra h
    have h1 : x < b := lt_of_le_of_ne (not_lt.1 h) hxb
    rw [ar0_pos (sub_pos.2 h1), ar0_neg (sub_neg.2 h1), ar0_neg hb, ar0_pos (neg_pos.2 hb)] at key
    linarith

end IGBlueprint.Lib.N72_6Fin.Cel
