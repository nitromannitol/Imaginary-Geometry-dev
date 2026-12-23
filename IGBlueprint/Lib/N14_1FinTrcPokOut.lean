import IGBlueprint.Lib.N14_1FinTrcPokMon
import IGBlueprint.Lib.N14_1FinTrcChnDefs

/-!
# The outer side of a crosscut with both ends on one ray

`outer`: a chart of the side of the crosscut which has `0` and `∞` on its boundary, in the form of the gate lemma (`∞` goes to `0`, the segment `[-1, 1]` to the
crosscut), with the order of the points on the two banks. `och_of`: the same side with a chart which fixes `0` and `∞`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcPok
open IGBlueprint IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N9_3Fin (Cht)
open IGBlueprint.Lib.N17_2Chart (aff aff_pt)

local notation "I" => unitInterval

/-! ### The real Moebius map which fixes `0` and takes `p` to `∞` -/

/-- The map `z ↦ p z / (p - z)`. -/
def Mo (p : ℝ) : SphereMap := aff (p ^ 2) (-p) ∘ exchange ∘ aff 1 (-p)

theorem mo_cht {p : ℝ} (hp : p ≠ 0) : Cht (Mo p) :=
  (N7_3Fin.Emb.aff (by positivity) (-p)).cht.comp (N9_3Fin.cht_exchange.comp (N7_3Fin.Emb.aff one_pos (-p)).cht)

theorem mo_pt {p : ℝ} {z : ℂ} (hz : z ≠ p) : Mo p (pt z) = pt (p * z / (p - z)) := by
  have h1 : ((1 : ℝ) : ℂ) * z + ((-p : ℝ) : ℂ) ≠ 0 := by
    push_cast; rw [one_mul, ← sub_eq_add_neg]; exact sub_ne_zero.2 hz
  have h2 : (p : ℂ) - z ≠ 0 := sub_ne_zero.2 hz.symm
  show aff (p ^ 2) (-p) (exchange (aff 1 (-p) (pt z))) = _
  rw [aff_pt, N6_3.exchange_pt h1, aff_pt]
  congr 1
  push_cast at h1 ⊢
  have h3 : (1 : ℂ) * z + -p = -((p : ℂ) - z) := by ring
  rw [h3]
  field_simp
  ring

theorem mo_self (p : ℝ) : Mo p (pt p) = pole := by
  show aff (p ^ 2) (-p) (exchange (aff 1 (-p) (pt p))) = _
  rw [aff_pt, show ((1 : ℝ) : ℂ) * (p : ℂ) + ((-p : ℝ) : ℂ) = 0 by push_cast; ring, N17_2Ends.exchange_pt_zero]; rfl

theorem mo_pole (p : ℝ) : Mo p pole = realPt (-p) := by
  show aff (p ^ 2) (-p) (exchange pole) = _
  rw [show exchange pole = pt 0 from N17_2Ends.exchange_pole, aff_pt]
  show pt _ = pt _
  congr 1; push_cast; ring

theorem mo_zero {p : ℝ} (hp : p ≠ 0) : Mo p (pt 0) = pt 0 := by
  rw [mo_pt (by exact_mod_cast hp.symm)]; simp

/-- The value on the line. -/
theorem mo_real {p x : ℝ} (hx : x ≠ p) : Mo p (realPt x) = realPt (p * x / (p - x)) := by
  rw [show realPt x = pt (x : ℂ) from rfl, mo_pt (by exact_mod_cast hx)]
  show pt _ = pt _
  congr 1; push_cast; ring

theorem mo_line (p x : ℝ) : Mo p (realPt x) ∉ half := by
  by_cases hx : x = p
  · rw [hx, show realPt p = pt (p : ℂ) from rfl, mo_self]; exact pole_not
  · rw [mo_real hx]; exact real_not _

variable {j : Side} {κ : ℝ → ℂ} {b c : ℝ}

theorem ray_iff (j : Side) (x : ℝ) : x ∈ j.ray ↔ 0 < j.sign * x := Iff.rfl

theorem _root_.IGBlueprint.Lib.N14_1FinTrc.Sct.im_nonneg (h : Sct j κ b c) {t : ℝ} (ht : t ∈ I) : 0 ≤ (κ t).im := by
  rcases ht.1.eq_or_lt with rfl | h1
  · rw [h.zero]; simp
  rcases ht.2.eq_or_lt with rfl | h2
  · rw [h.one]; simp
  · exact (h.up t ⟨h1, h2⟩).le

/-- The real points of a crosscut are its ends. -/
theorem _root_.IGBlueprint.Lib.N14_1FinTrc.Sct.real_ends (h : Sct j κ b c) {t : ℝ} (ht : t ∈ I) {x : ℝ} (e : κ t = x) : x = b ∨ x = c := by
  rcases ht.1.eq_or_lt with rfl | h1
  · left; rw [h.zero] at e; exact_mod_cast e.symm
  rcases ht.2.eq_or_lt with rfl | h2
  · right; rw [h.one] at e; exact_mod_cast e.symm
  · have := h.up t ⟨h1, h2⟩; rw [e] at this; simp at this

/-- **The outer side of a crosscut.** -/
theorem outer (h : Sct j κ b c) : ∃ (m : SphereMap) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ N14_1FinTrcFwd.Cap m ∧ m pole = pt 0 ∧ m '' Ct = pt '' (κ '' I) ∧
    (∃ z : ℝ, m (realPt z) = pole) ∧
    (∀ x : ℝ, 1 ≤ x → m (realPt (σ * x)) = pole ∨ ∃ r, m (realPt (σ * x)) = realPt r ∧ (r ∈ j.opp.ray ∨ (r ∈ j.ray ∧ |b| ≤ |r|))) ∧
    ∀ x : ℝ, 1 ≤ x → ∃ r ∈ j.ray, m (realPt (-(σ * x))) = realPt r ∧ |r| ≤ |c| := by
  have ob := h.out
  have oc := h.inn
  have hl := h.lt
  rw [ray_iff] at ob oc
  set p := (b + c) / 2 with hp
  have hs : j.sign = 1 ∨ j.sign = -1 := by cases j <;> simp [Side.sign]
  have ab : |b| = j.sign * b := by rcases hs with e | e <;> rw [e] at ob ⊢; exacts [by rw [abs_of_pos (by linarith), one_mul], by rw [abs_of_neg (by linarith)]; ring]
  have ac : |c| = j.sign * c := by rcases hs with e | e <;> rw [e] at oc ⊢; exacts [by rw [abs_of_pos (by linarith), one_mul], by rw [abs_of_neg (by linarith)]; ring]
  have s2 : j.sign * j.sign = 1 := by rcases hs with e | e <;> rw [e] <;> norm_num
  rw [ab, ac] at hl
  have op : 0 < j.sign * p := by rw [hp]; linarith
  have h1 : j.sign * c < j.sign * p := by rw [hp]; linarith
  have h2 : j.sign * p < j.sign * b := by rw [hp]; linarith
  have p0 : p ≠ 0 := by rintro e; rw [e] at op; simp at op
  have hpb : b ≠ p := by rintro e; rw [← e] at h2; exact lt_irrefl _ h2
  have hpc : c ≠ p := by rintro e; rw [← e] at h1; exact lt_irrefl _ h1
  have hne : ∀ t ∈ I, κ t ≠ p := fun t ht e => (h.real_ends ht e).elim (fun h3 => hpb h3.symm) fun h3 => hpc h3.symm
  -- the crosscut after the Moebius map
  set y₁ := p * b / (p - b) with hy₁
  set y₀ := p * c / (p - c) with hy₀
  have d1 : j.sign * (p - b) < 0 := by linarith [mul_sub j.sign p b]
  have d0 : 0 < j.sign * (p - c) := by linarith [mul_sub j.sign p c]
  have sfrac : ∀ x : ℝ, j.sign * (p * x / (p - x)) = (j.sign * p) * (j.sign * x) / (j.sign * (p - x)) := fun x => by
    rcases hs with e | e <;> rw [e]
    · simp
    · rw [show (-1 : ℝ) * p * (-1 * x) = p * x by ring, show (-1 : ℝ) * (p - x) = -(p - x) by ring, div_neg]; ring
  have r1 : j.sign * y₁ < 0 := by rw [hy₁, sfrac]; exact div_neg_of_pos_of_neg (mul_pos op ob) d1
  have r0 : 0 < j.sign * y₀ := by rw [hy₀, sfrac]; exact div_pos (mul_pos op oc) d0
  have r1p : j.sign * y₁ < -(j.sign * p) := by
    rw [hy₁, sfrac, div_lt_iff_of_neg d1]; nlinarith [mul_pos op ob, mul_pos op op, mul_sub j.sign p b]
  have hK : Crs (fun t => p * κ t / (p - κ t)) y₁ y₀ := by
    refine ⟨(continuousOn_const.mul h.cont).div (continuousOn_const.sub h.cont) fun t ht => sub_ne_zero.2 (hne t ht).symm, fun s hs t ht e => ?_, ?_, ?_, fun t ht => ?_, ?_⟩
    · refine h.inj hs ht (OnePoint.coe_injective ((mo_cht p0).inj (closed_pt (h.im_nonneg hs)) (closed_pt (h.im_nonneg ht)) ?_))
      show Mo p (pt _) = Mo p (pt _)
      rw [mo_pt (hne s hs), mo_pt (hne t ht)]; exact congrArg pt e
    · simp only [h.zero, hy₁]; push_cast; ring
    · simp only [h.one, hy₀]; push_cast; ring
    · have h3 := (mo_cht p0).up ⟨κ t, h.up t ht, rfl⟩
      rw [mo_pt (hne t ⟨ht.1.le, ht.2.le⟩)] at h3
      exact N17_2Chart.mem_half.1 h3
    · nlinarith [mul_pos (neg_pos.2 r1) r0]
  obtain ⟨m₀, s, hs1, hc, h0, hct, e1, e0, -, hr⟩ := crosscut_chart hK
  have q0 : -p ≠ 0 := neg_ne_zero.2 p0
  have o1 : y₁ ∈ j.opp.ray := by cases j <;> simp only [Side.opp, Side.ray, Side.sign, mem_ofPred_eq] at r1 ⊢ <;> linarith
  have o0 : y₀ ∈ j.ray := r0
  have back : ∀ z : ℂ, z ≠ p → Mo (-p) (pt (p * z / (p - z))) = pt z := fun z hz => by
    have h3 : (p : ℂ) - z ≠ 0 := sub_ne_zero.2 hz.symm
    have h4 : (p : ℂ) ≠ 0 := by exact_mod_cast p0
    have h5 : (p : ℂ) * z / (p - z) ≠ ((-p : ℝ) : ℂ) := fun e => by
      rw [div_eq_iff h3] at e; push_cast at e
      exact h4 (by have : (p : ℂ) * p = 0 := by linear_combination e
                   exact mul_self_eq_zero.1 this)
    rw [mo_pt h5]
    congr 1
    push_cast
    have h6 : -(p : ℂ) - p * z / (p - z) = -(p * p) / (p - z) := by field_simp; ring
    rw [h6]; field_simp
  obtain ⟨A1, A2⟩ := cap_ray hc h0 hs1 e1 o1 (by rw [N9_3Fin.opp_opp]; exact o0) hr
  obtain ⟨B1, -⟩ := cap_ray hc h0 (s := -s) (by rcases hs1 with rfl | rfl <;> simp) e0 o0 o1 (fun x hx => by rw [uIcc_comm]; exact hr x hx)
  have aopp : ∀ y ∈ j.opp.ray, |y| = -(j.sign * y) ∧ j.sign * y < 0 := fun y hy => by
    cases j <;> simp only [Side.opp, Side.ray, Side.sign, mem_ofPred_eq] at hy ⊢
    · rw [abs_of_pos (by linarith)]; constructor <;> linarith
    · rw [abs_of_neg (by linarith)]; constructor <;> linarith
  have aray : ∀ y ∈ j.ray, |y| = j.sign * y := fun y hy => by
    cases j <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at hy ⊢
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  have nfrac : ∀ x : ℝ, j.sign * (-p * x / (-p - x)) = (j.sign * p) * (j.sign * x) / (j.sign * p + j.sign * x) := fun x => by
    have : -p * x / (-p - x) = p * x / (p + x) := by rw [show -p - x = -(p + x) by ring, neg_mul, neg_div_neg_eq]
    rw [this]
    rcases hs with e | e <;> rw [e]
    · simp
    · rw [show (-1 : ℝ) * p * (-1 * x) = p * x by ring, show (-1 : ℝ) * p + -1 * x = -(p + x) by ring, div_neg]; ring
  refine ⟨Mo (-p) ∘ m₀, s, hs1, ⟨(mo_cht q0).comp hc.cht, fun x hx => (mo_cht q0).up (hc.cut x hx), fun x hx => ?_, ?_⟩, ?_, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, -, e⟩ := hr x hx
    show Mo (-p) (m₀ (realPt x)) ∉ half
    rw [e]; exact mo_line _ _
  · show Mo (-p) (m₀ pole) ∉ half
    rw [h0, mo_zero q0, ← realPt_zero]; exact real_not 0
  · show Mo (-p) (m₀ pole) = _
    rw [h0, mo_zero q0]
  · rw [image_comp, hct, ← image_comp, ← image_comp, ← image_comp]
    refine image_congr fun t ht => ?_
    exact back _ (hne t ht)
  · obtain ⟨x, -, e⟩ := A2 (-p) (by cases j <;> simp only [Side.opp, Side.ray, Side.sign, mem_ofPred_eq] at op ⊢ <;> linarith) (by
      rw [(aopp _ o1).1, abs_neg, aray p op]; linarith)
    refine ⟨s * x, ?_⟩
    show Mo (-p) (m₀ (realPt (s * x))) = pole
    rw [e]; exact mo_self (-p)
  · obtain ⟨y, hy, h3, e⟩ := A1 x hx
    show Mo (-p) (m₀ (realPt (s * x))) = pole ∨ ∃ r, Mo (-p) (m₀ (realPt (s * x))) = realPt r ∧ _
    rw [e]
    by_cases h4 : y = -p
    · left; rw [h4]; exact mo_self (-p)
    right
    refine ⟨_, mo_real h4, ?_⟩
    obtain ⟨g1, g2⟩ := aopp y hy
    rw [g1, (aopp _ o1).1] at h3
    have h5 : j.sign * p + j.sign * y ≠ 0 := fun e' => h4 (by
      have : j.sign * (p + y) = 0 := by linarith
      rcases mul_eq_zero.1 this with h6 | h6
      · rw [h6] at s2; norm_num at s2
      · linarith)
    rcases lt_or_gt_of_ne h5 with h6 | h6
    · right
      have h7 : 0 < j.sign * (-p * y / (-p - y)) := by rw [nfrac]; exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg op g2) h6
      refine ⟨h7, ?_⟩
      rw [aray _ h7, ab, nfrac, le_div_iff_of_neg h6]
      have h8 : j.sign * y₁ * (j.sign * (p - b)) = j.sign * p * (j.sign * b) := by rw [hy₁, sfrac]; field_simp
      nlinarith [mul_sub j.sign p b]
    · left
      have h7 : j.sign * (-p * y / (-p - y)) < 0 := by rw [nfrac]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg op g2) h6
      cases j <;> simp only [Side.opp, Side.ray, Side.sign, mem_ofPred_eq] at h7 ⊢ <;> linarith
  · obtain ⟨y, hy, h3, e⟩ := B1 x hx
    have h4 : y ≠ -p := by rintro rfl; have : 0 < j.sign * -p := hy; linarith [mul_neg j.sign p]
    have hy' : 0 < j.sign * y := hy
    rw [aray y hy, aray y₀ o0] at h3
    have h7 : 0 < j.sign * (-p * y / (-p - y)) := by rw [nfrac]; positivity
    refine ⟨_, h7, ?_, ?_⟩
    · show Mo (-p) (m₀ (realPt (-(s * x)))) = _
      rw [show -(s * x) = -s * x by ring, e]; exact mo_real h4
    · rw [aray _ h7, ac, nfrac, div_le_iff₀ (by linarith)]
      have h8 : j.sign * y₀ * (j.sign * (p - c)) = j.sign * p * (j.sign * c) := by rw [hy₀, sfrac]; field_simp
      nlinarith [mul_sub j.sign p c]

end IGBlueprint.Lib.N14_1FinTrcPok
