import IGBlueprint.Lib.N79_1FogeoLin

/-!
# `GeoStep` of 79.1, part 2: the line `b` is pushed off the stub

`G r x`: the point over `b r` at the height `x` in a chart of the plane which straightens `b`. `push`: along a compact piece of `b` which is not touched
from both sides, a continuous height `h` of the right signs gives paths `G r (η h r)` off the sheets of the stub and of the past, close to `b`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Fogeo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N54_2Fin
open IGBlueprint.Lib.N79_1RulOrd (Straight exists_global)

variable {a b f : ℝ → ℂ} {F : Flattening}

/-! ### The sheets are a closed set -/

theorem deck_re (j : ℤ) (z : ℂ) : (deck j z).re = z.re := by simp [deck]
theorem deck_im (j : ℤ) (z : ℂ) : (deck j z).im = z.im + 2 * π * j := by simp [deck, fullTurn]

theorem sheets_closed (hf : ProperLine f) (J : Set ℤ) {S : Set ℝ} (hS : IsClosed S) : IsClosed {z | ∃ j ∈ J, ∃ s ∈ S, deck j (f s) = z} := by
  have hc : Continuous fun q : ℤ × ℝ => deck q.1 (f q.2) := by
    have h1 : Continuous fun q : ℤ × ℝ => ((q.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_of_discreteTopology (f := fun n : ℤ => (n : ℝ))).comp continuous_fst)
    have h2 : (fun q : ℤ × ℝ => deck q.1 (f q.2)) = fun q => f q.2 + fullTurn * ((q.1 : ℝ) : ℂ) * Complex.I := by
      funext q; simp [deck]
    rw [h2]
    exact (hf.cont.comp continuous_snd).add ((continuous_const.mul h1).mul continuous_const)
  have hp : IsProperMap fun q : ℤ × ℝ => deck q.1 (f q.2) := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hc, fun K hK => ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨M, hM⟩ := hf.exists_im_bound (-R) R
    have hfin : ({n : ℤ | |(n : ℝ)| ≤ M + R} : Set ℤ).Finite := by
      refine (Set.finite_Icc (-⌈M + R⌉) ⌈M + R⌉).subset fun n hn => ?_
      have h1 := abs_le.1 (show |(n : ℝ)| ≤ M + R from hn)
      have h2 := Int.le_ceil (M + R)
      constructor
      · have : (-(⌈M + R⌉ : ℤ) : ℝ) ≤ n := by linarith
        exact_mod_cast this
      · have : (n : ℝ) ≤ (⌈M + R⌉ : ℤ) := h1.2.trans h2
        exact_mod_cast this
    refine (hfin.isCompact.prod (hf.isCompact_pre (-R) R)).of_isClosed_subset (hK.isClosed.preimage hc) ?_
    rintro ⟨n, s⟩ hq
    have h1 : ‖deck n (f s)‖ ≤ R := by simpa using hR hq
    have h2 := (Complex.abs_re_le_norm _).trans h1
    have h3 := (Complex.abs_im_le_norm _).trans h1
    rw [deck_re] at h2
    rw [deck_im] at h3
    have h4 : (f s).re ∈ Icc (-R) R := abs_le.1 h2
    have h5 : |(f s).im| ≤ M := le_of_lt (hM s h4)
    refine ⟨?_, h4⟩
    show |(n : ℝ)| ≤ M + R
    have h6 : |2 * π * (n : ℝ)| ≤ M + R := by
      have := abs_sub (((f s).im) + 2 * π * n) ((f s).im)
      rw [add_sub_cancel_left] at this
      linarith
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at h6
    have h7 := Real.pi_gt_three
    nlinarith [abs_nonneg (n : ℝ)]
  have := hp.isClosedMap _ ((isClosed_discrete J).prod hS)
  convert this using 1
  ext z
  constructor
  · rintro ⟨j, hj, s, hs, e⟩; exact ⟨(j, s), ⟨hj, hs⟩, e⟩
  · rintro ⟨⟨j, s⟩, ⟨hj, hs⟩, e⟩; exact ⟨j, hj, s, hs, e⟩

theorem Mid.low_closed (h : Mid a b) {S : Set ℝ} (hS : IsClosed S) : IsClosed {z | Low a b S z} :=
  (sheets_closed h.la (Iic 0) (isClosed_Iic (a := (1 : ℝ)))).union (sheets_closed h.lb (Iic (-1)) hS)

theorem Mid.high_closed (h : Mid a b) {S : Set ℝ} (hS : IsClosed S) : IsClosed {z | High a b S z} :=
  (sheets_closed h.la (Ici 1) (isClosed_Iic (a := (1 : ℝ)))).union (sheets_closed h.lb (Ici 1) hS)

theorem Mid.low_side (h : Mid a b) {S : Set ℝ} {z : ℂ} (hz : Low a b S z) : z ∉ upSet b := by
  rcases hz with ⟨j, hj, s, -, rfl⟩ | ⟨j, hj, s, -, rfl⟩
  · exact (h.a_below hj).down (h.da j) s
  · exact (h.b_below (by omega)).down (h.db j) s

theorem Mid.high_side (h : Mid a b) {S : Set ℝ} {z : ℂ} (hz : High a b S z) : z ∉ downSet b := by
  rcases hz with ⟨j, hj, s, -, rfl⟩ | ⟨j, hj, s, -, rfl⟩
  · exact (h.a_above hj).up (h.da j) s
  · exact (h.b_above (by omega)).up (h.db j) s

/-! ### Heights over the line -/

/-- The point over `b r` at the height `x`. -/
def G (F : Flattening) (b : ℝ → ℂ) (r x : ℝ) : ℂ := F.F.symm (F.F (b r) + (x : ℂ) * Complex.I)

theorem F_G (r x : ℝ) : F.F (G F b r x) = F.F (b r) + (x : ℂ) * Complex.I := F.F.apply_symm_apply _

theorem G_zero (r : ℝ) : G F b r 0 = b r := by simp [G]

theorem G_cont (hb : ProperLine b) : Continuous fun q : ℝ × ℝ => G F b q.1 q.2 :=
  F.F.symm.continuous.comp ((F.F.continuous.comp (hb.cont.comp continuous_fst)).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))

theorem G_im (hF : Straight F b) (r x : ℝ) : (F.F (G F b r x)).im = x := by rw [F_G]; simp [hF.real r]

theorem G_up (hF : Straight F b) {r x : ℝ} (hx : 0 < x) : G F b r x ∈ upSet b := (hF.up _).1 (by rw [G_im hF]; exact hx)
theorem G_down (hF : Straight F b) {r x : ℝ} (hx : x < 0) : G F b r x ∈ downSet b := (hF.down _).1 (by rw [G_im hF]; exact hx)

theorem G_off (hF : Straight F b) {r x s : ℝ} (h : G F b r x = b s) : r = s := by
  have h1 : (F.F (G F b r x)).re = (F.F (b s)).re := by rw [h]
  rw [F_G] at h1
  exact hF.mono.injective (by simpa using h1)

/-- **The line is pushed off the sheets.** -/
theorem push (h : Mid a b) (hF : Straight F b) {S : Set ℝ} (hS : IsClosed S) {α β : ℝ}
    (hno : ∀ r ∈ Icc α β, ¬ (Low a b S (b r) ∧ High a b S (b r))) :
    ∃ m : ℝ → ℝ, Continuous m ∧ (∀ r ∈ Icc α β, (Low a b S (b r) → 0 < m r) ∧ (High a b S (b r) → m r < 0)) ∧
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ r ∈ Icc α β, ∀ η ∈ Ioc 0 η₀, ¬ Low a b S (G F b r (η * m r)) ∧ ¬ High a b S (G F b r (η * m r)) := by
  have hbc := h.lb.cont
  have hcL := h.low_closed hS
  have hcH := h.high_closed hS
  obtain ⟨m₀, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed (s := Icc α β ∩ {r | Low a b S (b r)}) (t := Icc α β ∩ {r | High a b S (b r)})
    (isClosed_Icc.inter (hcL.preimage hbc)) (isClosed_Icc.inter (hcH.preimage hbc))
    (disjoint_left.2 fun r h1 h2 => hno r h1.1 ⟨h1.2, h2.2⟩)
  set m : ℝ → ℝ := fun r => 1 - 2 * m₀ r with hm
  have hmc : Continuous m := continuous_const.sub (continuous_const.mul m₀.continuous)
  have hL : ∀ r ∈ Icc α β, Low a b S (b r) → 0 < m r := fun r hr hl => by
    have : m₀ r = 0 := h0 ⟨hr, hl⟩
    simp only [hm, this]; norm_num
  have hH : ∀ r ∈ Icc α β, High a b S (b r) → m r < 0 := fun r hr hl => by
    have : m₀ r = 1 := h1 ⟨hr, hl⟩
    simp only [hm, this]; norm_num
  have hGc : Continuous fun q : ℝ × ℝ => G F b q.1 (q.2 * m q.1) :=
    (G_cont h.lb).comp (continuous_fst.prodMk (continuous_snd.mul (hmc.comp continuous_fst)))
  have key : ∀ {K : Set ℝ} {P : Set ℂ}, IsCompact K → IsClosed P → (∀ r ∈ K, b r ∉ P) →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ r ∈ K, ∀ η ∈ Ioc 0 η₀, G F b r (η * m r) ∉ P := by
    intro K P hK hP hKP
    have h2 : IsCompact (Prod.snd '' ((K ×ˢ Icc (0 : ℝ) 1) ∩ (fun q : ℝ × ℝ => G F b q.1 (q.2 * m q.1)) ⁻¹' P)) :=
      ((hK.prod isCompact_Icc).inter_right (hP.preimage hGc)).image continuous_snd
    have h3 : (0 : ℝ) ∉ Prod.snd '' ((K ×ˢ Icc (0 : ℝ) 1) ∩ (fun q : ℝ × ℝ => G F b q.1 (q.2 * m q.1)) ⁻¹' P) := by
      rintro ⟨⟨r, x⟩, ⟨⟨hr, -⟩, h4⟩, rfl⟩
      have h5 : G F b r (0 * m r) ∈ P := h4
      rw [zero_mul, G_zero] at h5
      exact hKP r hr h5
    obtain ⟨ε, hε, h4⟩ := Metric.isOpen_iff.1 h2.isClosed.isOpen_compl 0 h3
    refine ⟨min 1 (ε / 2), lt_min one_pos (half_pos hε), fun r hr η hη h5 => ?_⟩
    have h6 := hη.2.trans (min_le_left _ _)
    have h7 := hη.2.trans (min_le_right _ _)
    refine h4 (show η ∈ ball (0 : ℝ) ε from ?_) ⟨(r, η), ⟨⟨hr, hη.1.le, h6⟩, h5⟩, rfl⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hη.1]; linarith
  obtain ⟨η₁, h2, h3⟩ := key (K := Icc α β ∩ {r | 0 ≤ m r}) (isCompact_Icc.inter_right (isClosed_le continuous_const hmc)) hcH
    fun r hr hh => absurd (hH r hr.1 hh) (not_lt.2 hr.2)
  obtain ⟨η₂, h4, h5⟩ := key (K := Icc α β ∩ {r | m r ≤ 0}) (isCompact_Icc.inter_right (isClosed_le hmc continuous_const)) hcL
    fun r hr hh => absurd (hL r hr.1 hh) (not_lt.2 hr.2)
  refine ⟨m, hmc, fun r hr => ⟨hL r hr, hH r hr⟩, min η₁ η₂, lt_min h2 h4, fun r hr η hη => ?_⟩
  have e1 : η ∈ Ioc 0 η₁ := ⟨hη.1, hη.2.trans (min_le_left _ _)⟩
  have e2 : η ∈ Ioc 0 η₂ := ⟨hη.1, hη.2.trans (min_le_right _ _)⟩
  rcases lt_trichotomy (m r) 0 with h6 | h6 | h6
  · exact ⟨h5 r ⟨hr, h6.le⟩ η e2, fun hh => h.high_side hh (G_down hF (mul_neg_of_pos_of_neg hη.1 h6))⟩
  · exact ⟨h5 r ⟨hr, h6.le⟩ η e2, h3 r ⟨hr, h6.ge⟩ η e1⟩
  · exact ⟨fun hh => h.low_side hh (G_up hF (mul_pos hη.1 h6)), h3 r ⟨hr, h6.le⟩ η e1⟩

end IGBlueprint.Lib.N79_1Fogeo
