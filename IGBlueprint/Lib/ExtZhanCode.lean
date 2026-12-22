import IGBlueprint.Lib.ExtZhanChart
import IGBlueprint.Lib.ExtZhanRead
import IGBlueprint.Lib.N3_2Conjugate
import IGBlueprint.Lib.N3_2Decode

/-! # The inverse chart on the positive ray as a code of the curve -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate Classical
open IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N6_6Region QuantumZipper.CA

namespace IGBlueprint.Lib.ExtZhan

variable {c d : Curve} {p : Pocket}

/-- The inverse of the chart on the positive ray. -/
def Jr (p : Pocket) (y : ℝ) : ℝ := if h : ∃ x, 0 < x ∧ phr p x = y then h.choose else 0

theorem Jr_spec (hc : Free c) (hp : N9_8.ispec c 1 p) {y : ℝ} (hy : 0 < y) :
    0 < Jr p y ∧ phr p (Jr p y) = y := by
  have h := phr_surj hc hp hy
  rw [Jr, dif_pos h]; exact h.choose_spec

theorem le_iff (hp : N9_8.ispec c 1 p) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    phr p x ≤ phr p y ↔ x ≤ y := (phr_mono hp).le_iff_le hx hy

theorem Jr_le_iff (hc : Free c) (hp : N9_8.ispec c 1 p) {y s : ℝ} (hy : 0 < y) (hs : 0 < s) :
    Jr p y ≤ s ↔ y ≤ phr p s := by
  obtain ⟨h1, h2⟩ := Jr_spec hc hp hy
  rw [← le_iff hp h1 hs, h2]

theorem Jr_eq (hc : Free c) (hp : N9_8.ispec c 1 p) {y s : ℝ} (hs : 0 < s) (h : phr p s = y) :
    Jr p y = s := by
  obtain ⟨h1, h2⟩ := Jr_spec hc hp (y := y) (h ▸ (phr_pos hp hs).1)
  exact (phr_mono hp).injOn h1 hs (h2.trans h.symm)

theorem Jr_mono (hc : Free c) (hp : N9_8.ispec c 1 p) : StrictMonoOn (Jr p) (Ioi 0) := by
  intro x hx y hy hxy
  obtain ⟨h1, h2⟩ := Jr_spec hc hp hx
  obtain ⟨h3, h4⟩ := Jr_spec hc hp hy
  exact ((phr_mono hp).lt_iff_lt h1 h3).1 (by rw [h2, h4]; exact hxy)

/-- The code of the curve. -/
def Jc (c : Curve) (q : QP) : ℝ := if Free c then Jr (incident c 1) (rv q) else 1

theorem measurable_Jc : Measurable Jc := by
  refine measurable_pi_iff.2 fun q => measurable_of_Iic fun s => ?_
  have hm : Measurable fun c => (value (fillChart (wallChart .right c) (realPt s))).re :=
    Complex.measurable_re.comp (N1_1.measurable_value.comp (measurable_fill .right (realPt s)))
  have h1 : MeasurableSet {c : Curve | rv q ≤ (value (fillChart (wallChart .right c) (realPt s))).re} :=
    measurableSet_le measurable_const hm
  have h2 : (fun c => Jc c q) ⁻¹' Iic s =
      ({c | Free c} ∩ ({c | rv q ≤ (value (fillChart (wallChart .right c) (realPt s))).re} ∩
        {_c | 0 < s})) ∪ ({c | Free c}ᶜ ∩ {_c | 1 ≤ s}) := by
    ext c
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_setOf_eq, mem_compl_iff]
    by_cases hc : Free c
    · have e : (value (fillChart (wallChart .right c) (realPt s))).re = phr (incident c 1) s := by
        rw [wall_eq (s := .right) hc.spec]; rfl
      rw [Jc, if_pos hc, e]
      constructor
      · intro h
        have hs := (Jr_spec hc hc.spec (rv_pos q)).1.trans_le h
        exact .inl ⟨hc, (Jr_le_iff hc hc.spec (rv_pos q) hs).1 h, hs⟩
      · rintro (⟨_, h, hs⟩ | ⟨h, _⟩)
        · exact (Jr_le_iff hc hc.spec (rv_pos q) hs).2 h
        · exact absurd hc h
    · rw [Jc, if_neg hc]
      exact ⟨fun h => .inr ⟨hc, h⟩, fun h => h.elim (fun h => absurd h.1 hc) fun h => h.2⟩
  rw [h2]
  exact (measurable_free.inter (h1.inter (.const _))).union (measurable_free.compl.inter (.const _))

theorem phr_eq_of_code (hc : Free c) (hd : Free d) (h : Jc c = Jc d) {s : ℝ} (hs : 0 < s) :
    phr (incident c 1) s = phr (incident d 1) s := by
  have key : ∀ {c d : Curve}, Free c → Free d → Jc c = Jc d →
      phr (incident d 1) s ≤ phr (incident c 1) s := fun {c d} hc hd h => by
    by_contra hlt
    push Not at hlt
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
    have hq : (0 : ℝ) < q := (phr_pos hc.spec hs).1.trans h1
    let q' : QP := ⟨q, by exact_mod_cast hq⟩
    have e := congrFun h q'
    rw [Jc, Jc, if_pos hc, if_pos hd] at e
    have h3 := (Jr_le_iff hd hd.spec (rv_pos q') hs).2 h2.le
    rw [← e] at h3
    exact h1.not_ge ((Jr_le_iff hc hc.spec (rv_pos q') hs).1 h3)
  exact le_antisymm (key hd hc h.symm) (key hc hd h)

theorem Jc_inj (hc : Free c) (hd : Free d) (h : Jc c = Jc d) : c = d := by
  refine free_inj hc hd ?_
  have hA := fun {e : Curve} (he : Free e) =>
    (phi_diff he.spec).analyticOnNhd Complex.isOpen_slitPlane
  have hfr : ∃ᶠ z in 𝓝[≠] (1 : ℂ), phi (incident c 1) z = phi (incident d 1) z := by
    have ht : Tendsto (fun n : ℕ => (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
        rw [add_zero] at this
        have := (Complex.continuous_ofReal.tendsto _).comp this
        rwa [Complex.ofReal_one] at this
      · intro h1
        have h2 : (1 : ℝ) + 1 / ((n : ℝ) + 1) = 1 :=
          Complex.ofReal_eq_one.1 (mem_singleton_iff.1 h1)
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    refine ht.frequently (Eventually.frequently (Eventually.of_forall fun n => ?_))
    have hs : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by positivity
    rw [(phr_pos hc.spec hs).2.2, (phr_pos hd.spec hs).2.2, phr_eq_of_code hc hd h hs]
  have he := (hA hc).eqOn_of_preconnected_of_frequently_eq (hA hd)
    (StarConvex.isPathConnected Complex.starConvex_one_slitPlane
      Complex.one_mem_slitPlane).isConnected.isPreconnected Complex.one_mem_slitPlane hfr
  rintro _ ⟨z, hz, rfl⟩
  have hz' : 0 < z.im := hz
  have h1 := he (slit_of_upper hz')
  simp only [phi_up hz'.le] at h1
  rw [(upper_positive hc.spec hz').2, (upper_positive hd.spec hz').2, h1]

theorem exists_code_decode : ∃ D : (QP → ℝ) → Curve, Measurable D ∧ ∀ c, Free c → D (Jc c) = c := by
  let ψ := fun y : QP → ℝ => Classical.epsilon (fun c => Free c ∧ Jc c = y)
  have h (c : Curve) (hc : Free c) : id c = ψ (Jc c) := by
    have hψ : Free (ψ (Jc c)) ∧ Jc (ψ (Jc c)) = Jc c :=
      Classical.epsilon_spec (p := fun d : Curve => Free d ∧ Jc d = Jc c) ⟨c, hc, rfl⟩
    exact Jc_inj hc hψ.1 hψ.2.symm
  obtain ⟨g, hg, he⟩ := AeFactor.exists_factor measurable_Jc measurable_id measurable_free (ψ := ψ) h
  exact ⟨g, hg, fun c hc => (he c hc).symm⟩

/-- **The code of the reversed curve.** -/
theorem Jc_star (hc : Free c) (q : QP) : Jc (starPath c) q = (Jc c (qi q))⁻¹ := by
  have hs := hc.star
  rw [Jc, Jc, if_pos hc, if_pos hs]
  obtain ⟨h1, h2⟩ := Jr_spec hc hc.spec (rv_pos (qi q))
  refine Jr_eq hs hs.spec (inv_pos.2 h1) ?_
  have h3 := conjugate_chart (s := .right) hc.spec hs.spec
    (N9_8.realPt_mem_closure_half (Jr (incident c 1) (rv (qi q)))⁻¹)
  have h4 : (incident (starPath c) 1).chart (realPt (Jr (incident c 1) (rv (qi q)))⁻¹) =
      realPt (rv q) := by
    rw [h3, Function.comp_apply, Function.comp_apply, anti_real (inv_ne_zero h1.ne'), inv_inv,
      (phr_pos hc.spec h1).2.1, h2, anti_real (rv_pos _).ne', rv_qi, inv_inv]
  rw [phr, h4]; rfl

/-- The code of a curve whose chart is a limit of the flow. -/
theorem JLim.rel {W : ℝ → ℝ} (hc : Free c) (hJ : JLim W (Jr (incident c 1))) :
    Rel (Gv W hJ.alive) (Jc c) := by
  have hp := hc.spec
  have e : ∀ q, Jc c q = Jr (incident c 1) (rv q) := fun q => if_pos hc
  have hs : ∀ y : ℝ, 0 < y → 0 < Jr (incident c 1) y := fun y hy => (Jr_spec hc hp hy).1
  refine ⟨fun q => by rw [e]; exact hs _ (rv_pos q), fun a b h => ?_, by rw [e, rv_q1, hJ.one], ?_, ?_,
    fun a b c d h1 h2 h3 h4 => ?_⟩
  · rw [e, e] at h
    exact rv_inj ((Jr_mono hc hp).injOn (rv_pos a) (rv_pos b) h)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have h1 := (phr_pos hp (half_pos hε)).1
    obtain ⟨N, hN⟩ := exists_nat_gt (phr (incident c 1) (ε / 2))⁻¹
    refine ⟨N, fun n hn => ?_⟩
    have h2 : rv (qa n) ≤ phr (incident c 1) (ε / 2) := by
      rw [rv_qa]
      refine inv_le_of_inv_le₀ h1 (hN.le.trans ?_)
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h3 := (Jr_le_iff hc hp (rv_pos _) (half_pos hε)).2 h2
    rw [Real.dist_eq, sub_zero, e, abs_of_pos (hs _ (rv_pos _))]
    linarith
  · rw [tendsto_atTop_atTop]
    intro b
    have hb : 0 < max b 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨N, hN⟩ := exists_nat_gt (phr (incident c 1) (max b 1))
    refine ⟨N, fun n hn => ?_⟩
    rw [e]
    by_contra hlt
    push Not at hlt
    have h3 := (Jr_le_iff hc hp (rv_pos _) hb).1 (hlt.le.trans (le_max_left _ _))
    rw [rv_qd] at h3
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · rw [e, e, e, e]
    exact hJ.cross (rv_pos _) (rv_pos _) (rv_pos _) (rv_pos _) (rv_inj.ne h1) (rv_inj.ne h2)
      (rv_inj.ne h3) (rv_inj.ne h4)

end IGBlueprint.Lib.ExtZhan
