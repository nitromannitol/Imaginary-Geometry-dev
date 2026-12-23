import IGBlueprint.Lib.N77_4Stubs
import IGBlueprint.Lib.N4_1ClosedCurveMap
import IGBlueprint.S76LimitData

/-! # 77.4, first half: the lifts of two paths with the same stubs -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N77_4Match

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked)
open IGBlueprint.Lib.N77_4Stubs

local notation "I01" => Icc (0 : ℝ) 1

attribute [local instance] sphMetric sph_secondCountable

/-- Two lines with the same exponential lift the same curve. -/
theorem same_curve {a b : Passage} (ha : a.line) (hb : b.line)
    (h : ∀ u, Complex.exp (b.pos u) = Complex.exp (a.pos u)) :
    b.packedLine.map expPacked = a.packedLine.map expPacked := by
  have key : ∀ (a : Passage), a.line →
      a.packedLine.map expPacked = Curve.ofFun (fun u => expPacked (N29_5.packedPath a.pos u)) := by
    intro a hl
    set G : ℝ → Sph := fun u => expPacked (N29_5.packedPath a.pos u) with hG
    have hf := N29_5.properLine_of_line hl
    have hmid : ∀ u ∈ Ioo (0 : ℝ) 1, G u = pt (Complex.exp (a.pos (N29_5.logit u))) := by
      intro u hu
      have h1 : N29_5.packedPath a.pos u = packed (a.pos (N29_5.logit u)) := by
        unfold N29_5.packedPath N29_5.phi
        rw [if_neg (not_le.2 hu.1), if_neg (not_le.2 hu.2)]
        exact (N29_5.packed_eq _).symm
      simp only [hG, h1, N34_3.expPacked_packed_gap]
    have h0 : G 0 = pt 0 := by
      have : N29_5.packedPath a.pos 0 = pt (-1) := by simp [N29_5.packedPath, N29_5.phi]
      simp only [hG, this, N34_3.expPacked_neg_one]
    have h1 : G 1 = pole := by
      have : N29_5.packedPath a.pos 1 = pt 1 := by
        unfold N29_5.packedPath N29_5.phi
        rw [if_neg (by norm_num), if_pos le_rfl]
      simp only [hG, this, N34_3.expPacked_one]
    have hposc : ContinuousOn (fun u => a.pos (N29_5.logit u)) (Ioo 0 1) :=
      hl.2.1.comp_continuousOn continuousOn_logit
    have hGc : ContinuousOn G I01 := by
      intro u hu
      rcases eq_or_lt_of_le hu.1 with h | h
      · subst h
        have : Tendsto G (𝓝[>] 0) (𝓝 (pt 0)) := by
          have h2 : Tendsto (fun u => Complex.exp (a.pos (N29_5.logit u))) (𝓝[>] 0) (𝓝 0) :=
            Complex.tendsto_exp_comap_re_atBot.comp
              (tendsto_comap_iff.2 (hl.2.2.2.1.comp tendsto_logit_zero))
          refine ((OnePoint.continuous_coe.tendsto 0).comp h2).congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with v hv using (hmid v hv).symm
        have h3 : ContinuousWithinAt G (Ici 0) 0 := by
          rw [← continuousWithinAt_Ioi_iff_Ici]
          show Tendsto G (𝓝[>] 0) (𝓝 (G 0))
          rwa [h0]
        exact h3.mono Icc_subset_Ici_self
      rcases eq_or_lt_of_le hu.2 with h' | h'
      · subst h'
        have : Tendsto G (𝓝[<] 1) (𝓝 pole) := by
          have h2 : Tendsto (fun u => Complex.exp (a.pos (N29_5.logit u))) (𝓝[<] 1) (coclosedCompact ℂ) := by
            rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
            exact Complex.tendsto_exp_comap_re_atTop.comp
              (tendsto_comap_iff.2 (hl.2.2.2.2.comp tendsto_logit_one))
          refine (OnePoint.tendsto_coe_infty.comp h2).congr' ?_
          filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with v hv using (hmid v hv).symm
        have h3 : ContinuousWithinAt G (Iic 1) 1 := by
          rw [← continuousWithinAt_Iio_iff_Iic]
          show Tendsto G (𝓝[<] 1) (𝓝 (G 1))
          rwa [h1]
        exact h3.mono Icc_subset_Iic_self
      have hm : u ∈ Ioo (0 : ℝ) 1 := ⟨h, h'⟩
      have h2 : ContinuousOn G (Ioo 0 1) :=
        (OnePoint.continuous_coe.comp_continuousOn (Complex.continuous_exp.comp_continuousOn hposc)).congr
          fun v hv => hmid v hv
      exact (h2.continuousAt (isOpen_Ioo.mem_nhds hm)).continuousWithinAt
    rw [N29_5.packedLine_eq]
    have hF := (N29_5.line_facts hf).1
    exact map_ofFun hF (N62_7Fin.contOn_image hF hGc)
  rw [key a ha, key b hb]
  congr 1
  funext u
  unfold N29_5.packedPath N29_5.phi
  split_ifs with h0 h1
  · rfl
  · rfl
  · rw [← N29_5.packed_eq, ← N29_5.packed_eq, N34_3.expPacked_packed_gap, N34_3.expPacked_packed_gap, h]

/-- A line which lifts a curve runs through it with an increasing change of time. -/
theorem clock (a : Passage) (X : Curve) (hl : a.line) (hX : a.packedLine.map expPacked = X) :
    ∃ e : ℝ ≃o Ioo (0 : ℝ) 1, (∀ u, X.run (e u) = pt (Complex.exp (a.pos u))) ∧
      X.run 0 = pt 0 ∧ X.run 1 = pole := by
  obtain ⟨L, -, -, -, h00, h11⟩ := hasLog_of_lifts a X hl hX
  have hf := N29_5.properLine_of_line hl
  set G : ℝ → Sph := fun u => expPacked (N29_5.packedPath a.pos u) with hG
  have hmid : ∀ u ∈ Ioo (0 : ℝ) 1, G u = pt (Complex.exp (a.pos (N29_5.logit u))) := by
    intro u hu
    have h1 : N29_5.packedPath a.pos u = packed (a.pos (N29_5.logit u)) := by
      unfold N29_5.packedPath N29_5.phi
      rw [if_neg (not_le.2 hu.1), if_neg (not_le.2 hu.2)]
      exact (N29_5.packed_eq _).symm
    simp only [hG, h1, N34_3.expPacked_packed_gap]
  have h0 : G 0 = pt 0 := by
    have : N29_5.packedPath a.pos 0 = pt (-1) := by simp [N29_5.packedPath, N29_5.phi]
    simp only [hG, this, N34_3.expPacked_neg_one]
  have h1 : G 1 = pole := by
    have : N29_5.packedPath a.pos 1 = pt 1 := by
      unfold N29_5.packedPath N29_5.phi
      rw [if_neg (by norm_num), if_pos le_rfl]
    simp only [hG, this, N34_3.expPacked_one]
  have hposc : ContinuousOn (fun u => a.pos (N29_5.logit u)) (Ioo 0 1) :=
    hl.2.1.comp_continuousOn continuousOn_logit
  have hGc : ContinuousOn G I01 := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h | h
    · subst h
      have : Tendsto G (𝓝[>] 0) (𝓝 (pt 0)) := by
        have h2 : Tendsto (fun u => Complex.exp (a.pos (N29_5.logit u))) (𝓝[>] 0) (𝓝 0) :=
          Complex.tendsto_exp_comap_re_atBot.comp
            (tendsto_comap_iff.2 (hl.2.2.2.1.comp tendsto_logit_zero))
        refine ((OnePoint.continuous_coe.tendsto 0).comp h2).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with v hv using (hmid v hv).symm
      have h3 : ContinuousWithinAt G (Ici 0) 0 := by
        rw [← continuousWithinAt_Ioi_iff_Ici]
        show Tendsto G (𝓝[>] 0) (𝓝 (G 0))
        rwa [h0]
      exact h3.mono Icc_subset_Ici_self
    rcases eq_or_lt_of_le hu.2 with h' | h'
    · subst h'
      have : Tendsto G (𝓝[<] 1) (𝓝 pole) := by
        have h2 : Tendsto (fun u => Complex.exp (a.pos (N29_5.logit u))) (𝓝[<] 1) (coclosedCompact ℂ) := by
          rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
          exact Complex.tendsto_exp_comap_re_atTop.comp
            (tendsto_comap_iff.2 (hl.2.2.2.2.comp tendsto_logit_one))
        refine (OnePoint.tendsto_coe_infty.comp h2).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with v hv using (hmid v hv).symm
      have h3 : ContinuousWithinAt G (Iic 1) 1 := by
        rw [← continuousWithinAt_Iio_iff_Iic]
        show Tendsto G (𝓝[<] 1) (𝓝 (G 1))
        rwa [h1]
      exact h3.mono Icc_subset_Iic_self
    have hm : u ∈ Ioo (0 : ℝ) 1 := ⟨h, h'⟩
    have h2 : ContinuousOn G (Ioo 0 1) :=
      (OnePoint.continuous_coe.comp_continuousOn (Complex.continuous_exp.comp_continuousOn hposc)).congr
        fun v hv => hmid v hv
    exact (h2.continuousAt (isOpen_Ioo.mem_nhds hm)).continuousWithinAt
  have hXG : X = Curve.ofFun G := by
    rw [← hX, N29_5.packedLine_eq]
    have hF := (N29_5.line_facts hf).1
    exact map_ofFun hF (N62_7Fin.contOn_image hF hGc)
  obtain ⟨φ, hφ⟩ := exists_clocked hGc
  have hφr := hφ.run
  rw [← hXG] at hφr
  have hne : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ c ∈ Icc x y, G c ≠ G x := by
    intro x y hx hxy hy
    by_contra hcon
    push Not at hcon
    set v := x + (y - x) / 3 with hv
    set w := x + (y - x) * (2 / 3) with hw
    have hvw : v ≤ w := by rw [hv, hw]; linarith
    have hsub : Icc v w ⊆ Ioo (0 : ℝ) 1 := fun z hz =>
      ⟨lt_of_lt_of_le (by rw [hv]; linarith) hz.1, lt_of_le_of_lt hz.2 (by rw [hw]; linarith)⟩
    have hsub' : Icc v w ⊆ Icc x y := fun z hz =>
      ⟨(show x ≤ v by rw [hv]; linarith).trans hz.1, hz.2.trans (by rw [hw]; linarith)⟩
    have hexp : ∀ z ∈ Icc v w, Complex.exp (a.pos (N29_5.logit v)) = Complex.exp (a.pos (N29_5.logit z)) := by
      intro z hz
      have h2 : G z = G v := by rw [hcon z (hsub' hz), hcon v (hsub' (left_mem_Icc.2 hvw))]
      rw [hmid z (hsub hz), hmid v (hsub (left_mem_Icc.2 hvw))] at h2
      exact (OnePoint.coe_injective h2).symm
    have h3 := exp_lift_eq (L := fun _ => a.pos (N29_5.logit v)) (M := fun z => a.pos (N29_5.logit z)) hvw
      continuousOn_const (hposc.mono hsub) hexp rfl
    have h4 := injOn_logit (hsub (left_mem_Icc.2 hvw)) (hsub (right_mem_Icc.2 hvw)) (hl.2.2.1 h3)
    rw [hv, hw] at h4
    linarith
  have hs := hφ.toClk
  have hsm : StrictMonoOn φ I01 := by
    intro x hx y hy hxy
    refine lt_of_le_of_ne (hs.mono hx hy hxy.le) fun he => ?_
    obtain ⟨c, hc, h2⟩ := hne x y hx.1 hxy hy.2
    have hc' : c ∈ I01 := ⟨hx.1.trans hc.1, hc.2.trans hy.2⟩
    refine h2 ?_
    have e1 := hφr c hc'
    have e2 := hφr x hx
    rw [← e1, ← e2]
    congr 1
    exact le_antisymm (he ▸ hs.mono hc' hy hc.2) (hs.mono hx hc' hc.1)
  have hop : ∀ u ∈ Ioo (0 : ℝ) 1, φ u ∈ Ioo (0 : ℝ) 1 := by
    intro u hu
    have h0' : (0 : ℝ) ∈ I01 := ⟨le_rfl, zero_le_one⟩
    have h1' : (1 : ℝ) ∈ I01 := ⟨zero_le_one, le_rfl⟩
    have a1 := hsm h0' (Ioo_subset_Icc_self hu) hu.1
    have a2 := hsm (Ioo_subset_Icc_self hu) h1' hu.2
    rw [hs.zero] at a1
    rw [hs.one] at a2
    exact ⟨a1, a2⟩
  let ψ : ℝ → Ioo (0 : ℝ) 1 := fun u => ⟨φ (N29_5.logistic u), hop _ (N29_5.logistic_mem u)⟩
  have hψm : StrictMono ψ := fun x y hxy =>
    hsm (Ioo_subset_Icc_self (N29_5.logistic_mem x)) (Ioo_subset_Icc_self (N29_5.logistic_mem y))
      (N29_5.strictMono_logistic hxy)
  have hψs : Function.Surjective ψ := by
    intro y
    obtain ⟨x, hx, e⟩ := hs.surj (Ioo_subset_Icc_self y.2)
    have hx' : x ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hx.1 fun h => ?_, lt_of_le_of_ne hx.2 fun h => ?_⟩
      · rw [← h, hs.zero] at e; exact y.2.1.ne e
      · rw [h, hs.one] at e; exact y.2.2.ne' e
    refine ⟨N29_5.logit x, Subtype.ext ?_⟩
    show φ (N29_5.logistic (N29_5.logit x)) = y
    rw [N29_5.logistic_logit hx', e]
  refine ⟨StrictMono.orderIsoOfSurjective ψ hψm hψs, fun u => ?_, h00, h11⟩
  show X.run (φ (N29_5.logistic u)) = _
  rw [hφr _ (Ioo_subset_Icc_self (N29_5.logistic_mem u)), hmid _ (N29_5.logistic_mem u),
    N29_5.logit_logistic]

/-- A curve with a logarithm is constant on no interval. -/
theorem run_nonconstant {a : Passage} {X : Curve} (hl : a.line) (e : ℝ ≃o Ioo (0 : ℝ) 1)
    (he : ∀ u, X.run (e u) = pt (Complex.exp (a.pos u))) {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) :
    ∃ c ∈ Icc p q, X.run c ≠ X.run p := by
  by_contra hcon
  push Not at hcon
  set v := p + (q - p) / 3 with hv
  set w := p + (q - p) * (2 / 3) with hw
  have hvw : v < w := by rw [hv, hw]; linarith
  have hsub : Icc v w ⊆ Ioo (0 : ℝ) 1 := fun z hz =>
    ⟨lt_of_lt_of_le (by rw [hv]; linarith) hz.1, lt_of_le_of_lt hz.2 (by rw [hw]; linarith)⟩
  have hsub' : Icc v w ⊆ Icc p q := fun z hz =>
    ⟨(show p ≤ v by rw [hv]; linarith).trans hz.1, hz.2.trans (by rw [hw]; linarith)⟩
  set v' := e.symm ⟨v, hsub (left_mem_Icc.2 hvw.le)⟩ with hv'
  set w' := e.symm ⟨w, hsub (right_mem_Icc.2 hvw.le)⟩ with hw'
  have hvw' : v' < w' := e.symm.strictMono hvw
  have hmem : ∀ z ∈ Icc v' w', (e z : ℝ) ∈ Icc v w := by
    intro z hz
    have h1 := e.monotone hz.1
    have h2 := e.monotone hz.2
    rw [hv', e.apply_symm_apply] at h1
    rw [hw', e.apply_symm_apply] at h2
    exact ⟨h1, h2⟩
  have hexp : ∀ z ∈ Icc v' w', Complex.exp (a.pos v') = Complex.exp (a.pos z) := by
    intro z hz
    have h1 : X.run (e z) = X.run (e v') := by
      rw [hcon _ (hsub' (hmem z hz)), hcon _ (hsub' (hmem v' (left_mem_Icc.2 hvw'.le)))]
    rw [he, he] at h1
    exact (OnePoint.coe_injective h1).symm
  have h3 := exp_lift_eq (L := fun _ => a.pos v') (M := a.pos) hvw'.le continuousOn_const
    hl.2.1.continuousOn hexp rfl
  exact hvw'.ne (hl.2.2.1 h3)

/-- Two curves without stationary intervals which are equal differ by an increasing change of time. -/
theorem same_clock {F G : ℝ → Sph} (hF : ContinuousOn F I01) (hG : ContinuousOn G I01)
    (nF : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, F c ≠ F a)
    (nG : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, G c ≠ G a)
    (h : Curve.ofFun F = Curve.ofFun G) :
    ∃ ψ : unitInterval ≃o unitInterval, ∀ s : unitInterval, F s = G (ψ s) := by
  have iso : ∀ (K : ℝ → Sph) (hK : ContinuousOn K I01)
      (_ : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, K c ≠ K a),
      ∃ e : unitInterval ≃o unitInterval, ∀ s : unitInterval, (Curve.ofFun K).run (e s) = K s := by
    intro K hK nK
    obtain ⟨φ, hφ⟩ := exists_clocked hK
    have hs := hφ.toClk
    have hsm := hφ.strict nK
    let ψ : unitInterval → unitInterval := fun u => ⟨φ u, hs.maps u.2⟩
    have hψm : StrictMono ψ := fun x y hxy => hsm x.2 y.2 hxy
    have hψs : Function.Surjective ψ := fun y => by
      obtain ⟨x, hx, e⟩ := hs.surj y.2
      exact ⟨⟨x, hx⟩, Subtype.ext e⟩
    exact ⟨StrictMono.orderIsoOfSurjective ψ hψm hψs, fun s => hφ.run s s.2⟩
  obtain ⟨e1, h1⟩ := iso F hF nF
  obtain ⟨e2, h2⟩ := iso G hG nG
  refine ⟨e1.trans e2.symm, fun s => ?_⟩
  rw [← h1 s, h, ← h2 (e1.trans e2.symm s)]
  simp

/-- A part of a curve without stationary intervals, and the two parts being one curve. -/
theorem part_clock {X1 X2 : Curve} {p1 q1 p2 q2 : ℝ}
    (n1 : ∀ p q : ℝ, 0 ≤ p → p < q → q ≤ 1 → ∃ c ∈ Icc p q, X1.run c ≠ X1.run p)
    (n2 : ∀ p q : ℝ, 0 ≤ p → p < q → q ≤ 1 → ∃ c ∈ Icc p q, X2.run c ≠ X2.run p)
    (c1 : ContinuousOn X1.run I01) (c2 : ContinuousOn X2.run I01)
    (a1 : 0 ≤ p1) (b1 : p1 < q1) (d1 : q1 ≤ 1) (a2 : 0 ≤ p2) (b2 : p2 < q2) (d2 : q2 ≤ 1)
    (h : X1.part p1 q1 = X2.part p2 q2) :
    ∃ ψ : unitInterval ≃o unitInterval, ∀ s : unitInterval,
      X1.run (p1 + (q1 - p1) * s) = X2.run (p2 + (q2 - p2) * (ψ s : ℝ)) := by
  have key : ∀ (X : Curve) (p q : ℝ), 0 ≤ p → p < q → q ≤ 1 → ContinuousOn X.run I01 →
      (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, X.run c ≠ X.run a) →
      ContinuousOn (fun s => X.run (p + (q - p) * s)) I01 ∧
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, X.run (p + (q - p) * c) ≠ X.run (p + (q - p) * a) := by
    intro X p q hp hpq hq hc hn
    have hd : 0 < q - p := sub_pos.2 hpq
    constructor
    · refine hc.comp (by fun_prop) fun s hs => ?_
      have h1 := mul_nonneg hd.le hs.1
      have h2 := mul_le_of_le_one_right hd.le hs.2
      exact ⟨by linarith, by linarith⟩
    · intro a b ha hab hb
      have h1 := mul_nonneg hd.le ha
      have h2 := mul_lt_mul_of_pos_left hab hd
      have h3 := mul_le_of_le_one_right hd.le hb
      obtain ⟨c, hc', hne⟩ := hn (p + (q - p) * a) (p + (q - p) * b) (by linarith) (by linarith)
        (by linarith)
      have e : p + (q - p) * ((c - p) / (q - p)) = c := by
        rw [mul_div_cancel₀ _ hd.ne']; ring
      refine ⟨(c - p) / (q - p), ⟨?_, ?_⟩, by rwa [e]⟩
      · rw [le_div_iff₀ hd]; linarith [hc'.1]
      · rw [div_le_iff₀ hd]; linarith [hc'.2]
  have k1 := key X1 p1 q1 a1 b1 d1 c1 n1
  have k2 := key X2 p2 q2 a2 b2 d2 c2 n2
  exact same_clock k1.1 k2.1 k1.2 k2.2 h

/-- Two lines over the same curve values, along a preconnected set of times, differ by a constant. -/
theorem lift_const {L M : ℝ → ℂ} {S : Set ℝ} (hS : OrdConnected S) (hL : ContinuousOn L S)
    (hM : ContinuousOn M S) (he : ∀ z ∈ S, Complex.exp (L z) = Complex.exp (M z)) {v w : ℝ}
    (hv : v ∈ S) (hw : w ∈ S) : L w - M w = L v - M v := by
  have key : ∀ v ∈ S, ∀ w ∈ S, v ≤ w → L w - M w = L v - M v := by
    intro v hv w hw hvw
    have hsub : Icc v w ⊆ S := hS.out hv hw
    have h := exp_lift_eq (L := L) (M := fun z => M z + (L v - M v)) hvw (hL.mono hsub)
      ((hM.mono hsub).add continuousOn_const) (fun z hz => by
        rw [Complex.exp_add, Complex.exp_sub, he v hv, div_self (Complex.exp_ne_zero _), mul_one]
        exact he z (hsub hz)) (by ring)
    rw [h]; ring
  rcases le_total v w with h | h
  · exact key v hv w hw h
  · exact (key w hw v hv h).symm

/-- The inverse of a change of time, as a function on the line. -/
theorem inv_clock (e : ℝ ≃o Ioo (0 : ℝ) 1) : ∃ g : ℝ → ℝ, ContinuousOn g (Ioo 0 1) ∧ (∀ u, g (e u) = u) ∧
    ∀ x ∈ Ioo (0 : ℝ) 1, (e (g x) : ℝ) = x := by
  let g : ℝ → ℝ := fun x => if h : x ∈ Ioo (0 : ℝ) 1 then e.symm ⟨x, h⟩ else 0
  have hg : ∀ y : Ioo (0 : ℝ) 1, g y = e.symm y := fun y => by
    show dite _ _ _ = _
    rw [dif_pos y.2]
  refine ⟨g, ?_, fun u => by rw [hg, e.symm_apply_apply], fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    exact e.symm.continuous.congr fun y => (hg y).symm
  · rw [hg ⟨x, hx⟩, e.apply_symm_apply]

/-- The turning of a path between two times is the rise of its line. -/
theorem turn_eq {a : Passage} {X : Curve} (l : a.line) (e : ℝ ≃o Ioo (0 : ℝ) 1)
    (r : ∀ u, X.run (e u) = pt (Complex.exp (a.pos u))) (u v : ℝ) :
    Classical.epsilon X.argLift (e v) - Classical.epsilon X.argLift (e u) =
      (a.pos v).im - (a.pos u).im := by
  have ucis : ∀ w : ℂ, Complex.exp w / (‖Complex.exp w‖ : ℂ) = cis w.im := by
    intro w
    unfold cis
    rw [Complex.norm_exp, Complex.ofReal_exp, div_eq_iff (Complex.exp_ne_zero _), ← Complex.exp_add,
      add_comm, Complex.re_add_im]
  obtain ⟨g, gc, gl, eg⟩ := inv_clock e
  have ex : X.argLift (fun x => (a.pos (g x)).im) := by
    refine ⟨Complex.continuous_im.comp_continuousOn (l.2.1.comp_continuousOn gc), fun t ht => ?_⟩
    have h : X.run t = pt (Complex.exp (a.pos (g t))) := by rw [← r, eg t ht]
    rw [h]
    exact ⟨OnePoint.coe_ne_infty _, fun h0 => Complex.exp_ne_zero _ (OnePoint.coe_injective h0),
      (ucis _).symm⟩
  have sp : X.argLift (Classical.epsilon X.argLift) := Classical.epsilon_spec ⟨_, ex⟩
  set θ := Classical.epsilon X.argLift with hθ
  have he : ∀ x ∈ Ioo (0 : ℝ) 1, Complex.exp ((θ x : ℂ) * Complex.I) =
      Complex.exp (((a.pos (g x)).im : ℂ) * Complex.I) := by
    intro x hx
    have h1 := (sp.2 x hx).2.2
    have h2 := (ex.2 x hx).2.2
    exact h1.trans h2.symm
  have h := lift_const (L := fun x => (θ x : ℂ) * Complex.I)
    (M := fun x => ((a.pos (g x)).im : ℂ) * Complex.I) ordConnected_Ioo
    ((Complex.continuous_ofReal.comp_continuousOn sp.1).mul continuousOn_const)
    ((Complex.continuous_ofReal.comp_continuousOn ex.1).mul continuousOn_const) he (e u).2 (e v).2
  simp only [gl] at h
  have h' := congrArg Complex.im h
  simp at h'
  linarith

theorem arg_exp_int (w : ℂ) : ∃ n : ℤ, (Complex.exp w).arg = w.im + n * (2 * π) := by
  have h := Complex.norm_mul_exp_arg_mul_I (Complex.exp w)
  rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa using this

/-- `match_lines` with the clocks of the two lines and the parameters of the entry and the exit. -/
theorem match_lines_at {A D X1 X2 : Curve} {a1 a2 : Passage} (l1 : a1.line) (l2 : a2.line)
    (hX1 : a1.packedLine.map expPacked = X1) (hX2 : a2.packedLine.map expPacked = X2)
    (hA1 : A.Prefix X1) (hD1 : D.rev.Prefix X1.rev) (hA2 : A.Prefix X2) (hD2 : D.rev.Prefix X2.rev)
    (hrr : D.rev.rev = D) (vA1 : X1.visits A.finish = 1) (vD1 : X1.visits D.start = 1)
    (vA2 : X2.visits A.finish = 1) (vD2 : X2.visits D.start = 1) (hd : Disjoint A.trace D.trace)
    (hA0 : A.finish ≠ pt 0) (hD0 : D.start ≠ pole)
    (hturn :
      ⌊(Classical.epsilon X1.argLift (X1.firstTime {D.start}) -
          Classical.epsilon X1.argLift (X1.firstTime {A.finish}) -
          (value (X1.run (X1.firstTime {D.start}))).arg +
          (value (X1.run (X1.firstTime {A.finish}))).arg) / fullTurn⌋ =
      ⌊(Classical.epsilon X2.argLift (X2.firstTime {D.start}) -
          Classical.epsilon X2.argLift (X2.firstTime {A.finish}) -
          (value (X2.run (X2.firstTime {D.start}))).arg +
          (value (X2.run (X2.firstTime {A.finish}))).arg) / fullTurn⌋) :
    ∃ (k : ℤ) (e1 e2 : ℝ ≃o Ioo (0 : ℝ) 1) (s t s' t' : ℝ),
      (∀ u, X1.run (e1 u) = pt (Complex.exp (a1.pos u))) ∧
      (∀ u, X2.run (e2 u) = pt (Complex.exp (a2.pos u))) ∧
      (e1 s : ℝ) = X1.firstTime {A.finish} ∧ (e1 t : ℝ) = X1.firstTime {D.start} ∧
      (e2 s' : ℝ) = X2.firstTime {A.finish} ∧ (e2 t' : ℝ) = X2.firstTime {D.start} ∧
      s < t ∧ a1.pos s = deck k (a2.pos s') ∧ (∀ u ≤ s, a1.pos u ∈ range (deck k ∘ a2.pos)) ∧
      (∀ u, t ≤ u → a1.pos u ∈ range (deck k ∘ a2.pos)) ∧
      ∀ u ∈ Icc s t, pt (Complex.exp (a1.pos u)) ∈
        (X1.part (X1.firstTime {A.finish}) (X1.firstTime {D.start})).trace := by
  obtain ⟨e1, r1, z1, p1⟩ := clock a1 X1 l1 hX1
  obtain ⟨e2, r2, z2, p2⟩ := clock a2 X2 l2 hX2
  obtain ⟨t1, m1, t1', m1', lt1, eA1, eD1, fA1, fD1, T1, T1', -, -⟩ := stubs_times hA1 hD1 hrr vA1 vD1 hd
  obtain ⟨t2, m2, t2', m2', lt2, eA2, eD2, fA2, fD2, T2, T2', -, -⟩ := stubs_times hA2 hD2 hrr vA2 vD2 hd
  have inner : ∀ (X : Curve) (t t' : ℝ), t ∈ I01 → t' ∈ I01 → t < t' → A.finish = X.run t →
      D.start = X.run t' → X.run 0 = pt 0 → X.run 1 = pole → 0 < t ∧ t' < 1 := by
    intro X t t' m m' h fa fd z p
    refine ⟨lt_of_le_of_ne m.1 fun h0 => ?_, lt_of_le_of_ne m'.2 fun h1 => ?_⟩
    · exact hA0 (by rw [fa, ← h0, z])
    · exact hD0 (by rw [fd, h1, p])
  obtain ⟨i1, j1⟩ := inner X1 t1 t1' m1 m1' lt1 fA1 fD1 z1 p1
  obtain ⟨i2, j2⟩ := inner X2 t2 t2' m2 m2' lt2 fA2 fD2 z2 p2
  have o1 : t1 ∈ Ioo (0 : ℝ) 1 := ⟨i1, lt1.trans j1⟩
  have o1' : t1' ∈ Ioo (0 : ℝ) 1 := ⟨i1.trans lt1, j1⟩
  have o2 : t2 ∈ Ioo (0 : ℝ) 1 := ⟨i2, lt2.trans j2⟩
  have o2' : t2' ∈ Ioo (0 : ℝ) 1 := ⟨i2.trans lt2, j2⟩
  set s1 := e1.symm ⟨t1, o1⟩ with hs1
  set s1' := e1.symm ⟨t1', o1'⟩ with hs1'
  set s2 := e2.symm ⟨t2, o2⟩ with hs2
  set s2' := e2.symm ⟨t2', o2'⟩ with hs2'
  have hss : s1 < s1' := e1.symm.strictMono lt1
  have es1 : (e1 s1 : ℝ) = t1 := by rw [hs1, e1.apply_symm_apply]
  have es1' : (e1 s1' : ℝ) = t1' := by rw [hs1', e1.apply_symm_apply]
  have es2 : (e2 s2 : ℝ) = t2 := by rw [hs2, e2.apply_symm_apply]
  have es2' : (e2 s2' : ℝ) = t2' := by rw [hs2', e2.apply_symm_apply]
  have ec : ∀ e : ℝ ≃o Ioo (0 : ℝ) 1, Continuous fun u => (e u : ℝ) := fun e =>
    continuous_subtype_val.comp e.continuous
  have rc : ∀ (X : Curve), ContinuousOn X.run I01 := fun X => by
    have h := (N1_2.continuousOn_run X)
    exact h
  have n1 := fun p q (hp : (0 : ℝ) ≤ p) (hpq : p < q) (hq : q ≤ 1) => run_nonconstant l1 e1 r1 hp hpq hq
  have n2 := fun p q (hp : (0 : ℝ) ≤ p) (hpq : p < q) (hq : q ≤ 1) => run_nonconstant l2 e2 r2 hp hpq hq
  -- the entry stubs
  obtain ⟨ψ, hψ⟩ := part_clock n1 n2 (rc X1) (rc X2) le_rfl i1 m1.2 le_rfl i2 m2.2 (eA1.symm.trans eA2)
  -- the exit stubs
  obtain ⟨χ, hχ⟩ := part_clock n1 n2 (rc X1) (rc X2) m1'.1 j1 le_rfl m2'.1 j2 le_rfl (eD1.symm.trans eD2)
  have hPm : ∀ u ∈ Iic s1, (e1 u : ℝ) / t1 ∈ unitInterval := by
    intro u hu
    have h1 : (e1 u : ℝ) ≤ t1 := es1 ▸ e1.monotone hu
    exact ⟨div_nonneg (e1 u).2.1.le i1.le, (div_le_one i1).2 h1⟩
  have hQm : ∀ u ∈ Ici s1', ((e1 u : ℝ) - t1') / (1 - t1') ∈ unitInterval := by
    intro u hu
    have h1 : t1' ≤ (e1 u : ℝ) := es1' ▸ e1.monotone hu
    have h2 : 0 < 1 - t1' := sub_pos.2 j1
    exact ⟨div_nonneg (sub_nonneg.2 h1) h2.le, (div_le_one h2).2 (by linarith [(e1 u).2.2])⟩
  set P : ℝ → ℝ := fun u => t2 * (ψ (projIcc 0 1 zero_le_one ((e1 u : ℝ) / t1)) : ℝ) with hP
  set Q : ℝ → ℝ := fun u => t2' + (1 - t2') *
    (χ (projIcc 0 1 zero_le_one (((e1 u : ℝ) - t1') / (1 - t1'))) : ℝ) with hQ
  have hPc : Continuous P := continuous_const.mul (continuous_subtype_val.comp (ψ.continuous.comp
    (continuous_projIcc.comp ((ec e1).div_const _))))
  have hQc : Continuous Q := continuous_const.add (continuous_const.mul (continuous_subtype_val.comp
    (χ.continuous.comp (continuous_projIcc.comp (((ec e1).sub continuous_const).div_const _)))))
  have h01 : (⊥ : unitInterval) = ⟨0, le_rfl, zero_le_one⟩ := rfl
  have pos_of : ∀ (ω : unitInterval ≃o unitInterval) (x : unitInterval), 0 < (x : ℝ) → 0 < (ω x : ℝ) := by
    intro ω x hx
    have h : (⊥ : unitInterval) < x := hx
    have := ω.strictMono h
    rw [ω.map_bot] at this
    exact this
  have lt_of : ∀ (ω : unitInterval ≃o unitInterval) (x : unitInterval), (x : ℝ) < 1 → (ω x : ℝ) < 1 := by
    intro ω x hx
    have h : x < (⊤ : unitInterval) := hx
    have := ω.strictMono h
    rw [ω.map_top] at this
    exact this
  have hPI : ∀ u ∈ Iic s1, P u ∈ Ioo (0 : ℝ) 1 := by
    intro u hu
    have h := hPm u hu
    have h0 : 0 < (projIcc 0 1 zero_le_one ((e1 u : ℝ) / t1) : ℝ) := by
      rw [projIcc_of_mem zero_le_one h]; exact div_pos (e1 u).2.1 i1
    have h2 := pos_of ψ _ h0
    have h3 := (ψ (projIcc 0 1 zero_le_one ((e1 u : ℝ) / t1))).2.2
    exact ⟨mul_pos i2 h2, (mul_le_of_le_one_right i2.le h3).trans_lt o2.2⟩
  have hQI : ∀ u ∈ Ici s1', Q u ∈ Ioo (0 : ℝ) 1 := by
    intro u hu
    have h := hQm u hu
    have h0 : (projIcc 0 1 zero_le_one (((e1 u : ℝ) - t1') / (1 - t1')) : ℝ) < 1 := by
      rw [projIcc_of_mem zero_le_one h]
      show ((e1 u : ℝ) - t1') / (1 - t1') < 1
      rw [div_lt_one (sub_pos.2 j1)]; linarith [(e1 u).2.2]
    have h2 := lt_of χ _ h0
    have h3 := (χ (projIcc 0 1 zero_le_one (((e1 u : ℝ) - t1') / (1 - t1')))).2.1
    have h4 : 0 < 1 - t2' := sub_pos.2 j2
    have h5 := mul_nonneg h4.le h3
    have h6 := mul_lt_mul_of_pos_left h2 h4
    exact ⟨by simp only [hQ]; linarith [o2'.1], by simp only [hQ]; linarith⟩
  obtain ⟨g1, g1c, g1l, eg1⟩ := inv_clock e1
  obtain ⟨g2, g2c, g2l, eg2⟩ := inv_clock e2
  set wP : ℝ → ℝ := fun u => g2 (P u) with hwP
  set wQ : ℝ → ℝ := fun u => g2 (Q u) with hwQ
  have wPc : ContinuousOn wP (Iic s1) := g2c.comp hPc.continuousOn hPI
  have wQc : ContinuousOn wQ (Ici s1') := g2c.comp hQc.continuousOn hQI
  have expP : ∀ u ∈ Iic s1, Complex.exp (a1.pos u) = Complex.exp (a2.pos (wP u)) := by
    intro u hu
    have h := hψ ⟨(e1 u : ℝ) / t1, hPm u hu⟩
    have q1 : (0 : ℝ) + (t1 - 0) * ((e1 u : ℝ) / t1) = e1 u := by
      rw [sub_zero, zero_add, mul_div_cancel₀ _ i1.ne']
    have q2 : (0 : ℝ) + (t2 - 0) * (ψ ⟨(e1 u : ℝ) / t1, hPm u hu⟩ : ℝ) = e2 (wP u) := by
      rw [eg2 _ (hPI u hu), sub_zero, zero_add]
      simp only [hP, projIcc_of_mem zero_le_one (hPm u hu)]
    simp only at h
    rw [q1, q2, r1, r2] at h
    exact OnePoint.coe_injective h
  have expQ : ∀ u ∈ Ici s1', Complex.exp (a1.pos u) = Complex.exp (a2.pos (wQ u)) := by
    intro u hu
    have h := hχ ⟨((e1 u : ℝ) - t1') / (1 - t1'), hQm u hu⟩
    have q1 : t1' + (1 - t1') * (((e1 u : ℝ) - t1') / (1 - t1')) = e1 u := by
      rw [mul_div_cancel₀ _ (sub_pos.2 j1).ne']; ring
    have q2 : t2' + (1 - t2') * (χ ⟨((e1 u : ℝ) - t1') / (1 - t1'), hQm u hu⟩ : ℝ) = e2 (wQ u) := by
      rw [eg2 _ (hQI u hu)]
      simp only [hQ, projIcc_of_mem zero_le_one (hQm u hu)]
    simp only at h
    rw [q1, q2, r1, r2] at h
    exact OnePoint.coe_injective h
  have wP1 : wP s1 = s2 := by
    have h : (e1 s1 : ℝ) / t1 = 1 := by rw [es1, div_self i1.ne']
    have h' : projIcc 0 1 zero_le_one ((e1 s1 : ℝ) / t1) = (⊤ : unitInterval) := by
      rw [h, projIcc_right]; rfl
    have : P s1 = e2 s2 := by
      simp only [hP]
      rw [h', ψ.map_top, es2]
      exact mul_one t2
    simp only [hwP, this, g2l]
  have wQ1 : wQ s1' = s2' := by
    have h : ((e1 s1' : ℝ) - t1') / (1 - t1') = 0 := by rw [es1', sub_self, zero_div]
    have h' : projIcc 0 1 zero_le_one (((e1 s1' : ℝ) - t1') / (1 - t1')) = (⊥ : unitInterval) := by
      rw [h, projIcc_left]; rfl
    have : Q s1' = e2 s2' := by
      simp only [hQ]
      rw [h', χ.map_bot, es2']
      show t2' + (1 - t2') * (0 : ℝ) = t2'
      ring
    simp only [hwQ, this, g2l]
  -- the winding
  have v1 : ∀ w, value (X1.run (e1 w)) = Complex.exp (a1.pos w) := fun w => by rw [r1]; rfl
  have q : Complex.exp (a1.pos s1) = Complex.exp (a2.pos s2) := by
    have h : X1.run (e1 s1) = X2.run (e2 s2) := by rw [es1, es2, ← fA1, ← fA2]
    rw [r1, r2] at h
    exact OnePoint.coe_injective h
  have q' : Complex.exp (a1.pos s1') = Complex.exp (a2.pos s2') := by
    have h : X1.run (e1 s1') = X2.run (e2 s2') := by rw [es1', es2', ← fD1, ← fD2]
    rw [r1, r2] at h
    exact OnePoint.coe_injective h
  rw [T1, T1', T2, T2', ← es1, ← es1', ← es2, ← es2'] at hturn
  rw [turn_eq l1 e1 r1 s1 s1', turn_eq l2 e2 r2 s2 s2',
    show value (X2.run (e2 s2')) = value (X1.run (e1 s1')) by rw [es1', es2', ← fD1, ← fD2],
    show value (X2.run (e2 s2)) = value (X1.run (e1 s1)) by rw [es1, es2, ← fA1, ← fA2],
    v1, v1] at hturn
  obtain ⟨N1, hn1⟩ := arg_exp_int (a1.pos s1')
  obtain ⟨M1, hm1⟩ := arg_exp_int (a1.pos s1)
  obtain ⟨N2, hn2⟩ := arg_exp_int (a2.pos s2')
  obtain ⟨M2, hm2⟩ := arg_exp_int (a2.pos s2)
  rw [← q'] at hn2
  rw [← q] at hm2
  have key : ∀ (d : ℝ) (n : ℤ), d = n * (2 * π) → ⌊d / fullTurn⌋ = n := fun d n h => by
    unfold fullTurn
    rw [h, mul_div_cancel_right₀ _ (by positivity), Int.floor_intCast]
  have E1 := key ((a1.pos s1').im - (a1.pos s1).im - (Complex.exp (a1.pos s1')).arg +
    (Complex.exp (a1.pos s1)).arg) (M1 - N1) (by push_cast; linear_combination hm1 - hn1)
  have E2 := key ((a2.pos s2').im - (a2.pos s2).im - (Complex.exp (a1.pos s1')).arg +
    (Complex.exp (a1.pos s1)).arg) (M2 - N2) (by push_cast; linear_combination hm2 - hn2)
  rw [E1, E2] at hturn
  have him : (a1.pos s1 - a2.pos s2).im = (a1.pos s1' - a2.pos s2').im := by
    have h : (M1 : ℝ) - N1 = M2 - N2 := by exact_mod_cast hturn
    simp only [Complex.sub_im]
    linear_combination -(2 * π) * h - hm1 + hn1 + hm2 - hn2
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (show Complex.exp (a1.pos s1 - a2.pos s2) = 1 by
    rw [Complex.exp_sub, q, div_self (Complex.exp_ne_zero _)])
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 (show Complex.exp (a1.pos s1' - a2.pos s2') = 1 by
    rw [Complex.exp_sub, q', div_self (Complex.exp_ne_zero _)])
  have km : k = m := by
    rw [hk, hm] at him
    simp [Real.pi_ne_zero] at him
    exact_mod_cast him
  have h00 : a1.pos s1 = deck k (a2.pos s2) := by
    unfold deck fullTurn; push_cast; linear_combination hk
  refine ⟨k, e1, e2, s1, s1', s2, s2', r1, r2, es1.trans T1.symm, es1'.trans T1'.symm,
    es2.trans T2.symm, es2'.trans T2'.symm, hss, h00,
    fun u hu => ⟨wP u, ?_⟩, fun u hu => ⟨wQ u, ?_⟩, fun u hu => ?_⟩
  · have h := lift_const (L := a1.pos) (M := fun z => a2.pos (wP z)) ordConnected_Iic
      l1.2.1.continuousOn (l2.2.1.comp_continuousOn wPc) expP (v := s1) (w := u) self_mem_Iic hu
    rw [wP1, hk] at h
    show deck k (a2.pos (wP u)) = a1.pos u
    unfold deck fullTurn
    push_cast
    linear_combination -h
  · have h := lift_const (L := a1.pos) (M := fun z => a2.pos (wQ z)) ordConnected_Ici
      l1.2.1.continuousOn (l2.2.1.comp_continuousOn wQc) expQ (v := s1') (w := u) self_mem_Ici hu
    rw [wQ1, hm, ← km] at h
    show deck k (a2.pos (wQ u)) = a1.pos u
    unfold deck fullTurn
    push_cast
    linear_combination -h
  · have h1 : t1 ≤ (e1 u : ℝ) := es1 ▸ e1.monotone hu.1
    have h2 : (e1 u : ℝ) ≤ t1' := es1' ▸ e1.monotone hu.2
    have hd : 0 < t1' - t1 := sub_pos.2 lt1
    rw [T1, T1']
    have hc : ContinuousOn (fun s => X1.run (t1 + (t1' - t1) * s)) I01 := by
      refine (N1_2.continuousOn_run X1).comp (by fun_prop) fun s hs => ?_
      have a1' := mul_nonneg hd.le hs.1
      have a2' := mul_le_of_le_one_right hd.le hs.2
      exact ⟨by linarith [m1.1], by linarith [m1'.2]⟩
    show _ ∈ (Curve.ofFun fun s => X1.run (t1 + (t1' - t1) * s)).trace
    rw [N4_1.trace_ofFun_closed hc]
    refine ⟨((e1 u : ℝ) - t1) / (t1' - t1),
      ⟨div_nonneg (sub_nonneg.2 h1) hd.le, (div_le_one hd).2 (by linarith)⟩, ?_⟩
    show X1.run (t1 + (t1' - t1) * (((e1 u : ℝ) - t1) / (t1' - t1))) = _
    rw [mul_div_cancel₀ _ hd.ne', show t1 + ((e1 u : ℝ) - t1) = e1 u by ring, r1]

/-- **The matching of the lifts.** Two paths with the same stubs and the same winding between them:
the line of the first one runs, up to one translation, on the line of the second one before the
entry and after the exit, and over the middle arc in between. -/
theorem match_lines {A D X1 X2 : Curve} {a1 a2 : Passage} (l1 : a1.line) (l2 : a2.line)
    (hX1 : a1.packedLine.map expPacked = X1) (hX2 : a2.packedLine.map expPacked = X2)
    (hA1 : A.Prefix X1) (hD1 : D.rev.Prefix X1.rev) (hA2 : A.Prefix X2) (hD2 : D.rev.Prefix X2.rev)
    (hrr : D.rev.rev = D) (vA1 : X1.visits A.finish = 1) (vD1 : X1.visits D.start = 1)
    (vA2 : X2.visits A.finish = 1) (vD2 : X2.visits D.start = 1) (hd : Disjoint A.trace D.trace)
    (hA0 : A.finish ≠ pt 0) (hD0 : D.start ≠ pole)
    (hturn :
      ⌊(Classical.epsilon X1.argLift (X1.firstTime {D.start}) -
          Classical.epsilon X1.argLift (X1.firstTime {A.finish}) -
          (value (X1.run (X1.firstTime {D.start}))).arg +
          (value (X1.run (X1.firstTime {A.finish}))).arg) / fullTurn⌋ =
      ⌊(Classical.epsilon X2.argLift (X2.firstTime {D.start}) -
          Classical.epsilon X2.argLift (X2.firstTime {A.finish}) -
          (value (X2.run (X2.firstTime {D.start}))).arg +
          (value (X2.run (X2.firstTime {A.finish}))).arg) / fullTurn⌋) :
    ∃ (k : ℤ) (s t : ℝ), s < t ∧ (∀ u ≤ s, a1.pos u ∈ range (deck k ∘ a2.pos)) ∧
      (∀ u, t ≤ u → a1.pos u ∈ range (deck k ∘ a2.pos)) ∧
      ∀ u ∈ Icc s t, pt (Complex.exp (a1.pos u)) ∈
        (X1.part (X1.firstTime {A.finish}) (X1.firstTime {D.start})).trace := by
  obtain ⟨k, -, -, s, t, -, -, -, -, -, -, -, -, h1, -, h2, h3, h4⟩ :=
    match_lines_at l1 l2 hX1 hX2 hA1 hD1 hA2 hD2 hrr vA1 vD1 vA2 vD2 hd hA0 hD0 hturn
  exact ⟨k, s, t, h1, h2, h3, h4⟩

end IGBlueprint.Lib.N77_4Match
