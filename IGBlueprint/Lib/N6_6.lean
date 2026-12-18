import IGBlueprint.Lib.N9_8D
import IGBlueprint.Lib.N4_5
import QuantumZipper.Proofs.Complex.BasicsAutomorphisms
import InteractingSLE.Spec.Supplement.R6RefPhase

/-!
# Node 6.6: the derivative quotient along a holder

The identity `componentProduct k C Y l = sideTilt k l Y / sideTilt k l C` is a product over the
marks of `l` of the geometric chain rule at one mark: for `x = -(m.1)⁻¹`,

  `sideD Y x = sideD C x * withinHolderD C Y x`,   with `sideD C x > 0`.

* `componentProduct_eq`: the product identity from the identity at each mark (positive powers
  multiply).
* `mobius_id`: a real Möbius map of positive determinant that keeps one real half-line inside
  itself where it is defined, sends the other into its closure, and fixes `±1`, is the identity.
* `bdry_eq`: two charts continuous on `closure half` that differ by a real Möbius map on `ℍ`
  differ by it at every real point off its pole.
* `eqOn_of_signs`: two strip charts of the same region which send one real half-line off a set
  `T` and the other into `T`, the second chart sending `0` into `T`, and which agree at `±1`, agree
  on `closure half`.
* `ispec_side`, `ispec_dom_eq`, `ispec_chart_eq`: the property chosen by `incident c x` fixes the
  side, the domain and the chart on `closure half`; hence `sideD_eq`, `withinHolderD_eq` read
  `sideD` and `withinHolderD` off any witness.
* `base_nhds`: the base of a pocket is a neighbourhood of each of its points in the real line.
* `realInv_hasDerivAt`: the inverse chart has a nonzero derivative at each point of the base
  (Schwarz reflection, `InteractingSLE.R16.IsRealBoundaryConformal.deriv_schwarzReflect_pos`).
* `sideD_chain`: **the chain rule at one mark**, from witnesses whose charts compose.
* `componentProduct_eq_of_witnesses`: the identity of 6.6 from witnesses at the marks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N6_6

open IGBlueprint

/-! ### The product over the marks -/

theorem sideD_nonneg (c : Curve) (x : ℝ) : 0 ≤ sideD c x := by
  unfold sideD; exact abs_nonneg _

theorem withinHolderD_nonneg (C Y : Curve) (x : ℝ) : 0 ≤ withinHolderD C Y x := by
  unfold withinHolderD; exact sideD_nonneg _ _

/-- **The derivative quotient from the chain rule at each mark.** -/
theorem componentProduct_eq (k : ℝ) (C Y : Curve) (l : Marks)
    (h : ∀ m ∈ l, m.1 ≠ 0 → 0 < sideD C (-(m.1)⁻¹) ∧
      sideD Y (-(m.1)⁻¹) = sideD C (-(m.1)⁻¹) * withinHolderD C Y (-(m.1)⁻¹)) :
    componentProduct k C Y l = sideTilt k l Y / sideTilt k l C := by
  have hfac : ∀ i : Fin l.length, (l.get i).1 ≠ 0 →
      0 < sideD C (-((l.get i).1)⁻¹) ∧
        sideD Y (-((l.get i).1)⁻¹) =
          sideD C (-((l.get i).1)⁻¹) * withinHolderD C Y (-((l.get i).1)⁻¹) :=
    fun i hi => h _ (List.get_mem l i) hi
  have hne : sideTilt k l C ≠ 0 := by
    unfold sideTilt
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    dsimp only
    split_ifs with h0
    · exact one_ne_zero
    · exact (Real.rpow_pos_of_pos (hfac i h0).1 _).ne'
  rw [eq_div_iff hne]
  unfold componentProduct sideTilt
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp only
  split_ifs with h0
  · exact one_mul 1
  · rw [(hfac i h0).2, Real.mul_rpow (sideD_nonneg _ _) (withinHolderD_nonneg _ _ _), mul_comm]


/-! ### Uniqueness of the incident chart -/

local notation "QH" => QuantumZipper.H

theorem mobius_id {σ a b c d : ℝ} (hσ : σ * σ = 1) (hdet : 0 < a * d - b * c)
    (h1 : ∀ t, 0 < σ * t → c * t + d ≠ 0 → 0 < σ * ((a * t + b) * (c * t + d)))
    (h2 : ∀ t, σ * t < 0 → σ * ((a * t + b) * (c * t + d)) ≤ 0)
    (h3 : c * σ + d ≠ 0 → a * σ + b = σ * (c * σ + d)) :
    b = 0 ∧ c = 0 ∧ a = d := by
  set Q : ℝ → ℝ := fun t => σ * ((a * t + b) * (c * t + d)) with hQ
  have hQc : Continuous Q := by rw [hQ]; fun_prop
  have hpos : ∀ t, 0 < σ * t → 0 ≤ Q t := by
    intro t ht
    by_cases hd : c * t + d = 0
    · simp [hQ, hd]
    · exact (h1 t ht hd).le
  have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hn : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hQ0a : 0 ≤ Q 0 := by
    have ht : Tendsto (fun n : ℕ => Q (σ * (1 / ((n : ℝ) + 1)))) atTop (𝓝 (Q (σ * 0))) :=
      (hQc.tendsto _).comp (hseq.const_mul σ)
    rw [mul_zero] at ht
    refine ge_of_tendsto' ht fun n => hpos _ ?_
    rw [← mul_assoc, hσ, one_mul]; exact hn n
  have hQ0b : Q 0 ≤ 0 := by
    have ht : Tendsto (fun n : ℕ => Q (-σ * (1 / ((n : ℝ) + 1)))) atTop (𝓝 (Q (-σ * 0))) :=
      (hQc.tendsto _).comp (hseq.const_mul (-σ))
    rw [mul_zero] at ht
    refine le_of_tendsto' ht fun n => h2 _ ?_
    rw [← mul_assoc, mul_neg, hσ]; have := hn n; linarith
  have hbd : b * d = 0 := by
    have h0 : Q 0 = σ * (b * d) := by simp [hQ]
    have : σ * (b * d) = 0 := by rw [← h0]; exact le_antisymm hQ0b hQ0a
    have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
    exact (mul_eq_zero.1 this).resolve_left hσ0
  -- the linear part is nonnegative off `0`
  have hL : ∀ t, t ≠ 0 → 0 ≤ a * c * t + (a * d + b * c) := by
    intro t ht
    have hexp : Q t = σ * t * (a * c * t + (a * d + b * c)) := by
      simp only [hQ]; linear_combination σ * hbd
    rcases lt_or_gt_of_ne (show σ * t ≠ 0 from mul_ne_zero (by rintro rfl; simp at hσ) ht)
      with hneg | hpos'
    · have := h2 t hneg
      rw [show σ * ((a * t + b) * (c * t + d)) = Q t from rfl, hexp] at this
      nlinarith
    · have := hpos t hpos'
      rw [hexp] at this
      nlinarith
  have hac : a * c = 0 := by
    by_contra hne
    set B := a * d + b * c
    have hB := le_abs_self B
    rcases lt_or_gt_of_ne hne with hn' | hp'
    · have hne' : -(a * c) ≠ 0 := neg_ne_zero.2 hne
      have h := hL ((|B| + 1) / -(a * c)) (div_ne_zero (by positivity) hne')
      have e : a * c * ((|B| + 1) / -(a * c)) = -(|B| + 1) := by
        rw [div_neg, mul_neg, mul_div_assoc', mul_comm, mul_div_assoc, div_self hne, mul_one]
      rw [e] at h; linarith
    · have h := hL (-(|B| + 1) / (a * c)) (div_ne_zero (by have := abs_nonneg B; linarith) hne)
      have e : a * c * (-(|B| + 1) / (a * c)) = -(|B| + 1) := by
        rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hne, mul_one]
      rw [e] at h; linarith
  rcases mul_eq_zero.1 hbd with hb | hd
  · have ha : a ≠ 0 := by rintro rfl; simp [hb] at hdet
    have hc : c = 0 := (mul_eq_zero.1 hac).resolve_left ha
    have hd : d ≠ 0 := by rintro rfl; simp [hb] at hdet
    have h := h3 (by rw [hc, zero_mul, zero_add]; exact hd)
    rw [hb, hc, add_zero, zero_mul, zero_add] at h
    refine ⟨hb, hc, ?_⟩
    have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
    have : (a - d) * σ = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hσ0)
  · exfalso
    have hc : c ≠ 0 := by rintro rfl; simp [hd] at hdet
    have ha : a = 0 := (mul_eq_zero.1 hac).resolve_right hc
    have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
    have h := h3 (by rw [hd, add_zero]; exact mul_ne_zero hc hσ0)
    rw [ha, hd, zero_mul, zero_add, add_zero] at h
    have : b = c * (σ * σ) := by linarith
    rw [hσ, mul_one] at this
    rw [this, ha, hd] at hdet
    nlinarith [sq_nonneg c]

open QuantumZipper.CA in
theorem realMobius_ofReal (a b c d t : ℝ) :
    realMobius a b c d (t : ℂ) = (((a * t + b) / (c * t + d) : ℝ) : ℂ) := by
  simp [realMobius]

open QuantumZipper.CA in
theorem continuousAt_realMobius {a b c d t : ℝ} (hden : c * t + d ≠ 0) :
    ContinuousAt (realMobius a b c d) (t : ℂ) := by
  have h : (c : ℂ) * t + d ≠ 0 := by exact_mod_cast hden
  unfold realMobius
  exact (continuousAt_const.mul continuousAt_id |>.add continuousAt_const).div
    (continuousAt_const.mul continuousAt_id |>.add continuousAt_const) h

theorem pt_mem_half {z : ℂ} (hz : z ∈ QH) : pt z ∈ half := ⟨z, hz, rfl⟩

theorem mem_of_pt_mem_half {z : ℂ} (hz : pt z ∈ half) : z ∈ QH := by
  obtain ⟨w, hw, he⟩ := hz
  rw [← OnePoint.coe_injective he]; exact hw

theorem neBot_real (t : ℝ) : (𝓝[QH] (t : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  rw [show closure QuantumZipper.H = QuantumZipper.Hbar from Complex.closure_setOfPred_lt_im 0]
  show (0 : ℝ) ≤ (t : ℂ).im
  simp

/-- Limit along `ℍ` at a real point through a chart continuous on `closure half`. -/
theorem tendsto_chart {g : SphereMap} (hgc : ContinuousOn g (closure half)) {φ : ℂ → ℂ} {L : Filter ℂ}
    {s : ℝ} (hφ : Tendsto φ L (𝓝 (s : ℂ))) (hφH : ∀ᶠ z in L, φ z ∈ QH) :
    Tendsto (fun z => g (pt (φ z))) L (𝓝 (g (realPt s))) := by
  have h1 : Tendsto (fun z => pt (φ z)) L (𝓝[closure half] (realPt s)) :=
    tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).comp hφ,
      hφH.mono fun z hz => subset_closure (pt_mem_half hz)⟩
  exact (hgc (realPt s) (N9_8.realPt_mem_closure_half s)).tendsto.comp h1

open QuantumZipper.CA in
/-- **Boundary values of two charts differing by a real Möbius map.** -/
theorem bdry_eq {f g : SphereMap} (hfc : ContinuousOn f (closure half))
    (hgc : ContinuousOn g (closure half)) {a b c d : ℝ} (hdet : 0 < a * d - b * c)
    (hfg : ∀ z ∈ QH, f (pt z) = g (pt (realMobius a b c d z))) {t : ℝ} (hden : c * t + d ≠ 0) :
    f (realPt t) = g (realPt ((a * t + b) / (c * t + d))) := by
  have := neBot_real t
  have hL : ∀ᶠ z in 𝓝[QH] (t : ℂ), z ∈ QH := self_mem_nhdsWithin
  have hf := tendsto_chart hfc (φ := id) (s := t) (tendsto_id.mono_left nhdsWithin_le_nhds) hL
  have hM : Tendsto (realMobius a b c d) (𝓝[QH] (t : ℂ)) (𝓝 (((a * t + b) / (c * t + d) : ℝ) : ℂ)) := by
    rw [← realMobius_ofReal]
    exact (continuousAt_realMobius hden).tendsto.mono_left nhdsWithin_le_nhds
  have hg := tendsto_chart hgc hM (hL.mono fun z hz => realMobius_mem_H hdet hz)
  refine tendsto_nhds_unique (hf.congr' ?_) hg
  filter_upwards [hL] with z hz
  exact hfg z hz

theorem sign_mul_self (s : Side) : s.sign * s.sign = 1 := by
  cases s <;> norm_num [Side.sign]

theorem opp_sign (s : Side) : s.opp.sign = -s.sign := by
  cases s <;> norm_num [Side.sign, Side.opp]

open QuantumZipper.CA in
/-- **Two strip charts of one region with the same sign pattern on the real line agree.** -/
theorem eqOn_of_signs {f g : SphereMap} {U : Region} {σ : ℝ} (hσ : σ * σ = 1)
    (hf : Extended f half U) (hg : Extended g half U)
    (hgi : InjOn g (closure half)) (hU : ∀ u ∈ U, u ≠ pole) {T : Set Sph}
    (hfs : ∀ t, 0 < σ * t → f (realPt t) ∉ T) (hfo : ∀ t, σ * t < 0 → f (realPt t) ∈ T)
    (hgs : ∀ t, 0 < σ * t → g (realPt t) ∉ T) (hgo : ∀ t, σ * t < 0 → g (realPt t) ∈ T)
    (hg0 : g (pt 0) ∈ T) (hσfg : f (realPt σ) = g (realPt σ)) :
    EqOn f g (closure half) := by
  obtain ⟨⟨-, -, hfb, -, hfd⟩, hfc⟩ := hf
  obtain ⟨⟨-, -, hgb, -, hgd⟩, hgc⟩ := hg
  have hHo : IsOpen QH := isOpen_lt continuous_const Complex.continuous_im
  have hlc : ∀ {F : SphereMap}, BijOn F half U → ∀ z ∈ QH, F (pt z) = pt (localCoord F z) :=
    fun hb z hz => (N4_5.pt_value' (hU _ (hb.mapsTo (pt_mem_half hz)))).symm
  have hdiff : ∀ {F : SphereMap}, BijOn F half U →
      (∀ z, pt z ∈ half → F (pt z) ≠ pole → DifferentiableAt ℂ (localCoord F) z) →
      DifferentiableOn ℂ (localCoord F) QH :=
    fun hb hd z hz => (hd z (pt_mem_half hz) (hU _ (hb.mapsTo (pt_mem_half hz)))).differentiableWithinAt
  have hinj : ∀ {F : SphereMap}, BijOn F half U → InjOn (localCoord F) QH := by
    intro F hb z hz w hw he
    have : F (pt z) = F (pt w) := by rw [hlc hb z hz, hlc hb w hw, he]
    exact OnePoint.coe_injective (hb.injOn (pt_mem_half hz) (pt_mem_half hw) this)
  -- matching points of the two charts
  have hmatch : ∀ {F G : SphereMap}, BijOn F half U → BijOn G half U →
      ∀ z ∈ QH, ∃ w ∈ QH, localCoord G w = localCoord F z := by
    intro F G hF hG z hz
    obtain ⟨y, hy, hye⟩ := hG.surjOn (hF.mapsTo (pt_mem_half hz))
    obtain ⟨w, hw, rfl⟩ := hy
    exact ⟨w, hw, by simp only [localCoord, Function.comp_apply, hye]⟩
  have hGd := hdiff hgb hgd
  have hGi := hinj hgb
  set e := univalentOPH hHo hGd hGi
  set h : ℂ → ℂ := fun z => e.symm (localCoord f z)
  have hFim : ∀ z ∈ QH, localCoord f z ∈ localCoord g '' QH := fun z hz => by
    obtain ⟨w, hw, he⟩ := hmatch hfb hgb z hz
    exact ⟨w, hw, he⟩
  have hhd : DifferentiableOn ℂ h QH :=
    (differentiableOn_univalentOPH_symm hHo hGd hGi).comp (hdiff hfb hfd) fun z hz => hFim z hz
  have hGh : ∀ z ∈ QH, localCoord g (h z) = localCoord f z := fun z hz =>
    univalentOPH_apply_symm_apply hHo hGd hGi (hFim z hz)
  have hhH : ∀ z ∈ QH, h z ∈ QH := fun z hz =>
    (univalentOPH hHo hGd hGi).map_target (hFim z hz)
  have hbij : BijOn h QH QH := by
    refine ⟨fun z hz => hhH z hz, fun z hz w hw he => ?_, fun w hw => ?_⟩
    · have : localCoord f z = localCoord f w := by rw [← hGh z hz, ← hGh w hw, he]
      exact hinj hfb hz hw this
    · obtain ⟨z, hz, he⟩ := hmatch hgb hfb w hw
      refine ⟨z, hz, ?_⟩
      show e.symm (localCoord f z) = w
      rw [he]; exact univalentOPH_symm_apply_apply hHo hGd hGi hw
  obtain ⟨a, b, c, d, hdet, hM⟩ := exists_realMobius_of_bijOn_H hhd hbij
  have hfg : ∀ z ∈ QH, f (pt z) = g (pt (realMobius a b c d z)) := by
    intro z hz
    rw [← hM hz, hlc hgb _ (hhH z hz), hGh z hz, ← hlc hfb z hz]
  have hB := fun {t : ℝ} (hden : c * t + d ≠ 0) => bdry_eq hfc hgc hdet hfg hden
  have hrp : ∀ {t den : ℝ}, den ≠ 0 → (a * t + b) * den = (a * t + b) / den * den ^ 2 := by
    intro t den hd; field_simp
  have key := mobius_id hσ hdet (fun t ht hden => ?_) (fun t ht => ?_) (fun hden => ?_)
  rotate_left
  · -- the side half-line stays on its side
    have e1 := hB hden
    have hpos : 0 < σ * ((a * t + b) / (c * t + d)) := by
      by_contra hn
      rcases (not_lt.1 hn).lt_or_eq with hlt | heq
      · exact hfs t ht (e1 ▸ hgo _ hlt)
      · have h0 : (a * t + b) / (c * t + d) = 0 := by
          rcases mul_eq_zero.1 heq with h | h
          · rw [h] at hσ; simp at hσ
          · exact h
        rw [h0] at e1
        exact hfs t ht (by rw [e1]; simpa [realPt] using hg0)
    rw [show (a * t + b) * (c * t + d) = (a * t + b) / (c * t + d) * (c * t + d) ^ 2 from hrp hden,
      ← mul_assoc]
    exact mul_pos hpos (by positivity)
  · by_cases hden : c * t + d = 0
    · simp [hden]
    have e1 := hB hden
    have hle : σ * ((a * t + b) / (c * t + d)) ≤ 0 := by
      by_contra hn
      exact hgs _ (not_le.1 hn) (e1 ▸ hfo t ht)
    rw [show (a * t + b) * (c * t + d) = (a * t + b) / (c * t + d) * (c * t + d) ^ 2 from hrp hden,
      ← mul_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _)
  · have e1 := hB (t := σ) hden
    rw [hσfg] at e1
    have := hgi (N9_8.realPt_mem_closure_half σ) (N9_8.realPt_mem_closure_half _) e1
    have h2 : σ = (a * σ + b) / (c * σ + d) := N9_8.realPt_injective this
    rw [eq_div_iff hden] at h2
    linarith
  obtain ⟨hb0, hc0, had⟩ := key
  have ha : a ≠ 0 := by rintro rfl; simp [hb0, hc0] at hdet
  have hhalf : EqOn f g half := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hfg z hz]
    congr 2
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    simp only [realMobius, hb0, hc0, Complex.ofReal_zero, add_zero, zero_mul, zero_add]
    rw [← had]
    exact mul_div_cancel_left₀ z ha'
  exact hhalf.of_subset_closure hfc hgc subset_closure subset_rfl

/-! ### The incident pocket -/

theorem ispec_sign {c : Curve} {x : ℝ} {p : Pocket} (hp : N9_8.ispec c x p) :
    0 < p.side.sign * x :=
  N9_8.mem_physicalRay.1 (hp.1.2.2.2.2.2.1 hp.2.1)

theorem ispec_side {c : Curve} {x : ℝ} {p q : Pocket} (hp : N9_8.ispec c x p)
    (hq : N9_8.ispec c x q) : p.side = q.side := by
  have h1 := ispec_sign hp
  have h2 := ispec_sign hq
  cases hps : p.side <;> cases hqs : q.side <;> rw [hps] at h1 <;> rw [hqs] at h2 <;>
    simp only [Side.sign] at h1 h2 <;> first | rfl | linarith

theorem not_mem_trace {c : Curve} {x : ℝ} {p : Pocket} (hp : N9_8.ispec c x p) :
    realPt x ∉ c.trace :=
  fun h => Set.disjoint_left.1 hp.1.2.2.2.2.2.2.1 hp.2.1 h

/-- A point of the domain of a witness in every neighbourhood of `x` above the line. -/
theorem exists_dom_near {c : Curve} {x : ℝ} {p : Pocket} (hp : N9_8.ispec c x p) {ε : ℝ}
    (hε : 0 < ε) : ∃ z ∈ points p.dom, z ∈ Metric.ball (x : ℂ) ε := by
  have hfc : ContinuousOn p.chart (closure half) :=
    hp.1.2.2.2.2.1.1.1.2
  have hcl : Tendsto p.chart (𝓝[closure half] (realPt p.side.sign)) (𝓝 (realPt x)) := by
    have := (hfc (realPt p.side.sign) (N9_8.realPt_mem_closure_half _)).tendsto
    rwa [hp.2.2.1] at this
  have hnhds : pt '' Metric.ball (x : ℂ) ε ∈ 𝓝 (realPt x) :=
    (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).mem_nhds ⟨x, Metric.mem_ball_self hε, rfl⟩
  have hev : p.chart ⁻¹' (pt '' Metric.ball (x : ℂ) ε) ∈ 𝓝[closure half] (realPt p.side.sign) :=
    hcl hnhds
  have hmem : realPt p.side.sign ∈ closure half := N9_8.realPt_mem_closure_half _
  rw [mem_nhdsWithin] at hev
  obtain ⟨V, hVo, hVs, hV⟩ := hev
  obtain ⟨y, hyV, hyh⟩ := mem_closure_iff.1 hmem V hVo hVs
  obtain ⟨z, hz, hze⟩ := hV ⟨hyV, subset_closure hyh⟩
  have hdom : p.chart y ∈ onSphere p.dom := by
    rw [← N9_8.image_half hp.1]; exact ⟨y, hyh, rfl⟩
  obtain ⟨w, hw, hwe⟩ := hdom
  rw [← hze] at hwe
  rw [OnePoint.coe_injective hwe] at hw
  exact ⟨z, hw, hz⟩

/-- **The domain of the incident pocket.** -/
theorem ispec_dom_eq {c : Curve} {x : ℝ} {p q : Pocket} (hp : N9_8.ispec c x p)
    (hq : N9_8.ispec c x q) : p.dom = q.dom := by
  set A := IGBlueprint.H \ c.finiteTrace
  have hcl : IsClosed c.finiteTrace := (N9_8.isClosed_trace c).preimage OnePoint.continuous_coe
  have hx : (x : ℂ) ∉ c.finiteTrace := not_mem_trace hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ hx
  set B := Metric.ball (x : ℂ) ε ∩ QH
  have hBc : IsPreconnected B :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hBA : B ⊆ A := fun z hz => ⟨hz.2, hball hz.1⟩
  have hcomp : ∀ {r : Pocket}, N9_8.ispec c x r → ∃ z ∈ B, points r.dom = connectedComponentIn A z := by
    intro r hr
    obtain ⟨z, hzd, hzb⟩ := exists_dom_near hr hε
    have hzA := N9_8.dom_subset hr.1 hzd
    obtain ⟨z₀, -, hz₀⟩ := hr.1.2.2.2.1
    refine ⟨z, ⟨hzb, hzA.1⟩, ?_⟩
    rw [hz₀] at hzd ⊢
    exact (connectedComponentIn_eq hzd).symm ▸ rfl
  obtain ⟨z, hzB, hpz⟩ := hcomp hp
  obtain ⟨z', hzB', hqz⟩ := hcomp hq
  have hsub := hBc.subset_connectedComponentIn hzB hBA
  have : connectedComponentIn A z' = connectedComponentIn A z :=
    (connectedComponentIn_eq (hsub hzB')).symm
  apply TopologicalSpace.Opens.ext
  show points p.dom = points q.dom
  rw [hpz, hqz, this]

/-- **The chart of the incident pocket is unique on `closure half`.** -/
theorem ispec_chart_eq {c : Curve} {x : ℝ} {p q : Pocket} (hp : N9_8.ispec c x p)
    (hq : N9_8.ispec c x q) : EqOn p.chart q.chart (closure half) := by
  have hs := ispec_side hp hq
  have hd := ispec_dom_eq hp hq
  have hpc := hp.1.2.2.2.2.1
  have hqc := hq.1.2.2.2.2.1
  rw [← hd] at hqc
  refine eqOn_of_signs (σ := p.side.sign) (T := c.trace) (sign_mul_self _) hpc.1.1 hqc.1.1 hqc.2
    (fun u hu => by obtain ⟨z, -, rfl⟩ := hu; exact OnePoint.coe_ne_infty z) ?_ ?_ ?_ ?_ ?_ ?_
  · intro t ht h
    exact Set.disjoint_left.1 hp.1.2.2.2.2.2.2.1 ⟨realPt t, N9_8.mem_physicalRay.2 ht, rfl⟩ h
  · intro t ht
    have hm : realPt t ∈ p.side.opp.physicalRay := N9_8.mem_physicalRay.2 (by rw [opp_sign]; linarith)
    have : p.chart (realPt t) ∈ bank p.chart p.side.opp := ⟨_, hm, rfl⟩
    rw [hp.1.2.2.2.2.2.2.2.1] at this
    exact N9_8.openTrace_part_subset c _ _ this
  · intro t ht h
    rw [hs] at ht
    exact Set.disjoint_left.1 hq.1.2.2.2.2.2.2.1 ⟨realPt t, N9_8.mem_physicalRay.2 ht, rfl⟩ h
  · intro t ht
    rw [hs] at ht
    have hm : realPt t ∈ q.side.opp.physicalRay := N9_8.mem_physicalRay.2 (by rw [opp_sign]; linarith)
    have : q.chart (realPt t) ∈ bank q.chart q.side.opp := ⟨_, hm, rfl⟩
    rw [hq.1.2.2.2.2.2.2.2.1] at this
    exact N9_8.openTrace_part_subset c _ _ this
  · rw [hqc.1.2.1]; exact N9_8.run_mem_trace c _
  · rw [hp.2.2.1, hs, hq.2.2.1]



/-! ### The base is open in the real line -/

theorem isEmbedding_realPt : Topology.IsEmbedding realPt :=
  OnePoint.isOpenEmbedding_coe.isEmbedding.comp Complex.isometry_ofReal.isEmbedding

/-- **The base of a pocket is a neighbourhood of each of its points in the real line.** -/
theorem base_nhds {c : Curve} {q : Pocket} (hq : q.ofChord c) {y : ℝ} (hy : realPt y ∈ q.base) :
    ∀ᶠ y' in 𝓝 y, realPt y' ∈ q.base := by
  set σ := q.side.sign
  have hσ : σ * σ = 1 := sign_mul_self _
  set γ : ℝ → Sph := fun v => realPt (σ * Real.exp v)
  have hγ : ∀ v, γ v ∈ q.side.physicalRay := fun v =>
    N9_8.mem_physicalRay.2 (by rw [← mul_assoc, hσ, one_mul]; exact Real.exp_pos v)
  have hreal : ∀ v, ∃ w, q.chart (γ v) = realPt w := fun v => by
    obtain ⟨w, -, hw⟩ := hq.2.2.2.2.2.1 ⟨γ v, hγ v, rfl⟩
    exact ⟨w, hw.symm⟩
  choose φ hφ using hreal
  have hinj : InjOn q.chart (closure half) := hq.2.2.2.2.1.2
  have hcont : ContinuousOn q.chart (closure half) := hq.2.2.2.2.1.1.1.2
  have hγc : Continuous γ :=
    isEmbedding_realPt.continuous.comp (continuous_const.mul Real.continuous_exp)
  have hφc : Continuous φ := by
    rw [isEmbedding_realPt.continuous_iff]
    have : realPt ∘ φ = q.chart ∘ γ := funext fun v => (hφ v).symm
    rw [this]
    exact hcont.comp_continuous hγc fun v => N9_8.realPt_mem_closure_half _
  have hφi : Function.Injective φ := by
    intro v v' he
    have h1 : q.chart (γ v) = q.chart (γ v') := by rw [hφ, hφ, he]
    have h2 := N9_8.realPt_injective
      (hinj (N9_8.realPt_mem_closure_half _) (N9_8.realPt_mem_closure_half _) h1)
    have h3 : Real.exp v = Real.exp v' := by
      have := congrArg (σ * ·) h2
      simp only [← mul_assoc, hσ, one_mul] at this
      exact this
    exact Real.exp_injective h3
  -- `y` is a value of `φ`
  obtain ⟨_, ⟨u, hu, rfl⟩, hyu⟩ := hy
  have hσu : 0 < σ * u := hu
  set v₀ := Real.log (σ * u)
  have hv₀ : γ v₀ = realPt u := by
    simp only [γ, v₀, Real.exp_log hσu, ← mul_assoc, hσ, one_mul]
  have hyv : φ v₀ = y := by
    apply N9_8.realPt_injective
    rw [← hφ, hv₀, hyu]
  have hint : Ioo (min (φ (v₀ - 1)) (φ (v₀ + 1))) (max (φ (v₀ - 1)) (φ (v₀ + 1))) ∈ 𝓝 y := by
    refine Ioo_mem_nhds ?_ ?_ <;>
    rcases hφc.strictMono_of_inj hφi with hm | hm
    · exact lt_of_le_of_lt (min_le_left _ _) (hyv ▸ hm (by linarith))
    · exact lt_of_le_of_lt (min_le_right _ _) (hyv ▸ hm (by linarith))
    · exact lt_of_lt_of_le (hyv ▸ hm (by linarith)) (le_max_right _ _)
    · exact lt_of_lt_of_le (hyv ▸ hm (by linarith)) (le_max_left _ _)
  filter_upwards [hint] with y' hy'
  obtain ⟨v, -, hv⟩ := intermediate_value_uIcc hφc.continuousOn (Ioo_subset_Icc_self hy')
  rw [← hv, ← hφ]
  exact ⟨γ v, hγ v, rfl⟩


/-! ### The chain rule at one mark -/

theorem inverseOn_congr {f g : SphereMap} {U : Region} (h : EqOn f g U) :
    InverseOn f U = InverseOn g U := by
  funext y
  unfold InverseOn
  congr 1
  funext z
  apply propext
  exact ⟨fun ⟨hz, he⟩ => ⟨hz, (h hz) ▸ he⟩, fun ⟨hz, he⟩ => ⟨hz, (h hz).symm ▸ he⟩⟩

theorem realInv_congr {p q : Pocket} (h : EqOn p.chart q.chart (closure half)) :
    p.realInv = q.realInv := by
  funext y
  unfold Pocket.realInv
  rw [inverseOn_congr h]

theorem pt_zero_mem_closure_half : pt 0 ∈ closure half := by
  simpa [realPt] using N9_8.realPt_mem_closure_half 0

theorem branch_congr {p q : Pocket} (h : EqOn p.chart q.chart (closure half)) (Y : Curve) :
    p.branch Y = q.branch Y := by
  unfold Pocket.branch Pocket.entry Pocket.exit
  rw [inverseOn_congr h, h pt_zero_mem_closure_half, h N4_5.pole_mem_closure_half]

/-- `sideD` read off any witness of the incident property. -/
theorem sideD_eq {c : Curve} {x : ℝ} {p : Pocket} (hp : N9_8.ispec c x p) :
    sideD c x = |x * deriv p.realInv x / p.realInv x| := by
  have hi := N9_8.incident_spec ⟨p, hp⟩
  unfold sideD
  rw [realInv_congr (ispec_chart_eq hi hp)]

/-- `withinHolderD` read off any witness of the incident property. -/
theorem withinHolderD_eq {C : Curve} {x : ℝ} {p : Pocket} (hp : N9_8.ispec C x p) (Y : Curve) :
    withinHolderD C Y x = sideD (p.branch Y) (p.realInv x) := by
  have hi := N9_8.incident_spec ⟨p, hp⟩
  have he := ispec_chart_eq hi hp
  unfold withinHolderD
  simp only
  rw [branch_congr he, realInv_congr he]

/-- The inverse chart at the image of a real point. -/
theorem realInv_of_chart {c : Curve} {q : Pocket} (hq : q.ofChord c) {u y : ℝ}
    (h : q.chart (realPt u) = realPt y) : q.realInv y = u := by
  have hex : ∃ z, z ∈ closure half ∧ q.chart z = realPt y :=
    ⟨realPt u, N9_8.realPt_mem_closure_half u, h⟩
  have hs := Classical.epsilon_spec hex
  have hinj : InjOn q.chart (closure half) := hq.2.2.2.2.1.2
  have he : InverseOn q.chart (closure half) (realPt y) = realPt u :=
    hinj hs.1 (N9_8.realPt_mem_closure_half u) (hs.2.trans h.symm)
  unfold Pocket.realInv
  rw [he]
  show ((u : ℂ)).re = u
  simp

theorem realInv_at {c : Curve} {x : ℝ} {p : Pocket} (hp : N9_8.ispec c x p) :
    p.realInv x = p.side.sign :=
  realInv_of_chart hp.1 hp.2.2.1

theorem side_eq_of_sign {s s' : Side} {y : ℝ} (h : 0 < s.sign * y) (h' : 0 < s'.sign * y) :
    s = s' := by
  cases s <;> cases s' <;> simp only [Side.sign] at h h' <;> first | rfl | linarith

/-- Inverse charts compose along a composed chart, at the points of the composed base. -/
theorem realInv_comp {C B Y : Curve} {p q' q : Pocket} (hp : p.ofChord C) (hq' : q'.ofChord B)
    (hq : q.ofChord Y) (hside : q.side = q'.side)
    (hcomp : EqOn q.chart (p.chart ∘ q'.chart) (closure half)) {y : ℝ} (hy : realPt y ∈ q.base) :
    q.realInv y = q'.realInv (p.realInv y) := by
  obtain ⟨_, ⟨u, hu, rfl⟩, hqu⟩ := hy
  rw [realInv_of_chart hq hqu]
  have hu' : realPt u ∈ q'.side.physicalRay := ⟨u, hside ▸ hu, rfl⟩
  obtain ⟨v, -, hv⟩ := hq'.2.2.2.2.2.1 ⟨realPt u, hu', rfl⟩
  have hpv : p.chart (realPt v) = realPt y := by
    rw [hv]; rw [hcomp (N9_8.realPt_mem_closure_half u)] at hqu; exact hqu
  rw [realInv_of_chart hp hpv, realInv_of_chart hq' hv.symm]

/-! ### The inverse chart is differentiable along the base -/

/-- Real boundary conformality and both derivatives follow on the same ball. -/
theorem base_conformal_and_realDerivatives {c : Curve} {q : Pocket} (hq : q.ofChord c) {u y : ℝ}
    (hu : u ∈ q.side.ray) (hyu : q.chart (realPt u) = realPt y) :
    InteractingSLE.R16.IsRealBoundaryConformal (localCoord q.chart) u |u| ∧
    ∃ d : ℝ, 0 < d ∧ HasDerivAt q.atReal d u ∧ HasDerivAt q.realInv d⁻¹ y := by
  set σ := q.side.sign
  have hσ : σ * σ = 1 := sign_mul_self _
  have hσu : 0 < σ * u := hu
  have hu0 : 0 < |u| := abs_pos.2 (by rintro rfl; simp at hσu)
  set r := |u|
  -- real points of the ball lie on the side of the pocket
  have habsσ : |σ| = 1 := by rcases hσs : q.side with _ | _ <;> simp [σ, hσs, Side.sign]
  have hru : r = σ * u := by
    rw [← abs_of_pos hσu, abs_mul, habsσ, one_mul]
  have hside : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (u : ℂ) r → 0 < σ * t := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at ht
    have h1 : |σ * (t - u)| < σ * u := by rw [abs_mul, habsσ, one_mul, ← hru]; exact ht
    have h2 := (abs_lt.1 h1).1
    linarith
  have hpt_cl : ∀ z : ℂ, z ∈ QuantumZipper.Hbar → pt z ∈ closure half := fun z hz =>
    mem_closure_image OnePoint.continuous_coe.continuousAt
      (by
        show z ∈ closure QuantumZipper.H
        rw [show closure QuantumZipper.H = QuantumZipper.Hbar from
          Complex.closure_setOfPred_lt_im 0]
        exact hz)
  have hreal : ∀ t : ℝ, 0 < σ * t → ∃ w : ℝ, q.chart (pt t) = realPt w := fun t ht => by
    obtain ⟨w, -, hw⟩ := hq.2.2.2.2.2.1 ⟨realPt t, N9_8.mem_physicalRay.2 ht, rfl⟩
    exact ⟨w, hw.symm⟩
  have hdom : ∀ z ∈ QH, ∃ w ∈ points q.dom, q.chart (pt z) = pt w := fun z hz => by
    have : q.chart (pt z) ∈ onSphere q.dom := by
      rw [← N9_8.image_half hq]; exact ⟨pt z, pt_mem_half hz, rfl⟩
    obtain ⟨w, hw, he⟩ := this
    exact ⟨w, hw, he.symm⟩
  have hdomH : ∀ w ∈ points q.dom, w ∈ QH := fun w hw => (N9_8.dom_subset hq hw).1
  have hcc : ContinuousOn q.chart (closure half) := hq.2.2.2.2.1.1.1.2
  have hU := hq.2.2.2.2.1.1.1.1
  set F := localCoord q.chart
  have hFt : ∀ t : ℝ, ∀ w : ℝ, q.chart (pt t) = realPt w → F t = w := fun t w h => by
    show value (q.chart (pt t)) = w
    rw [h]; rfl
  have hne : ∀ z ∈ QuantumZipper.Hbar ∩ Metric.ball (u : ℂ) r, q.chart (pt z) ≠ pole := by
    rintro z ⟨hz, hzb⟩
    rcases (show (0 : ℝ) ≤ z.im from hz).lt_or_eq with hlt | heq
    · obtain ⟨w, -, hw⟩ := hdom z hlt
      rw [hw]; exact OnePoint.coe_ne_infty w
    · have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [heq])
      rw [hz'] at hzb ⊢
      obtain ⟨w, hw⟩ := hreal _ (hside _ hzb)
      rw [hw]; exact OnePoint.coe_ne_infty _
  have hRBC : InteractingSLE.R16.IsRealBoundaryConformal F u r := by
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz him => ?_, fun z hz => ?_, fun z hz w hw he => ?_⟩
    · obtain ⟨w, -, hw⟩ := hdom z hz.1
      exact (hU.2.2.2.2 z (pt_mem_half hz.1) (by rw [hw]; exact OnePoint.coe_ne_infty w))
        |>.differentiableWithinAt
    · have hzH : z ∈ QuantumZipper.Hbar := hz.1
      have h1 : ContinuousWithinAt (q.chart ∘ pt) (QuantumZipper.Hbar ∩ Metric.ball (u : ℂ) r) z :=
        (hcc _ (hpt_cl z hzH)).comp OnePoint.continuous_coe.continuousWithinAt
          fun z' (hz' : z' ∈ QuantumZipper.Hbar ∩ Metric.ball (u : ℂ) r) => hpt_cl z' hz'.1
      exact ContinuousAt.comp_continuousWithinAt (f := q.chart ∘ pt) (x := z)
        (N4_5.continuousAt_value (hne z ⟨hz.1, hz.2⟩)) h1
    · have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
      rw [hz'] at hz ⊢
      obtain ⟨w, hw⟩ := hreal _ (hside _ hz)
      rw [hFt _ _ hw]; simp
    · obtain ⟨w, hw, hwe⟩ := hdom z hz.1
      show (value (q.chart (pt z))) ∈ QH
      rw [hwe]; exact hdomH w hw
    · obtain ⟨a, -, ha⟩ := hdom z hz.1
      obtain ⟨b, -, hb⟩ := hdom w hw.1
      have e1 : q.chart (pt z) = q.chart (pt w) := by
        rw [ha, hb]
        have : value (q.chart (pt z)) = value (q.chart (pt w)) := he
        rw [ha, hb] at this
        exact congrArg pt this
      exact OnePoint.coe_injective (hU.2.2.1.injOn (pt_mem_half hz.1) (pt_mem_half hw.1) e1)
  refine ⟨hRBC,?_⟩
  have hub : (u : ℂ) ∈ Metric.ball (u : ℂ) r := Metric.mem_ball_self hu0
  have hGd := hRBC.differentiableOn_schwarzReflect
  have hpos := hRBC.deriv_schwarzReflect_pos hub
  set G := QuantumZipper.CA.schwarzReflect F
  have hstrict : HasStrictDerivAt (fun t : ℝ => (G t).re) (deriv G u).re u :=
    (hGd.analyticAt (Metric.isOpen_ball.mem_nhds hub)).hasStrictDerivAt.real_of_complex
  have hGt : ∀ t : ℝ, G t = F t := fun t => by
    show (if 0 ≤ (t : ℂ).im then F t else _) = F t
    exact ite_eq_left_iff.2 fun h => absurd (by simp) h
  have hleft : ∀ᶠ t : ℝ in 𝓝 u, q.realInv ((G (t : ℂ)).re) = t := by
    filter_upwards [Metric.ball_mem_nhds u hu0] with t ht
    have ht' : (t : ℂ) ∈ Metric.ball (u : ℂ) r := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        ← Real.dist_eq]; exact ht
    obtain ⟨w, hw⟩ := hreal _ (hside _ ht')
    rw [hGt, hFt _ _ hw]
    simpa using realInv_of_chart hq hw
  have hinv := hstrict.to_local_left_inverse (ne_of_gt hpos.2) hleft
  have hGu : (G u).re = y := by
    rw [hGt, hFt u y hyu]; simp
  rw [hGu] at hinv
  have he : q.atReal = fun t : ℝ => (G t).re := funext fun t => by
    rw [hGt]
    rfl
  rw [he]
  exact ⟨_, hpos.2, hstrict.hasDerivAt, hinv.hasDerivAt⟩

/-- Reflection gives positive derivative of the forward real coordinate and
the reciprocal derivative of its local inverse. -/
theorem realDerivatives {c : Curve} {q : Pocket} (hq : q.ofChord c) {u y : ℝ}
    (hu : u ∈ q.side.ray) (hyu : q.chart (realPt u) = realPt y) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt q.atReal d u ∧ HasDerivAt q.realInv d⁻¹ y := by
  exact (base_conformal_and_realDerivatives hq hu hyu).2

theorem base_conformal {c : Curve} {q : Pocket} (hq : q.ofChord c) {u : ℝ}
    (hu : u ∈ q.side.ray) :
    InteractingSLE.R16.IsRealBoundaryConformal (localCoord q.chart) u |u| := by
  obtain ⟨w, -, hw⟩ := hq.2.2.2.2.2.1 ⟨realPt u, ⟨u,hu,rfl⟩, rfl⟩
  exact (base_conformal_and_realDerivatives hq hu hw.symm).1

/-- **The inverse chart has a nonzero derivative at every point of the base** (Schwarz reflection
of the chart across the real ray). -/
theorem realInv_hasDerivAt {c : Curve} {q : Pocket} (hq : q.ofChord c) {y : ℝ}
    (hy : realPt y ∈ q.base) : ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt q.realInv d y := by
  obtain ⟨_, ⟨u, hu, rfl⟩, hyu⟩ := hy
  obtain ⟨d, hd, -, hi⟩ := realDerivatives hq hu hyu
  exact ⟨d⁻¹, inv_ne_zero hd.ne', hi⟩


/-- **The chain rule at one mark.** `p` is the incident pocket of `C` at `x`, `q'` the incident
pocket of the branch at `p.side.sign`, and `q` the incident pocket of `Y` at `x`, whose chart is the
composition. -/
theorem sideD_chain {C Y : Curve} {x : ℝ} {p q' q : Pocket} (hp : N9_8.ispec C x p)
    (hq' : N9_8.ispec (p.branch Y) p.side.sign q') (hq : N9_8.ispec Y x q)
    (hcomp : EqOn q.chart (p.chart ∘ q'.chart) (closure half)) :
    0 < sideD C x ∧ sideD Y x = sideD C x * withinHolderD C Y x := by
  obtain ⟨dp, hdp0, hdp⟩ := realInv_hasDerivAt hp.1 hp.2.1
  obtain ⟨dq, -, hdq⟩ := realInv_hasDerivAt hq'.1 hq'.2.1
  have hx : x ≠ 0 := by have := ispec_sign hp; rintro rfl; simp at this
  have hs1 : q'.side = p.side := by
    have := ispec_sign hq'
    exact side_eq_of_sign this (by have := sign_mul_self p.side; linarith)
  have hs2 : q.side = p.side := side_eq_of_sign (ispec_sign hq) (ispec_sign hp)
  have hpx := realInv_at hp
  have habs : ∀ s : Side, |s.sign| = 1 := fun s => by cases s <;> norm_num [Side.sign]
  have hcompd : HasDerivAt q.realInv (dq * dp) x := by
    have h := (hpx ▸ hdq : HasDerivAt q'.realInv dq (p.realInv x)).comp x hdp
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [base_nhds hq.1 hq.2.1] with y hy
    exact realInv_comp hp.1 hq'.1 hq.1 (hs2.trans hs1.symm) hcomp hy
  rw [sideD_eq hp, sideD_eq hq, withinHolderD_eq hp, hpx, sideD_eq hq', realInv_at hq, realInv_at hq',
    hdp.deriv, hcompd.deriv, hdq.deriv]
  simp only [abs_div, abs_mul, habs, div_one]
  refine ⟨mul_pos (abs_pos.2 hx) (abs_pos.2 hdp0), by ring⟩


/-! ### Assembly -/

/-- The incident pockets at one point `x`: `p` of the holder `C`, `q'` of the branch of `Y` in it
at `p.side.sign`, and `q` of `Y`, with the chart of `q` the composition. -/
def Witnesses (C Y : Curve) (x : ℝ) : Prop :=
  ∃ p q' q : Pocket, N9_8.ispec C x p ∧ N9_8.ispec (p.branch Y) p.side.sign q' ∧
    N9_8.ispec Y x q ∧ EqOn q.chart (p.chart ∘ q'.chart) (closure half)

/-- **The derivative quotient along a holder, from the incident pockets at the marks.** -/
theorem componentProduct_eq_of_witnesses (k : ℝ) (C Y : Curve) (l : Marks)
    (h : ∀ m ∈ l, m.1 ≠ 0 → Witnesses C Y (-(m.1)⁻¹)) :
    componentProduct k C Y l = sideTilt k l Y / sideTilt k l C :=
  componentProduct_eq k C Y l fun m hm hm0 => by
    obtain ⟨p, q', q, hp, hq', hq, hcomp⟩ := h m hm hm0
    exact sideD_chain hp hq' hq hcomp

end IGBlueprint.Lib.N6_6
