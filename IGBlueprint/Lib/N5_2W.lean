import IGBlueprint.Lib.N5_2J
import IGBlueprint.Lib.N4_5B

/-!
# Node 5.2, clause 2: the join inside a pocket with finite lifetimes

IG.tex 2037-2054 without legality: the lifetimes may be finite. A first meeting at a point of `H`
on the bank of a pocket of the first completed curve opposite to its base, with agreement as curves
afterwards, gives `JoinsInside` (`joinsInside_of_fin`); the tails are comparable (one is a prefix
of the other).

* `clock_pos_of_ne`: a raw curve with two distinct points has positive clock.
* `part_Phi2`: the part of `ofFun F` between the clock times `Φ(U)` and `Φ(Y)` is `F` on `[U, Y]`.
* `ctFun_fin_lt`, `ctFun_fin_one`, `ctFun_psi_le`, `ctFun_zero`: values of the completed curve.
* `ct_between`, `ct_simple`: the completed curve of a path injective on its available times is
  simple.
* `iso_fun`: the order isomorphism of `AgreeAsCurvesAfter` as a monotone map of `ℝ≥0`.
* `tail_prefix`: a finite agreement gives a prefix of tails.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

/-! ### Clock and parts -/

/-- A raw curve with two distinct points has positive clock. -/
theorem clock_pos_of_ne (p : RawCurve) {a b : I} (h : p a ≠ p b) : 0 < Curve.clock p 1 := by
  rcases (clock_nonneg p 1).lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    have hz : ∀ t : I, Curve.clock p 0 = Curve.clock p t := fun t => by
      rw [clock_zero]
      exact (le_antisymm ((clock_mono p (I_le.2 t.2.2)).trans h1.symm.le) (clock_nonneg p t)).symm
    exact h ((eq_of_clock_eq p (I_le.2 (by simp [a.2.1])) (hz a)).symm.trans
      (eq_of_clock_eq p (I_le.2 (by simp [b.2.1])) (hz b)))

/-- **The part of `ofFun F` between the clock times `Φ(U)` and `Φ(Y)`** is `F` on `[U, Y]`. -/
theorem part_Phi2 {F : ℝ → Sph} (hF : ContinuousOn F I) (hL : 0 < Curve.clock (rawOf F) 1)
    (U Y : I) (hUY : (U : ℝ) ≤ Y) (hlt : (Phi (rawOf F) U : ℝ) < Phi (rawOf F) Y) :
    (Curve.ofFun F).part (Phi (rawOf F) U) (Phi (rawOf F) Y) =
      Curve.ofFun (fun x => F (U + (Y - U) * x)) := by
  set s : ℝ := (Phi (rawOf F) U : ℝ) with hs_def
  set s' : ℝ := (Phi (rawOf F) Y : ℝ) with hs'_def
  have hd : 0 < s' - s := by linarith
  have hU0 := U.2.1
  have hY1 := Y.2.2
  have hYU : 0 ≤ (Y : ℝ) - U := sub_nonneg.2 hUY
  let w : ℝ → I := fun x => projIcc 0 1 zero_le_one ((U : ℝ) + (Y - U) * x)
  have hw : ∀ x ∈ I, ((w x : I) : ℝ) = U + (Y - U) * x := fun x hx => by
    show ((projIcc (0 : ℝ) 1 zero_le_one _ : I) : ℝ) = _
    rw [projIcc_of_mem]
    exact ⟨by linarith [mul_nonneg hYU hx.1], by linarith [mul_le_mul_of_nonneg_left hx.2 hYU]⟩
  have hwm : Monotone w := fun x y hxy =>
    monotone_projIcc zero_le_one (by linarith [mul_nonneg hYU (sub_nonneg.2 hxy)])
  have hw0 : w 0 = U := by
    show projIcc (0 : ℝ) 1 zero_le_one ((U : ℝ) + (Y - U) * 0) = U
    rw [mul_zero, add_zero, projIcc_val]
  have hw1 : w 1 = Y := by
    show projIcc (0 : ℝ) 1 zero_le_one ((U : ℝ) + (Y - U) * 1) = Y
    rw [show (U : ℝ) + (Y - U) * 1 = Y by ring, projIcc_val]
  let φ : ℝ → ℝ := fun x => ((Phi (rawOf F) (w x) : ℝ) - s) / (s' - s)
  have hwc : Continuous w := continuous_projIcc.comp
    (continuous_const.add (continuous_const.mul continuous_id))
  have hφc : Continuous φ :=
    ((continuous_subtype_val.comp ((Phi_continuous _).comp hwc)).sub continuous_const).div_const _
  have hbd : ∀ x ∈ I, s ≤ Phi (rawOf F) (w x) ∧ (Phi (rawOf F) (w x) : ℝ) ≤ s' := fun x hx => by
    have a1 : U ≤ w x := by
      have := hwm hx.1
      rwa [hw0] at this
    have a2 : w x ≤ Y := by
      have := hwm hx.2
      rwa [hw1] at this
    have b1 := Phi_mono (rawOf F) a1
    have b2 := Phi_mono (rawOf F) a2
    exact ⟨b1, b2⟩
  have hmap : ∀ x ∈ I, φ x ∈ I := fun x hx => by
    obtain ⟨a1, a2⟩ := hbd x hx
    exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  have hmono : MonotoneOn φ I := fun x _ y _ hxy => by
    have h' : (Phi (rawOf F) (w x) : ℝ) ≤ Phi (rawOf F) (w y) := Phi_mono (rawOf F) (hwm hxy)
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  have h0 : φ 0 = 0 := by
    show ((Phi (rawOf F) (w 0) : ℝ) - s) / (s' - s) = 0
    rw [hw0, sub_self, zero_div]
  have h1 : φ 1 = 1 := by
    show ((Phi (rawOf F) (w 1) : ℝ) - s) / (s' - s) = 1
    rw [hw1]
    exact div_self hd.ne'
  have e1 : Curve.ofFun (fun x => F (U + (Y - U) * x)) =
      Curve.ofFun ((fun x => (Curve.ofFun F).run (s + (s' - s) * x)) ∘ φ) := by
    refine ofFun_congr fun x hx => ?_
    show F _ = (Curve.ofFun F).run (s + (s' - s) * φ x)
    have : s + (s' - s) * φ x = Phi (rawOf F) (w x) := by
      show s + (s' - s) * (((Phi (rawOf F) (w x) : ℝ) - s) / (s' - s)) = _
      rw [mul_comm, div_mul_cancel₀ _ hd.ne']
      ring
    rw [this, run_Phi hF hL, hw x hx]
  have hGc : ContinuousOn (fun x => (Curve.ofFun F).run (s + (s' - s) * x)) I :=
    ((N17_2Window.continuous_run _).comp (continuous_const.add
      (continuous_const.mul continuous_id))).continuousOn
  rw [e1, ofFun_comp hGc hmap hφc.continuousOn hmono h0 h1]
  rfl

/-! ### Values of the completed curve -/

theorem ctFun_fin_lt (η : ℝ≥0 → ℂ) (z : ℝ≥0) {u : ℝ} (hu : u < 1) :
    ctFun η z u = pt (η (min z (u / (1 - u)).toNNReal)) := by
  simp only [ctFun]
  rw [if_pos hu, ← ENNReal.coe_min, ENNReal.toNNReal_coe]

theorem ctFun_fin_one (η : ℝ≥0 → ℂ) (z : ℝ≥0) : ctFun η z 1 = pt (η z) := by
  simp [ctFun]

theorem ctFun_psi_le (η : ℝ≥0 → ℂ) {ζ : ℝ≥0∞} {σ : ℝ≥0} (hσ : (σ : ℝ≥0∞) ≤ ζ) :
    ctFun η ζ (N1_2.psi σ) = pt (η σ) := by
  simp only [ctFun]
  rw [if_pos (N1_2.psi_lt_one (NNReal.coe_nonneg σ)), N1_2.psi_ratio (NNReal.coe_nonneg σ),
    Real.toNNReal_coe, min_eq_right hσ,
    ENNReal.toNNReal_coe]

theorem ctFun_zero (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) : ctFun η ζ 0 = pt (η 0) := by
  have h := ctFun_psi_le η (ζ := ζ) (σ := 0) (by simp)
  rwa [NNReal.coe_zero, show N1_2.psi 0 = 0 by simp [N1_2.psi]] at h

/-! ### The completed curve is simple -/

/-- Between two parameters with the same point the completed curve of a path injective on its
available times is constant. -/
theorem ct_between {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hinj : InjOn η {t | (t : ℝ≥0∞) ≤ ζ})
    {u t u' : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (htu : t ≤ u') (hu' : u' ≤ 1)
    (he : ctFun η ζ u = ctFun η ζ u') : ctFun η ζ t = ctFun η ζ u := by
  rcases eq_or_ne ζ ⊤ with rfl | hζ
  · have hI : Function.Injective η := fun x y h =>
      hinj (show (x : ℝ≥0∞) ≤ ⊤ from le_top) (show (y : ℝ≥0∞) ≤ ⊤ from le_top) h
    rcases lt_or_ge u' 1 with h' | h'
    · have ht1 : t < 1 := htu.trans_lt h'
      have hu1 : u < 1 := hut.trans_lt ht1
      rw [ctFun_lt hu1, ctFun_lt h'] at he
      have hq := hI (OnePoint.coe_injective he)
      rw [ctFun_lt ht1, ctFun_lt hu1]
      have a1 : (u / (1 - u)).toNNReal ≤ (t / (1 - t)).toNNReal :=
        Real.toNNReal_le_toNNReal (N1_2.ratio_le hu hut ht1)
      have a2 : (t / (1 - t)).toNNReal ≤ (u' / (1 - u')).toNNReal :=
        Real.toNNReal_le_toNNReal (N1_2.ratio_le (hu.trans hut) htu h')
      rw [le_antisymm (a2.trans hq.symm.le) a1]
    · have hu'1 : u' = 1 := le_antisymm hu' h'
      rw [hu'1, ctFun_one] at he
      have hu1 : ¬ u < 1 := fun h => by
        rw [ctFun_lt h] at he
        exact OnePoint.coe_ne_infty _ he
      have : u = t := le_antisymm hut (htu.trans (hu'.trans (not_lt.1 hu1)))
      rw [this]
  · lift ζ to ℝ≥0 using hζ with z
    obtain ⟨M, hM⟩ : ∃ M : ℝ → ℝ≥0, ∀ x, M x = if x < 1 then min z (x / (1 - x)).toNNReal else z :=
      ⟨_, fun _ => rfl⟩
    have hMv : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ctFun η z x = pt (η (M x)) := fun x _ hx1 => by
      rcases lt_or_ge x 1 with h | h
      · rw [ctFun_fin_lt η z h, hM, if_pos h]
      · obtain rfl : x = 1 := le_antisymm hx1 h
        rw [ctFun_fin_one, hM, if_neg (lt_irrefl 1)]
    have hMz : ∀ x, M x ≤ z := fun x => by
      rw [hM]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    have hMm : ∀ x y : ℝ, 0 ≤ x → x ≤ y → M x ≤ M y := fun x y hx hxy => by
      rcases lt_or_ge y 1 with hy | hy
      · rw [hM, hM, if_pos (lt_of_le_of_lt hxy hy), if_pos hy]
        exact min_le_min le_rfl (Real.toNNReal_le_toNNReal (N1_2.ratio_le hx hxy hy))
      · rw [hM y, if_neg (not_lt.2 hy)]
        exact hMz x
    have ht0 : 0 ≤ t := hu.trans hut
    rw [hMv u hu (hut.trans (htu.trans hu')), hMv u' (ht0.trans htu) hu'] at he
    have hq := hinj (show ((M u : ℝ≥0) : ℝ≥0∞) ≤ (z : ℝ≥0∞) from ENNReal.coe_le_coe.2 (hMz u))
      (show ((M u' : ℝ≥0) : ℝ≥0∞) ≤ (z : ℝ≥0∞) from ENNReal.coe_le_coe.2 (hMz u'))
      (OnePoint.coe_injective he)
    rw [hMv t ht0 (htu.trans hu'), hMv u hu (hut.trans (htu.trans hu')),
      le_antisymm ((hMm t u' ht0 htu).trans hq.symm.le) (hMm u t hu hut)]

/-- **The completed curve of a path injective on its available times is simple.** -/
theorem ct_simple {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : Regular η ζ)
    (hinj : InjOn η {t | (t : ℝ≥0∞) ≤ ζ}) (hL : 0 < Curve.clock (rawOf (ctFun η ζ)) 1) :
    (completedTrace η ζ).Simple := by
  have hF := continuousOn_ctFun hr
  have hp : ∀ u : I, rawOf (ctFun η ζ) u = ctFun η ζ u := N1_2.ofFun_spec hF
  have key : ∀ u u' : I, u ≤ u' → ctFun η ζ u = ctFun η ζ u' →
      Phi (rawOf (ctFun η ζ)) u = Phi (rawOf (ctFun η ζ)) u' := by
    intro u u' huu he
    have hc := N1_1.clock_eq_of_const (rawOf (ctFun η ζ)) huu fun t h1 h2 => by
      rw [hp, hp]
      exact ct_between hinj u.2.1 h1 h2 u'.2.2 he
    exact Subtype.ext (by rw [Phi_coe _ hL, Phi_coe _ hL, hc])
  intro r hr r' hr' he
  obtain ⟨u, hu⟩ := Phi_surj _ hL ⟨r, hr⟩
  obtain ⟨u', hu'⟩ := Phi_surj _ hL ⟨r', hr'⟩
  have e1 : r = Phi (rawOf (ctFun η ζ)) u := by rw [hu]
  have e2 : r' = Phi (rawOf (ctFun η ζ)) u' := by rw [hu']
  rw [e1, e2, completedTrace_eq, run_Phi hF hL, run_Phi hF hL] at he
  rw [e1, e2]
  rcases le_total u u' with h | h
  · rw [key u u' h he]
  · rw [key u' u h he.symm]

/-! ### Agreement as a monotone map -/

/-- The order isomorphism of a finite agreement as a monotone map of `ℝ≥0`. -/
theorem iso_fun {η₁ η₂ : ℝ≥0 → ℂ} {s₀ t₀ z c : ℝ≥0} (hsz : s₀ ≤ z)
    (e : {s : ℝ≥0 // s₀ ≤ s ∧ (s : ℝ≥0∞) ≤ (z : ℝ≥0∞)} ≃o
      {t : ℝ≥0 // t₀ ≤ t ∧ (t : ℝ≥0∞) ≤ (c : ℝ≥0∞)})
    (he : ∀ s, η₂ (e s) = η₁ s) :
    ∃ g : ℝ≥0 → ℝ≥0, Monotone g ∧ g s₀ = t₀ ∧ g z = c ∧ (∀ σ, t₀ ≤ g σ ∧ g σ ≤ c) ∧
      (∀ σ, s₀ ≤ σ → σ ≤ z → η₂ (g σ) = η₁ σ) ∧
      (∀ ρ, t₀ ≤ ρ → ρ ≤ c → ∃ σ, s₀ ≤ σ ∧ σ ≤ z ∧ g σ = ρ) := by
  have hm : ∀ σ : ℝ≥0, s₀ ≤ max s₀ (min z σ) ∧ ((max s₀ (min z σ) : ℝ≥0) : ℝ≥0∞) ≤ (z : ℝ≥0∞) :=
    fun σ => ⟨le_max_left _ _, ENNReal.coe_le_coe.2 (max_le hsz (min_le_left _ _))⟩
  have hin : ∀ σ (h1 : s₀ ≤ σ) (h2 : σ ≤ z),
      (⟨max s₀ (min z σ), hm σ⟩ : {s : ℝ≥0 // s₀ ≤ s ∧ (s : ℝ≥0∞) ≤ (z : ℝ≥0∞)}) =
        ⟨σ, h1, ENNReal.coe_le_coe.2 h2⟩ := fun σ h1 h2 =>
    Subtype.ext (show max s₀ (min z σ) = σ by rw [min_eq_right h2, max_eq_right h1])
  have htc : t₀ ≤ c := (e ⟨s₀, le_rfl, ENNReal.coe_le_coe.2 hsz⟩).2.1.trans
    (ENNReal.coe_le_coe.1 (e ⟨s₀, le_rfl, ENNReal.coe_le_coe.2 hsz⟩).2.2)
  refine ⟨fun σ => (e ⟨max s₀ (min z σ), hm σ⟩).1, fun σ σ' h => ?_, ?_, ?_,
    fun σ => ⟨(e ⟨max s₀ (min z σ), hm σ⟩).2.1,
      ENNReal.coe_le_coe.1 (e ⟨max s₀ (min z σ), hm σ⟩).2.2⟩, fun σ h1 h2 => ?_,
    fun ρ h1 h2 => ?_⟩
  · exact Subtype.coe_le_coe.2
      (e.monotone (Subtype.mk_le_mk.2 (max_le_max le_rfl (min_le_min le_rfl h))))
  · show (e ⟨max s₀ (min z s₀), hm s₀⟩).1 = t₀
    rw [hin s₀ le_rfl hsz]
    refine le_antisymm ?_ (e _).2.1
    have h1 : (⟨s₀, le_rfl, ENNReal.coe_le_coe.2 hsz⟩ :
        {s : ℝ≥0 // s₀ ≤ s ∧ (s : ℝ≥0∞) ≤ (z : ℝ≥0∞)}) ≤
        e.symm ⟨t₀, le_rfl, ENNReal.coe_le_coe.2 htc⟩ :=
      Subtype.coe_le_coe.1 (e.symm ⟨t₀, le_rfl, ENNReal.coe_le_coe.2 htc⟩).2.1
    have h2 := e.monotone h1
    rw [e.apply_symm_apply] at h2
    exact Subtype.coe_le_coe.2 h2
  · show (e ⟨max s₀ (min z z), hm z⟩).1 = c
    rw [hin z hsz le_rfl]
    refine le_antisymm (ENNReal.coe_le_coe.1 (e _).2.2) ?_
    have h1 : e.symm ⟨c, htc, le_rfl⟩ ≤
        (⟨z, hsz, le_rfl⟩ : {s : ℝ≥0 // s₀ ≤ s ∧ (s : ℝ≥0∞) ≤ (z : ℝ≥0∞)}) :=
      Subtype.coe_le_coe.1 (ENNReal.coe_le_coe.1 (e.symm ⟨c, htc, le_rfl⟩).2.2)
    have h2 := e.monotone h1
    rw [e.apply_symm_apply] at h2
    exact Subtype.coe_le_coe.2 h2
  · show η₂ (e ⟨max s₀ (min z σ), hm σ⟩) = η₁ σ
    rw [hin σ h1 h2, he]
  · obtain ⟨y, hy⟩ : ∃ y, y = e.symm ⟨ρ, h1, ENNReal.coe_le_coe.2 h2⟩ := ⟨_, rfl⟩
    refine ⟨y.1, y.2.1, ENNReal.coe_le_coe.1 y.2.2, ?_⟩
    show (e ⟨max s₀ (min z y.1), hm y.1⟩).1 = ρ
    rw [hin y.1 y.2.1 (ENNReal.coe_le_coe.1 y.2.2), Subtype.coe_eta, hy, e.apply_symm_apply]

/-! ### A finite agreement gives a prefix of tails -/

/-- A small identity of the reparametrization. -/
theorem alg_tail {V C P : ℝ} (h1 : V < 1) (h2 : V < C) :
    V + (1 - V) * (0 + ((C - V) / (1 - V) - 0) * ((P - V) / (C - V))) = P := by
  have k1 : (1 - V) * ((C - V) / (1 - V)) = C - V := by
    rw [mul_comm, div_mul_cancel₀ _ (sub_pos.2 h1).ne']
  have k2 : (C - V) * ((P - V) / (C - V)) = P - V := by
    rw [mul_comm, div_mul_cancel₀ _ (sub_pos.2 h2).ne']
  calc V + (1 - V) * (0 + ((C - V) / (1 - V) - 0) * ((P - V) / (C - V)))
      = V + ((1 - V) * ((C - V) / (1 - V))) * ((P - V) / (C - V)) := by ring
    _ = P := by rw [k1, k2]; ring

set_option maxHeartbeats 1000000 in
/-- **A finite agreement gives a prefix of tails.** The first path has finite lifetime `z` and
agrees, from `s₀` to its end, with the second path from `t₀` to `c ≤ ζ₂` (through `g`). Then the
tail of the first completed curve after `η₁ s₀` is a prefix of the tail of the second after
`η₂ t₀`, and both clock times are `< 1`. -/
theorem tail_prefix {η₁ η₂ : ℝ≥0 → ℂ} {z : ℝ≥0} {ζ₂ : ℝ≥0∞} (h₁ : Regular η₁ z)
    (h₂ : Regular η₂ ζ₂) {s₀ t₀ c : ℝ≥0} (hsz : s₀ < z) (hc : (c : ℝ≥0∞) ≤ ζ₂)
    (hne : η₁ s₀ ≠ η₁ z) {g : ℝ≥0 → ℝ≥0} (hgm : Monotone g) (hg0 : g s₀ = t₀) (hg1 : g z = c)
    (hgr : ∀ σ, t₀ ≤ g σ ∧ g σ ≤ c) (hgη : ∀ σ, s₀ ≤ σ → σ ≤ z → η₂ (g σ) = η₁ σ)
    (hgs : ∀ ρ, t₀ ≤ ρ → ρ ≤ c → ∃ σ, s₀ ≤ σ ∧ σ ≤ z ∧ g σ = ρ) :
    ((completedTrace η₁ z).part
        (Phi (rawOf (ctFun η₁ z)) ⟨N1_2.psi s₀, N1_2.psi_mem (NNReal.coe_nonneg s₀)⟩) 1).Prefix
      ((completedTrace η₂ ζ₂).part
        (Phi (rawOf (ctFun η₂ ζ₂)) ⟨N1_2.psi t₀, N1_2.psi_mem (NNReal.coe_nonneg t₀)⟩) 1) ∧
    (Phi (rawOf (ctFun η₂ ζ₂)) ⟨N1_2.psi t₀, N1_2.psi_mem (NNReal.coe_nonneg t₀)⟩ : ℝ) < 1 ∧
    (Phi (rawOf (ctFun η₁ z)) ⟨N1_2.psi s₀, N1_2.psi_mem (NNReal.coe_nonneg s₀)⟩ : ℝ) < 1 := by
  have hF₁ := continuousOn_ctFun h₁
  have hF₂ := continuousOn_ctFun h₂
  have ht0 : (0 : ℝ) ≤ t₀ := (NNReal.coe_nonneg t₀)
  have htc : t₀ ≤ c := by
    have := (hgr s₀).2
    rwa [hg0] at this
  have htc' : t₀ < c := by
    refine lt_of_le_of_ne htc fun h => hne ?_
    rw [← hgη s₀ le_rfl hsz.le, ← hgη z hsz.le le_rfl, hg0, hg1, h]
  have hCV : N1_2.psi t₀ < N1_2.psi c := N1_2.psi_lt ht0 (NNReal.coe_lt_coe.2 htc')
  have hC1 : N1_2.psi c < 1 := N1_2.psi_lt_one (NNReal.coe_nonneg c)
  have hU1 : N1_2.psi s₀ < 1 := N1_2.psi_lt_one (NNReal.coe_nonneg s₀)
  have hV1 : N1_2.psi t₀ < 1 := N1_2.psi_lt_one (NNReal.coe_nonneg t₀)
  have hU0 : 0 ≤ N1_2.psi s₀ := (N1_2.psi_mem (NNReal.coe_nonneg s₀)).1
  have hV0 : 0 ≤ N1_2.psi t₀ := (N1_2.psi_mem (NNReal.coe_nonneg t₀)).1
  have hF₂V : ctFun η₂ ζ₂ (N1_2.psi t₀) = pt (η₁ s₀) := by
    rw [ctFun_psi_le η₂ ((ENNReal.coe_le_coe.2 htc).trans hc), ← hg0, hgη s₀ le_rfl hsz.le]
  have hF₂C : ctFun η₂ ζ₂ (N1_2.psi c) = pt (η₁ z) := by
    rw [ctFun_psi_le η₂ hc, ← hg1, hgη z hsz.le le_rfl]
  have hF₁U : ctFun η₁ z (N1_2.psi s₀) = pt (η₁ s₀) :=
    ctFun_psi_le η₁ (ENNReal.coe_le_coe.2 hsz.le)
  have hF₁1 : ctFun η₁ z 1 = pt (η₁ z) := ctFun_fin_one η₁ z
  have hp₁ : ∀ u : I, rawOf (ctFun η₁ z) u = ctFun η₁ z u := N1_2.ofFun_spec hF₁
  have hp₂ : ∀ u : I, rawOf (ctFun η₂ ζ₂) u = ctFun η₂ ζ₂ u := N1_2.ofFun_spec hF₂
  let UI : I := ⟨N1_2.psi s₀, N1_2.psi_mem (NNReal.coe_nonneg s₀)⟩
  let VI : I := ⟨N1_2.psi t₀, N1_2.psi_mem (NNReal.coe_nonneg t₀)⟩
  let CI : I := ⟨N1_2.psi c, N1_2.psi_mem (NNReal.coe_nonneg c)⟩
  have hne₁ : rawOf (ctFun η₁ z) UI ≠ rawOf (ctFun η₁ z) 1 := by
    rw [hp₁, hp₁, Set.Icc.coe_one, hF₁1]
    show ctFun η₁ z (N1_2.psi s₀) ≠ _
    rw [hF₁U]
    exact fun h => hne (OnePoint.coe_injective h)
  have hL₁ : 0 < Curve.clock (rawOf (ctFun η₁ z)) 1 := clock_pos_of_ne _ hne₁
  have hne₂ : rawOf (ctFun η₂ ζ₂) VI ≠ rawOf (ctFun η₂ ζ₂) CI := by
    rw [hp₂, hp₂]
    show ctFun η₂ ζ₂ (N1_2.psi t₀) ≠ ctFun η₂ ζ₂ (N1_2.psi c)
    rw [hF₂V, hF₂C]
    exact fun h => hne (OnePoint.coe_injective h)
  have hL₂ : 0 < Curve.clock (rawOf (ctFun η₂ ζ₂)) 1 := clock_pos_of_ne _ hne₂
  have hPU : (Phi (rawOf (ctFun η₁ z)) UI : ℝ) < 1 := by
    refine lt_of_le_of_ne (Phi _ UI).2.2 fun h => hne₁ ?_
    refine eq_of_Phi_eq _ hL₁ ?_
    rw [Phi_one _ hL₁]
    exact Subtype.ext h
  have hPVC : (Phi (rawOf (ctFun η₂ ζ₂)) VI : ℝ) < Phi (rawOf (ctFun η₂ ζ₂)) CI := by
    have hm : (Phi (rawOf (ctFun η₂ ζ₂)) VI : ℝ) ≤ Phi (rawOf (ctFun η₂ ζ₂)) CI :=
      Phi_mono (rawOf (ctFun η₂ ζ₂)) (I_le.2 hCV.le : VI ≤ CI)
    exact lt_of_le_of_ne hm fun h => hne₂ (eq_of_Phi_eq _ hL₂ (Subtype.ext h))
  have hT₁ : (completedTrace η₁ z).part (Phi (rawOf (ctFun η₁ z)) UI) 1 =
      Curve.ofFun (fun x => ctFun η₁ z (N1_2.psi s₀ + (1 - N1_2.psi s₀) * x)) := by
    rw [completedTrace_eq]
    exact part_Phi hF₁ hL₁ UI hPU
  obtain ⟨G₂, hG₂⟩ : ∃ G : ℝ → Sph,
      G = fun x => ctFun η₂ ζ₂ (N1_2.psi t₀ + (1 - N1_2.psi t₀) * x) := ⟨_, rfl⟩
  have hT₂ : (completedTrace η₂ ζ₂).part (Phi (rawOf (ctFun η₂ ζ₂)) VI) 1 = Curve.ofFun G₂ := by
    rw [hG₂, completedTrace_eq]
    exact part_Phi hF₂ hL₂ VI (hPVC.trans_le (Phi _ CI).2.2)
  have hVpos : (0 : ℝ) < 1 - N1_2.psi t₀ := by linarith
  have hCVpos : (0 : ℝ) < N1_2.psi c - N1_2.psi t₀ := by linarith
  have hUpos : (0 : ℝ) < 1 - N1_2.psi s₀ := by linarith
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = (N1_2.psi c - N1_2.psi t₀) / (1 - N1_2.psi t₀) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by
    rw [hYdef]
    exact div_nonneg hCVpos.le hVpos.le
  have hY1 : Y ≤ 1 := by
    rw [hYdef]
    exact (div_le_one hVpos).2 (by linarith)
  have hVY : N1_2.psi t₀ + (1 - N1_2.psi t₀) * Y = N1_2.psi c := by
    rw [hYdef, mul_comm, div_mul_cancel₀ _ hVpos.ne']
    ring
  have hG₂c : ContinuousOn G₂ I := by
    rw [hG₂]
    refine hF₂.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun x hx => ?_
    show N1_2.psi t₀ + (1 - N1_2.psi t₀) * x ∈ I
    exact ⟨by linarith [mul_nonneg hVpos.le hx.1],
      by linarith [mul_le_mul_of_nonneg_left hx.2 hVpos.le]⟩
  have hq : ∀ u : I, rawOf G₂ u = G₂ u := N1_2.ofFun_spec hG₂c
  let YI : I := ⟨Y, hY0, hY1⟩
  have hG₂0 : G₂ 0 = pt (η₁ s₀) := by
    rw [hG₂]
    simp only [mul_zero, add_zero]
    exact hF₂V
  have hG₂Y : G₂ Y = pt (η₁ z) := by
    rw [hG₂]
    dsimp only
    rw [hVY]
    exact hF₂C
  have hneG : rawOf G₂ 0 ≠ rawOf G₂ YI := by
    rw [hq, hq, Set.Icc.coe_zero]
    show G₂ 0 ≠ G₂ Y
    rw [hG₂0, hG₂Y]
    exact fun h => hne (OnePoint.coe_injective h)
  have hLG : 0 < Curve.clock (rawOf G₂) 1 := clock_pos_of_ne _ hneG
  have h0Y : ((0 : I) : ℝ) ≤ YI := by
    simp only [Set.Icc.coe_zero]
    exact hY0
  have hPG : (Phi (rawOf G₂) 0 : ℝ) < Phi (rawOf G₂) YI := by
    have hm : (Phi (rawOf G₂) 0 : ℝ) ≤ Phi (rawOf G₂) YI := Phi_mono (rawOf G₂) (I_le.2 h0Y)
    exact lt_of_le_of_ne hm fun h => hneG (eq_of_Phi_eq _ hLG (Subtype.ext h))
  have hpart := part_Phi2 hG₂c hLG 0 YI h0Y hPG
  rw [Phi_zero _ hLG, Set.Icc.coe_zero] at hpart
  -- the times on the first path
  obtain ⟨wf, hwf⟩ : ∃ f : ℝ → ℝ, ∀ x, f x = N1_2.psi s₀ + (1 - N1_2.psi s₀) * x :=
    ⟨_, fun _ => rfl⟩
  have hw0 : ∀ x : ℝ, 0 ≤ x → N1_2.psi s₀ ≤ wf x := fun x hx => by
    rw [hwf]
    linarith [mul_nonneg hUpos.le hx]
  have hw1 : ∀ x : ℝ, x < 1 → wf x < 1 := fun x hx => by
    rw [hwf]
    linarith [mul_lt_mul_of_pos_left hx hUpos]
  obtain ⟨σ, hσ⟩ : ∃ f : ℝ → ℝ≥0, ∀ x,
      f x = if x < 1 then min z (wf x / (1 - wf x)).toNNReal else z := ⟨_, fun _ => rfl⟩
  have hσz : ∀ x, σ x ≤ z := fun x => by
    rw [hσ]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hσs : ∀ x : ℝ, 0 ≤ x → s₀ ≤ σ x := fun x hx => by
    rw [hσ]
    split_ifs with h
    · refine le_min hsz.le (NNReal.le_toNNReal_of_coe_le ?_)
      rw [← N1_2.psi_ratio (NNReal.coe_nonneg s₀)]
      exact N1_2.ratio_le hU0 (hw0 x hx) (hw1 x h)
    · exact hsz.le
  have hG₁ : ∀ x ∈ I, ctFun η₁ z (N1_2.psi s₀ + (1 - N1_2.psi s₀) * x) = pt (η₁ (σ x)) := by
    intro x hx
    rcases lt_or_ge x 1 with h | h
    · rw [← hwf, ctFun_fin_lt η₁ z (hw1 x h), hσ, if_pos h]
    · obtain rfl : x = 1 := le_antisymm hx.2 h
      rw [show N1_2.psi s₀ + (1 - N1_2.psi s₀) * 1 = 1 by ring, ctFun_fin_one, hσ,
        if_neg (lt_irrefl 1)]
  -- the reparametrization
  obtain ⟨φ, hφ⟩ : ∃ f : ℝ → ℝ, ∀ x,
      f x = (N1_2.psi (g (σ x)) - N1_2.psi t₀) / (N1_2.psi c - N1_2.psi t₀) :=
    ⟨_, fun _ => rfl⟩
  have hτ : ∀ x, N1_2.psi t₀ ≤ N1_2.psi (g (σ x)) ∧ N1_2.psi (g (σ x)) ≤ N1_2.psi c := fun x =>
    ⟨N1_2.psi_le (NNReal.coe_nonneg t₀) (NNReal.coe_le_coe.2 (hgr _).1),
      N1_2.psi_le (NNReal.coe_nonneg (g (σ x))) (NNReal.coe_le_coe.2 (hgr _).2)⟩
  have hmap : ∀ x ∈ I, φ x ∈ I := fun x _ => by
    rw [hφ]
    obtain ⟨a1, a2⟩ := hτ x
    exact ⟨div_nonneg (by linarith) hCVpos.le, (div_le_one hCVpos).2 (by linarith)⟩
  have hσm : ∀ x y : ℝ, 0 ≤ x → x ≤ y → σ x ≤ σ y := fun x y hx hxy => by
    rcases lt_or_ge y 1 with hy | hy
    · rw [hσ, hσ, if_pos (lt_of_le_of_lt hxy hy), if_pos hy]
      refine min_le_min le_rfl (Real.toNNReal_le_toNNReal ?_)
      refine N1_2.ratio_le (hU0.trans (hw0 x hx)) ?_ (hw1 y hy)
      rw [hwf, hwf]
      linarith [mul_le_mul_of_nonneg_left hxy hUpos.le]
    · rw [hσ y, if_neg (not_lt.2 hy)]
      exact hσz x
  have hmono : MonotoneOn φ I := fun x hx y _ hxy => by
    rw [hφ, hφ]
    refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) hCVpos.le
    exact N1_2.psi_le (NNReal.coe_nonneg (g (σ x))) (NNReal.coe_le_coe.2 (hgm (hσm x y hx.1 hxy)))
  have hσ0 : σ 0 = s₀ := by
    rw [hσ, if_pos one_pos, hwf, mul_zero, add_zero, N1_2.psi_ratio (NNReal.coe_nonneg s₀), Real.toNNReal_coe,
      min_eq_right hsz.le]
  have hσ1 : σ 1 = z := by rw [hσ, if_neg (lt_irrefl 1)]
  have hφ0 : φ 0 = 0 := by rw [hφ, hσ0, hg0, sub_self, zero_div]
  have hφ1 : φ 1 = 1 := by
    rw [hφ, hσ1, hg1]
    exact div_self hCVpos.ne'
  have hφI_surj : Function.Surjective (fun u : I => (⟨φ u, hmap u u.2⟩ : I)) := by
    rintro ⟨y, hy⟩
    obtain ⟨wv, hwv⟩ : ∃ w : ℝ, w = N1_2.psi t₀ + (N1_2.psi c - N1_2.psi t₀) * y := ⟨_, rfl⟩
    have hwv0 : N1_2.psi t₀ ≤ wv := by
      rw [hwv]
      linarith [mul_nonneg hCVpos.le hy.1]
    have hwvC : wv ≤ N1_2.psi c := by
      rw [hwv]
      linarith [mul_le_mul_of_nonneg_left hy.2 hCVpos.le]
    have hwv1 : wv < 1 := hwvC.trans_lt hC1
    have hρnn : (0 : ℝ) ≤ wv / (1 - wv) := div_nonneg (hV0.trans hwv0) (by linarith)
    obtain ⟨ρ, hρdef⟩ : ∃ r : ℝ≥0, r = (wv / (1 - wv)).toNNReal := ⟨_, rfl⟩
    have hρv : (ρ : ℝ) = wv / (1 - wv) := by
      rw [hρdef]
      exact Real.coe_toNNReal _ hρnn
    have hρ0 : t₀ ≤ ρ := by
      rw [← NNReal.coe_le_coe, hρv, ← N1_2.psi_ratio (NNReal.coe_nonneg t₀)]
      exact N1_2.ratio_le hV0 hwv0 hwv1
    have hρ1 : ρ ≤ c := by
      rw [← NNReal.coe_le_coe, hρv, ← N1_2.psi_ratio (NNReal.coe_nonneg c)]
      exact N1_2.ratio_le (hV0.trans hwv0) hwvC hC1
    obtain ⟨σ', hσ'0, hσ'1, hgσ'⟩ := hgs ρ hρ0 hρ1
    have hp' : N1_2.psi s₀ ≤ N1_2.psi σ' := N1_2.psi_le (NNReal.coe_nonneg s₀) (NNReal.coe_le_coe.2 hσ'0)
    have hp1 : N1_2.psi σ' < 1 := N1_2.psi_lt_one (NNReal.coe_nonneg σ')
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (N1_2.psi σ' - N1_2.psi s₀) / (1 - N1_2.psi s₀) := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by
      rw [hx]
      exact div_nonneg (by linarith) hUpos.le
    have hx1 : x < 1 := by
      rw [hx]
      exact (div_lt_one hUpos).2 (by linarith)
    have hwx : wf x = N1_2.psi σ' := by
      rw [hwf, hx, mul_comm, div_mul_cancel₀ _ hUpos.ne']
      ring
    have hσx : σ x = σ' := by
      rw [hσ, if_pos hx1, hwx, N1_2.psi_ratio (NNReal.coe_nonneg σ'), Real.toNNReal_coe, min_eq_right hσ'1]
    refine ⟨⟨x, hx0, hx1.le⟩, Subtype.ext ?_⟩
    show φ x = y
    rw [hφ, hσx, hgσ', hρv, N1_2.psi_of_ratio hwv1, hwv,
      show N1_2.psi t₀ + (N1_2.psi c - N1_2.psi t₀) * y - N1_2.psi t₀ =
        y * (N1_2.psi c - N1_2.psi t₀) by ring, mul_div_assoc, div_self hCVpos.ne', mul_one]
  have hφI_mono : Monotone (fun u : I => (⟨φ u, hmap u u.2⟩ : I)) := fun u v huv =>
    hmono u.2 v.2 huv
  have hφI_c : Continuous (fun u : I => (⟨φ u, hmap u u.2⟩ : I)) :=
    hφI_mono.continuous_of_surjective hφI_surj
  have hφc : ContinuousOn φ I :=
    continuousOn_iff_continuous_restrict.2 (continuous_subtype_val.comp hφI_c)
  have hH₂c : ContinuousOn (fun x => G₂ (0 + (Y - 0) * x)) I := by
    refine hG₂c.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun x hx => ?_
    show 0 + (Y - 0) * x ∈ I
    rw [zero_add, sub_zero]
    exact ⟨mul_nonneg hY0 hx.1, (mul_le_of_le_one_left hx.1 hY1).trans hx.2⟩
  have hG2φ : ∀ x ∈ I, G₂ (0 + (Y - 0) * φ x) = pt (η₁ (σ x)) := by
    intro x hx
    rw [hG₂]
    dsimp only
    rw [hφ x, hYdef, alg_tail hV1 hCV,
      ctFun_psi_le η₂ ((ENNReal.coe_le_coe.2 (hgr _).2).trans hc),
      hgη _ (hσs x hx.1) (hσz x)]
  have hmain : Curve.ofFun (fun x => G₂ (0 + (Y - 0) * x)) =
      Curve.ofFun (fun x => ctFun η₁ z (N1_2.psi s₀ + (1 - N1_2.psi s₀) * x)) := by
    rw [← ofFun_comp hH₂c hmap hφc hmono hφ0 hφ1]
    refine ofFun_congr fun x hx => ?_
    show G₂ (0 + (Y - 0) * φ x) = ctFun η₁ z (N1_2.psi s₀ + (1 - N1_2.psi s₀) * x)
    rw [hG2φ x hx, hG₁ x hx]
  refine ⟨⟨_, (Phi (rawOf G₂) YI).2, ?_⟩, hPVC.trans_le (Phi _ CI).2.2, hPU⟩
  exact (congrArg (fun T : Curve => T.part 0 (Phi (rawOf G₂) YI : ℝ)) hT₂).trans
    (hpart.trans (hmain.trans hT₁.symm))

/-! ### The join inside a pocket -/

/-- **Clause 2 of `n5_2`, deterministic part, any lifetimes.** A first meeting at a point of `H`
on the bank of a pocket of the first completed curve opposite to its base, before both ends, with
agreement as curves afterwards, is a join inside the pocket. -/
theorem joinsInside_of_fin {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞} (h₁ : Regular η₁ ζ₁)
    (h₂ : Regular η₂ ζ₂) (h0₁ : η₁ 0 ∉ H) (h0₂ : η₂ 0 ∉ H)
    (hinj : InjOn η₁ {t | (t : ℝ≥0∞) ≤ ζ₁}) {s₀ t₀ : ℝ≥0} (hs₀ : (s₀ : ℝ≥0∞) < ζ₁)
    (ht₀ : (t₀ : ℝ≥0∞) < ζ₂) (hst : η₁ s₀ = η₂ t₀) (hH : η₁ s₀ ∈ H)
    (hA : InteractingSLE.AgreeAsCurvesAfter η₁ ζ₁ s₀ η₂ ζ₂ t₀) {p : Pocket}
    (hp : p.ofChord (completedTrace η₁ ζ₁)) (hb : pt (η₁ s₀) ∈ bank p.chart p.side.opp) :
    JoinsInside (completedTrace η₁ ζ₁) (completedTrace η₂ ζ₂) p := by
  by_cases hT : ζ₁ = ⊤ ∧ ζ₂ = ⊤
  · obtain ⟨rfl, rfl⟩ := hT
    exact joinsInside_of h₁ h₂ h0₁ h0₂
      (fun x y h => hinj (show (x : ℝ≥0∞) ≤ ⊤ from le_top) (show (y : ℝ≥0∞) ≤ ⊤ from le_top) h)
      hst hH hA hp hb
  have hFA := continuousOn_ctFun h₁
  have hFB := continuousOn_ctFun h₂
  have hpA : ∀ u : I, rawOf (ctFun η₁ ζ₁) u = ctFun η₁ ζ₁ u := N1_2.ofFun_spec hFA
  have hpB : ∀ u : I, rawOf (ctFun η₂ ζ₂) u = ctFun η₂ ζ₂ u := N1_2.ofFun_spec hFB
  have hH₂ : η₂ t₀ ∈ H := by
    rw [← hst]
    exact hH
  have hAU : ctFun η₁ ζ₁ (N1_2.psi s₀) = pt (η₁ s₀) := ctFun_psi_le η₁ hs₀.le
  have hBV : ctFun η₂ ζ₂ (N1_2.psi t₀) = pt (η₂ t₀) := ctFun_psi_le η₂ ht₀.le
  have hneA : rawOf (ctFun η₁ ζ₁) 0 ≠ rawOf (ctFun η₁ ζ₁) ⟨N1_2.psi s₀, N1_2.psi_mem (NNReal.coe_nonneg s₀)⟩ := by
    rw [hpA, hpA, Set.Icc.coe_zero, ctFun_zero]
    show pt (η₁ 0) ≠ ctFun η₁ ζ₁ (N1_2.psi s₀)
    rw [hAU]
    exact fun h => h0₁ (by rw [OnePoint.coe_injective h]; exact hH)
  have hneB : rawOf (ctFun η₂ ζ₂) 0 ≠ rawOf (ctFun η₂ ζ₂) ⟨N1_2.psi t₀, N1_2.psi_mem (NNReal.coe_nonneg t₀)⟩ := by
    rw [hpB, hpB, Set.Icc.coe_zero, ctFun_zero]
    show pt (η₂ 0) ≠ ctFun η₂ ζ₂ (N1_2.psi t₀)
    rw [hBV]
    exact fun h => h0₂ (by rw [OnePoint.coe_injective h]; exact hH₂)
  have hLA : 0 < Curve.clock (rawOf (ctFun η₁ ζ₁)) 1 := clock_pos_of_ne _ hneA
  have hLB : 0 < Curve.clock (rawOf (ctFun η₂ ζ₂)) 1 := clock_pos_of_ne _ hneB
  have hsimp := ct_simple h₁ hinj hLA
  obtain ⟨h0f, hfl, hl1, -, -, -, -, hbank, -, -⟩ := hp
  rw [hbank] at hb
  have hb' : pt (η₁ s₀) ∈ ((completedTrace η₁ ζ₁).part p.first p.last).openTrace := hb
  rw [N4_5B.openTrace_part hsimp h0f hfl hl1] at hb'
  obtain ⟨r, hr, hrun⟩ := hb'
  have hrunU : (completedTrace η₁ ζ₁).run
      (Phi (rawOf (ctFun η₁ ζ₁)) ⟨N1_2.psi s₀, N1_2.psi_mem (NNReal.coe_nonneg s₀)⟩) = pt (η₁ s₀) := by
    rw [completedTrace_eq, run_Phi hFA hLA]
    exact hAU
  have hm1 := mul_pos (sub_pos.2 hfl) hr.1
  have hm2 := mul_lt_mul_of_pos_left hr.2 (sub_pos.2 hfl)
  have hmemr : p.first + (p.last - p.first) * r ∈ I := ⟨by linarith, by linarith⟩
  have hs'eq : p.first + (p.last - p.first) * r =
      Phi (rawOf (ctFun η₁ ζ₁)) ⟨N1_2.psi s₀, N1_2.psi_mem (NNReal.coe_nonneg s₀)⟩ :=
    hsimp hmemr (Phi (rawOf (ctFun η₁ ζ₁)) ⟨N1_2.psi s₀, N1_2.psi_mem (NNReal.coe_nonneg s₀)⟩).2
      (hrun.trans hrunU.symm)
  have htB0 : (0 : ℝ) < Phi (rawOf (ctFun η₂ ζ₂)) ⟨N1_2.psi t₀, N1_2.psi_mem (NNReal.coe_nonneg t₀)⟩ := by
    refine lt_of_le_of_ne (Phi _ _).2.1 fun h => hneB ?_
    refine eq_of_Phi_eq _ hLB ?_
    rw [Phi_zero _ hLB]
    exact Subtype.ext h
  have hcomp : ((completedTrace η₁ ζ₁).part
        (Phi (rawOf (ctFun η₁ ζ₁)) ⟨N1_2.psi s₀, N1_2.psi_mem (NNReal.coe_nonneg s₀)⟩) 1).comparable
        ((completedTrace η₂ ζ₂).part
          (Phi (rawOf (ctFun η₂ ζ₂)) ⟨N1_2.psi t₀, N1_2.psi_mem (NNReal.coe_nonneg t₀)⟩) 1) ∧
      (Phi (rawOf (ctFun η₂ ζ₂)) ⟨N1_2.psi t₀, N1_2.psi_mem (NNReal.coe_nonneg t₀)⟩ : ℝ) < 1 := by
    obtain ⟨a, c, ha₀, haζ, hc₀, hcζ, hac, e, he⟩ := hA
    rcases hac with hac | hac
    · -- the first path ends inside the agreement
      rcases eq_or_ne ζ₁ ⊤ with hζ | hζ
      · exfalso
        have hc := top_of_iso e (hac.trans hζ) hc₀
        rw [hc] at hcζ
        exact hT ⟨hζ, top_unique hcζ⟩
      obtain ⟨z, rfl⟩ : ∃ z : ℝ≥0, ζ₁ = z := ⟨ζ₁.toNNReal, (ENNReal.coe_toNNReal hζ).symm⟩
      subst hac
      have hcT : c ≠ ⊤ := fun hc' => ENNReal.coe_ne_top (top_of_iso e.symm hc' ha₀)
      obtain ⟨c', rfl⟩ : ∃ c' : ℝ≥0, c = c' := ⟨c.toNNReal, (ENNReal.coe_toNNReal hcT).symm⟩
      have hsz : s₀ < z := ENNReal.coe_lt_coe.1 hs₀
      have hne : η₁ s₀ ≠ η₁ z := fun h => hsz.ne
        (hinj hs₀.le (show ((z : ℝ≥0) : ℝ≥0∞) ≤ (z : ℝ≥0∞) from le_rfl) h)
      obtain ⟨g, hgm, hg0, hg1, hgr, hgη, hgs⟩ := iso_fun hsz.le e he
      obtain ⟨hpre, hlt, -⟩ := tail_prefix h₁ h₂ hsz hcζ hne hgm hg0 hg1 hgr hgη hgs
      exact ⟨Or.inl hpre, hlt⟩
    · -- the second path ends inside the agreement
      rcases eq_or_ne ζ₂ ⊤ with hζ | hζ
      · exfalso
        have ha := top_of_iso e.symm (hac.trans hζ) ha₀
        rw [ha] at haζ
        exact hT ⟨top_unique haζ, hζ⟩
      obtain ⟨z₂, rfl⟩ : ∃ z : ℝ≥0, ζ₂ = z := ⟨ζ₂.toNNReal, (ENNReal.coe_toNNReal hζ).symm⟩
      subst hac
      have haT : a ≠ ⊤ := fun ha' => ENNReal.coe_ne_top (top_of_iso e ha' hc₀)
      obtain ⟨a', rfl⟩ : ∃ a' : ℝ≥0, a = a' := ⟨a.toNNReal, (ENNReal.coe_toNNReal haT).symm⟩
      have htz : t₀ < z₂ := ENNReal.coe_lt_coe.1 ht₀
      have he' : ∀ t, η₁ (e.symm t) = η₂ t := fun t => by
        rw [← he (e.symm t), e.apply_symm_apply]
      obtain ⟨g, hgm, hg0, hg1, hgr, hgη, hgs⟩ := iso_fun (η₁ := η₂) (η₂ := η₁) htz.le e.symm he'
      have hne : η₂ t₀ ≠ η₂ z₂ := by
        intro h
        have h1 : η₁ s₀ = η₁ a' := by
          rw [hst, h, ← hgη z₂ htz.le le_rfl, hg1]
        have h2 : s₀ = a' := hinj hs₀.le haζ h1
        have k : ∀ x, (e.symm x).1 = s₀ := fun x =>
          le_antisymm ((ENNReal.coe_le_coe.1 (e.symm x).2.2).trans h2.symm.le) (e.symm x).2.1
        have k2 := e.symm.injective (Subtype.ext
          ((k ⟨t₀, le_rfl, ENNReal.coe_le_coe.2 htz.le⟩).trans
            (k ⟨z₂, htz.le, le_rfl⟩).symm))
        exact htz.ne (congrArg Subtype.val k2)
      obtain ⟨hpre, -, hlt⟩ := tail_prefix h₂ h₁ htz haζ hne hgm hg0 hg1 hgr hgη hgs
      exact ⟨Or.inr hpre, hlt⟩
  obtain ⟨hcmp, htB1⟩ := hcomp
  refine ⟨Phi (rawOf (ctFun η₁ ζ₁)) ⟨N1_2.psi s₀, N1_2.psi_mem (NNReal.coe_nonneg s₀)⟩,
    Phi (rawOf (ctFun η₂ ζ₂)) ⟨N1_2.psi t₀, N1_2.psi_mem (NNReal.coe_nonneg t₀)⟩, ?_, ?_, ⟨htB0, htB1⟩, ?_, hcmp⟩
  · rw [← hs'eq]
    linarith
  · rw [← hs'eq]
    linarith
  · rw [hrunU]
    exact ⟨_, hH, rfl⟩

end IGBlueprint.Lib.N5_2

