import IGBlueprint.Lib.N29_13FinLin
import IGBlueprint.Lib.N29_13FinUpw
import IGBlueprint.Lib.N29_1Deck

/-!
# Node 29.13: a path which runs along itself with turns is simple from some time on

If a path runs along itself for ever with `i ≠ 0` additional turns, its height in the log plane tends to infinity in the
direction of `i`. After its last visit of a half plane it is simple, by the rule for loops (`lap_simple`). The secants of
the simple part have a branch which the shift does not change (`lap_secant`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N28_2FinPer (outer)

variable {z : ℝ → ℂ} {R : ℝ → ℝ} {s : ℝ} {i : ℤ}

/-- The shift takes every later time as a value. -/
theorem lap_onto (hc : ContinuousOn R (Ici s)) (hlt : ∀ t ∈ Ici s, t < R t) {X r : ℝ} (hX : s ≤ X) (hr : R X ≤ r) :
    ∃ t, X ≤ t ∧ t < r ∧ R t = r := by
  have hXr : X ≤ r := (hlt X hX).le.trans hr
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hXr (hc.mono fun x hx => hX.trans hx.1)
    ⟨hr, (hlt r (hX.trans hXr)).le⟩
  exact ⟨t, ht.1, he ▸ hlt t (hX.trans ht.1), he⟩

/-- A function which grows by a fixed amount under the shift tends to infinity. -/
theorem lap_grow (hc : ContinuousOn R (Ici s)) (hlt : ∀ t ∈ Ici s, t < R t) {g : ℝ → ℝ} (hg : Continuous g) {d : ℝ}
    (hd : 0 < d) (hs : ∀ t ∈ Ici s, g (R t) = g t + d) (c : ℝ) : ∃ X, s ≤ X ∧ ∀ r, X ≤ r → c ≤ g r := by
  have hsR : s < R s := hlt s self_mem_Ici
  obtain ⟨m, -, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hsR.le) hg.continuousOn
  have h0 : ∀ r, s ≤ r → g m ≤ g r := by
    intro r1 hr1
    by_contra hcon
    push Not at hcon
    set E := Icc s r1 ∩ g ⁻¹' Iic (g r1) with hE
    have hEc : IsCompact E := isCompact_Icc.inter_right (isClosed_Iic.preimage hg)
    have hq : sInf E ∈ E := hEc.sInf_mem ⟨r1, ⟨hr1, le_rfl⟩, le_refl (g r1)⟩
    have hq2 : g (sInf E) ≤ g r1 := hq.2
    have hq3 : R s < sInf E := by
      by_contra h
      have : g m ≤ g (sInf E) := hm ⟨hq.1.1, not_lt.1 h⟩
      linarith
    obtain ⟨t, h1, h2, h3⟩ := lap_onto hc hlt le_rfl hq3.le
    have h4 := hs t h1
    rw [h3] at h4
    have h5 : t ∈ E := ⟨⟨h1, h2.le.trans hq.1.2⟩, by show g t ≤ g r1; linarith⟩
    exact absurd (csInf_le hEc.bddBelow h5) (not_le.2 h2)
  have hn : ∀ n : ℕ, ∃ X, s ≤ X ∧ ∀ r, X ≤ r → g m + n * d ≤ g r := by
    intro n
    induction n with
    | zero => exact ⟨s, le_rfl, fun r hr => by simpa using h0 r hr⟩
    | succ n ih =>
      obtain ⟨X, h1, h2⟩ := ih
      refine ⟨R X, h1.trans (hlt X h1).le, fun r hr => ?_⟩
      obtain ⟨t, h3, -, rfl⟩ := lap_onto hc hlt h1 hr
      rw [hs t (h1.trans h3)]
      have := h2 t h3
      push_cast
      linarith
  obtain ⟨n, h1⟩ := exists_nat_ge ((c - g m) / d)
  obtain ⟨X, h2, h3⟩ := hn n
  refine ⟨X, h2, fun r hr => ?_⟩
  have h4 := h3 r hr
  have h5 := (div_le_iff₀ hd).1 h1
  linarith

/-- **Simple from some time on.** -/
theorem lap_simple (hz : Continuous z) (hloc : ∀ t, ∃ d > 0, InjOn z (ball t d))
    (hloop : ∀ a b, a < b → z a = z b → InjOn z (Ico a b) → ¬ ∃ᶠ s in 𝓝[<] a, z s ∈ outer (z '' Icc a b))
    (hc : ContinuousOn R (Ici s)) (hlt : ∀ t ∈ Ici s, t < R t) (hi : i ≠ 0)
    (hR : ∀ t ∈ Ici s, z (R t) = deck i (z t)) : ∃ a, s ≤ a ∧ InjOn z (Ici a) := by
  have hi' : (i : ℝ) ≠ 0 := Int.cast_ne_zero.2 hi
  have hT : 0 < fullTurn := by unfold fullTurn; positivity
  let G : ℂ → ℝ := fun x => i * x.im
  have hGc : Continuous G := continuous_const.mul Complex.continuous_im
  have hg : Continuous fun t => G (z t) := hGc.comp hz
  have hd : 0 < fullTurn * (i : ℝ) ^ 2 := by positivity
  have hs : ∀ t ∈ Ici s, G (z (R t)) = G (z t) + fullTurn * (i : ℝ) ^ 2 := fun t ht => by
    show (i : ℝ) * (z (R t)).im = i * (z t).im + _
    rw [hR t ht]
    simp [deck]; ring
  set c := G (z s) + 1 with hcdef
  obtain ⟨X, hX, hXc⟩ := lap_grow hc hlt hg hd hs c
  set E := {r : ℝ | G (z r) < c} with hE
  have hsE : s ∈ E := by show G (z s) < c; linarith
  have hEb : BddAbove E := ⟨X, fun r hr => by
    by_contra h
    exact absurd (hXc r (not_le.1 h).le) (not_le.2 hr)⟩
  set τ := sSup E with hτ
  have hsτ : s ≤ τ := le_csSup hEb hsE
  have hEo : IsOpen E := isOpen_lt hg continuous_const
  have hτE : τ ∉ E := fun h => by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hEo τ h
    have h1 : τ + ε / 2 ∈ E := hb (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    linarith [le_csSup hEb h1]
  refine ⟨τ, hsτ, simple_after hz hloc (S := {x | G x < c}) ?_ ?_ (fun r hr h => ?_) ?_ hloop⟩
  · have l : IsLinearMap ℝ G := ⟨fun x y => by simp [G]; ring, fun a x => by simp [G]; ring⟩
    exact (convex_halfSpace_lt l c).isPreconnected
  · intro hb
    obtain ⟨M, hM⟩ := hb.exists_norm_le
    have h1 : ((|M| + 1 : ℝ) : ℂ) + ((z s).im : ℂ) * Complex.I ∈ {x | G x < c} := by
      show (i : ℝ) * _ < c
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
        mul_one, mul_zero, zero_add, add_zero]
      show G (z s) < c
      linarith
    have h2 := (Complex.abs_re_le_norm _).trans (hM _ h1)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_im, Complex.I_re,
      mul_zero, zero_mul, sub_zero, add_zero] at h2
    linarith [le_abs_self (|M| + 1), le_abs_self M]
  · rcases (le_csSup hEb h).lt_or_eq with h1 | h1
    · exact absurd hr (not_le.2 h1)
    · have h3 : τ = r := h1.symm
      exact hτE (by rw [h3]; exact h)
  · rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro ε hε
    obtain ⟨r, hr, h1⟩ := exists_lt_of_lt_csSup ⟨s, hsE⟩ (show τ - ε < sSup E by rw [← hτ]; linarith)
    have h2 : r < τ := lt_of_le_of_ne (le_csSup hEb hr) fun h => hτE (h ▸ hr)
    exact ⟨r, by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, hr, h2⟩

/-- **The branch of the secants.** -/
theorem lap_secant {a : ℝ} (hz : Continuous z) (hinj : InjOn z (Ici a)) (hc : ContinuousOn R (Ici a))
    (hmono : StrictMonoOn R (Ici a)) (hlt : ∀ t ∈ Ici a, t < R t) (hi : i ≠ 0)
    (hR : ∀ t ∈ Ici a, z (R t) = deck i (z t)) :
    ∃ ℓ : ℝ × ℝ → ℂ, ContinuousOn ℓ {q | a ≤ q.1 ∧ q.1 < q.2} ∧
      (∀ q ∈ {q : ℝ × ℝ | a ≤ q.1 ∧ q.1 < q.2}, Complex.exp (ℓ q) = z q.2 - z q.1) ∧
      ∀ u v, a ≤ u → u < v → ℓ (R u, R v) = ℓ (u, v) := by
  set D : Set (ℝ × ℝ) := {q | a ≤ q.1 ∧ q.1 < q.2} with hD
  let E : Set (ℝ × ℝ) := {q | q.1 < q.2 ∧ a < q.2}
  let ρ : ℝ × ℝ → ℝ := fun q => max q.1 a
  have hρc : Continuous ρ := continuous_fst.max continuous_const
  have l1 : IsLinearMap ℝ fun q : ℝ × ℝ => q.2 - q.1 := ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩
  have hEo : IsOpen E := (isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_const continuous_snd)
  have e1 : {q : ℝ × ℝ | q.1 < q.2} = {q : ℝ × ℝ | 0 < q.2 - q.1} := by ext q; simp
  have hEc : Convex ℝ E := by
    have e : E = {q : ℝ × ℝ | q.1 < q.2} ∩ {q : ℝ × ℝ | a < q.2} := rfl
    rw [e, e1]
    exact (convex_halfSpace_gt l1 0).inter (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear a)
  obtain ⟨ℓ, hℓ, he⟩ := N27_1Fin.exists_lift hEo hEc ⟨(a, a + 1), by constructor <;> simp⟩
    (B := fun q => z q.2 - z (ρ q)) ((hz.comp continuous_snd).sub (hz.comp hρc)).continuousOn
    fun q hq h => by
      have h1 : ρ q < q.2 := max_lt hq.1 hq.2
      exact h1.ne' (hinj (show a ≤ q.2 from hq.2.le) (show a ≤ ρ q from le_max_right _ _) (sub_eq_zero.1 h))
  have hDE : D ⊆ E := fun q hq => ⟨hq.2, hq.1.trans_lt hq.2⟩
  have heD : ∀ q ∈ D, Complex.exp (ℓ q) = z q.2 - z q.1 := fun q hq => by
    rw [he q (hDE hq)]
    show z q.2 - z (max q.1 a) = _
    rw [max_eq_left hq.1]
  have hℓD := hℓ.mono hDE
  have hRa : ∀ t, a ≤ t → a ≤ R t := fun t ht => ht.trans (hlt t ht).le
  have hRD : ∀ q ∈ D, (R q.1, R q.2) ∈ D := fun q hq =>
    ⟨hRa _ hq.1, hmono hq.1 (hq.1.trans hq.2.le) hq.2⟩
  have hDc : Convex ℝ D := by
    have e : D = {q : ℝ × ℝ | a ≤ q.1} ∩ {q : ℝ × ℝ | q.1 < q.2} := rfl
    rw [e, e1]
    exact (convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear a).inter (convex_halfSpace_gt l1 0)
  have hsub : ∀ q ∈ D, z q.2 - z q.1 ≠ 0 := fun q hq h =>
    hq.2.ne' (hinj (show a ≤ q.2 from hq.1.trans hq.2.le) hq.1 (sub_eq_zero.1 h))
  -- the change of the branch under the shift is constant
  have hd : ∀ q ∈ D, ∀ q' ∈ D, ℓ (R q.1, R q.2) - ℓ q = ℓ (R q'.1, R q'.2) - ℓ q' := fun q hq q' hq' => by
    refine N29_5Fin.const_of_exp_one hDc.isPreconnected (d := fun q => ℓ (R q.1, R q.2) - ℓ q)
      ((hℓD.comp ((hc.comp continuousOn_fst fun q hq => hq.1).prodMk
        (hc.comp continuousOn_snd fun q hq => hq.1.trans hq.2.le)) hRD).sub hℓD) (fun q hq => ?_) hq hq'
    rw [Complex.exp_sub, heD _ (hRD q hq), heD q hq]
    show (z (R q.2) - z (R q.1)) / _ = 1
    rw [hR _ hq.1, hR _ (hq.1.trans hq.2.le)]
    simp only [deck, add_sub_add_right_eq_sub]
    exact div_self (hsub q hq)
  -- the branch from a time to its shift is constant
  have hgD : ∀ t ∈ Ici a, (t, R t) ∈ D := fun t ht => ⟨ht, hlt t ht⟩
  have hT : 0 < fullTurn := by unfold fullTurn; positivity
  have hK : (fullTurn : ℂ) * i * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hT.ne') (Int.cast_ne_zero.2 hi)) Complex.I_ne_zero
  have hge : ∀ t ∈ Ici a, Complex.exp (ℓ (t, R t)) = fullTurn * i * Complex.I := fun t ht => by
    rw [heD _ (hgD t ht)]
    show z (R t) - z t = _
    rw [hR t ht, deck, add_sub_cancel_left]
  have hg : ∀ t ∈ Ici a, ℓ (t, R t) = ℓ (a, R a) := fun t ht => by
    have h1 := N29_5Fin.const_of_exp_one (isPreconnected_Ici (a := a)) (d := fun t => ℓ (t, R t) - ℓ (a, R a))
      ((hℓD.comp (continuousOn_id.prodMk hc) hgD).sub continuousOn_const) (fun t ht => by
        rw [Complex.exp_sub, hge t ht, hge a self_mem_Ici, div_self hK]) ht self_mem_Ici
    simpa [sub_eq_zero] using h1
  refine ⟨ℓ, hℓD, heD, fun u v hu huv => ?_⟩
  have h1 := hd (u, v) ⟨hu, huv⟩ (a, R a) (hgD a self_mem_Ici)
  have h2 : ℓ (R a, R (R a)) = ℓ (a, R a) := hg (R a) (hRa a le_rfl)
  dsimp only at h1
  rw [h2, sub_self] at h1
  exact sub_eq_zero.1 h1

end IGBlueprint.Lib.N29_13Fin
