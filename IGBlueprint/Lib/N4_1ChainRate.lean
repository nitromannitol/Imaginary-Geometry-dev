import IGBlueprint.Lib.N4_1ChainGrow
import InteractingSLE.Foundations.Loewner.ConformalImageFullRate

/-!
# The first-order expansion of the comparison maps in time

For the image chain (`N4_1Chain`). For `s < t` close, write `h = 2 (t − s)` and `h'` for the capacities of the
increment and of its image. `Chain.expand` is the pointwise expansion
`F t w − F s w = h' / (F s w − U s) − (F t)' w · h / (w − W s) + o(h' + h)` above the real line, and
`Chain.tendsto_rate` the capacity rate `h' / h → ((F s)' (W s))²`, from the circle integral of the expansion.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology Complex
open scoped ComplexConjugate
open InteractingSLE hiding isMapOut_mapOut
open InteractingSLE.ConformalImage
open InteractingSLE.Aux10 (rect isOpen_rect convex_rect conj_mem_rect re_mem_rect rect_mono exists_near_of_mem_rect)
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N4_1Chain

/-- The limit of a nonnegative rate from an implicit estimate. -/
theorem tendsto_of_implicit {l : Filter ℝ} {q : ℝ → ℝ} {c : ℝ → ℂ} {a : ℝ} (ha : 0 < a)
    (hq : ∀ᶠ t in l, 0 ≤ q t) (hc : Tendsto c l (𝓝 (a : ℂ)))
    (hE : ∀ η > 0, ∀ᶠ t in l, ‖(q t : ℂ) / a - c t‖ ≤ η * (q t + 1)) : Tendsto q l (𝓝 (a ^ 2)) := by
  have hb : ∀ᶠ t in l, q t ≤ 2 * a * (a + 1) + 1 := by
    have h1 : ∀ᶠ t in l, ‖c t‖ < a + 1 := by
      have : Tendsto (fun t => ‖c t‖) l (𝓝 ‖(a : ℂ)‖) := hc.norm
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at this
      exact this.eventually_lt_const (by linarith)
    filter_upwards [hq, h1, hE (1 / (2 * a)) (by positivity)] with t h0 h1 h2
    have h3 : ‖(q t : ℂ) / a‖ = q t / a := by
      rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0,
        abs_of_pos ha]
    have h4 := norm_sub_norm_le ((q t : ℂ) / a) (c t)
    rw [h3] at h4
    have h5 : q t / a ≤ (a + 1) + 1 / (2 * a) * (q t + 1) := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * a by positivity)
    have e1 : 2 * a * (q t / a) = 2 * q t := by field_simp
    have e2 : 2 * a * (a + 1 + 1 / (2 * a) * (q t + 1)) = 2 * a * (a + 1) + (q t + 1) := by field_simp
    rw [e1, e2] at h6
    linarith
  have h1 : Tendsto (fun t => (q t : ℂ) / a - c t) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set m : ℝ := 2 * a * (a + 1) + 2 with hm
    have hmpos : 0 < m := by positivity
    filter_upwards [hq, hb, hE (ε / (2 * m)) (by positivity)] with t h0 h1 h2
    rw [dist_zero_right]
    refine h2.trans_lt ?_
    calc ε / (2 * m) * (q t + 1) ≤ ε / (2 * m) * m := by gcongr; linarith
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have h2 : Tendsto (fun t => (q t : ℂ) / a) l (𝓝 (a : ℂ)) := by
    have := h1.add hc
    simpa using this
  have h3 : Tendsto (fun t => ((q t : ℂ) / a * a)) l (𝓝 ((a : ℂ) * a)) := h2.mul_const _
  have h4 := (Complex.continuous_re.tendsto _).comp h3
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have e : (Complex.re ∘ fun t => ((q t : ℂ) / a * a)) = q := by
    funext t
    simp only [Function.comp_apply]
    rw [div_mul_cancel₀ _ haC, Complex.ofReal_re]
  rw [e] at h4
  have e' : ((a : ℂ) * a).re = a ^ 2 := by
    rw [← Complex.ofReal_mul, Complex.ofReal_re]; ring
  rwa [e'] at h4

namespace Chain

variable {Ω C Ω' C' : Set ℂ} {p L R q p' L' R' q' : ℝ} {ψ φ : ℂ → ℂ} {K : ℝ → Set ℂ} {W : ℝ → ℝ} {S ρ M κ : ℝ}

/-- The capacity of the image increment. -/
abbrev kap (ψ : ℂ → ℂ) (K : ℝ → Set ℂ) (s t : ℝ) : ℝ := hcapSet (inc (fun t => ψ '' K t) s t)

theorem kap_nonneg (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ) {s t : ℝ} (hs : s ∈ Icc 0 S)
    (ht : t ∈ Icc 0 S) (hst : s ≤ t) : 0 ≤ kap ψ K s t := by
  rw [kap, hcapSet_eq (h.grow'.isHPHull_inc hs ht hst)]
  exact HPHull.hcap_nonneg _

/-- **The pointwise expansion**, with explicit error. -/
theorem expand_le (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ)
    (hcap : ∀ t ∈ Icc 0 S, hcapSet (K t) = 2 * t) {s t ε r d : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S)
    (hst : s ≤ t) (hε : 0 < ε) (hερ : ε < ρ / 2) (hr : 0 < r) (hεr : 12 * ε ≤ r)
    (hL : inc K s t ⊆ closedBall (W s : ℂ) ε) (hd : 0 < d) (hεd : 4 * (Λ ρ M * ε) ≤ d)
    (hsmall : 2 * (2 * (t - s)) / r ≤ ρ / 8) {w : ℂ} (hws : w ∈ P K L R s ρ) (hwt : w ∈ P K L R t (3 * ρ / 8))
    (h0 : 0 < w.im) (hwr : r ≤ ‖w - W s‖) (hwd : d ≤ ‖rf ψ (K s) w - (U ψ K W s : ℂ)‖) :
    ‖(rf ψ (K t) w - rf ψ (K s) w) - ((kap ψ K s t : ℂ) / (rf ψ (K s) w - (U ψ K W s : ℂ)) -
        deriv (rf ψ (K t)) w * ((2 * (t - s) : ℝ) : ℂ) / (w - W s))‖ ≤
      12 * (Λ ρ M * ε) * kap ψ K s t / d ^ 2 + Λ ρ M * (12 * ε * (2 * (t - s)) / r ^ 2) +
        2 * M / (ρ / 4) ^ 2 * (2 * (2 * (t - s)) / r) ^ 2 := by
  have hρ := h.ρpos
  have hΛ := h.Λpos
  set hh : ℝ := 2 * (t - s) with hhh
  have hh0 : 0 ≤ hh := by linarith
  have hLh : IsHPHull (inc K s t) := h.grow.isHPHull_inc hs ht hst
  have hIh : IsHPHull (inc (fun t => ψ '' K t) s t) := h.grow'.isHPHull_inc hs ht hst
  have hcapL : HPHull.hcap ⟨_, hLh⟩ = hh := by
    rw [← hcapSet_eq hLh]
    have := h.grow.hcapSet_eq_add hs ht hst
    rw [hcap t ht, hcap s hs] at this
    linarith
  have hcapI : HPHull.hcap ⟨_, hIh⟩ = kap ψ K s t := (hcapSet_eq hIh).symm
  have hk0 := h.kap_nonneg hs ht hst
  have hgL := isMapOut_mapOut hLh
  have hgI := isMapOut_mapOut hIh
  have hσ := hgL.norm_sub_sub_hcap_div_le hLh hε hL h0 (by linarith)
  rw [hcapL] at hσ
  set w₁ := mapOut (inc K s t) w with hw₁
  have hwL : w ∉ inc K s t := fun hw => by
    have := hL hw
    rw [mem_closedBall, dist_eq_norm] at this
    linarith
  obtain ⟨hvH, hid⟩ := h.comp_eq hs ht hst hws h0 hwL
  set v := rf ψ (K s) w with hv
  have hsub := h.inc_sub hs ht hερ hL
  have hσ' := hgI.norm_sub_sub_hcap_div_le hIh (mul_pos hΛ hε) hsub hvH.1 (hεd.trans hwd)
  rw [hcapI] at hσ'
  have hσ'' : 12 * (Λ ρ M * ε) * kap ψ K s t / ‖v - (U ψ K W s : ℂ)‖ ^ 2 ≤
      12 * (Λ ρ M * ε) * kap ψ K s t / d ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hd.le hwd 2)
  have hσ3 : 12 * ε * hh / ‖w - W s‖ ^ 2 ≤ 12 * ε * hh / r ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hr.le hwr 2)
  -- `|w₁ − w| ≤ 2 h / r`
  have hw₁w : ‖w₁ - w‖ ≤ 2 * hh / r := by
    have h1 : ‖(hh : ℂ) / (w - W s)‖ ≤ hh / r := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh0]
      exact div_le_div_of_nonneg_left hh0 hr hwr
    have h2 : ‖w₁ - w‖ ≤ ‖w₁ - w - (hh : ℂ) / (w - W s)‖ + ‖(hh : ℂ) / (w - W s)‖ := by
      have := norm_add_le (w₁ - w - (hh : ℂ) / (w - W s)) ((hh : ℂ) / (w - W s))
      rwa [sub_add_cancel] at this
    have h3 : 12 * ε * hh / r ^ 2 ≤ hh / r := by
      rw [div_le_div_iff₀ (by positivity) hr]
      nlinarith [mul_nonneg (mul_nonneg hh0 hr.le) (sub_nonneg.2 hεr)]
    have h4 : 2 * hh / r = hh / r + hh / r := by ring
    linarith [hσ.trans hσ3]
  have hsubP : P K L R t (ρ / 2) ⊆ P K L R t ρ := rect_mono (by linarith)
  have hRt := h.refl ht
  have hw₁P : w₁ ∈ P K L R t (ρ / 2) := rect_near hwt (by linarith)
  have hwP : w ∈ P K L R t (ρ / 2) := rect_mono (by linarith) hwt
  have hM2 : ∀ z ∈ P K L R t (ρ / 2), ‖deriv (deriv (rf ψ (K t))) z‖ ≤ 2 * M / (ρ / 4) ^ 2 := fun z hz => by
    have := hRt.norm_iteratedDeriv_le 2 hz
    rw [iteratedDeriv_succ, iteratedDeriv_one] at this
    simpa [Nat.factorial] using this
  have hτ := ConformalImageFull.norm_taylor_le (convex_rect _ _ _) (isOpen_rect _ _ _) (hRt.diff.mono hsubP) hM2
    hwP hw₁P
  have hD : ‖deriv (rf ψ (K t)) w‖ ≤ Λ ρ M := by
    have := hRt.norm_iteratedDeriv_le 1 hwP
    rw [iteratedDeriv_one] at this
    simpa using this
  have hτ' : ‖rf ψ (K t) w₁ - rf ψ (K t) w - deriv (rf ψ (K t)) w * (w₁ - w)‖ ≤
      2 * M / (ρ / 4) ^ 2 * (2 * hh / r) ^ 2 :=
    hτ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw₁w 2) (by have := h.Mpos; positivity))
  have hkey : (rf ψ (K t) w - v) - ((kap ψ K s t : ℂ) / (v - (U ψ K W s : ℂ)) -
        deriv (rf ψ (K t)) w * (hh : ℂ) / (w - W s)) =
      (mapOut (inc (fun t => ψ '' K t) s t) v - v - (kap ψ K s t : ℂ) / (v - (U ψ K W s : ℂ))) -
        deriv (rf ψ (K t)) w * (w₁ - w - (hh : ℂ) / (w - W s)) -
          (rf ψ (K t) w₁ - rf ψ (K t) w - deriv (rf ψ (K t)) w * (w₁ - w)) := by
    rw [hid]; ring
  rw [hkey]
  have hb2 : ‖deriv (rf ψ (K t)) w * (w₁ - w - (hh : ℂ) / (w - W s))‖ ≤ Λ ρ M * (12 * ε * hh / r ^ 2) := by
    rw [norm_mul]
    exact mul_le_mul hD (hσ.trans hσ3) (norm_nonneg _) hΛ.le
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (hσ'.trans hσ'') hb2)) hτ')

/-- **The pointwise expansion**, qualitatively, above the real line. -/
theorem expand (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ)
    (hcap : ∀ t ∈ Icc 0 S, hcapSet (K t) = 2 * t) {s r d : ℝ} (hs : s ∈ Ico 0 S) (hr : 0 < r) (hd : 0 < d)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ t in 𝓝[>] s, t ∈ Icc 0 S ∧ ∀ w ∈ P K L R s (ρ / 4), w.im ≠ 0 →
      r ≤ ‖w - W s‖ → d ≤ ‖rf ψ (K s) w - (U ψ K W s : ℂ)‖ →
      ‖(rf ψ (K t) w - rf ψ (K s) w) - ((kap ψ K s t : ℂ) / (rf ψ (K s) w - (U ψ K W s : ℂ)) -
        deriv (rf ψ (K t)) w * ((2 * (t - s) : ℝ) : ℂ) / (w - W s))‖ ≤ η * (kap ψ K s t + 2 * (t - s)) := by
  have hρ := h.ρpos
  have hΛ := h.Λpos
  have hM := h.Mpos
  have hs' : s ∈ Icc 0 S := ⟨hs.1, hs.2.le⟩
  -- the choice of `ε`
  have hlin : ∀ c b : ℝ, 0 < b → ∀ᶠ ε in 𝓝[>] (0 : ℝ), c * ε ≤ b := fun c b hb => by
    have h1 : Tendsto (fun ε : ℝ => c * ε) (𝓝[>] 0) (𝓝 (c * 0)) :=
      ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at h1
    exact (h1.eventually_lt_const hb).mono fun _ h => h.le
  obtain ⟨ε, hε1, hε2, hε3, hε4, hε5, hε⟩ := ((hlin 1 (ρ / 4) (by positivity)).and ((hlin 12 r hr).and
    ((hlin (4 * Λ ρ M) d hd).and ((hlin (12 * Λ ρ M / d ^ 2) η hη).and
      ((hlin (12 * Λ ρ M / r ^ 2) (η / 2) (by positivity)).and self_mem_nhdsWithin))))).exists
  have hεpos : 0 < ε := hε
  obtain ⟨δ₁, hδ₁, hg⟩ := h.grow.growth ε hεpos
  obtain ⟨δ₂, hδ₂, hcl⟩ := h.close one_pos
  have hlin' : ∀ c b : ℝ, 0 < b → ∀ᶠ t in 𝓝[>] s, c * (t - s) ≤ b := fun c b hb => by
    have h1 : Tendsto (fun t : ℝ => c * (t - s)) (𝓝[>] s) (𝓝 (c * (s - s))) :=
      ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto s).mono_left nhdsWithin_le_nhds
    rw [sub_self, mul_zero] at h1
    exact (h1.eventually_lt_const hb).mono fun _ h => h.le
  filter_upwards [Ioo_mem_nhdsGT hs.2, hlin' 1 δ₁ hδ₁, hlin' 1 δ₂ hδ₂, hlin' (4 / r) (ρ / 8) (by positivity),
    hlin' (2 * M / (ρ / 4) ^ 2 * (8 / r ^ 2)) (η / 2) (by positivity)] with t ht h1 h2 h3 h4
  have htS : t ∈ Icc 0 S := ⟨hs.1.trans ht.1.le, ht.2.le⟩
  have hst : s ≤ t := ht.1.le
  refine ⟨htS, ?_⟩
  have hL : inc K s t ⊆ closedBall (W s : ℂ) ε := hg s hs' t htS hst (by linarith)
  obtain ⟨hsub, -⟩ := hcl s hs' t htS (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hk0 := h.kap_nonneg hs' htS hst
  have hts : 0 ≤ t - s := by linarith
  have key : ∀ w ∈ P K L R s (ρ / 4), 0 < w.im →
      r ≤ ‖w - W s‖ → d ≤ ‖rf ψ (K s) w - (U ψ K W s : ℂ)‖ →
      ‖(rf ψ (K t) w - rf ψ (K s) w) - ((kap ψ K s t : ℂ) / (rf ψ (K s) w - (U ψ K W s : ℂ)) -
        deriv (rf ψ (K t)) w * ((2 * (t - s) : ℝ) : ℂ) / (w - W s))‖ ≤ η * (kap ψ K s t + 2 * (t - s)) := by
    intro w hw h0 hwr hwd
    have hsm : 2 * (2 * (t - s)) / r ≤ ρ / 8 := by
      have : 2 * (2 * (t - s)) / r = 4 / r * (t - s) := by ring
      rwa [this]
    refine (h.expand_le hcap hs' htS hst hεpos (by linarith) hr hε2 hL hd (by linarith) hsm
      (rect_mono (by linarith) hw) (hsub hw) h0 hwr hwd).trans ?_
    have e1 : 12 * (Λ ρ M * ε) * kap ψ K s t / d ^ 2 = (12 * Λ ρ M / d ^ 2 * ε) * kap ψ K s t := by ring
    have e2 : Λ ρ M * (12 * ε * (2 * (t - s)) / r ^ 2) = (12 * Λ ρ M / r ^ 2 * ε) * (2 * (t - s)) := by ring
    have e3 : 2 * M / (ρ / 4) ^ 2 * (2 * (2 * (t - s)) / r) ^ 2 =
        (2 * M / (ρ / 4) ^ 2 * (8 / r ^ 2) * (t - s)) * (2 * (t - s)) := by ring
    rw [e1, e2, e3]
    have b1 := mul_le_mul_of_nonneg_right hε4 hk0
    have b2 := mul_le_mul_of_nonneg_right hε5 (show 0 ≤ 2 * (t - s) by linarith)
    have b3 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 2 * (t - s) by linarith)
    linarith
  intro w hw hw0 hwr hwd
  rcases lt_or_gt_of_ne hw0 with hneg | hpos
  · have hRs := h.refl hs'
    have hRt := h.refl htS
    have hwρ : w ∈ P K L R s ρ := rect_mono (by linarith) hw
    have hwtρ : w ∈ P K L R t ρ := rect_mono (by linarith) (hsub hw)
    have c1 : conj w - (W s : ℂ) = conj (w - W s) := by simp [map_sub]
    have c2 : rf ψ (K s) (conj w) - (U ψ K W s : ℂ) = conj (rf ψ (K s) w - (U ψ K W s : ℂ)) := by
      rw [hRs.symm w hwρ]; simp [map_sub]
    have c3 : deriv (rf ψ (K t)) (conj w) = conj (deriv (rf ψ (K t)) w) := by
      have hd : HasDerivAt (rf ψ (K t)) (deriv (rf ψ (K t)) w) w :=
        (hRt.diff.differentiableAt ((isOpen_rect _ _ _).mem_nhds hwtρ)).hasDerivAt
      have heq : (conj ∘ rf ψ (K t) ∘ conj) =ᶠ[𝓝 (conj w)] rf ψ (K t) := by
        filter_upwards [(isOpen_rect _ _ _).mem_nhds (conj_mem_rect hwtρ)] with u hu
        have := hRt.symm (conj u) (conj_mem_rect hu)
        simp only [Complex.conj_conj] at this
        simp only [Function.comp_apply, this]
      exact (hd.conj_conj.congr_of_eventuallyEq heq.symm).deriv
    have := key (conj w) (conj_mem_rect hw) (by simpa using hneg) (by rw [c1, Complex.norm_conj]; exact hwr)
      (by rw [c2, Complex.norm_conj]; exact hwd)
    rw [c1, c2, c3, hRs.symm w hwρ, hRt.symm w hwtρ] at this
    rw [← Complex.norm_conj]
    convert this using 2
    simp only [map_sub, map_mul, map_div₀, Complex.conj_ofReal]
  · exact key w hw hpos hwr hwd

end Chain

end IGBlueprint.Lib.N4_1Chain
