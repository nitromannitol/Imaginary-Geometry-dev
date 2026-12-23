import IGBlueprint.Lib.N14_2FinCore
import QuantumZipper.Proofs.Complex.BasicsReflection

/-! A closed image loop cannot leave a dense part of the boundary unturned. Let `F` be univalent
on the half-plane, with boundary values in `T`, and let `c` run in the closed half-plane between
two real points where `F` vanishes. If the image loop has no net turn about a dense set of points
of `T` which it misses, then `F` has a doubled access, which `no_double_access` excludes. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped Real

namespace IGBlueprint.Lib.N14_2Fin

open IGBlueprint

/-- The zero value is not taken on a whole real interval. -/
theorem exists_ne_zero {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F H) {K : Set ℂ} (hHK : H ⊆ K)
    (hc : ContinuousOn F K) (hne : ∀ z ∈ H, F z ≠ 0) {p q : ℝ} (hpq : p < q)
    (hK : ∀ x ∈ Ioo p q, (x : ℂ) ∈ K) : ∃ x ∈ Ioo p q, F x ≠ 0 := by
  by_contra! h0
  set m := (p + q) / 2 with hm
  set r := (q - p) / 2 with hrd
  have hr : 0 < r := by rw [hrd]; linarith
  have hre (z : ℂ) (hz : z ∈ ball (m : ℂ) r) : z.re ∈ Ioo p q := by
    rw [mem_ball, dist_eq_norm] at hz
    have h1 := (Complex.abs_re_le_norm (z - m)).trans_lt hz
    rw [sub_re, ofReal_re, abs_lt] at h1
    constructor <;> linarith [h1.1, h1.2]
  have hreal (z : ℂ) (h : z.im = 0) : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
  have hsub : QuantumZipper.Hbar ∩ ball (m : ℂ) r ⊆ K := by
    rintro z ⟨hz, hzb⟩
    rcases (show (0 : ℝ) ≤ z.im from hz).lt_or_eq with h | h
    · exact hHK h
    · rw [hreal z h.symm]
      exact hK _ (hre z hzb)
  have h := QuantumZipper.CA.eqOn_const_of_eq_const_on_Ioo (g := F) (x := m) (r := r) (c := 0)
    (hF.mono inter_subset_left) (hc.mono hsub)
    (fun z hz h => by rw [hreal z h, h0 _ (hre z hz)]; simp) hpq
    (fun t ht => ⟨by
      rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [ht.1, ht.2], h0 t ht⟩)
  have hw : ((m : ℂ) + ((r / 2 : ℝ) : ℂ) * I) ∈ H := by
    show 0 < ((m : ℂ) + ((r / 2 : ℝ) : ℂ) * I).im
    simp [hr]
  refine hne _ hw (h _ ⟨le_of_lt (show (0 : ℝ) < Complex.im _ from hw), ?_⟩)
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
    Real.norm_eq_abs, abs_of_pos (half_pos hr)]
  exact half_lt_self hr

theorem no_loop {F : ℂ → ℂ} {K T : Set ℂ} (hF : DifferentiableOn ℂ F H) (hi : InjOn F H)
    (hHK : H ⊆ K) (hKH : K ⊆ QuantumZipper.Hbar) (hFc : ContinuousOn F K) {a b : ℝ} (hab : a < b)
    (ha : F a = 0) (hb : F b = 0) (haK : (a : ℂ) ∈ K)
    (hKo : ∃ ε > 0, ∀ x : ℝ, |x - b| < ε → (x : ℂ) ∈ K)
    {c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1)) (hc0 : c 0 = a) (hc1 : c 1 = b)
    (hcK : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ K) (h0T : (0 : ℂ) ∈ T) (hTU : ∀ z ∈ H, F z ∉ T)
    (hbd : ∀ x : ℝ, (x : ℂ) ∈ K → F x ∈ T)
    (hfar : ∀ p ∈ T, ∀ ε > 0, ∃ p' ∈ T, ‖p' - p‖ < ε ∧
      (∀ t ∈ Icc (0 : ℝ) 1, F (c t) ≠ p') ∧ Flat fun t => F (c t) - p') : False := by
  obtain ⟨ε, hε, hKε⟩ := hKo
  have hbK : (b : ℂ) ∈ K := hKε b (by simpa using hε)
  have hne : ∀ z ∈ H, F z ≠ 0 := fun z hz h => hTU z hz (h ▸ h0T)
  obtain ⟨u, hu, hu0⟩ := exists_ne_zero hF hHK hFc hne (p := max a (b - ε)) (q := b)
    (max_lt hab (by linarith)) (fun x hx => hKε x (by
      rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, le_max_right a (b - ε)]))
  obtain ⟨v, hv, hv0⟩ := exists_ne_zero hF hHK hFc hne (p := b) (q := b + ε)
    (by linarith) (fun x hx => hKε x (by
      rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]))
  have huK : (u : ℂ) ∈ K := hKε u (by
    rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, le_max_right a (b - ε)])
  have hvK : (v : ℂ) ∈ K := hKε v (by rw [abs_lt]; constructor <;> linarith [hv.1, hv.2])
  have hbow (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : bow a b t ∈ K := by
    rcases bow_cases a b ht with h | h | h
    · exact hHK h
    · rwa [h]
    · rwa [h]
  have hFb : ContinuousOn (fun t => F (bow a b t)) (Icc 0 1) :=
    hFc.comp (continuous_bow a b).continuousOn hbow
  have hFb01 : F (bow a b 0) = F (bow a b 1) := by rw [bow_zero, bow_one, ha, hb]
  -- the loop over the crosscut does not turn about a nonzero point of `T`
  have key (p : ℂ) (hp : p ∈ T) (hp0 : p ≠ 0) : Flat fun t => F (bow a b t) - p := by
    have hC : IsCompact ((fun t => F (bow a b t)) '' Icc 0 1) :=
      isCompact_Icc.image_of_continuousOn hFb
    have hpC : p ∈ ((fun t => F (bow a b t)) '' Icc 0 1)ᶜ := by
      rintro ⟨t, ht, h⟩
      dsimp only at h
      rcases bow_cases a b ht with h' | h' | h'
      · exact hTU _ h' (h ▸ hp)
      · rw [h', ha] at h; exact hp0 h.symm
      · rw [h', hb] at h; exact hp0 h.symm
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hC.isClosed.isOpen_compl p hpC
    have hfarδ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : δ ≤ ‖F (bow a b t) - p‖ := by
      by_contra! hlt
      exact hball (show F (bow a b t) ∈ ball p δ by rwa [mem_ball, dist_eq_norm]) ⟨t, ht, rfl⟩
    obtain ⟨p', hp', hpp, hmiss, hflat⟩ := hfar p hp (δ / 2) (half_pos hδ)
    let h : ℝ × ℝ → ℂ := fun x => ((1 - x.1 : ℝ) : ℂ) * c x.2 + ((x.1 : ℝ) : ℂ) * bow a b x.2
    have hhc : ContinuousOn h (Icc 0 1 ×ˢ Icc 0 1) := by
      refine ContinuousOn.add (ContinuousOn.mul (by fun_prop)
        (hc.comp continuous_snd.continuousOn fun x hx => hx.2)) (ContinuousOn.mul (by fun_prop)
          ((continuous_bow a b).comp continuous_snd).continuousOn)
    have hcases (x : ℝ × ℝ) (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
        h x ∈ H ∨ h x = c x.2 := by
      obtain ⟨s, t⟩ := x
      obtain ⟨hs, ht⟩ : s ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1 := hx
      rcases hs.1.eq_or_lt with h' | h'
      · right; simp only [h, ← h']; simp
      rcases ht.1.eq_or_lt with h1 | h1
      · right
        simp only [h, ← h1, hc0, bow_zero]
        push_cast; ring
      rcases ht.2.eq_or_lt with h2 | h2
      · right
        simp only [h, h2, hc1, bow_one]
        push_cast; ring
      left
      show 0 < (((1 - s : ℝ) : ℂ) * c t + ((s : ℝ) : ℂ) * bow a b t).im
      rw [add_im, im_ofReal_mul, im_ofReal_mul]
      have e1 : (0 : ℝ) ≤ (c t).im := hKH (hcK t ht)
      have e2 : 0 < (bow a b t).im := bow_mem a b ⟨h1, h2⟩
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) e1) (mul_pos h' e2)
    have hflat' : Flat fun t => F (bow a b t) - p' := by
      have hH := flat_homotopy (h := fun x => F (h x) - p')
        ((hFc.comp hhc fun x hx => (hcases x hx).elim (fun e => hHK e)
          fun e => by rw [e]; exact hcK _ hx.2).sub continuousOn_const)
        (fun x hx => sub_ne_zero.2 ((hcases x hx).elim (fun e he => hTU _ e (he ▸ hp'))
          fun e => by rw [e]; exact hmiss _ hx.2))
        (fun s _ => by
          have e0 : h (s, 0) = a := by simp only [h, hc0, bow_zero]; push_cast; ring
          have e1 : h (s, 1) = b := by simp only [h, hc1, bow_one]; push_cast; ring
          simp only [e0, e1, ha, hb])
        (flat_congr (fun t _ => by simp [h]) hflat)
      exact flat_congr (fun t _ => by simp [h]) hH
    refine flat_move hFb hFb01 hflat' fun t ht => ?_
    have e1 := hfarδ t ht
    have e2 := norm_add_le (F (bow a b t) - p') (p' - p)
    rw [sub_add_sub_cancel] at e2
    linarith
  refine no_double_access hF hi ((le_max_left _ _).trans_lt hu.1) hu.2 hv.1 (hFc.mono ?_)
    (ha.trans hb.symm) (fun z hz => by rw [ha]; exact hne z hz)
    (fun z hz h => hTU z hz (h ▸ hbd u huK)) (fun z hz h => hTU z hz (h ▸ hbd v hvK))
    (by rwa [ha]) (by rwa [ha]) (key _ (hbd u huK) hu0) (key _ (hbd v hvK) hv0)
  rintro z (hz | hz)
  · exact hHK hz
  · simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption

end IGBlueprint.Lib.N14_2Fin
