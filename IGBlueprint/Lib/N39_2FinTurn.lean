import IGBlueprint.Lib.N29_11FinTrans

/-!
# Node 39.2: how a second ray leaves a contact, at `κ = 2`

`Tn D x y s t`: the rule `NR` of 29.11 and the side on which `y` goes on after the contact `x s = y t`. If `y` arrives from the
side from which the height difference `D` lets it cross, then it goes over; if it arrives from the other side, it stays there.
`tn_of_rule`: contained in the frozen `LocalRule` when `2 λ = 2 π χ`. `ae_tn`: at all common points of two rays of the plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

variable {k D : ℝ} {x y x' y' : ℝ → ℂ} {s t s' t' : ℝ}

/-- The rule at a contact, with the side after it. -/
structure Tn (k D : ℝ) (x y : ℝ → ℂ) (s t : ℝ) : Prop where
  nr : NR k D x y s t
  turn : ∃ (e : Side) (f : Flattening), f.straight (pass x) s ∧
    (Dir k D e → ∃ᶠ u in 𝓝[>] t, 0 < f.height e.opp (pass y) u) ∧
    (Dir k D e.opp → ∀ᶠ u in 𝓝[>] t, 0 ≤ f.height e (pass y) u)

theorem opp_sign (e : Side) : e.opp.sign = -e.sign := by cases e <;> simp [Side.opp, Side.sign]

theorem sign_or (e : Side) : e.sign = 1 ∨ e.sign = -1 := by cases e <;> simp [Side.sign]

/-- Two values in the window of width one period with the same class are equal. -/
theorem window_unique {c : ℝ} (hc : 0 < c) {A : ℝ} {m n : ℤ} (hm : A + m * (2 * c) ∈ Ioo (-c) c)
    (hn : A + n * (2 * c) ∈ Ioo (-c) c) : m = n := by
  have h1 : ((m - n : ℤ) : ℝ) * (2 * c) < 1 * (2 * c) := by push_cast; linarith [hm.2, hn.1]
  have h2 : (-1 : ℝ) * (2 * c) < ((m - n : ℤ) : ℝ) * (2 * c) := by push_cast; linarith [hm.1, hn.2]
  have h3 := lt_of_mul_lt_mul_right h1 (by positivity)
  have h4 := lt_of_mul_lt_mul_right h2 (by positivity)
  have h5 : m - n < 1 := by exact_mod_cast h3
  have h6 : -1 < m - n := by exact_mod_cast h4
  omega

/-- **The rule with the side after the contact**, from the frozen `LocalRule`. -/
theorem tn_of_rule (hχ : 0 < chi k) (hl : lam k = π * chi k) {T : GatePair → Set HField} {O : Window} {H : Fld O}
    {a b : Passage} (ha : IsPath a) (hb : IsPath b) (hs : s ∈ a.I) (ht : t ∈ b.I)
    (hD : ¬ a.raises b k 0) (h0 : a.pos s = b.pos t) (h : LocalRule k T H a b s t) :
    Tn k (b.offset - a.offset) a.pos b.pos s t := by
  have hnr := nr_of_rule ha hb hs ht hD h0 h
  refine ⟨hnr, ?_⟩
  have la := ha.arc s hs
  have lb := hb.arc t ht
  have hp : a.pairedAt b s t := ⟨la, lb, h0⟩
  have hin : ¬ a.sameIn b s t := fun h1 =>
    hD (raises_of_out la lb ((matchedOut_iff ha hb hs ht).1 (h.1 h1).2))
  obtain ⟨-, ⟨e, d, hd⟩, h2, -⟩ := h.2.1 hin
  obtain ⟨hw, ⟨j, hj⟩, h4, h5, h6⟩ := h2 e d hd
  obtain ⟨-, f, hf, -, -⟩ := hd
  have hc : 0 < π * chi k := by positivity
  have hP : period k = 2 * (π * chi k) := by unfold period; ring
  rw [hl] at hw
  have hw' : e.sign * d ∈ Ioo (-(π * chi k)) (π * chi k) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
  rw [hj, hP] at hw'
  -- the value of the window with a prescribed sign
  have hd' : d ∈ Ioo (-(π * chi k)) (π * chi k) := by
    rw [hj, hP]
    rcases sign_or e with h7 | h7 <;> rw [h7] at hw' <;> constructor <;> linarith [hw'.1, hw'.2]
  rw [hj, hP] at hd'
  refine ⟨e, f, hf, fun hdir => ?_, fun hdir => ?_⟩
  · obtain ⟨m, hm⟩ := hdir
    rw [hP] at hm
    have hm' : b.offset - a.offset + m * (2 * (π * chi k)) ∈ Ioo (-(π * chi k)) (π * chi k) := by
      rcases sign_or e with h7 | h7 <;> rw [h7] at hm <;> constructor <;> linarith [hm.1, hm.2]
    have hmj := window_unique hc hm' hd'
    subst hmj
    have h8 : e.sign * d < 0 := by rw [hj, hP]; exact hm.2
    obtain ⟨-, f', hf', -, h9⟩ := h4.1 h8
    exact (h9.and_eventually ((N27_3Fin.height_congr hf hf' hp e.opp).filter_mono nhdsWithin_le_nhds)).mono
      fun u hu => hu.2.2 hu.1
  · obtain ⟨m, hm⟩ := hdir
    rw [hP, opp_sign] at hm
    have hm' : b.offset - a.offset + m * (2 * (π * chi k)) ∈ Ioo (-(π * chi k)) (π * chi k) := by
      rcases sign_or e with h7 | h7 <;> rw [h7] at hm <;> constructor <;> linarith [hm.1, hm.2]
    have hmj := window_unique hc hm' hd'
    subst hmj
    have h8 : 0 < e.sign * d := by rw [hj, hP]; linarith [hm.2]
    obtain ⟨⟨-, f', hf', h9⟩, -⟩ := h6.1 h8
    filter_upwards [nhdsWithin_le_nhds h9,
      (N27_3Fin.height_congr hf hf' hp e.opp).filter_mono nhdsWithin_le_nhds] with u h10 h11
    by_contra h12
    have h13 : ∀ g : Flattening, g.height e.opp b u = -g.height e b u := fun g => by
      unfold Flattening.height; rw [opp_sign]; ring
    have h14 := h11.1 (by rw [h13]; change ¬ 0 ≤ f.height e b u at h12; linarith)
    rw [h13] at h14; linarith

/-- The rule is a property of the two germs. -/
theorem Tn.germ (hx : Germ x x' s s') (hy : Germ y y' t t') (h : Tn k D x' y' s' t') : Tn k D x y s t := by
  obtain ⟨h1, e, f, hf, h2, h3⟩ := h
  refine ⟨h1.germ hx hy, e, f, hx.straight hf, fun hd => ?_, fun hd => ?_⟩
  · exact Germ.tendsto_right (Germ.symm hy) (p := fun w => 0 < -e.opp.sign * (f.F w).im) (h2 hd)
  · by_contra hn
    have h4 := Germ.tendsto_right hy (p := fun w => ¬ 0 ≤ -e.sign * (f.F w).im) (not_eventually.1 hn)
    exact h4 (Eventually.mono (h3 hd) fun u hu hu' => hu' hu)

variable {θ φ : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- **The rule with the side at all common points in the plane.** -/
theorem ae_tn (h27 : Frozen27_5) (hk : flowing k) (hk' : k ≤ 8 / 3) (hl : lam k = π * chi k)
    (hF : PlaneVersion (sd k) F) (ha : Apart θ φ) (z w : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∀ s t, ln F θ z h s = ln F φ w h t →
      Tn k (hd k θ φ) (ln F θ z h) (ln F φ w h) s t := by
  obtain ⟨S, -, hS, hS'⟩ := exists_ray_sample hk hF θ z
  obtain ⟨T, -, hT, hT'⟩ := exists_ray_sample hk hF φ w
  filter_upwards [ae_fresh_local2 h27 hk hF θ φ hS hS' hT hT', hS', hT', ae_ray hk hF θ z,
    ae_ray hk hF φ w, ae_injective hk hk' hF θ z, ae_injective hk hk' hF φ w]
    with h h1 ⟨i, hi⟩ ⟨j, hj⟩ hx hy h2 h3 s t hst
  have hs : Fr (ln F θ z h) s :=
    fr_of_ridge (hx.ridge z) (hx.ne_seed s) fun r hr => fun he => hr.ne (h2 he)
  have ht : Fr (ln F φ w h) t :=
    fr_of_ridge (hy.ridge w) (hy.ne_seed t) fun r hr => fun he => hr.ne (h3 he)
  have hfx := hx.fine i z
  have hfy := hy.fine j w
  rw [← hi] at hfx
  rw [← hj] at hfy
  have hsA : s ∈ N25_6Fin.Alive (around ⊤ z) (S h) := by rw [hi, hx.alive]; trivial
  have htA : t ∈ N25_6Fin.Alive (around ⊤ w) (T h) := by rw [hj, hy.alive]; trivial
  have hpa : ∀ r, (Passage.fromRay ⊤ z (S h) (sd k) θ 0).pos r = ln F θ z h r := fun r => by
    rw [hi]; exact hx.pos_eq r
  have hpb : ∀ r, (Passage.fromRay ⊤ w (T h) (sd k) φ 0).pos r = ln F φ w h r := fun r => by
    rw [hj]; exact hy.pos_eq r
  have hfr : (Passage.fromRay ⊤ z (S h) (sd k) θ 0).freshAt
      (Passage.fromRay ⊤ w (T h) (sd k) φ 0) s t := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hi]; exact hx.fresh_iff.2 hs
    · rw [hj]; exact hy.fresh_iff.2 ht
    · rw [hpa, hpb]; exact hst
  obtain ⟨O, H, hrule⟩ := h1 s t hfr
  have e1 : (Passage.fromRay ⊤ z (S h) (sd k) θ 0).pos = ln F θ z h := funext hpa
  have e2 : (Passage.fromRay ⊤ w (T h) (sd k) φ 0).pos = ln F φ w h := funext hpb
  have h4 := tn_of_rule (chi_pos' hk) hl hfx.isPath hfy.isPath hsA htA (not_raises hk ha) hfr.2.2 hrule
  have e3 : (Passage.fromRay ⊤ w (T h) (sd k) φ 0).offset -
      (Passage.fromRay ⊤ z (S h) (sd k) θ 0).offset = hd k θ φ := by
    change (-φ * chi k - (0 : ℤ) * (sd k).r) - (-θ * chi k - (0 : ℤ) * (sd k).r) = _
    unfold hd; push_cast; ring
  rwa [e1, e2, e3] at h4

end IGBlueprint.Lib.N39_2Fin
