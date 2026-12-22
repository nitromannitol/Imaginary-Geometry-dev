import IGBlueprint.Lib.N10_9FinSet
import IGBlueprint.Lib.N7_4FinY2
import IGBlueprint.Lib.N7_4FinAH

/-!
# Node 10.9: one window of a chart with given banks

`dl h`: the shift of the levels by `h`. `Scn Φ K h B`: near the level `h` the banks of the chart are the two given
sets. `win_clear`, `win_pat`: closeness to a protected bank, and a bad window, are rare after every past; these are the
hypotheses `Win` of the estimate for one chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N9_3Fin (lg lg_spec lg_logPoint logPoint_mem Rim)
open IGBlueprint.Lib.N10_8Fin (zp_zp high_mono low_mono)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-! ### The shift of the levels -/

/-- The shift of the levels by `h`. -/
def dl (h : ℝ) : SphereMap := dilation (Real.exp (-h))

theorem dl_log (h : ℝ) (ζ : ℂ) : dl h (logPoint ζ) = logPoint (ζ - h) := dil_log h ζ

theorem dl_neg (h : ℝ) (p : Sph) : dl (-h) (dl h p) = p := by
  have h1 := N8_1Fin.dil_cancel (Real.exp_pos (- -h)).ne' p
  rw [← Real.exp_neg, neg_neg] at h1
  unfold dl
  rw [neg_neg]
  exact h1

theorem dl_zero (h : ℝ) : dl h (pt 0) = pt 0 := by
  show pt (((Real.exp (-h) : ℝ) : ℂ) * 0) = pt 0
  rw [mul_zero]

theorem dl_pole (h : ℝ) : dl h pole = pole := rfl

theorem dl_inj (h : ℝ) : Function.Injective (dl h) := N61_1.dilation_injective (Real.exp_pos _).ne'

theorem level_dl {h : ℝ} {p : Sph} (h0 : p ≠ pt 0) (h1 : p ≠ pole) : level (dl h p) = level p - h := by
  obtain ⟨z, rfl⟩ : ∃ z : ℂ, p = pt z := ⟨value p, (N17_2Chart.pt_value h1).symm⟩
  have hz : z ≠ 0 := fun e => h0 (by rw [e])
  show Real.log ‖((Real.exp (-h) : ℝ) : ℂ) * z‖ = Real.log ‖z‖ - h
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 hz), Real.log_exp]
  ring

theorem dl_eq_zero {h : ℝ} {p : Sph} : dl h p = pt 0 ↔ p = pt 0 :=
  ⟨fun e => dl_inj h (e.trans (dl_zero h).symm), fun e => by rw [e, dl_zero]⟩

theorem dl_eq_pole {h : ℝ} {p : Sph} : dl h p = pole ↔ p = pole :=
  ⟨fun e => dl_inj h (e.trans (dl_pole h).symm), fun e => by rw [e, dl_pole]⟩

theorem high_dl {a h : ℝ} {p : Sph} : high a (dl h p) ↔ high (h + a) p := by
  unfold high
  rw [dl_eq_pole, Ne, dl_eq_zero]
  by_cases h1 : p = pole
  · simp [h1]
  by_cases h0 : p = pt 0
  · simp [h0]
  · rw [level_dl h0 h1]
    simp only [h1, h0, ne_eq, false_or, not_false_eq_true, true_and]
    constructor
    · intro h2; linarith
    · intro h2; linarith

theorem low_dl {a h : ℝ} {p : Sph} : low a (dl h p) ↔ low (h + a) p := by
  unfold low
  rw [dl_eq_zero, Ne, dl_eq_pole]
  by_cases h0 : p = pt 0
  · simp [h0]
  by_cases h1 : p = pole
  · simp [h1]
  · rw [level_dl h0 h1]
    simp only [h1, h0, ne_eq, false_or, not_false_eq_true, true_and]
    constructor
    · intro h2; linarith
    · intro h2; linarith

theorem emb_dl (h : ℝ) : N7_3Fin.Emb (dl h) := N7_4Fin.emb_dil (Real.exp_pos _)

theorem zp_dl {Φ : SphereMap} (hΦ : Zp Φ) (h : ℝ) : Zp (dl h ∘ Φ) := zp_zp (emb_dl h).cht.zp hΦ

theorem dl_half {h : ℝ} {p : Sph} (hp : p ∈ closure half) : dl h p ∈ closure half := (emb_dl h).maps hp

theorem dl_ray {h : ℝ} {s : Side} {p : Sph} : dl h p ∈ closure s.physicalRay ↔ p ∈ closure s.physicalRay := by
  have key : ∀ (h : ℝ) (p : Sph), p ∈ closure s.physicalRay → dl h p ∈ closure s.physicalRay := fun h p hp => by
    rw [closure_ray] at hp ⊢
    rcases hp with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Or.inl (dl_zero h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((N7_4Fin.dil_ray (Real.exp_pos _) s x).2 hx))
  exact ⟨fun h1 => by have := key (-h) _ h1; rwa [dl_neg] at this, key h p⟩

/-- A pattern at the level `h`. -/
def sh (h : ℝ) (O : Set Tr) : Set Tr := {x | (dl h x.1, dl h x.2.1, dl h x.2.2) ∈ O}

theorem isOpen_sh (h : ℝ) {O : Set Tr} (hO : IsOpen O) : IsOpen (sh h O) := by
  have hc : Continuous (dl h) := dil_cont h
  exact hO.preimage ((hc.comp continuous_fst).prodMk ((hc.comp (continuous_fst.comp continuous_snd)).prodMk
    (hc.comp (continuous_snd.comp continuous_snd))))

theorem occ_sh {f : I → Sph} {h : ℝ} {O : Set Tr} : Occ f (sh h O) ↔ Occ (dl h ∘ f) O := Iff.rfl

theorem mem_wd_dl {A h : ℝ} {p : Sph} : dl h p ∈ Wd A ↔ high (h - A) p ∧ low (h + A) p := by
  rw [show h - A = h + -A by ring, ← high_dl, ← low_dl]; rfl

theorem wd_mono {A B : ℝ} (h : A ≤ B) : Wd A ⊆ Wd B := fun _ hp =>
  ⟨high_mono (by linarith) hp.1, low_mono h hp.2⟩

/-! ### The banks near a level -/

/-- Near the level `h` the banks of the chart are the sets `K s`. -/
structure Scn (Φ : SphereMap) (K : Side → Set Sph) (h B : ℝ) : Prop where
  zp : Zp Φ
  sub : ∀ s, K s ⊆ closure half
  bk : ∀ (s : Side) (q : Sph), dl h q ∈ Wd B → (q ∈ Φ '' closure s.physicalRay ↔ q ∈ K s)

theorem Scn.mono {Φ : SphereMap} {K : Side → Set Sph} {h B B' : ℝ} (H : Scn Φ K h B) (hB : B' ≤ B) :
    Scn Φ K h B' := ⟨H.zp, H.sub, fun s q hq => H.bk s q (wd_mono hB hq)⟩

/-- After a past the protected banks are the same and there are no new banks. -/
theorem Scn.after {Φ Ψ : SphereMap} {K : Side → Set Sph} {h B : ℝ} (H : Scn Φ K h B) {P : Side → Prop} {ℓ : ℝ}
    (hℓ : ℓ ≤ h - B) (hb : Bnk Φ Ψ P ℓ) :
    (∀ (s : Side) (q : Sph), dl h q ∈ Wd B → q ∈ Ψ '' closure s.physicalRay → q ∈ K s) ∧
      ∀ (s : Side) (q : Sph), P s → dl h q ∈ Wd B → q ∈ K s → q ∈ Ψ '' closure s.physicalRay := by
  have h1 : ∀ q, dl h q ∈ Wd B → high ℓ q := fun q hq => high_mono hℓ (mem_wd_dl.1 hq).1
  exact ⟨fun s q hq hm => (H.bk s q hq).1 (hb.sub s q hm (h1 q hq)),
    fun s q hs hq hm => hb.sup s hs q ((H.bk s q hq).2 hm) (h1 q hq)⟩

/-- A point of a bank in the recentred logarithmic coordinate. -/
theorem bankLog_dl {Ψ : SphereMap} {s : Side} {h B : ℝ} {y : ℂ} (hB : |y.re| < B) :
    y ∈ bankLog (dl h ∘ Ψ) s ↔ y ∈ Sclosed ∧ dl h (logPoint (y + h)) ∈ Wd B ∧
      logPoint (y + h) ∈ Ψ '' closure s.physicalRay := by
  have e : dl h (logPoint (y + h)) = logPoint y := by rw [dl_log]; congr 1; ring
  constructor
  · rintro ⟨h1, p, hp, h2⟩
    refine ⟨h1, by rw [e, Wd_log]; exact hB, p, hp, dl_inj h ?_⟩
    rw [e]; exact h2
  · rintro ⟨h1, -, p, hp, h2⟩
    refine ⟨h1, p, hp, ?_⟩
    show dl h (Ψ p) = logPoint y
    rw [h2, e]

/-! ### Closeness to a protected bank -/

/-- The points of the window close to `K` and far from `F`. -/
def ClP (A d δ : ℝ) (K F : Set Sph) : Set Sph := {p | p ∈ Wd A ∧ (∃ y ∈ K, dist p y < δ) ∧ d < infDist p F}

theorem isOpen_ClP (A d δ : ℝ) (K F : Set Sph) : IsOpen (ClP A d δ K F) := by
  refine (isOpen_Wd A).inter (IsOpen.inter ?_ (isOpen_lt continuous_const (continuous_infDist_pt F)))
  have e : {p : Sph | ∃ y ∈ K, dist p y < δ} = ⋃ y ∈ K, ball y δ := by ext p; simp
  show IsOpen {p : Sph | ∃ y ∈ K, dist p y < δ}
  rw [e]
  exact isOpen_biUnion fun y _ => isOpen_ball

theorem isOpen_OnP {K : Set Sph} (hK : IsOpen K) : IsOpen (OnP K) :=
  (hK.preimage continuous_fst).inter ((hK.preimage (continuous_fst.comp continuous_snd)).inter
    (hK.preimage (continuous_snd.comp continuous_snd)))

/-- **Closeness to a protected bank is rare after every past.** -/
theorem win_clear {k l r A d θ : ℝ} (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (hA : 0 < A) (hd : 0 < d)
    (hθ : 0 < θ) : ∃ δ : ℝ, 0 < δ ∧ ∀ (P : Side → Prop) (s : Side), P s → ∀ {Φ : SphereMap} {K : Side → Set Sph}
      {h : ℝ}, Scn Φ K h (A + 2) → ∀ {ℓ : ℝ}, ℓ ≤ h - (A + 2) → ∀ NC : Set Tr,
      Win k l r P Φ ℓ (sh h (OnP (ClP A d δ (dl h '' K s) (dl h '' K s.opp)))) NC (ENNReal.ofReal θ) := by
  obtain ⟨d', hd', H1⟩ := log_dist A hd
  obtain ⟨δ', hδ', H2⟩ := clear_zp k l r hk hl hr A (min d' 1) θ hA (by positivity) hθ
  obtain ⟨δ, hδ, H3⟩ := near_dist A (ε := min (δ' / 2) (1 / 2)) (by positivity)
  refine ⟨δ, hδ, fun P s hs {Φ K h} hS {ℓ} hℓ NC w hw Ψ hb => ?_⟩
  obtain ⟨b1, b2⟩ := hS.after hℓ hb
  have hP := N9_3Fin.prob_chordal hk (ok_ready (single_ok hk.1 hl hr hw.1))
  rw [← ENNReal.ofReal_toReal (measure_ne_top (chordal k w) _)]
  refine ENNReal.ofReal_le_ofReal (le_trans (measureReal_mono ?_) (H2 w s 0 (dl h ∘ Ψ) hw.1 (hw.2 s hs)
    (zp_dl hb.zp h)).le)
  rintro c ⟨hc, ⟨t, u, v, htu, huv, ho⟩, -⟩
  obtain ⟨hW, ⟨y, ⟨q, hq, rfl⟩, hy⟩, hF⟩ := ho.1
  have hcm : ∀ t : I, dl h (Ψ (c.rep t)) ∈ closure half := fun t => dl_half (hb.zp.maps (rep_mem hc t))
  obtain ⟨z, hz, ez⟩ := mem_Wd (hcm t) hW
  have hzA : |z.re| < A := by rwa [show (dl h ((Ψ ∘ c.rep) t)) = logPoint z from ez, Wd_log] at hW
  have hy' : dist (logPoint z) (dl h q) < δ := by rw [← ez]; exact hy
  have hre : ∀ x : ℂ, ‖z - x‖ ≤ 1 → |x.re| < A + 2 := fun x hx => by
    have h1 := (Complex.abs_re_le_norm (z - x)).trans hx
    rw [Complex.sub_re, abs_sub_comm] at h1
    linarith [abs_sub_abs_le_abs_sub x.re z.re]
  -- the bank point lies in the closed half-plane
  have hqh : dl h q ∈ closure half := dl_half (hS.sub s hq)
  obtain ⟨n1, n2, n3⟩ := H3 z hz _ hqh hy'.le
  obtain ⟨n4, n5⟩ := lg_spec hqh n1 n2
  set y := lg (dl h q) with hyd
  have hyr : |y.re| < A + 2 := hre y (by linarith [min_le_right (δ' / 2) (1 / 2)])
  have eq1 : logPoint (y + h) = q := by
    apply dl_inj h
    rw [dl_log, ← n5]; congr 1; ring
  refine ⟨z, mem_strip hc (zp_dl hb.zp h) hz.1 ez, by simpa using hz.2, ⟨y, ?_, ?_⟩, fun x hx => ?_⟩
  · refine (bankLog_dl hyr).2 ⟨n4, ?_, ?_⟩
    · rw [eq1, ← n5, Wd_log]; exact hyr
    · rw [eq1]
      refine b2 s q hs ?_ hq
      rw [← n5, Wd_log]; exact hyr
  · linarith [min_le_left (δ' / 2) (1 / 2)]
  · by_contra hn
    push Not at hn
    have hx1 : |x.re| < A + 2 := hre x (hn.le.trans (min_le_right _ _))
    obtain ⟨m1, m2, m3⟩ := (bankLog_dl (h := h) hx1).1 hx
    have m4 := b1 s.opp _ m2 m3
    have m5 := H1 z hz x m1 (hn.le.trans (min_le_left _ _))
    have m6 : logPoint x ∈ dl h '' K s.opp := ⟨_, m4, by rw [dl_log]; congr 1; ring⟩
    have m7 := (infDist_le_dist_of_mem m6).trans m5
    rw [← ez] at m7
    exact absurd hF (not_lt.2 m7)

end IGBlueprint.Lib.N10_9Fin
