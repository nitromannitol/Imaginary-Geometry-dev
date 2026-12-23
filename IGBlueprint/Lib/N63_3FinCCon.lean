import IGBlueprint.Lib.N63_3FinCHgt
import IGBlueprint.Lib.N63_1FinCor

/-!
# Node 63.3: an arc at its contact with a wall

**`con_gen`**: an arc `Z` of the half-plane comes to a real point, along the ray `b`; the line is the ray `a` there, in one of the two directions. Then all
data of 62.8 are at hand (`Con`), and the height difference is the one of `hgt_gen`. `mrg_gen`: when it is zero, the ray `b` goes on with the wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N63_1Fin (PairOk)

variable {k θ v x₀ t₀ t κ : ℝ} {U : Window} {h : Fld U} {g : HField} {d : Receiver} {a b C Z : Passage} {S : Set Sample}

/-- The arc does not run along the wall, so the wall and the ray have no common incoming arc. -/
theorem not_sameIn' (h0 : 0 < d.radius) (hi : InjOn d.F d.rim)
    (hG : Cmr k g Z t₀ t x₀ κ) (ha : IsPath a) (hb : IsPath b) (hx : x₀ ∈ d.base) {ρ : ℝ → ℝ}
    (r1 : ContinuousOn ρ d.base) (r2 : StrictMonoOn (fun x => d.s.sign * ρ x) d.base)
    (r3 : ∀ x ∈ d.base, ρ x ∈ a.I ∧ d.F (realPt x) = pt (a.pos (ρ x)))
    {σ : ℝ → ℝ} (h : Cry d Z b t₀ t σ) : ¬ a.sameIn b (ρ x₀) (σ t) := by
  intro hc
  have hs' := hG.lt
  have hσt := h.mem t ⟨hs'.le, le_rfl⟩
  obtain ⟨u', hu', τ, t0, t1, t2, t3⟩ := ((sameIn_iff ha hb (r3 x₀ hx).1 hσt.2.1).1 hc).symm
  have hN : ρ '' d.base ∈ 𝓝 (ρ x₀) := by
    have hop : IsOpen d.base := isOpen_Ioo
    obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 hop x₀ hx
    have hsub : Icc (x₀ - ε / 2) (x₀ + ε / 2) ⊆ d.base := fun y hy => hB (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    have m1 : x₀ - ε / 2 ∈ d.base := hsub ⟨le_rfl, by linarith⟩
    have m2 : x₀ + ε / 2 ∈ d.base := hsub ⟨by linarith, le_rfl⟩
    have g1 := r2 m1 hx (by linarith)
    have g2 := r2 hx m2 (by linarith)
    have hcc := r1.mono hsub
    have hiv := intermediate_value_uIcc (a := x₀ - ε / 2) (b := x₀ + ε / 2) (f := ρ)
      (by rwa [uIcc_of_le (by linarith)])
    refine mem_of_superset ?_ (hiv.trans (by rw [uIcc_of_le (by linarith)]; exact image_mono hsub))
    cases hs : d.s <;> rw [hs] at g1 g2 <;> simp only [Side.sign] at g1 g2
    · rw [uIcc_of_ge (by linarith)]; exact Icc_mem_nhds (by linarith) (by linarith)
    · rw [uIcc_of_le (by linarith)]; exact Icc_mem_nhds (by linarith) (by linarith)
  -- near the visit the stage is on the wall
  have h1 : ∀ᶠ r in 𝓝[<] t, pt (Z.pos r) ∈ realPt '' d.base := by
    have e1 : Tendsto (fun r => -σ r) (𝓝[<] t) (𝓝[≥] (-σ t)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (h.cont t ⟨hs'.le, le_rfl⟩).neg
        exact this.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hs')
          Ioo_subset_Icc_self))
      · filter_upwards [Ioo_mem_nhdsLT hs'] with r hr
        exact neg_le_neg (h.mono ⟨hr.1.le, hr.2.le⟩ ⟨hs'.le, le_rfl⟩ hr.2).le
    have e2 : ∀ᶠ y in 𝓝[≥] (-σ t), y ∈ Icc (-σ t) u' := Icc_mem_nhdsGE hu'
    have e3 : ∀ᶠ y in 𝓝[≥] (-σ t), -τ y ∈ ρ '' d.base := by
      have := (t1 (-σ t) ⟨le_rfl, hu'.le⟩).neg
      rw [ContinuousWithinAt, Pi.neg_apply, t0, neg_neg, nhdsWithin_Icc_eq_nhdsGE hu'] at this
      exact this hN
    filter_upwards [e1.eventually e2, e1.eventually e3, Ioo_mem_nhdsLT hs'] with r k1 k2 k3
    obtain ⟨x, hx', hxe⟩ := k2
    have k4 := t3 _ k1
    simp only [neg, neg_neg] at k4
    have k5 := h.mem r ⟨k3.1.le, k3.2.le⟩
    refine ⟨x, hx', hi (real_mem_rim ⟨hx'.1.le, hx'.2.le⟩ h0) k5.1 ?_⟩
    rw [(r3 x hx').2, k5.2.2, hxe, k4]
  obtain ⟨p, hp, hp'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show t - 1 < t by linarith)).1 h1
  obtain ⟨r, hr, hr'⟩ := hG.leaves (max p t₀) t (le_max_right _ _) (max_lt hp hs') le_rfl
  obtain ⟨x, -, hx'⟩ := hp' ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩
  have := pt_inj hx'
  rw [← this] at hr'
  exact absurd (show (0 : ℝ) < (x : ℂ).im from hr') (by simp)

/-- An incoming clock for a passage which follows the ray. -/
theorem in_push' {s : ℝ} (hs : s < t) {σ : ℝ → ℝ} (h : Cry d Z b s t σ) {t' : ℝ}
    (hT : Twin b C (σ t) t') : ∃ s' ∈ Ico s t, ∃ σ, σ t = t' ∧ Cry d Z C s' t σ := by
  obtain ⟨-, δ, hδ, τ, h1, -, h3, h4, h5, h6, -⟩ := hT.fwd
  have hc : ContinuousWithinAt σ (Iic t) t := by
    have := h.cont t ⟨hs.le, le_rfl⟩
    rwa [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsLE hs] at this
  have h7 : ∀ᶠ r in 𝓝[≤] t, σ r ∈ Icc (σ t - δ) (σ t + δ) :=
    hc (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨p, hp, hp'⟩ := (mem_nhdsLE_iff_exists_Icc_subset (a := t)).1 h7
  have hm : max s p < t := max_lt hs hp
  have h8 : ∀ r ∈ Icc (max s p) t, r ∈ Icc s t ∧ σ r ∈ Icc (σ t - δ) (σ t + δ) := fun r hr =>
    ⟨⟨(le_max_left _ _).trans hr.1, hr.2⟩, hp' ⟨(le_max_right _ _).trans hr.1, hr.2⟩⟩
  refine ⟨max s p, ⟨le_max_left _ _, hm⟩, τ ∘ σ, h1,
    h4.comp (h.cont.mono fun r hr => (h8 r hr).1) fun r hr => (h8 r hr).2,
    fun x hx y hy hxy => h5 (h8 x hx).2 (h8 y hy).2 (h.mono (h8 x hx).1 (h8 y hy).1 hxy), fun r hr => ?_⟩
  have h9 := h.mem r (h8 r hr).1
  exact ⟨h9.1, h3 (h8 r hr).2, by rw [Function.comp_apply, h6 _ (h8 r hr).2]; exact h9.2.2⟩

/-- A later part of an arc. -/
theorem Cmr.cut (hG : Cmr k g Z t₀ t x₀ κ) {t₁ : ℝ} (h1 : t₁ ∈ Ico t₀ t) : Cmr k g Z t₁ t x₀ κ :=
  have hs : Icc t₁ t ⊆ Icc t₀ t := Icc_subset_Icc_left h1.1
  have hs' : Ico t₁ t ⊆ Ico t₀ t := Ico_subset_Ico_left h1.1
  have hs'' : Ioo t₁ t ⊆ Ioo t₀ t := Ioo_subset_Ioo_left h1.1
  ⟨h1.2, hG.cont.mono hs, hG.inj.mono hs, fun r hr => hG.up r (hs hr), hG.at_, fun _ q hp => hG.leaves _ q (h1.1.trans hp),
    fun r hr => hG.loc r (hs'' hr), ⟨hG.sec.1.mono fun p hp => ⟨hs' hp.1, hs' hp.2.1, hp.2.2⟩, fun p hp => hG.sec.2 p ⟨hs' hp.1, hs' hp.2.1, hp.2.2⟩⟩,
    fun r hr => hG.bank r (hs'' hr), hG.off, fun r hr => hG.fin r (hs' hr)⟩

/-- The receiver without the wall. -/
structure Rc0 (k θ : ℝ) {U : Window} (h : Fld U) (g : HField) (d : Receiver) (v x₀ : ℝ) : Prop where
  pos : 0 < d.radius
  bv : boundaryValue g d.base v
  cont : ContinuousOn d.F d.rim
  inj : InjOn d.F d.rim
  diff : DifferentiableOn ℂ (localCoord d.F) (points d.cap)
  lift : Lift (points d.cap) (localCoord d.F) d.arg
  maps : MapsTo d.F d.rim (onSphere U)
  field : restrictField d.cap g = coordField d.cap (localCoord d.F) d.arg (chi k) (shift h (θ * chi k))
  base : x₀ ∈ d.base

/-- The line near `x₀` is the ray `a`, with the clock `ρ`. -/
structure Wl (d : Receiver) (a : Passage) (ρ : ℝ → ℝ) : Prop where
  cont : ContinuousOn ρ d.base
  mono : StrictMonoOn (fun x => d.s.sign * ρ x) d.base
  mem : ∀ x ∈ d.base, ρ x ∈ a.I ∧ d.F (realPt x) = pt (a.pos (ρ x))

/-- The data of 62.8 at the contact of the wall `a` and the ray `b`, at the times `s`, `u`. -/
structure Con (k θ : ℝ) (S : Set Sample) {U : Window} (h : Fld U) (g : HField) (d : Receiver) (v x₀ κ t₀ t : ℝ) (Z a b : Passage) (s u : ℝ)
    (A C : Passage) (s' t' : ℝ) (O : Window) : Prop where
  le : O ≤ U
  mem : a.pos s ∈ points O
  tA : Twin a A s s'
  tC : Twin b C u t'
  fresh : A.freshAt C s' t'
  rule : A.rule C k s' t'
  land : LandBankE k (testOf S) (restrictField O h) A C s' t'
  rcr : Rcr k θ h g d v A C x₀ s' t'
  inc : ∃ t₁ ∈ Ico t₀ t, ∃ σ, σ t = t' ∧ Cmr k g Z t₁ t x₀ κ ∧ Cry d Z C t₁ t σ
  hgt : A.signed C k s' t' d.s.opp (-v - d.s.sign * lam k + chi k * (κ + d.s.sign * π))

/-- **The contact.** -/
theorem con_gen (hk : flowing k) (hP : PairOk k S h a b) (hoff : b.offset = -(θ * chi k)) (R : Rc0 k θ h g d v x₀) {ρ : ℝ → ℝ} (W : Wl d a ρ)
    (hG : Cmr k g Z t₀ t x₀ κ) {σ : ℝ → ℝ} (hσ : Cry d Z b t₀ t σ) :
    ∃ A C s' t' O, Con k θ S h g d v x₀ κ t₀ t Z a b (ρ x₀) (σ t) A C s' t' O := by
  obtain ⟨pa, pb, hP⟩ := hP
  have hns := not_sameIn' R.pos R.inj hG pa pb R.base W.cont W.mono W.mem hσ
  obtain ⟨-, hu, hut⟩ := hσ.mem t ⟨hG.lt.le, le_rfl⟩
  have hab : a.pos (ρ x₀) = b.pos (σ t) := pt_inj (by rw [← (W.mem x₀ R.base).2, ← hut, hG.at_]; rfl)
  obtain ⟨A, C, s', t', O, hO, haO, tA, tC, hfr, hrl, bA, bC, hat⟩ := hP (ρ x₀) (W.mem x₀ R.base).1 (σ t) hu hab hns
  have hR : Rcr k θ h g d v A C x₀ s' t' :=
    { pos := R.pos, bv := R.bv, cont := R.cont, inj := R.inj, diff := R.diff, lift := R.lift, maps := R.maps, field := R.field, base := R.base,
      wall := wall_push R.base W.cont W.mono W.mem tA, pathC := tC.pb, offset := by rw [← tC.fwd.1, hoff] }
  obtain ⟨t₁, ht₁, σ', e1, h1⟩ := in_push' hG.lt hσ tC
  obtain ⟨D, hD, e⟩ := hgt_gen hk (hG.cut ht₁) hR e1 h1 hrl bA bC
  rw [e] at hD
  exact ⟨A, C, s', t', O, hO, haO, tA, tC, hfr, hrl, hat, hR, ⟨t₁, ht₁, σ', e1, hG.cut ht₁, h1⟩, hD⟩

/-- **A ray with the height of the wall goes on with the wall.** -/
theorem mrg_gen (hk : flowing k) (hP : PairOk k S h a b) (hoff : b.offset = -(θ * chi k)) (R : Rc0 k θ h g d v x₀) {ρ : ℝ → ℝ} (W : Wl d a ρ)
    (hG : Cmr k g Z t₀ t x₀ κ) {σ : ℝ → ℝ} (hσ : Cry d Z b t₀ t σ)
    (h0 : -v - d.s.sign * lam k + chi k * (κ + d.s.sign * π) = 0) : Co b.pos a.pos (σ t) (ρ x₀) := by
  obtain ⟨A, C, s', t', O, H⟩ := con_gen hk hP hoff R W hG hσ
  have h1 := H.hgt
  rw [h0] at h1
  obtain ⟨u, hu, w, hw, h2, h3, h4⟩ := ((H.rule.2.1 _ _ h1).2.2.2.1).1 (mul_zero _)
  have h5 := (sameOut_iff H.tA.pb H.tC.pb H.tA.hb H.tC.hb).1 ⟨u, hu, w, hw, h2, h3, h4.1⟩
  exact (H.tC.co.trans h5.symm).trans H.tA.symm.co

end IGBlueprint.Lib.N63_3Fin
