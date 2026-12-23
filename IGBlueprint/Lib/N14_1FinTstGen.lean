import IGBlueprint.Lib.N14_1FinTstCfg
import IGBlueprint.Lib.N14_1FinTstBot
import IGBlueprint.Lib.N10_9CtFinFlat
import IGBlueprint.Lib.N9_4FinRat

/-!
# Node 14.1, uniqueness: windows far away in the chart of a shore law

`Nb s z d Ψ`: above the level `d` the banks of the chart `Ψ` are the wall of the side `s` and the curve `z`.
`gen_pat`: at a level far from zero a pattern of a window is bounded by the chords with two force points in such charts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N14_1FinTst

open IGBlueprint IGBlueprint.Lib.N10_9Fin IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N10_8Fin (high_mono low_mono high_not_low not_high_low Full Pos zp_zp mem_closed)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ}

/-- The two banks. -/
def KK (s : Side) (z : Curve) (σ : Side) : Set Sph := if σ = s then closure s.physicalRay else z.trace

theorem KK_self (s : Side) (z : Curve) : KK s z s = closure s.physicalRay := ite_eq_left rfl
theorem KK_opp (s : Side) (z : Curve) : KK s z s.opp = z.trace := ite_eq_right (by cases s <;> simp [Side.opp])

/-- Above the level `d` the banks of `Ψ` are the wall and the curve. -/
structure Nb (s : Side) (z : Curve) (d : ℝ) (Ψ : SphereMap) : Prop where
  zp : Zp Ψ
  pole : Ψ IGBlueprint.pole = IGBlueprint.pole
  zero : ¬ high d (Ψ (pt 0))
  bk : ∀ (σ : Side) (q : Sph), high d q → (q ∈ Ψ '' closure σ.physicalRay ↔ q ∈ KK s z σ)

theorem Nb.mono {s : Side} {z : Curve} {d d' : ℝ} {Ψ : SphereMap} (h : Nb s z d Ψ) (hd : d ≤ d') : Nb s z d' Ψ :=
  ⟨h.zp, h.pole, fun h1 => h.zero (high_mono hd h1), fun σ q hq => h.bk σ q (high_mono hd hq)⟩

theorem cfg_bank {s : Side} {z : Curve} {Φ : SphereMap} (h : Cfg s z Φ) (σ : Side) :
    Φ '' closure σ.physicalRay = KK s z σ := by
  by_cases e : σ = s
  · subst e; rw [KK_self, h.wall']
  · obtain rfl : σ = s.opp := by cases σ <;> cases s <;> simp_all [Side.opp]
    rw [KK_opp, h.crv']

theorem Cfg.nb {s : Side} {z : Curve} {Φ : SphereMap} (h : Cfg s z Φ) (d : ℝ) : Nb s z d Φ :=
  ⟨h.zp, h.pole, by rw [h.zero]; exact fun h1 => high_not_low h1 (Or.inl rfl), fun σ q _ => by rw [cfg_bank h σ]⟩

theorem half_sub (s : Side) {z : Curve} (hz : halfChord z) (σ : Side) : KK s z σ ⊆ closure half := by
  unfold KK
  split_ifs
  · exact N5_2Fin.ray_closure_half s
  · exact hz.2.2

theorem Nb.scn {s : Side} {z : Curve} {d : ℝ} {Ψ : SphereMap} (h : Nb s z d Ψ) (hz : halfChord z) {l B : ℝ}
    (hd : d ≤ l - B) : Scn Ψ (KK s z) l B :=
  ⟨h.zp, half_sub s hz, fun σ q hq => h.bk σ q (high_mono hd (mem_wd_dl.1 hq).1)⟩

/-- The curve visits all levels. -/
theorem exists_level {z : Curve} (hz : halfChord z) (ℓ : ℝ) : ∃ p ∈ z.trace, p ∈ atLevel ℓ := by
  obtain ⟨t, ht, h⟩ := hit_level (u := z.run) (ℓ := ℓ) zero_le_one (N17_2Window.continuous_run z).continuousOn
    (Or.inr ⟨by rw [show z.run 0 = pt 0 from hz.1]; exact Or.inl rfl,
      by rw [show z.run 1 = IGBlueprint.pole from hz.2.1]; exact Or.inl rfl⟩)
  exact ⟨_, ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, h⟩

theorem Nb.cut {s : Side} {z : Curve} {d : ℝ} {Ψ : SphereMap} (h : Nb s z d Ψ) (hz : halfChord z)
    (hoff : Disjoint z.openTrace s.physicalRay) {ℓ : ℝ} (hℓ : d < ℓ) : N10_9Fin.HasCut Ψ 0 ℓ := by
  refine cut_flat h.zp s (K := z.trace) (isCompact_Icc.image (N17_2Window.continuous_run z)).isClosed ?_ ?_ ?_ (fun m _ => exists_level hz m)
    h.zero h.pole hℓ
  · rw [disjoint_left]
    rintro p hp ⟨x, hx, rfl⟩
    exact disjoint_left.1 (real_off hz s hoff) (show realPt x ∈ z.trace from hp) hx
  · ext q
    refine and_congr_left fun hq => ?_
    rw [h.bk s q hq, KK_self]
  · ext q
    refine and_congr_left fun hq => ?_
    rw [h.bk s.opp q hq, KK_opp]

/-- **The chart after a cut in a fixed ball.** -/
theorem Cfg.after {s : Side} {z : Curve} {Φ : SphereMap} (h : Cfg s z Φ) {ρ : ℝ} {d : ℝ}
    (hd : ∀ ζ : ℂ, 0 ≤ ζ.im → ‖ζ‖ ≤ ρ → ¬ high d (Φ (pt ζ))) {w : Word} {a : Stage} (hF : Full w a) {T : ℝ≥0}
    (hT : 0 < T) (hb : ∀ t ≤ T, ‖a.η t‖ ≤ ρ) : Nb s z d (Φ ∘ a.zipChart T) := by
  have hz := zp_stage (N10_6Fin.Gd.gst hF.gd) hT (hF.lt T)
  have hlow : ∀ t ≤ T, ¬ high d (Φ (pt (a.η t))) := fun t ht => hd _ (hF.im t) (hb t ht)
  refine ⟨zp_zp h.zp hz.1, ?_, ?_, fun σ q hq => ?_⟩
  · show Φ (a.zipChart T IGBlueprint.pole) = _
    rw [hz.2.2.1, h.pole]
  · show ¬ high d (Φ (a.zipChart T (pt 0)))
    rw [hz.2.1]; exact hlow T le_rfl
  · rw [← cfg_bank h σ]
    constructor
    · exact fun h1 => bank_sub hF hT hlow σ h1 hq
    · rintro ⟨p, hp, rfl⟩
      rw [closure_ray] at hp ⊢
      rcases hp with rfl | rfl | ⟨x, hx, rfl⟩
      · rw [h.zero] at hq; exact absurd (Or.inl rfl) (high_not_low hq)
      · exact ⟨IGBlueprint.pole, Or.inr (Or.inl rfl), by show Φ (a.zipChart T _) = _; rw [hz.2.2.1]⟩
      · have hx' : 0 < σ.sign * x := hx
        have hxn : ρ < |x| := by
          by_contra hn
          refine hd (x : ℂ) (by simp) ?_ hq
          rw [Complex.norm_real]; exact not_lt.1 hn
        have e : σ.sign * (σ.sign * x) = x := by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
        have e2 : |x| = σ.sign * x := N14_1.abs_of_ray hx'
        obtain ⟨p, hp, h3⟩ := rim_zip hF.good hT σ hx' fun y hy hn => by
          obtain ⟨u, hu, e3⟩ := (mem_seg hF.facts.gen).1 hn
          have h4 := hb u hu
          rw [OnePoint.coe_injective e3, Complex.norm_real] at h4
          have h5 : ‖σ.sign * y‖ = |y| := by rw [norm_mul]; cases σ <;> simp [Side.sign]
          rw [h5, abs_of_pos (hx'.trans_le hy)] at h4
          linarith
        rw [e] at h3
        exact ⟨p, hp, by show Φ (a.zipChart T p) = _; rw [h3]⟩

/-- The pairs of weights at the two ends. -/
def WP (s : Side) (w : Word) (l r : ℝ) : Prop :=
  (l = s.select (w.cum .left 0) 0 ∧ r = s.select 0 (w.cum .right 0)) ∨ (l = (wl s w).sum ∧ r = (wr s w).sum)

theorem WP.gt {s : Side} {w : Word} (hw : w.legal) {l r : ℝ} (h : WP s w l r) : -2 < l ∧ -2 < r := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases s
    · exact ⟨hw.2 .left 0 le_rfl, by norm_num [Side.select]⟩
    · exact ⟨by norm_num [Side.select], hw.2 .right 0 le_rfl⟩
  · exact ⟨wl_sum hw s, wr_sum hw s⟩

theorem WP.opp {s : Side} {w : Word} {l r : ℝ} (h : WP s w l r) : s.opp.select l r = 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases s <;> simp [Side.opp, Side.select, wl, wr]

/-- **A pattern of a window far from the level zero.** -/
theorem gen_pat (hk : ordinary k) {w : Word} (hw : w.legal) (s : Side) : ∃ ε : ℝ, 0 < ε ∧
    ∀ {z : Curve} {Φ : SphereMap}, Cfg s z Φ → ∀ (A : ℝ) {η : ℝ}, 0 < η → ∃ H₀ : ℝ, ∀ h : ℝ, H₀ ≤ |h| →
      ∀ {O : Set Tr}, IsOpen O → (∀ x ∈ O, high (-A) x.1 ∧ low A x.2.2) → ∀ {p : ℝ≥0∞},
      (∀ Ψ, Nb s z (h - A) Ψ → ∀ l r, WP s w l r → ∀ x y, Pos ε x y →
        chordal k (.two l r x y) {c | Occ (Ψ ∘ c.rep) (sh h O)} ≤ p) →
      chordal k (sw s w Φ) {c | Occ (Φ ∘ c.rep) (sh h O)} ≤ p + ENNReal.ofReal η := by
  obtain ⟨ε, hε, Htop⟩ := top_pat hk (wl_sum hw s) (wr_sum hw s)
  refine ⟨ε, hε, fun {z Φ} hC A {η} hη => ?_⟩
  obtain ⟨U, hU⟩ := hC.strip
  obtain ⟨hvl, hv0⟩ := sw_spec hU hC.wall hw
  obtain ⟨ρ, hρ, Htop⟩ := Htop (sw_weights s w Φ) hvl hη
  obtain ⟨b, Hbot⟩ := bot_pat hk hvl hη
  have hcomp : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  -- below
  obtain ⟨b', hb'⟩ : ∃ b' : ℝ, ∀ p ∈ closure half, ¬ low b p → ¬ low b' (Φ p) := by
    have h1 : IsCompact (Φ '' (closure half ∩ {p | ¬ low b p})) :=
      (hcomp.inter_right (isClosed_not_low b)).image_of_continuousOn (hC.cont.mono inter_subset_left)
    have h2 : pt 0 ∈ (Φ '' (closure half ∩ {p | ¬ low b p}))ᶜ := by
      rintro ⟨p, ⟨hp, hpb⟩, e⟩
      rw [← hC.zero] at e
      rw [hC.inj hp (mem_closed.2 le_rfl) e] at hpb
      exact hpb (Or.inl rfl)
    obtain ⟨b', h3⟩ := low_small h1.isClosed.isOpen_compl h2
    exact ⟨b', fun p hp hpb h4 => h3 _ h4 ⟨p, ⟨hp, hpb⟩, rfl⟩⟩
  -- above
  obtain ⟨d, hd⟩ : ∃ d : ℝ, ∀ ζ : ℂ, 0 ≤ ζ.im → ‖ζ‖ ≤ ρ → ¬ high d (Φ (pt ζ)) := by
    have h0 : IsCompact ({ζ : ℂ | 0 ≤ ζ.im} ∩ closedBall 0 ρ) :=
      (isCompact_closedBall 0 ρ).inter_left (isClosed_le continuous_const Complex.continuous_im)
    have hsub : pt '' ({ζ : ℂ | 0 ≤ ζ.im} ∩ closedBall 0 ρ) ⊆ closure half := by
      rintro _ ⟨ζ, hζ, rfl⟩; exact mem_closed.2 hζ.1
    have h1 : IsCompact (exchange '' (Φ '' (pt '' ({ζ : ℂ | 0 ≤ ζ.im} ∩ closedBall 0 ρ)))) :=
      ((h0.image OnePoint.continuous_coe).image_of_continuousOn (hC.cont.mono hsub)).image N17_2Rev.continuous_exchange
    have h2 : pt 0 ∈ (exchange '' (Φ '' (pt '' ({ζ : ℂ | 0 ≤ ζ.im} ∩ closedBall 0 ρ))))ᶜ := by
      rintro ⟨_, ⟨p, hp, rfl⟩, e⟩
      have e1 : Φ p = IGBlueprint.pole := by
        have := congrArg exchange e
        rwa [N3_2.exchange_exchange, N6_3.exchange_zero] at this
      rw [← hC.pole] at e1
      have e2 := hC.inj (hsub hp) N9_4Fin.pole_cl e1
      obtain ⟨ζ, -, h3⟩ := hp
      rw [e2] at h3
      exact OnePoint.coe_ne_infty _ h3
    obtain ⟨b', h3⟩ := low_small h1.isClosed.isOpen_compl h2
    refine ⟨-b', fun ζ h4 h5 h6 => ?_⟩
    refine h3 (exchange (Φ (pt ζ))) (N10_8Fin.low_exch.2 h6) ⟨_, ⟨_, ⟨ζ, ⟨h4, mem_closedBall_zero_iff.2 h5⟩, rfl⟩, rfl⟩, rfl⟩
  refine ⟨max (|b'| + |A|) (|d| + |A|), fun h hh {O} hO hOA {p} H => ?_⟩
  have hends : ∀ x ∈ sh h O, high (h - A) x.1 ∧ low (h + A) x.2.2 := fun x hx => by
    obtain ⟨h1, h2⟩ := hOA _ hx
    exact ⟨by rw [show h - A = h + -A by ring, ← high_dl]; exact h1, by rw [← low_dl]; exact h2⟩
  have hh1 := (le_max_left _ _).trans hh
  have hh2 := (le_max_right _ _).trans hh
  rcases le_total 0 h with h0 | h0
  · -- far away
    rw [abs_of_nonneg h0] at hh2
    have hdA : d ≤ h - A := by linarith [le_abs_self d, le_abs_self A]
    refine Htop hC.cont (isOpen_sh h hO) (G := fun _ => True) (Eventually.of_forall fun _ => trivial)
      (fun ζ h1 h2 x hx e => hd ζ h1 h2 (e ▸ high_mono hdA (hends x hx).1)) fun a T hF _ hT hb x y hxy => ?_
    exact H _ ((hC.after hd hF hT hb).mono hdA) _ _ (Or.inr ⟨rfl, rfl⟩) x y (Or.inr hxy)
  · -- near the origin
    rw [abs_of_nonpos h0] at hh1
    have hbA : h + A ≤ b' := by linarith [neg_abs_le b', le_abs_self A]
    refine (Hbot hC.cont (isOpen_sh h hO) fun p hp hpb x hx e =>
      hb' p hp hpb (e ▸ low_mono hbA (hends x hx).2)).trans (add_le_add ?_ le_rfl)
    refine H Φ (hC.nb _) _ _ (Or.inl ?_) 0 0 (Or.inl ⟨rfl, rfl⟩)
    have h1 := sw_opp s w Φ 0
    cases s
    · exact ⟨hv0, h1⟩
    · exact ⟨h1, hv0⟩

end IGBlueprint.Lib.N14_1FinTst
