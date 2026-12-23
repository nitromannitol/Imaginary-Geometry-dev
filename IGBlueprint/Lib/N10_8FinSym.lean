import IGBlueprint.Lib.N10_8FinStp
import IGBlueprint.Lib.N9_3FinWalks
import IGBlueprint.Lib.N61_1K
import IGBlueprint.Lib.N9_4FinCnjF

/-!
# Node 10.8: the other direction

`Wc.rev`: a crosscut read from the other end. `rv`: the chart read from the other end. `route_rev`: low
routes of a chart are high routes of the reversed chart. `late_of_early`: a wrong visit before the crosscut is
a wrong visit after the crosscut for the reversed curve. `stage_late`: visits of the path of a stage as visits
at two times of the stage.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_8Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin

theorem half_lt {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- A crosscut read from the other end of the half-plane. -/
def rc (γ : ℝ → Sph) : ℝ → Sph := fun t => exchange (γ (1 - t))

theorem Wc.rev {γ : ℝ → Sph} {a : Side → ℝ} (h : Wc γ a) : Wc (rc γ) (fun s => (a s.opp)⁻¹) where
  cont := N17_2Rev.continuous_exchange.comp_continuousOn (h.cont.comp (by fun_prop) fun _ hu => half_lt hu)
  inj := fun u hu v hv e => by
    have := h.inj (half_lt hu) (half_lt hv) (N7_1C.exchange_injective e)
    linarith
  pos := fun s => inv_pos.2 (h.pos _)
  zero := by
    show exchange (γ (1 - 0)) = _
    rw [sub_zero, h.one, N9_4Fin.exch_real (h.pos _).ne']; rfl
  one := by
    show exchange (γ (1 - 1)) = _
    rw [sub_self, h.zero, N9_4Fin.exch_real (neg_ne_zero.2 (h.pos _).ne'), inv_neg, neg_neg]; rfl
  up := fun t ht => N17_2Raw.mapsTo_exchange_half (h.up _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)

theorem tr_rc (γ : ℝ → Sph) : tr (rc γ) = exchange '' tr γ := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨1 - t, half_lt ht, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨1 - t, half_lt ht, by show exchange (γ (1 - (1 - t))) = _; rw [sub_sub_cancel]⟩

/-- A chart read from the other end. -/
def rv (Φ : SphereMap) : SphereMap := exchange ∘ Φ ∘ exchange

theorem zp_rv {Φ : SphereMap} (h : Zp Φ) : Zp (rv Φ) :=
  zp_zp N9_3Fin.cht_exchange.zp (zp_zp h N9_3Fin.cht_exchange.zp)

theorem rv_exch (Φ : SphereMap) (p : Sph) : rv Φ (exchange p) = exchange (Φ p) := by
  show exchange (Φ (exchange (exchange p))) = _
  rw [N3_2.exchange_exchange]

theorem level_exch {p : Sph} (h0 : p ≠ pt 0) (hp : p ≠ pole) : level (exchange p) = -level p := by
  obtain ⟨z, rfl⟩ : ∃ z, pt z = p := ⟨_, N17_2Chart.pt_value hp⟩
  have hz : z ≠ 0 := fun e => h0 (by rw [e])
  rw [N6_3.exchange_pt hz]
  show Real.log ‖-z⁻¹‖ = -Real.log ‖z‖
  rw [norm_neg, norm_inv, Real.log_inv]

theorem exch_eq_zero {p : Sph} : exchange p = pt 0 ↔ p = pole := by
  rw [← N7_1C.exchange_pole]; exact N7_1C.exchange_injective.eq_iff

theorem exch_eq_pole {p : Sph} : exchange p = pole ↔ p = pt 0 := by
  rw [← N7_1C.exchange_zero]; exact N7_1C.exchange_injective.eq_iff

theorem high_exch {ℓ : ℝ} {p : Sph} : high ℓ (exchange p) ↔ low (-ℓ) p := by
  by_cases h0 : p = pt 0
  · exact ⟨fun _ => Or.inl h0, fun _ => Or.inl (exch_eq_pole.2 h0)⟩
  by_cases hp : p = pole
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with h | h
      · exact absurd (exch_eq_pole.1 h) h0
      · exact absurd (exch_eq_zero.2 hp) h.1
    · rcases h with h | h
      · exact absurd h h0
      · exact absurd hp h.1
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with h | h
      · exact absurd (exch_eq_pole.1 h) h0
      · refine Or.inr ⟨hp, ?_⟩
        have := h.2; rw [level_exch h0 hp] at this; linarith
    · rcases h with h | h
      · exact absurd h h0
      · refine Or.inr ⟨fun e => hp (exch_eq_zero.1 e), ?_⟩
        rw [level_exch h0 hp]; linarith [h.2]

theorem low_exch {ℓ : ℝ} {p : Sph} : low ℓ (exchange p) ↔ high (-ℓ) p := by
  have := high_exch (ℓ := -ℓ) (p := exchange p)
  rw [N3_2.exchange_exchange, neg_neg] at this
  exact this.symm

theorem atLevel_exch {ℓ : ℝ} {p : Sph} (h : p ∈ atLevel ℓ) : exchange p ∈ atLevel (-ℓ) :=
  ⟨fun h1 => h.2 (by simpa using high_exch.1 h1), fun h1 => h.1 (by simpa using low_exch.1 h1)⟩

/-- **Low routes are high routes of the reversed chart.** -/
theorem route_rev {Φ : SphereMap} {d : Curve} {ℓ : ℝ} :
    FreeRoute (Φ ∘ exchange) d {z | low ℓ z} ↔ FreeRoute (rv Φ) d {z | high (-ℓ) z} := by
  unfold FreeRoute
  refine exists_congr fun U => exists_congr fun g => exists_congr fun e => ?_
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro h _ ⟨p, hp, rfl⟩
    exact high_exch.2 (by rw [neg_neg]; exact h ⟨p, hp, rfl⟩)
  · rintro h _ ⟨p, hp, rfl⟩
    have h1 : high (-ℓ) (exchange (Φ (exchange (g p)))) := h ⟨p, hp, rfl⟩
    have h2 := high_exch.1 h1
    rwa [neg_neg] at h2

theorem not_high_low {ℓ ℓ' : ℝ} (h : ℓ < ℓ') {p : Sph} (hp : ¬ high ℓ p) : low ℓ' p := by
  by_cases h0 : p = pt 0
  · exact Or.inl h0
  · exact Or.inr ⟨fun e => hp (Or.inl e), lt_of_le_of_lt (not_lt.1 fun h1 => hp (Or.inr ⟨h0, h1⟩)) h⟩

theorem high_not_low {ℓ : ℝ} {p : Sph} (h : high ℓ p) : ¬ low ℓ p := by
  rintro (rfl | ⟨h1, h2⟩)
  · rcases h with h | h
    · exact OnePoint.coe_ne_infty _ h
    · exact h.1 rfl
  · rcases h with h | h
    · exact h1 h
    · exact lt_asymm h.2 h2

theorem high_mono {ℓ ℓ' : ℝ} (h : ℓ ≤ ℓ') {p : Sph} (hp : high ℓ' p) : high ℓ p :=
  hp.imp_right fun h1 => ⟨h1.1, h.trans_lt h1.2⟩

/-- A low visit after a visit of a crosscut. -/
def LateC (Φ : SphereMap) (γ : ℝ → Sph) (ℓ : ℝ) (c : Curve) : Prop :=
  ∃ u ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1, u < v ∧ c.run u ∈ tr γ ∧ low ℓ (Φ (c.run v))

/-- **A visit before the crosscut is a visit after the crosscut for the reversed curve.** -/
theorem late_of_early {Φ : SphereMap} {γ : ℝ → Sph} {ℓ : ℝ} {c : Curve} (hc : c.Simple) {u t : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hut : u < t) (h1 : c.run t ∈ tr γ)
    (h2 : low ℓ (rv Φ (exchange (c.run u)))) : LateC (rv Φ) (rc γ) ℓ (changeEnds c) := by
  set P : RawCurve := ⟨fun s => exchange (c.rep (unitInterval.symm s)),
    N17_2Rev.continuous_exchange.comp (c.rep.continuous.comp unitInterval.continuous_symm)⟩ with hP
  have e1 : changeEnds c = Curve.ofRaw P := by
    rw [N17_2Ends.changeEnds_eq]; rfl
  have hm : matchCost P (changeEnds c).rep = 0 := by
    rw [matchCost_comm, e1]; exact N17_2Rev.matchCost_rep_ofRaw P
  have hPe : ∀ s : ℝ, ∀ hs : s ∈ Icc (0 : ℝ) 1, P (unitInterval.symm ⟨s, hs⟩) = exchange (c.run s) := by
    intro s hs
    show exchange (c.rep (unitInterval.symm (unitInterval.symm ⟨s, hs⟩))) = _
    rw [unitInterval.symm_symm, ← N1_2.run_eq_rep]
  have hPi : Function.Injective P := fun a b e => by
    have e' : c.rep (unitInterval.symm a) = c.rep (unitInterval.symm b) := N7_1C.exchange_injective e
    rw [← N1_2.run_eq_rep, ← N1_2.run_eq_rep] at e'
    exact unitInterval.symm_bijective.1 (Subtype.ext (hc (unitInterval.symm a).2 (unitInterval.symm b).2 e'))
  obtain ⟨v₀, hv₀, h3⟩ := N61_1.exists_mono_match hm (unitInterval.symm ⟨t, ht⟩)
  obtain ⟨v₁, hv₁, -⟩ := N61_1.exists_mono_match hm (unitInterval.symm ⟨u, hu⟩)
  rw [hPe] at hv₀ hv₁
  have hlt : v₀ < v₁ := by
    by_contra hn
    obtain ⟨u', hu', e⟩ := h3 v₁ (not_lt.1 hn)
    rw [hv₁, ← hPe u hu] at e
    rw [hPi e] at hu'
    have h4 : 1 - u ≤ 1 - t := hu'
    linarith
  refine ⟨v₀, v₀.2, v₁, v₁.2, hlt, ?_, ?_⟩
  · rw [N1_2.run_eq_rep, hv₀, tr_rc]; exact ⟨_, h1, rfl⟩
  · rw [N1_2.run_eq_rep, hv₁]; exact h2

/-- **Late visits of the path of a stage.** -/
theorem stage_late {w : Word} {a : Stage} (h : Full w a) {Φ : SphereMap} {γ : ℝ → Sph} {ℓ : ℝ}
    (hpole : ¬ low ℓ (Φ pole)) (hl : LateC Φ γ ℓ a.path) :
    ∃ s t : ℝ≥0, s < t ∧ pt (a.η s) ∈ tr γ ∧ low ℓ (Φ (pt (a.η t))) := by
  obtain ⟨u, hu, v, hv, huv, h1, h2⟩ := hl
  have hfin : a.path.run 1 = pole := StrongMarkov.path_finish' h.facts.gen h.life
  have hv1 : v < 1 := lt_of_le_of_ne hv.2 fun e => hpole (by rw [e, hfin] at h2; exact h2)
  obtain ⟨φ, hφm, hφs, hφ0, hφ1, hrun, hlife⟩ :=
    N5_2Fin.path_clock h.facts.gen h.facts.simple (by rw [h.life]; simp)
  obtain ⟨u₀, hu₀⟩ := hφs ⟨u, hu⟩
  obtain ⟨u₁, hu₁⟩ := hφs ⟨v, hv⟩
  have hv₀ : (φ u₀ : ℝ) = u := congrArg Subtype.val hu₀
  have hv₁ : (φ u₁ : ℝ) = v := congrArg Subtype.val hu₁
  have hl₀ := (hlife u₀ (by rw [hv₀]; exact huv.trans hv1)).1
  have hl₁ := (hlife u₁ (by rw [hv₁]; exact hv1)).1
  have huu : (u₀ : ℝ) < u₁ := by
    by_contra hn
    have h3 : (φ u₁ : ℝ) ≤ φ u₀ := hφm (show u₁ ≤ u₀ from not_lt.1 hn)
    rw [hv₁, hv₀] at h3
    linarith
  have e0 := hrun u₀
  have e1 := hrun u₁
  rw [hv₀] at e0
  rw [hv₁] at e1
  unfold Stage.fromTime at e0 e1
  rw [ite_eq_left hl₀] at e0
  rw [ite_eq_left hl₁] at e1
  refine ⟨_, _, ?_, e0 ▸ h1, e1 ▸ h2⟩
  refine (Real.toNNReal_lt_toNNReal_iff_of_nonneg (div_nonneg u₀.2.1 (by linarith))).2 ?_
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

end IGBlueprint.Lib.N10_8Fin
