import IGBlueprint.Lib.N10_9FinRev
import IGBlueprint.Lib.N10_9CtFin

/-!
# Node 10.9: a chart with one flat wall near an end

`Ban`: near the end `e` one bank of the chart is the wall and the other bank is a given set. `Ban.scn`, `Ban.cut`: such a
chart satisfies the hypotheses of `chart_bad`, `chart_clear`, `ret_sites`. `end_order`: `same_end` at both ends.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N3_2 (exchange_exchange)
open IGBlueprint.Lib.N10_8Fin (high_exch low_exch high_mono low_mono not_low_high)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- The point at the end. -/
def tip (e : End) : Sph := if e = .bottom then pt 0 else pole

theorem near_top {d : ℝ} {z : Sph} : z ∈ End.top.near d ↔ high d z := by
  show low (-d) (exchange z) ↔ _
  rw [low_exch, neg_neg]

theorem near_bot {d : ℝ} {z : Sph} : z ∈ End.bottom.near d ↔ low (-d) z := Iff.rfl

theorem near_mono {e : End} {d d' : ℝ} (h : d ≤ d') : e.near d' ⊆ e.near d := fun z hz => by
  cases e
  · exact low_mono (by linarith) (near_bot.1 hz)
  · exact near_top.2 (high_mono h (near_top.1 hz))

theorem tip_near (e : End) (d : ℝ) : tip e ∈ e.near d := by
  cases e
  · exact Or.inl rfl
  · exact near_top.2 (Or.inl rfl)

theorem near_wd {e : End} {d h B : ℝ} (hB : d + B ≤ e.sign * h) {q : Sph} (hq : dl h q ∈ Wd B) : q ∈ e.near d := by
  obtain ⟨h1, h2⟩ := mem_wd_dl.1 hq
  cases e
  · refine near_bot.2 (low_mono ?_ h2)
    have : End.bottom.sign = -1 := rfl
    rw [this] at hB; linarith
  · refine near_top.2 (high_mono ?_ h1)
    have : End.top.sign = 1 := rfl
    rw [this] at hB; linarith

/-- **Near the end `e` the banks of the chart are the wall `σ` and the set `K`.** -/
structure Ban (Φ : SphereMap) (σ : Side) (K : Set Sph) (e : End) (d : ℝ) : Prop where
  zp : Zp Φ
  flat : Φ '' closure σ.physicalRay ∩ e.near d = closure σ.physicalRay ∩ e.near d
  opp : Φ '' closure σ.opp.physicalRay ∩ e.near d = K ∩ e.near d
  tip : Φ (tip e) = tip e
  far : Φ (if e = .bottom then pole else pt 0) ∉ e.near d

/-- The two banks. -/
def Kb (σ : Side) (K : Set Sph) : Side → Set Sph := fun s => if s = σ then closure σ.physicalRay else K

theorem Kb_self (σ : Side) (K : Set Sph) : Kb σ K σ = closure σ.physicalRay := by
  unfold Kb; rw [ite_eq_left rfl]

theorem Kb_opp (σ : Side) (K : Set Sph) : Kb σ K σ.opp = K := by
  unfold Kb; rw [ite_eq_right (by cases σ <;> decide)]

variable {Φ : SphereMap} {σ : Side} {K : Set Sph} {e : End} {d : ℝ}

theorem side_cases (σ s : Side) : s = σ ∨ s = σ.opp := by cases σ <;> cases s <;> simp [Side.opp]

theorem Ban.scn (H : Ban Φ σ K e d) (hK : K ⊆ closure half) {h B : ℝ} (hB : d + B ≤ e.sign * h) :
    Scn Φ (Kb σ K) h B := by
  refine ⟨H.zp, fun s => ?_, fun s q hq => ?_⟩
  · rcases side_cases σ s with rfl | rfl
    · rw [Kb_self]; exact N5_2Fin.ray_closure_half s
    · rw [Kb_opp]; exact hK
  · have hn := near_wd hB hq
    rcases side_cases σ s with rfl | rfl
    · rw [Kb_self]
      exact ⟨fun h1 => (H.flat.subset ⟨h1, hn⟩).1, fun h1 => (H.flat.superset ⟨h1, hn⟩).1⟩
    · rw [Kb_opp]
      exact ⟨fun h1 => (H.opp.subset ⟨h1, hn⟩).1, fun h1 => (H.opp.superset ⟨h1, hn⟩).1⟩

theorem Ban.cut {N : Curve} (hN : Middle N) (H : Ban Φ σ N.trace e d) {ℓ : ℝ} (hℓ : d < e.sign * ℓ) :
    HasCut Φ 0 ℓ := by
  have hcl := N9_8.isClosed_trace N
  have hoff := N7_3Fin.middle_off hN σ
  have hlev := chord_level hN.1
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  cases e
  · have e1 : End.bottom.near d = {p | low (-d) p} := rfl
    rw [e1] at h2 h3
    refine cut_flat' h1 σ hcl hoff h2 h3 (fun ℓ _ => hlev ℓ) h4 h5 ?_
    have : End.bottom.sign = -1 := rfl
    rw [this] at hℓ; linarith
  · have e1 : End.top.near d = {p | high d p} := Set.ext fun p => near_top
    rw [e1] at h2 h3
    refine cut_flat h1 σ hcl hoff h2 h3 (fun ℓ _ => hlev ℓ) (fun h => h5 (near_top.2 h)) h4 ?_
    have : End.top.sign = 1 := rfl
    rw [this] at hℓ; linarith

/-! ### The order of two curves with the same end -/

theorem trace_ce (c : Curve) : (changeEnds c).trace = exchange '' c.trace := by
  show (c.rev.map exchange).trace = _
  rw [N6_5Fin.exchange_map_trace, N14_1.trace_rev_eq]

theorem simple_ce {c : Curve} (h : c.Simple) : (changeEnds c).Simple := by
  have h1 := N14_1.simple_rev h
  have hc := N17_2Rev.continuous_exchange
  exact N9_3Fin.simple_map' isCompact_univ h1 (subset_univ _) hc.continuousOn N7_1C.exchange_injective.injOn

theorem ce_half {c : Curve} (h : halfChord c) : halfChord (changeEnds c) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [N17_2Ends.start_changeEnds, h.2.1, N17_2Ends.exchange_pole]
  · rw [N17_2Ends.finish_changeEnds, h.1, N17_2Ends.exchange_pt_zero]
  · rw [trace_ce]
    rintro _ ⟨p, hp, rfl⟩
    exact (N9_3Fin.cht_exchange.maps) (h.2.2 hp)

/-- **The patterns of a simple chord near an end are patterns of each simple curve with the same trace there.** -/
theorem end_order (e : End) {S P : Curve} (hS : halfChord S) (hSs : S.Simple) (hP : P.Simple)
    (hP1 : (if e = .bottom then P.start else P.finish) = tip e) {d : ℝ}
    (h : S.trace ∩ e.near d = P.trace ∩ e.near d) {ℓ g : ℝ} (hg : 0 ≤ g) (hd : d < e.sign * ℓ - g)
    (hr : ¬ Occ P.rep (Rt ℓ g)) {O : Set Tr}
    (hO : ∀ x ∈ O, x.1 ∈ e.near (e.sign * ℓ + g) ∧ x.2.1 ∈ e.near (e.sign * ℓ + g) ∧ x.2.2 ∈ e.near (e.sign * ℓ + g))
    (ho : Occ S.rep O) : Occ P.rep O := by
  cases e
  · have es : End.bottom.sign = -1 := rfl
    rw [es] at hd hO
    have hi := N7_1C.exchange_injective
    have ex : ∀ A : Set Sph, exchange '' A ∩ {p | high d p} = exchange '' (A ∩ End.bottom.near d) := fun A => by
      rw [image_inter hi]
      congr 1
      ext p
      constructor
      · exact fun hp => ⟨exchange p, low_exch.2 (by rwa [neg_neg]), exchange_exchange p⟩
      · rintro ⟨q, hq, rfl⟩; exact high_exch.2 hq
    rw [occ_ce'] at ho ⊢
    refine same_end (ce_half hS) (simple_ce hSs) (simple_ce hP) ?_ (d₀ := d) ?_ hg (ℓ := -ℓ) (by linarith) ?_ ?_ ho
    · rw [N17_2Ends.finish_changeEnds, show P.start = pt 0 from hP1, N17_2Ends.exchange_pt_zero]
    · rw [trace_ce, trace_ce, ex, ex, h]
    · rwa [← Fx_Rt, ← occ_ce']
    · rintro x hx
      obtain ⟨a, b, c⟩ := hO _ hx
      have key : ∀ p, exchange p ∈ End.bottom.near (-1 * ℓ + g) → high (-ℓ + g) p := fun p hp => by
        have := low_exch.1 (near_bot.1 hp); rwa [neg_neg, neg_one_mul] at this
      exact ⟨key _ c, key _ b, key _ a⟩
  · have es : End.top.sign = 1 := rfl
    rw [es, one_mul] at hd hO
    have e1 : End.top.near d = {p | high d p} := Set.ext fun p => near_top
    rw [e1] at h
    exact same_end hS hSs hP hP1 h hg (by linarith) hr (fun x hx => by
      obtain ⟨a, b, c⟩ := hO x hx
      exact ⟨near_top.1 a, near_top.1 b, near_top.1 c⟩) ho

/-! ### Returns inside a window -/

/-- A return that stays near its level. -/
def Rw (ℓ g η : ℝ) : Set Tr := Rt ℓ g ∩ OnP {p | high (ℓ - g - η) p ∧ low (ℓ + g + η) p}

theorem occ_rw {f : I → Sph} (hf : Continuous f) {ℓ g η : ℝ} (hg : 0 ≤ g) (hη : 0 < η) (h : Occ f (Rt ℓ g)) :
    Occ f (Rw ℓ g η) := by
  obtain ⟨s, u, t, hsu, hut, h1, h2⟩ := h
  set F : ℝ → Sph := fun x => f (projIcc 0 1 zero_le_one x) with hF
  have hFc : Continuous F := hf.comp continuous_projIcc
  have eF : ∀ x : I, F x = f x := fun x => by rw [hF]; simp
  have key : ∀ {a b : ℝ}, a ≤ b → ∀ {U V : Set Sph}, IsOpen U → IsOpen V → (∀ p, p ∈ U ∨ p ∈ V) → F a ∈ U →
      F b ∈ V → ∃ c ∈ Icc a b, F c ∈ U ∧ F c ∈ V := fun {a b} hab {U V} hU hV hc ha hb => by
    obtain ⟨c, hc1, hc2, hc3⟩ := isPreconnected_Icc (a := a) (b := b) (F ⁻¹' U) (F ⁻¹' V) (hU.preimage hFc)
      (hV.preimage hFc) (fun x _ => hc (F x)) ⟨a, ⟨le_rfl, hab⟩, ha⟩ ⟨b, ⟨hab, le_rfl⟩, hb⟩
    exact ⟨c, hc1, hc2, hc3⟩
  have cov : ∀ {a b : ℝ}, a < b → ∀ p, high a p ∨ low b p := fun {a b} hab p => by
    by_contra hn
    rw [not_or] at hn
    exact hn.1 (not_low_high hab hn.2)
  have hst : (s : ℝ) ≤ t := hsu.trans hut
  obtain ⟨a, ha, a1, a2⟩ := key hst (U := {p | high (ℓ + g) p}) (V := {p | low (ℓ + g + η) p}) (N14_1.isOpen_high _)
    (N14_1.isOpen_low _) (cov (by linarith)) (by rw [eF]; exact h1) (by rw [eF]; exact low_mono (by linarith) h2)
  obtain ⟨b, hb, b1, b2⟩ := key ha.2 (U := {p | high (ℓ - g - η) p}) (V := {p | low (ℓ - g) p}) (N14_1.isOpen_high _)
    (N14_1.isOpen_low _) (cov (by linarith)) (high_mono (by linarith) a1) (by rw [eF]; exact h2)
  have hab : projIcc (0 : ℝ) 1 zero_le_one a ≤ projIcc (0 : ℝ) 1 zero_le_one b := monotone_projIcc _ hb.1
  have wa : high (ℓ - g - η) (F a) ∧ low (ℓ + g + η) (F a) := ⟨high_mono (by linarith) a1, a2⟩
  exact ⟨_, _, _, le_rfl, hab, ⟨a1, b2⟩, wa, wa, b1, low_mono (by linarith) b2⟩

end IGBlueprint.Lib.N10_9Fin
