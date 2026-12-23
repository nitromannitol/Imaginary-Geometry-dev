import IGBlueprint.Lib.N11_4SdpLnb
import IGBlueprint.Lib.N11_4RdpKey
import IGBlueprint.Lib.N7_2FinTurn
import IGBlueprint.Lib.N9_4FinCnjB
import IGBlueprint.Lib.N17_2Rev

/-!
# Node 11.4, `LaneStep`

`laneStep`: at the bottom a lane is a chart of `Lnb`; at the top it becomes one after `exchange`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Sdp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N9_3Fin IGBlueprint.Lib.N11_4Rdp IGBlueprint.Lib.N11_4

local notation "I" => unitInterval

theorem exch_exch (z : Sph) : exchange (exchange z) = z := N3_2.exchange_exchange z
theorem exch_inj : Function.Injective exchange := fun a b h => by rw [← exch_exch a, h, exch_exch]

/-- Matching in order is carried by the exchange of the ends. -/
theorem match_ends {Z Z' : Region} (hZ : ∀ z, exchange z ∈ Z' ↔ z ∈ Z) {c d : Curve} (hc : c.Simple) (hd : d.Simple) (hm : OrderedMatch Z c d) :
    OrderedMatch Z' (changeEnds c) (changeEnds d) := by
  have clk : ∀ x : Curve, x.Simple → ∃ g : unitInterval ≃o unitInterval, ∀ t, (changeEnds x).rep t = exchange (x.rev.rep (g t)) := by
    intro x hx
    have sr : x.rev.Simple := N14_1.simple_rev hx
    have cont := N17_2Rev.continuous_exchange
    have m := N17_2Chart.map_eq (c := x.rev) (g := exchange) isCompact_univ (subset_univ _) cont.continuousOn
    set q : RawCurve := N17_2Chart.comp exchange x.rev.rep cont.continuousOn
      (fun u => subset_univ x.rev.trace (N17_2Chart.rep_mem_trace x.rev u)) with hq
    have sm : (changeEnds x).Simple := N6_6Pocket.simple_changeEnds hx
    have qi : InjOn q {u : unitInterval | (u : ℝ) < 1} := fun u _ v _ h => N10_9Fin.rep_inj sr (exch_inj h)
    have pi : InjOn (changeEnds x).rep {u : unitInterval | (u : ℝ) < 1} := fun u _ v _ h => N10_9Fin.rep_inj sm h
    have e : Curve.ofRaw (changeEnds x).rep = Curve.ofRaw q := by
      rw [N17_2Chart.ofRaw_rep]; exact m
    obtain ⟨g, hg⟩ := N11_1FinOne.exists_clock pi qi e
    exact ⟨g, fun t => hg t⟩
  obtain ⟨u, hu⟩ := orderedMatch_rev hc hd hm
  obtain ⟨g₁, h₁⟩ := clk c hc
  obtain ⟨g₂, h₂⟩ := clk d hd
  refine ⟨(g₁.trans u).trans g₂.symm, fun t ht => ?_⟩
  have e2 : (changeEnds d).rep (((g₁.trans u).trans g₂.symm) t) = exchange (d.rev.rep (u (g₁ t))) := by
    rw [h₂]
    show exchange (d.rev.rep (g₂ (g₂.symm (u (g₁ t))))) = _
    rw [OrderIso.apply_symm_apply]
  rw [h₁, e2] at ht ⊢
  rw [hu (g₁ t) (ht.imp (hZ _).1 (hZ _).1)]

/-- Agreement goes through the exchange. -/
theorem agrees_exch {W W' : Word} {f g : SphereMap} {Z Z' : Region} (hZ : ∀ z, exchange z ∈ Z' ↔ z ∈ Z)
    (H : (⟨W, f⟩ : ChordData).agrees ⟨W', g⟩ Z) : (⟨W, exchange ∘ f⟩ : ChordData).agrees ⟨W', exchange ∘ g⟩ Z' := by
  have mt : ∀ {W W' : Word} {f g : SphereMap} {u : Sph}, (⟨W, f⟩ : ChordData).matchesAt ⟨W', g⟩ u →
      (⟨W, exchange ∘ f⟩ : ChordData).matchesAt ⟨W', exchange ∘ g⟩ u := by
    rintro W W' f g u ⟨v, hv, h1, h2, h3⟩
    refine ⟨v, hv, congrArg exchange h1, h2, ?_⟩
    have e1 : InverseOn (exchange ∘ g) half ∘ (exchange ∘ f) = InverseOn g half ∘ f := funext fun z => inverse_zoom exch_inj g half (f z)
    show Tendsto (InverseOn (exchange ∘ g) half ∘ (exchange ∘ f)) _ _
    rw [e1]; exact h3
  obtain ⟨h1, h2, h3⟩ := H
  refine ⟨?_, fun u hu hu' => mt (h2 u hu ((hZ _).1 hu')), fun u hu hu' => mt (h3 u hu ((hZ _).1 hu'))⟩
  have hreg : ∀ d : SphereMap, (exchange ∘ d) '' half ∩ Z' = exchange '' (d '' half ∩ Z) := fun d => by
    ext q
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hq⟩
      exact ⟨d z, ⟨mem_image_of_mem _ hz, (hZ _).1 hq⟩, rfl⟩
    · rintro ⟨_, ⟨⟨z, hz, rfl⟩, hq⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, (hZ _).2 hq⟩
  show (exchange ∘ f) '' half ∩ Z' = (exchange ∘ g) '' half ∩ Z'
  rw [hreg, hreg]
  exact congrArg (exchange '' ·) h1

variable {a : End} {s t : Side} {η η' x : Curve} {φ φ' : SphereMap} {V V' : Region}

theorem sides_cases (t u : Side) : u = t ∨ u = t.opp := by cases t <;> cases u <;> simp [Side.opp]

theorem lane_off (K : Lane a s η x t φ V) : Disjoint V η.trace ∧ Disjoint V x.trace := by
  obtain ⟨z, -, e⟩ := K.comp
  have h : V ⊆ half \ (η.trace ∪ x.trace) := e ▸ connectedComponentIn_subset _ _
  exact ⟨disjoint_left.2 fun q hq hc => (h hq).2 (Or.inl hc), disjoint_left.2 fun q hq hc => (h hq).2 (Or.inr hc)⟩

/-- The two sides of the chart of a lane. -/
def sd2 (t : Side) (η x : Curve) (u : Side) : Curve := if u = t then η else x

theorem sd2_at (t : Side) (η x : Curve) : sd2 t η x t = η := ite_eq_left rfl
theorem sd2_opp (t : Side) (η x : Curve) : sd2 t η x t.opp = x := ite_eq_right (by cases t <;> decide)

theorem lnb_bottom (K : Lane .bottom s η x t φ V) : Lnb φ V (sd2 t η x) := by
  obtain ⟨o1, o2⟩ := lane_off K
  refine ⟨⟨⟨K.chart, K.launch, K.goal⟩, K.inj⟩, fun u => ?_, fun u => ?_, fun u => ?_, K.sub⟩ <;>
  · rcases sides_cases t u with rfl | rfl
    · rw [sd2_at]; first | exact ⟨K.simple, K.chord⟩ | exact K.bank_wall | exact o1
    · rw [sd2_opp]; first | exact ⟨K.mid.2.1, K.mid.1⟩ | exact K.bank_mid | exact o2

theorem lnb_top (K : Lane .top s η x t φ V) : Lnb (exchange ∘ φ) (exchange '' V) (sd2 t (changeEnds η) (changeEnds x)) := by
  obtain ⟨o1, o2⟩ := lane_off K
  have hV : IsRegion (exchange '' V) := by
    have h : IsOpen V ∧ IsConnected V := K.chart.1.2.1
    refine ⟨?_, h.2.image _ N17_2Rev.continuous_exchange.continuousOn⟩
    rw [N9_4Fin.exch_image]
    exact h.1.preimage N17_2Rev.continuous_exchange
  have disj : ∀ {c : Curve}, Disjoint V c.trace → Disjoint (exchange '' V) (changeEnds c).trace := fun h => by
    rw [N6_6Pocket.trace_changeEnds]; exact (disjoint_image_iff exch_inj).2 h
  have bk : ∀ {u : Side} {c : Curve}, c.Simple → bank φ u = c.openTrace → bank (exchange ∘ φ) u = (changeEnds c).openTrace := fun hc h => by
    rw [N9_4Fin.openTrace_ends hc, ← h]; exact image_comp _ _ _
  have l0 : φ (pt 0) = exchange (pt 0) := K.launch
  have g0 : φ pole = exchange pole := K.goal
  refine ⟨⟨⟨N7_2Fin.extended_exchange K.sub hV K.chart, ?_, ?_⟩, exch_inj.comp_injOn K.inj⟩, fun u => ?_, fun u => ?_, fun u => ?_, ?_⟩
  · show exchange (φ (pt 0)) = pt 0; rw [l0, exch_exch]
  · show exchange (φ pole) = pole; rw [g0, exch_exch]
  · rcases sides_cases t u with rfl | rfl
    · rw [sd2_at]; exact ⟨N6_6Pocket.simple_changeEnds K.simple, N9_4Fin.ends_chord K.chord⟩
    · rw [sd2_opp]; exact ⟨N6_6Pocket.simple_changeEnds K.mid.2.1, N9_4Fin.ends_chord K.mid.1⟩
  · rcases sides_cases t u with rfl | rfl
    · rw [sd2_at]; exact bk K.simple K.bank_wall
    · rw [sd2_opp]; exact bk K.mid.2.1 K.bank_mid
  · rcases sides_cases t u with rfl | rfl
    · rw [sd2_at]; exact disj o1
    · rw [sd2_opp]; exact disj o2
  · rintro _ ⟨q, hq, rfl⟩
    exact N17_2Raw.mapsTo_exchange_half (K.sub hq)

theorem sd2_match {Z : Region} (h : OrderedMatch Z η η') (u : Side) : OrderedMatch Z (sd2 t η x u) (sd2 t η' x u) := by
  rcases sides_cases t u with rfl | rfl
  · rw [sd2_at, sd2_at]; exact h
  · rw [sd2_opp, sd2_opp]; exact ⟨OrderIso.refl _, fun _ _ => rfl⟩

theorem ray_exch {z : Sph} (s : Side) : exchange z ∈ closure s.opp.physicalRay ↔ z ∈ closure s.physicalRay := by
  have h : ∀ (s : Side) (z : Sph), z ∈ closure s.physicalRay → exchange z ∈ closure s.opp.physicalRay := fun s z hz => by
    rw [← N9_4Fin.exch_ray]
    exact image_closure_subset_closure_image N17_2Rev.continuous_exchange (mem_image_of_mem _ hz)
  refine ⟨fun hz => ?_, h s z⟩
  have := h s.opp _ hz
  rwa [exch_exch, show s.opp.opp = s by cases s <;> rfl] at this

theorem reads_exch {W : Word} {ρ : ℝ} {b c : Side → ℝ} (R : ReadsD (End.top.near ρ) s b c W φ) :
    ReadsD (End.bottom.near ρ) s.opp b c W (exchange ∘ φ) :=
  ⟨fun t u hu hz hw => R.wall t u hu hz (hw.mono fun _ h => (ray_exch s).1 h), fun t u hu hz hw => R.off t u hu hz fun h => hw ((ray_exch s).2 h)⟩

/-- **`LaneStep`.** -/
theorem laneStep : LaneStep := by
  intro a s t x η η' φ φ' V V' K K' ρ hm W W' b c R R'
  cases a
  · exact lnb_agree (lnb_bottom K) (lnb_bottom K') (sd2_match hm) R R'
  · have hz : ∀ z, exchange z ∈ End.bottom.near ρ ↔ z ∈ End.top.near ρ := fun z => Iff.rfl
    have hz' : ∀ z, exchange z ∈ End.top.near ρ ↔ z ∈ End.bottom.near ρ := fun z => by rw [← hz, exch_exch]
    have h1 := lnb_agree (lnb_top K) (lnb_top K') (sd2_match (match_ends hz K.simple K'.simple hm)) (reads_exch R) (reads_exch R')
    have h2 := agrees_exch hz' h1
    have e : ∀ f : SphereMap, exchange ∘ (exchange ∘ f) = f := fun f => funext fun z => exch_exch (f z)
    rwa [e, e] at h2

end IGBlueprint.Lib.N11_4Sdp
