import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N1_1Cut

/-!
# Node 1.1, step 1: the driven curve almost surely (IG.tex 199-219)

`RestartU μ Q` is `S01.RestartProperty μ Q` with `RestartsAs` unfolded (the Lib files do not import
S01). From it:
* `ae_good`: almost surely the curve is a chord with null real trace that reaches `∞` only at its
  end (FirstAtEnd through `noDoubleAccess`);
* `ae_lifts`: at every rational clock level the tail lifts (`TailLift`), read through the Markov
  property with `ae_of_conditional`. This needs the set of pairs `(prefix, tail)` with a lift to be
  measurable (`LiftSetMeasurable`), the measurability that IG.tex 221-232 provides through
  "normalized maps on a simply connected component are Borel by kernel convergence";
* `ae_driven`: almost surely `cf c` is a driven curve (`isDrivenCurve_of_nullLifts`), and the
  null lifts at left-dense cut times hold.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.YuanCharacterisation InteractingSLE.Sec7.Lemma71C
  InteractingSLE.Sec7.PocketTraversal

local notation "I" => unitInterval

/-- `S01.RestartProperty` with `RestartsAs` unfolded. -/
def RestartU (μ : Measure Curve) (Q : Curve → SphereMap → Measure Curve → Prop) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ᵐ c ∂μ, IsChord half (pt 0) pole c ∧ volume c.realTrace = 0) ∧
  ∀ S : PrefixStop, S.Valid →
    Conditional (μ.restrict S.live) S.cut S.tail
      (fun c ν => ∃ U f ν', IsComp (half \ c.trace) U ∧ ChordChart f U c.finish pole ∧
        Q c f ν' ∧ HasLawOn ν' (fun d => d.map f) ν)

/-- The good chords. -/
def Good (c : Curve) : Prop :=
  IsChord half (pt 0) pole c ∧ volume c.realTrace = 0 ∧ c.times pole = {1}

/-- The pairs (prefix, tail) whose tail lifts through the hull map of the prefix. -/
def LiftSet : Set (Curve × Curve) := {p | Pre p.1 → TailLift p.1 p.2}

/-- The measurability of `LiftSet` (IG.tex 221-232). -/
def LiftSetMeasurable : Prop := MeasurableSet LiftSet

/-- **Almost every curve is a good chord.** -/
theorem ae_good {μ : Measure Curve} {Q : Curve → SphereMap → Measure Curve → Prop}
    (hR : RestartU μ Q) : ∀ᵐ c ∂μ, Good c := by
  have hF := firstAtEnd_of (hR.2.2 _ firstStop_valid) (hR.2.1.mono fun _ hc => hc.1)
    noDoubleAccess
  filter_upwards [hR.2.1, hF] with c hc hf
  exact ⟨hc.1, hc.2, hf⟩

/-- **The tails at the clock-level stops lift, almost surely.** -/
theorem ae_lifts {μ : Measure Curve} {Q : Curve → SphereMap → Measure Curve → Prop}
    (hR : RestartU μ Q) (hQ : ∀ c f ν', Q c f ν' → ∀ᵐ d ∂ν', Good d) (hE : LiftSetMeasurable)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᵐ c ∂μ, c ∈ (clockStop ℓ).live → ((clockStop ℓ).cut c, (clockStop ℓ).tail c) ∈ LiftSet := by
  haveI := hR.1
  have hV := clockStop_valid hℓ
  have hlivem : MeasurableSet (clockStop ℓ).live :=
    hV.1.inter (measurableSet_eq_fun hV.2.1 measurable_id).compl
  have h := ae_of_conditional (hR.2.2 _ hV) hE fun a ν hν => by
    obtain ⟨U, f, ν', hU, hf, hq, hlaw⟩ := hν
    by_cases hpre : Pre a
    · obtain ⟨α, b, hα, hfw⟩ := hpre.chart hU hf
      rw [← hlaw.2]
      have hsec : MeasurableSet {y : Curve | (a, y) ∈ LiftSet} := measurable_prodMk_left hE
      rw [ae_map_iff hlaw.1 hsec]
      filter_upwards [hQ _ _ _ hq] with d hd
      exact fun _ => tailLift_of_chart hpre hα hfw hf.2.2 hf.1.2 hd.1 hd.2.1 hd.2.2
    · exact Eventually.of_forall fun y h => absurd h hpre
  exact (ae_restrict_iff' hlivem).1 h

/-- The null lifts at left-dense cut times, for a good chord whose clock-level tails lift. -/
theorem lifts_of_good {c : Curve} (hc : Good c)
    (hlift : ∀ ℓ : ℚ, 0 < (ℓ : ℝ) → c ∈ (clockStop ℓ).live →
      ((clockStop ℓ).cut c, (clockStop ℓ).tail c) ∈ LiftSet) :
    ∀ s : ℝ, 0 ≤ s → ∀ δ > 0, ∃ r, 0 ≤ r ∧ r ≤ s ∧ s - r ≤ δ ∧ NullLiftFrom (cf c) r := by
  obtain ⟨hch, hn, hf⟩ := hc
  have hL : 0 < Lc c := Lc_pos_of_ne (by
    rw [show c.start = pt 0 from hch.1, show c.finish = pole from hch.2.1]
    exact OnePoint.coe_ne_infty 0)
  intro s hs δ hδ
  obtain ⟨r, hr0, hrs, hsr, hr⟩ := exists_cut_near hL hs hδ
  refine ⟨r, hr0, hrs, hsr, ?_⟩
  rcases hr with rfl | ⟨ℓ, hℓ0, hℓL, rfl⟩
  · exact nullLift_zero hch hf hn
  set τ := (ℓ : ℝ) / Lc c with hτdef
  have hτ0 : 0 < τ := div_pos hℓ0 hL
  have hτ1 : τ < 1 := (div_lt_one hL).2 hℓL
  have hτI : τ ∈ I := ⟨hτ0.le, hτ1.le⟩
  have hhit : (ℓ : ℝ) ≤ Lc c := hℓL.le
  have hcut : (clockStop ℓ).cut c = c.part 0 τ := clockStop_cut hhit
  have hlive : c ∈ (clockStop ℓ).live := by
    refine ⟨hhit, fun h => ?_⟩
    rw [hcut] at h
    have := congrArg Lc h
    rw [Lc_part c hτI, hτdef, div_mul_cancel₀ _ hL.ne'] at this
    exact absurd this hℓL.ne
  have hE := hlift ℓ hℓ0 hlive
  have htail : (clockStop ℓ).tail c = c.part τ 1 := by
    show c.after ((clockStop ℓ).cut c) = _
    rw [hcut]
    exact after_part c hτI hL
  rw [hcut, htail] at hE
  exact nullLift_of_tail hch hf hτ0 hτ1 (hE (pre_part hch hf hτ0.le hτ1))

/-- **Step 1: the driven curve, almost surely.** -/
theorem ae_driven {μ : Measure Curve} {Q : Curve → SphereMap → Measure Curve → Prop}
    (hR : RestartU μ Q) (hQ : ∀ c f ν', Q c f ν' → ∀ᵐ d ∂ν', Good d) (hE : LiftSetMeasurable) :
    ∀ᵐ c ∂μ, Good c ∧
      (∀ s : ℝ, 0 ≤ s → ∀ δ > 0, ∃ r, 0 ≤ r ∧ r ≤ s ∧ s - r ≤ δ ∧ NullLiftFrom (cf c) r) ∧
      IsDrivenCurve (cf c) := by
  have hall : ∀ᵐ c ∂μ, ∀ ℓ : ℚ, 0 < (ℓ : ℝ) → c ∈ (clockStop ℓ).live →
      ((clockStop ℓ).cut c, (clockStop ℓ).tail c) ∈ LiftSet := by
    rw [ae_all_iff]
    intro ℓ
    by_cases hℓ : 0 < (ℓ : ℝ)
    · filter_upwards [ae_lifts hR hQ hE hℓ] with c hc
      exact fun _ => hc
    · exact Eventually.of_forall fun c h => absurd h hℓ
  filter_upwards [ae_good hR, hall] with c hc hl
  have hD := lifts_of_good hc hl
  obtain ⟨hcc, h0, hH, -⟩ := cf_props hc.1 hc.2.2
  exact ⟨hc, hD, isDrivenCurve_of_nullLifts hcc h0 hH hD
    fun r t hr hrt => cf_nonconst hc.1 hc.2.2 hr hrt⟩

/-- **Step 1 for a right family.** Each law of the family restarts with laws of the family. -/
theorem ae_driven_family {G : ℝ → Measure Curve}
    (hG : ∀ x, 0 ≤ x → ∃ Q : Curve → SphereMap → Measure Curve → Prop, RestartU (G x) Q ∧
      ∀ c f ν, Q c f ν → ∃ v, 0 ≤ v ∧ ν = G v)
    (hE : LiftSetMeasurable) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ c ∂G x, Good c ∧
      (∀ s : ℝ, 0 ≤ s → ∀ δ > 0, ∃ r, 0 ≤ r ∧ r ≤ s ∧ s - r ≤ δ ∧ NullLiftFrom (cf c) r) ∧
      IsDrivenCurve (cf c) := by
  obtain ⟨Q, hR, hQ⟩ := hG x hx
  refine ae_driven hR (fun c f ν hq => ?_) hE
  obtain ⟨v, hv, rfl⟩ := hQ c f ν hq
  obtain ⟨Q', hR', -⟩ := hG v hv
  exact ae_good hR'

end IGBlueprint.Lib.N1_1
