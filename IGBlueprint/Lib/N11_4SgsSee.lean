import IGBlueprint.Lib.N11_4SgsAna
import IGBlueprint.Lib.N11_4SgsThn
import IGBlueprint.Lib.N11_4SdgDefs

/-!
# Node 11.4, `GoodStepW`: `SeeStep`, corrected

`SeeStepR`: the text `N11_4Sdg.SeeStep` with ONE more hypothesis, `Based Φ.p Φ.L A Φ.a Φ.J₀`: the junction at the first end is made of the labels of
the scheme. Without it the compact set `Φ.F₀.K` of the clause `Mid.boxed₀` is an arbitrary set of curves, since `Strand.OK` ties only the labels of `Φ.J₀`,
so `Mid` need not be analytic. `GoodStepW` has this hypothesis (`N11_4SgsTop`). `seeStepR`: **the corrected text holds**, for both walks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sgs

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdg
open IGBlueprint.Lib.N11_4Rdd2 (Ana)
open IGBlueprint.Lib.N9_3Fin (Shield)
open IGBlueprint.Lib.N11_4Sdj (Geo Before ThinAt)
open IGBlueprint.Lib.N11_4Sdp (resX resY meas_resX meas_resY res_view pre_good)
open Strand (Based)

/-- **`SeeStep` with the junction at the first end.** -/
def SeeStepR : Prop :=
  ∀ {A : Scheme} (Φ : Strand A) (Dm : ℝ), ordinary Φ.k → Φ.p.valid → Φ.p.one = none → Geo Φ → 40 * Φ.L < Φ.D →
    Based Φ.p Φ.L A Φ.a Φ.J₀ → Based Φ.p Φ.L A Φ.b Φ.J₁ → Φ.OK Dm → N11_4Sde.Boxed Φ.i Φ.b Φ.u →
    ∃ T : Set ((View × (Curve × Curve)) × Curve), Ana T ∧
      (∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, Ana {c | Φ.Mid y c} ∧ ∀ᵐ c ∂Φ.run x y, Φ.Mid y c → ((Φ.view x y, Φ.front c), Φ.arc c) ∈ T) ∧
      ∀ x y u m, x ∈ Φ.mids false → Before Φ y → (Φ.i = true → y = default) → ((Φ.view x y, u), m) ∈ T → Seen Φ x y u m

variable {A : Scheme} {Φ : Strand A}

/-- A walk `c` beside the middle `x`, with the first walk `y`. -/
structure Fits (Φ : Strand A) (x y : Curve) (u : Curve × Curve) (m c : Curve) : Prop where
  first : Φ.i = false → Pair Φ.s x y
  walk : Pair Φ.s x (fwd Φ.i c)
  simple : Φ.i = false → y.Simple
  mid : Φ.Mid y c
  front : Φ.front c = u
  arc : Φ.arc c = m

/-- The good points: a walk fits, and the path is thin at the rational heights. -/
def seenT (Φ : Strand A) : Set ((View × (Curve × Curve)) × Curve) :=
  {q | ∃ c, Fits Φ (resX q.1.1) (resY Φ.i q.1.1) q.1.2 q.2 c} ∩ ⋂ r : ℚ, {q | Φ.p.clearEnds r → ThinAt Φ.b r (way q.1.2 q.2)}

theorem meas_way : Measurable fun q : (View × (Curve × Curve)) × Curve => way q.1.2 q.2 := by
  have h1 : Measurable fun q : (View × (Curve × Curve)) × Curve => q.1.2.2.join q.1.2.1 :=
    CurveMeas.measurable_join.comp (measurable_fst.snd.snd.prodMk measurable_fst.snd.fst)
  exact CurveMeas.measurable_join.comp (h1.prodMk measurable_snd)

theorem ana_fits (G : Geo Φ) (B₀ : Based Φ.p Φ.L A Φ.a Φ.J₀) (B₁ : Based Φ.p Φ.L A Φ.b Φ.J₁) :
    Ana {z : ((View × (Curve × Curve)) × Curve) × Curve | Fits Φ (resX z.1.1.1) (resY Φ.i z.1.1.1) z.1.1.2 z.1.2 z.2} := by
  have mv : Measurable fun z : ((View × (Curve × Curve)) × Curve) × Curve => z.1.1.1 := measurable_fst.fst.fst
  have mx := meas_resX.comp mv
  have my := (meas_resY Φ.i).comp mv
  have mu : Measurable fun z : ((View × (Curve × Curve)) × Curve) × Curve => z.1.1.2 := measurable_fst.fst.snd
  have mm : Measurable fun z : ((View × (Curve × Curve)) × Curve) × Curve => z.1.2 := measurable_fst.snd
  have mc : Measurable fun z : ((View × (Curve × Curve)) × Curve) × Curve => z.2 := measurable_snd
  have h1 := N11_4.measurableSet_imp (Φ.i = false) ((mx.prodMk my) (meas_pair Φ.s))
  have h2 := (mx.prodMk ((meas_fwd Φ.i).comp mc)) (meas_pair Φ.s)
  have h3 := measurableSet_eq_fun (((N11_4Sdj.meas_cross G).prodMk (N11_4Sdj.meas_out G)).comp mc) mu
  have h4 := measurableSet_eq_fun ((N11_4Sdj.meas_arc G).comp mc) mm
  have h5 := (ana_mid₂ G B₀ B₁).preimage (my.prodMk mc)
  refine (congrArg Ana (Set.ext fun z => ?_)).mp (((h1.inter h2).inter (h3.inter h4)).ana.inter h5)
  constructor
  · rintro ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5, a6⟩
    exact ⟨a1, a2, a5, a6, a3, a4⟩
  · intro h
    exact ⟨⟨⟨h.first, h.walk⟩, h.front, h.arc⟩, h.simple, h.mid⟩

theorem ana_seenT (G : Geo Φ) (B₀ : Based Φ.p Φ.L A Φ.a Φ.J₀) (B₁ : Based Φ.p Φ.L A Φ.b Φ.J₁) : Ana (seenT Φ) :=
  (ana_fits G B₀ B₁).proj.inter
    (MeasurableSet.iInter fun r : ℚ => N11_4.measurableSet_imp _ (meas_way (N11_4Sdj.meas_thin Φ.b r))).ana

/-- The path before the box is a part of the walk. -/
theorem way_sub (G : Geo Φ) (c : Curve) : (way (Φ.front c) (Φ.arc c)).trace ⊆ c.trace := by
  obtain ⟨σ, τ, β, hσ, hτ, hβ, -, e1, e2, e3, -⟩ := N11_4Sdj.any_pieces G c
  have cr := N11_3Fin.run_cont c
  have hσI : σ ∈ unitInterval := ⟨hσ.1, hσ.2.trans hτ.2⟩
  have hβI : β ∈ unitInterval := ⟨hτ.1.trans hβ.1, hβ.2⟩
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have e : way (Φ.front c) (Φ.arc c) = N11_3Fin.seg c.run 0 β := by
    show ((Φ.out c).join (Φ.cross c)).join (Φ.arc c) = _
    rw [e1, e2, e3, N11_4Rdn.seg_join' cr h0 hτ hσ, N11_4Rdn.seg_join' cr h0 hβI ⟨hτ.1, hβ.1⟩]
  rw [e]
  intro q hq
  obtain ⟨v, hv, e4⟩ := (N11_4Rdn.seg_mem cr h0 hβI hβI.1).1 hq
  exact ⟨v, ⟨hv.1, hv.2.trans hβI.2⟩, e4⟩

/-- **The corrected `SeeStep` holds.** -/
theorem seeStepR : SeeStepR := by
  intro A Φ Dm hk hp hw G hD B₀ B₁ ok hb
  refine ⟨seenT Φ, ana_seenT G B₀ B₁, fun x hx => ?_, fun x y u m hx hy hd hq => ?_⟩
  · filter_upwards [pre_good G x, ae_seen hk hp hw hb hx.1] with y ⟨hy, hd⟩ ⟨h1, h2⟩
    have hs : Φ.i = false → y.Simple := fun h => (hy h).1
    refine ⟨ana_mid₁ G B₀ B₁ hs, ?_⟩
    obtain ⟨r1, r2⟩ := res_view G hD hx hy hd
    filter_upwards [h2] with c ⟨h3, h4⟩ hm
    refine ⟨⟨c, ?_⟩, mem_iInter.2 fun r hr => N11_4Sgs.thin_mono (h4 r hr) (way_sub G c)⟩
    show Fits Φ (resX (Φ.view x y)) (resY Φ.i (Φ.view x y)) _ _ c
    rw [r1, r2]
    exact ⟨fun h => (shield_iff hx.1).1 (h1 h), (shield_iff hx.1).1 h3, hs, hm, rfl, rfl⟩
  · obtain ⟨⟨c, F⟩, hθ⟩ := hq
    change Fits Φ (resX (Φ.view x y)) (resY Φ.i (Φ.view x y)) u m c at F
    obtain ⟨r1, r2⟩ := res_view G hD hx hy hd
    rw [r1, r2] at F
    have S := (shield_iff hx.1).2 F.walk
    have S1 := S.disj
    have S2 := S.sub
    rw [fwd_trace] at S1 S2
    have hs : c.Simple := by
      have := S.simple
      unfold fwd at this
      split_ifs at this
      · exact this
      · have h := N14_1.simple_rev this
        rwa [N14_1.rev_rev_curve] at h
    refine ⟨fun h => ?_, ⟨c, hs, S.chord, S1, S2, F.mid, F.front, F.arc⟩, fun R hR hc => thin_rat (fun r hr => mem_iInter.1 hθ r hr) ?_⟩
    · have S' := (shield_iff hx.1).2 (F.first h)
      exact ⟨S'.disj, S'.sub⟩
    · refine N11_4Sdj.clear_mono hc ?_
      have h1 : Φ.D ≤ Φ.D₁ := ok.tied₁.low
      have h2 : Φ.D₁ ≤ ht Φ := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by rw [B₁.len]; exact G.pos.le))
      linarith

end IGBlueprint.Lib.N11_4Sgs

end
