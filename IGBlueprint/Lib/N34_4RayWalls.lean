import IGBlueprint.Lib.N29_8NameUnique
import IGBlueprint.Lib.N29_5PinOrder
import IGBlueprint.Lib.N29_5Projection
import IGBlueprint.Lib.N29_2B
import IGBlueprint.Lib.N34_4MarkDefs
import IGBlueprint.Lib.N34_4PocketNoise

/-!
# Node 34.4: the three log paths around the mark

For the marked sample the log path of the first ray, that of the second ray and the deck copy
of the first are proper lines in this order, and the second ray passes through every lens of
the first ray from its entry to its exit. This is the piece `ray_walls` of `mark_event`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N29_5
open IGBlueprint.Lib.N34_3 (fp rayA rayB)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

/-- The strip of the first ray with the second ray (re-indexed with the first) as middle. -/
theorem ae_strip_companion {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    ∀ᵐ x ∂P, StripData (sheets p (θ 0) (γ x 0).ground 0)
      (sheets p (θ 1) ((γ x 0).companion (γ x 1)) 0)
      (sheets p (θ 0) (γ x 0).ground 1) := by
  have hσ := Lib.N29_2.seed_sigma_pos hp hk
  obtain ⟨F, hF⟩ := Lib.N29_1.exists_planeVersion_of_good hp hk
  have hn := Lib.N29_1.ae_no_sharedAny_of_all_contacts hp hk hg hF (n24_4 p hp).1
    (mul_pos hd.1 hσ) ((lt_div_iff₀ hσ).1 hd.2) (Lib.N29_1.ae_localRule_all_contacts hp hk hg)
  filter_upwards [Lib.N29_1.ae_isLine' hp hk hg, Lib.N29_2.ae_indexed_ordering hp hk hg hd, hn,
    Lib.N29_8.ae_sequence hp hk hg 0, Lib.N29_8.ae_sequence hp hk hg 1] with x hl hb hno h0 h1
  obtain ⟨e, n, he, hγ⟩ := h0
  obtain ⟨e', n', he', hγ'⟩ := h1
  have hs : StripData (sheets p (θ 0) (γ x 0) 0) (sheets p (θ 1) (γ x 1) 0)
      (sheets p (θ 0) (γ x 0) 1) := by
    refine ⟨hl 0 (θ 0) 0, hl 1 (θ 1) 0, hl 0 (θ 0) 1, ?_, hb, hno⟩
    funext t
    simp [sheets, Passage.logLine, deck, Function.comp]
  set k := (γ x 0).groundIndex
  have a0 := Lib.N29_8.sheets_ground_pos (p := p) (θ := θ 0) he hγ k 0
  have a1 := Lib.N29_8.sheets_ground_pos (p := p) (θ := θ 0) he hγ k 1
  have b0 := Lib.N29_8.sheets_ground_pos (p := p) (θ := θ 1) he' hγ' k 0
  exact Lib.N29_8.strip_move hs k a0.1 a0.2 b0.1 b0.2 a1.1 a1.2

theorem ray_walls_pair {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω)
    (H' : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (hk : flowing k)
    (hc : conicPair (fp k) P ![π/2,3*π/2] H' γ) :
    ∀ᵐ x ∂P,
      let A := Ray.logPath ⊤ (rayA γ x)
      let B := Ray.logPath ⊤ (rayB γ x)
      let A1 := fun t => deck 1 (A t)
      ProperLine A ∧ ProperLine B ∧ ProperLine A1 ∧ upSet A1 ⊆ upSet B ∧
        upSet B ⊆ upSet A ∧ downSet A ⊆ downSet B ∧ InjOn Complex.exp (upSet A ∩ downSet A1) ∧
        ∀ f : Lens, f.based (fp k) (π/2) (rayA γ x) →
          points f.dom ⊆ upSet A ∩ downSet A1 ∧
          (sheets (fp k) (3*π/2) (rayB γ x) 0).packedLine.precedes f.entry f.exit := by
  obtain ⟨hchi, hper⟩ := flow_params k hk.1 hk.2
  have hp : (fp k).good := Lib.PlaneTurn.flow_good hk
  have hq : (fp k).q < 4 := hk.2
  have hd : (![π/2,3*π/2] : Fin 2 → ℝ) 1 - (![π/2,3*π/2] : Fin 2 → ℝ) 0 ∈
      Ioo 0 ((fp k).r/(fp k).σ) := by
    have e : (fp k).r/(fp k).σ = 2*π := by
      change (Seed.flow k 0 0).r / chi k = 2*π
      rw [hper, mul_div_assoc, div_self hchi.ne', mul_one]
    rw [e]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  filter_upwards [ae_strip_companion hp hq hc hd] with x hs
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hs
  intro A B A1
  set a := sheets (fp k) (π/2) (rayA γ x) 0 with ha
  set b := sheets (fp k) (3*π/2) (rayB γ x) 0 with hb
  set c := sheets (fp k) (π/2) (rayA γ x) 1 with hc
  change StripData a b c at hs
  have hA : a.pos = A := by
    funext t
    show deck 0 (A t) = A t
    simp [deck]
  have hB : b.pos = B := by
    funext t
    show deck 0 (B t) = B t
    simp [deck]
  have hA1 : c.pos = A1 := rfl
  have pa := properLine_of_line hs.1
  have pb := properLine_of_line hs.2.1
  have pc := properLine_of_line hs.2.2.1
  have hab := above_ab hs
  have hbc := above_bc hs
  have hpair := deckPair_of_strip hs
  have u1 := Lib.N29_1.Above.up_subset pb pc hbc
  have u2 := Lib.N29_1.Above.up_subset pa pb hab
  have d1 := Lib.N29_1.Above.down_subset pa pb hab
  have inj := exp_injOn_gap hpair
  rw [← gapRegion_eq hpair] at inj
  change InjOn Complex.exp (upSet a.pos ∩ downSet c.pos) at inj
  rw [hA] at pa u2 d1 inj
  rw [hB] at pb u1 u2 d1
  rw [hA1] at pc u1 inj
  refine ⟨pa, pb, pc, u1, u2, d1, inj, fun f hf => ?_⟩
  have hinc : f.incident a c := hf.1
  constructor
  · obtain ⟨y, -, hy⟩ := hinc.2.1
    rw [hy]
    refine (connectedComponentIn_subset _ _).trans ?_
    show upSet a.pos ∩ downSet c.pos ⊆ _
    rw [hA, hA1]
  · have w := hinc.2.2
    exact ((pinOrder hs).2.2.2 f.entry ⟨w.1.1, w.2.1.1⟩ f.exit ⟨w.1.2.1, w.2.1.2.1⟩ w.1).2

/-- The same for the marked sample. -/
theorem ray_walls {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω) (z : ℂ)
    (h : Ω → PlaneField) (L R : Ω → Ray) (H' : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (S : Marked k P z h L R H' γ) :
    ∀ᵐ x ∂P,
      let A := Ray.logPath ⊤ (rayA γ x)
      let B := Ray.logPath ⊤ (rayB γ x)
      let A1 := fun t => deck 1 (A t)
      ProperLine A ∧ ProperLine B ∧ ProperLine A1 ∧ upSet A1 ⊆ upSet B ∧
        upSet B ⊆ upSet A ∧ downSet A ⊆ downSet B ∧ InjOn Complex.exp (upSet A ∩ downSet A1) ∧
        ∀ f : Lens, f.based (fp k) (π/2) (rayA γ x) →
          points f.dom ⊆ upSet A ∩ downSet A1 ∧
          (sheets (fp k) (3*π/2) (rayB γ x) 0).packedLine.precedes f.entry f.exit :=
  ray_walls_pair k P H' γ S.hk S.hc

end IGBlueprint.Lib.N34_4
