import IGBlueprint.Lib.PrintedP16ProperFrame
import IGBlueprint.Lib.PrintedP16ProperBanks
import IGBlueprint.Lib.PrintedP16StatementsProper
import IGBlueprint.S56Circle
import IGBlueprint.Lib.PrintedP16Cutoff
import IGBlueprint.Lib.PrintedP16Exhaust
import IGBlueprint.Lib.N25_1FinMove

/-!
# Theorem 1.6 in a proper domain from three pieces

The library gives existence and uniqueness of the coupling up to the exit of a window, the
conditional law of the integer, the maximal family, the recovery of the path and the three
statements on the class of the print. The values at the path come from `curve_values_of_grounded`
and the sides of a part cut off from the two theorems of the cut-off.

The three pieces are proved in `PrintedP16ProperFrame.lean` and `PrintedP16ProperBanks.lean`:

* `properFieldLaw_of`: the field of the coupling, read back in `D`, has the law of `h`;
* `green_toDomain`: the field given the path, read back in `D`;
* `exit_hasBanks`: the banks at all times up to the exit, at once.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin

/-- **Piece 1.** The two changes of frame, sign and translation, give a free field on `D` with the
data `m`. -/
theorem properFieldLaw_of (D : Window) (z : ℂ) (m : ℂ → ℝ) (hD : CounterData D z m)
    (J : Measure (ExitPair (around D z))) (hJ : GFF J Prod.snd (seedMean z m)) :
    ProperFieldLaw D z m J := by
  exact ProperFrame.properFieldLaw_of D z m hD J hJ

/-- **Piece 2.** The conditional law of the field of the seed, read back in `D`. The pattern is
`modGreenGiven_counterFrame`, which does it in the plane. -/
theorem green_toDomain {H : Type} [MeasurableSpace H] {D : Window} {z : ℂ}
    (J : Measure (ExitPair (around D z))) [IsFiniteMeasure J] (F : ExitPair (around D z) → H)
    (M : ExitPair (around D z) → Fld (around D z)) (A : ExitPair (around D z) → Set ℂ)
    (hA : ∀ᵐ x ∂J, IsOpen (A x) ∧ A x ⊆ points (around D z))
    (h : GreenGiven J (readSigma J F) Prod.snd M A) :
    GreenGiven J (readSigma J F) (fun x => backField D z x.2) (fun x => backField D z (M x))
      (fun x => (fun w => w + z) '' A x) := by
  exact ProperFrame.green_toDomain J F M A hA h

/-- **Piece 3.** `ExitPrescription` gives the banks at one stop at a time (they are part of
`grounded`). Here they are wanted at all times up to the exit, outside one null set. -/
theorem exit_hasBanks (p : Seed) (hp : p.good) (U : Window) (m : ℂ → ℝ) (hU : properData U m)
    (V : Window) (hV : exitWindow V U) (J : Measure (ExitPair U))
    (hJ : ExitPrescription p m V J) :
    ∀ᵐ x ∂J, ∀ s ≤ x.1.exitTime V, x.1.hasBanks p s := by
  exact ProperBanks.exit_hasBanks p hp U m hU V hV J hJ

/-- **The root.** Theorem 1.6 in a proper domain, from the three pieces. -/
theorem counterProper_of : CounterProperStmt := by
  refine ⟨fun K α β hK ha D z m hD => ?_, counter_whole, counter_member, counter_stop⟩
  have hD' := hD
  obtain ⟨hG, hc, hz, hne, hm⟩ := hD'
  have hp : (Seed.counter K α β).good := CounterExhaust.counter_good hK ha
  have hU : properData (around D z) (seedMean z m) :=
    CounterExhaust.properData_seen hG hne hc hm hz
  obtain ⟨hloc, hexh, hmax, -⟩ := n22_1 _ _ _ hp hU
  refine ⟨hU, fun V hV => ?_, hexh, hmax⟩
  obtain ⟨huniq, hpost, hcons⟩ := hloc V hV
  set J := exitJoint (Seed.counter K α β) (seedMean z m) V (around D z) with hJdef
  have hJ : ExitPrescription (Seed.counter K α β) (seedMean z m) V J :=
    Classical.epsilon_spec huniq.exists
  have hprob : IsProbabilityMeasure J := hJ.1.1
  have hadm : ∀ᵐ x ∂J, N22_1Fin.Adm (Seed.counter K α β) V x.1 := hJ.2.1
  have h0V : (0 : ℂ) ∈ points V := hV.1
  have hbanks := exit_hasBanks _ hp _ _ hU V hV J hJ
  have hmarkov : ∀ τ, exitStop V J τ → ProperMarkov (Seed.counter K α β) D z m J τ := by
    intro τ hτ
    obtain ⟨M, hM, hGr⟩ := hJ.2.2 τ hτ
    have hopen : ∀ᵐ x ∂J, IsOpen (points (around D z) \ x.1.trace (τ x.1)) ∧
        points (around D z) \ x.1.trace (τ x.1) ⊆ points (around D z) := by
      filter_upwards [hadm, hτ.2] with x hx hle
      have hgeo := hx.geometricTo_le hle
      exact ⟨(around D z).isOpen.sdiff (N21_3.isClosed_trace x.1 _ hgeo.1 hgeo.2.2.1),
        sdiff_subset⟩
    refine ⟨M, ?_, ?_⟩
    · filter_upwards [hM, hadm, hτ.2] with x hx hax hle
      exact ⟨hx, curve_values_of_grounded _ x.1 (τ x.1) (hax.geometricTo_le hle) hU.1
        ((hax.trace_subset h0V hle).trans hV.2.2.2) (seedMean z m) hU.2.2.2.2 (M x) hx⟩
    · have himg : (fun w => w + z) '' points (around D z) = points D := by
        ext w
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact IGBlueprint.Lib.N25_1Fin.mem_around.1 hu
        · intro hw
          exact ⟨w - z, IGBlueprint.Lib.N25_1Fin.mem_around.2 (by rwa [sub_add_cancel]), sub_add_cancel w z⟩
      have h := green_toDomain J _ M _ hopen hGr
      simpa only [image_sdiff (add_left_injective z), himg] using h
  have hsides : ∀ᵐ x ∂J, ∀ s ≤ x.1.exitTime V, SidesAt K α β x.1 s := by
    filter_upwards [hadm, hbanks] with x hax hbx
    intro s hs
    have hgeo : x.1.geometricTo s := hax.geometricTo_le hs
    have hadms : x.1.admissibleTo s :=
      ⟨hgeo, fun a b hab hb => hax.2.1.2 a b hab (hb.trans hs)⟩
    have hX : x.1.X s ∈ Icc 0 fullTurn := (hgeo.2.2.2 s le_rfl).1
    obtain ⟨g1, g2⟩ := arc_data K α β (x.1.U s) (x.1.X s) hK hX
    refine ⟨hX, lifted_eq x.1 _ s, g1, g2, mean_exact _ x.1 s hgeo,
      fun W F LF LD hW hF hL => ?_⟩
    obtain ⟨uP, hu, c₀, hS⟩ := Cutoff.theoremA x.1 s W F hadms hW hF
    obtain ⟨c, hc', hMD⟩ :=
      Cutoff.theoremB _ x.1 s W F LF LD uP c₀ hp hadms (hbx s hs) hW hF hL hS
    exact ⟨uP, hu, c₀, c, hS, hc', hMD⟩
  have hrec : α ≤ -3 * chi (dual K) / 2 →
      Recovers J Prod.snd (fun x => x.1.exitPath V) := by
    intro hα
    obtain ⟨-, -, -, -, hgraph, -⟩ := n56_5 K α β hK hα
    obtain ⟨O, hO, hVO⟩ : ∃ O, exitWindow O (around D z) ∧ insideCompactly V O := by
      obtain ⟨W, hW⟩ := hexh
      have hmono : Monotone fun i => points (W i) :=
        monotone_nat_of_le_succ fun i => subset_closure.trans (hW.1 i).2.2
      obtain ⟨i, hi⟩ := hV.2.2.1.elim_directed_cover (fun i => points (W i))
        (fun i => (W i).isOpen) (by rw [hW.2]; exact hV.2.2.2) hmono.directed_le
      exact ⟨W i, (hW.1 i).1, hV.2.2.1, hi⟩
    obtain ⟨-, f, hf, hfJ⟩ := (hcons O hO hVO).2 hgraph
    have hOU : O ≤ around D z := fun w hw => hO.2.2.2 (subset_closure hw)
    exact ⟨measurable_snd.aemeasurable,
      fun g => f (reduceField (Seed.counter K α β).r (restrictField O g)),
      hf.comp ((N22_1Fin.measurable_reduceField _).comp (N25_2.measurable_restrictField hOU)),
      hfJ⟩
  exact ⟨J, hJ, fun J' hJ' => huniq.unique hJ' hJ,
    properFieldLaw_of D z m hD J hJ.1, fun τ hτ => ⟨hmarkov τ hτ, hpost τ hτ⟩, hsides, hrec⟩

end IGBlueprint.PrintedIV
