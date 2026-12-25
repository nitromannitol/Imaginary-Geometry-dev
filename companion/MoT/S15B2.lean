import MoT.S15B2E
import MoT.S15B2G

/-!
# 15.B2: the common length clock of the interface (`21-thin` 247 to 285)

The, word for word. Files: `S15B2A` (clock of a measure, dense intervals), `S15B2B` (times of the pieces in one bead),
`S15B2C` (clock of one side), `S15B2D` (both sides, the deterministic part of the statement), `S15B2E` (inner lengths in dilated charts), `S15B2F`, `S15B2G` (law of the
left side).

Shorter than planned: the density of the length intervals follows for all weights from the infinite inner length alone. So 13.T2 and 13.V3 are not used, and
15.J1 is not needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15B2

open MoT.Anc

/-! ## Different labels -/

theorem meas_labelled : MeasurableSet {r : RawChain HField | S13C0.Labelled r} := by
  have e : {r : RawChain HField | S13C0.Labelled r} = ⋂ (i : ℕ) (j : ℕ),
      {r | (r i).isSome ∧ (r j).isSome ∧ lab r i = lab r j ∧ i ≠ j}ᶜ := by
    ext r
    simp only [S13C0.Labelled, mem_ofPred_eq, mem_iInter, mem_compl_iff, not_and, not_not]
  rw [e]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ((S15A4.meas_isSome i).inter ((S15A4.meas_isSome j).inter
    ((measurableSet_eq_fun (S15A4.meas_lab i) (S15A4.meas_lab j)).inter (MeasurableSet.const _)))).compl

theorem labelled_raw {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : ∀ᵐ r ∂rawWedge γ W, S13C0.Labelled r := by
  unfold rawWedge
  split_ifs with h
  · exact (ae_map_iff RawChain.measurable_single.aemeasurable meas_labelled).2 (ae_of_all _ fun g => S13C0.labelled_single g)
  · exact (MoT.GEN.ae_thin hγ hW (not_le.1 h)).mono fun r hr => hr.2.1

theorem labelled_cut {γ W₁ W₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) : ∀ᵐ r ∂cutWedge γ W₁ W₂, S13C0.Labelled r := by
  have hf : Measurable (forget (U := hWin) (n := 1)) := RawChain.measurable_map measurable_fst
  have e : (cutWedge γ W₁ W₂).map forget = rawWedge γ (W₁ + W₂) := by
    unfold cutWedge rawDecorated
    rw [Measure.map_map hf S15O1.measurable_attach]
    have : forget ∘ attach = (Prod.fst : RawChain HField × (ℕ → Fin 1 → Curve) → _) := by
      funext p; funext i; simp [forget, attach, RawChain.map, Function.comp_def]
    rw [this, Measure.map_fst_prod, measure_univ, one_smul]
  have h := labelled_raw hγ (add_pos h₁ h₂)
  rw [← e] at h
  filter_upwards [ae_of_ae_map hf.aemeasurable h] with r hr i j hi hj hij
  have h1 : ∀ i, (forget r i).isSome = (r i).isSome := fun i => by simp [forget, RawChain.map]
  have h2 : ∀ i, lab (forget r) i = lab r i := fun i => by
    show (((r i).map _).map _).getD 0 = ((r i).map _).getD 0
    cases r i <;> rfl
  exact hr i j (by rwa [h1]) (by rwa [h1]) (by rwa [h2, h2])

/-! ## The chords in the beads -/

/-- In all beads the chord has the geometry of 12.G. -/
theorem geom_cut {γ W₁ W₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) : ∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ i l h c, r i = some (l, h, c) →
    S12G.ChordGeom (γ ^ 2) (fun s => s.select (W₁ - 2) (W₂ - 2)) (c 0) := by
  have hk : flowing (γ ^ 2) := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩
  obtain ⟨G, hG, hGm, hGQ⟩ := ((S12G.chord_geometry hk (l := W₁ - 2) (r := W₂ - 2) (by linarith) (by linarith)).1).exists_measurable_mem
  have h1 : ∀ᵐ e ∂asProb (oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2))), e ∈ (fun c : Fin 1 → Curve => c 0) ⁻¹' G := by
    rw [asProb_adjLaw hγ h₁ h₂]; exact S15O1.ae_oneCurve hGm hG
  exact (S15O1.ae_beads (γ := γ) (W := W₁ + W₂) (hGm.preimage (measurable_pi_apply 0)) h1).mono
    fun r hr i l h c hi => hGQ _ (hr i l h c hi)

/-- What the clock needs of one side, from the matching. -/
theorem side_ok {γ k : ℝ} {ws : Side → ℝ} {r : RawChain (Dec hWin 1)} (hg : ∀ i l h c, r i = some (l, h, c) → S12G.ChordGeom k ws (c 0))
    {d : Side → CutData} (hd : IsCut γ r d) (hM : Matches γ r d) (s : Side) : SideOK γ r (d s) s where
  list := hd s
  good i l h c hi := ⟨⟨(hg i l h c hi).simple, (hg i l h c hi).chord⟩, (hg i l h c hi).null⟩
  fin m x hm hx := by
    cases s
    exacts [hM.seam.1 m x hm hx, hM.seam.2.1 m x hm hx]
  diffuse m hm := by
    obtain ⟨⟨l, g⟩, hp⟩ := Option.isSome_iff_exists.1 hm
    have e : fieldAt (d s).out m = g := by simp [fieldAt, hp]
    rw [e]
    exact hM.diffuse s m l g hp s.opp

/-- **15.B2: the common length clock of the interface** (`21-thin` 247 to 285). Almost surely the beads have different labels, and for every pair of
lists of the pieces there is a clock which is a homeomorphism in each bead and reads the length from both sides; the length intervals of the beads
follow each other in the order of the labels, and they are dense in `[0,∞]`. -/
theorem interface_clock {γ W₁ W₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    ∀ᵐ r ∂cutWedge γ W₁ W₂, S13C0.Labelled r ∧ ∀ d, IsCut γ r d → ∃ ℓ : ℕ → ℝ → ℝ≥0∞, InterfaceClock γ r d ℓ ∧
      (∀ i j, (r i).isSome → (r j).isSome → lab r i < lab r j → ℓ i 1 ≤ ℓ j 0) ∧
      Dense (⋃ i ∈ {i | (r i).isSome}, Ioo (ℓ i 0) (ℓ i 1)) := by
  filter_upwards [labelled_cut hγ h₁ h₂, geom_cut hγ h₁ h₂, (cut_facts hγ h₁ h₂).1, (cut_facts hγ h₁ h₂).2] with r hr hg hm hT
  refine ⟨hr, fun d hd => interface_of hr (side_ok hg hd (hm.2 d hd)) (hm.2 d hd).seam ?_⟩
  have h1 := (S13C0.sector_chain (γ := γ) hr 0 fun j l h c e =>
    S13C0.goodWalls_chord (hg j l h c e).simple (fun s => (hg j l h c e).order s) 0).2 (d .left) (hd .left)
  rw [h1, rightSum_beads] at hT
  rw [← hT]
  refine tsum_congr fun m => ?_
  split_ifs with h
  · exact (inner_beadLen hd (fun d' hd' => side_ok hg hd' (hm.2 d' hd')) (fun d' hd' => (hm.2 d' hd').seam) h).symm
  · rfl

end MoT.S15B2
