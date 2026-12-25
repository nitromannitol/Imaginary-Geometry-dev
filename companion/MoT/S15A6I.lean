import MoT.S15A6F
import MoT.S15A6H
import MoT.S11S1C
import MoT.Sk08Join

/-!
# 15.A62, part I: the contact with a fixed label, by Corollary 8.2

`coupling`: for a fixed label `s > 0`, on an extension of the probability space of the chord and the independent field there is a sample `r` of the
labelled family of the thin wedge, such that for every large `b` the record of the chain at the contact, for the field `h + b`, is the record
of `r` with `b + c` added, where `c` is the (random) constant of the field in the chart at reverse time zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A6

open MoT.Anc MoT.Sk15 MoT.Anc6 MoT.Anc8

variable {γ w : ℝ} {ℓ : Stage → ℝ≥0 → ℝ≥0} {L : ℝ}

/-- The pinned free field on the half-plane, whose law shifted by `-θ log|z|` is `modelH θ`. -/
abbrev gfH : Measure HField := gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi)

/-- `(a, G) ↦ (a, G - θ log|z|)`. -/
def addLog (θ : ℝ) (ω : Stage × HField) : Stage × HField := (ω.1, ω.2 + regular hWin fun z => -θ * Real.log ‖z‖)

theorem addLog_mp (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (θ : ℝ) :
    MeasurePreserving (addLog θ) ((fwdLaw γ w).prod gfH) ((fwdLaw γ w).prod (modelH θ)) := by
  have := prob_fwd hγ hw
  have h1 : Measurable fun G : HField => G + regular hWin fun z => -θ * Real.log ‖z‖ := S11S1.measurable_add_const _
  exact (MeasurePreserving.id (fwdLaw γ w)).prod ⟨h1, rfl⟩

/-- The chord with an independent field is the chordal experiment of Section 8. -/
theorem chord_pair (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hℓ : ContactClock γ w ℓ) :
    ChordPair γ w ((fwdLaw γ w).prod gfH) Prod.fst (fun ω => ℓ ω.1) (fun ω => (addLog (w / γ) ω).2) := by
  have := prob_fwd hγ hw
  refine ⟨measurable_fst, ?_, ?_, ?_⟩
  · rw [Measure.map_fst_prod, measure_univ, one_smul]; rfl
  · refine (Measure.quasiMeasurePreserving_fst.ae hℓ.clock).mono fun ω h => ⟨h.1, ?_⟩
    have e : 1 / 2 - w / γ ^ 2 = (1 - 2 * w / γ ^ 2) / 2 := by ring
    rw [e]; exact h.2
  · have hG : S03F1.IsFree hWin S03F1.kerH ((fwdLaw γ w).prod gfH) Prod.snd := by
      have h1 := (S03S2.free_pinned .half S03F1.semi_isPin).2
      refine ⟨inferInstance, measurable_snd.aemeasurable, fun φ hφ => ?_⟩
      have h2 := h1.char φ hφ
      have h3 := integral_prod_mul (μ := fwdLaw γ w) (ν := gfH) (fun _ => (1 : ℂ)) (fun G : HField => cis (G φ))
      simp only [one_mul, integral_const, probReal_univ, one_smul] at h3
      exact h3.trans h2
    have hi : Indep (MeasurableSpace.comap (Prod.fst : Stage × HField → Stage) inferInstance)
        (MeasurableSpace.comap (Prod.snd : Stage × HField → HField) inferInstance) ((fwdLaw γ w).prod gfH) :=
      (indepFun_prod (μ := fwdLaw γ w) (ν := gfH) measurable_id measurable_id)
    have hm : LocallyIntegrableOn (fun z : ℂ => -(w / γ) * Real.log ‖z‖) (points hWin) := by
      simpa using S11S1.locInt_logs (-(w / γ)) 0 0
    exact S11S1.free_terminal measurable_fst.comap_le hG measurable_snd hi hm (ae_of_all _ fun _ => rfl)

/-- Before a contact with positive label there is an excursion. -/
theorem gap_exists {a : Stage} {β : ℝ} (hc : Lev.IsClock (zeros a) (ℓ a)) (hg : Lev.GapClock β (zeros a) (ℓ a)) {s : ℝ≥0} (hs : 0 < s) :
    Nonempty (ArcGap a (cT ℓ a s)) := by
  by_contra hne
  have h0 : ∀ δ, Lev.gapCount (zeros a) δ (cT ℓ a s) = 0 := fun δ => by
    have : {g : ℝ≥0 × ℝ≥0 | Lev.IsGap (zeros a) g.1 g.2 ∧ g.2 ≤ cT ℓ a s ∧ δ < (g.2 : ℝ) - g.1} = ∅ :=
      eq_empty_of_forall_notMem fun g hg => hne ⟨⟨g, hg.1, hg.2.1⟩⟩
    unfold Lev.gapCount; rw [this, ncard_empty]
  have h1 := TendstoLocallyUniformlyOn.tendsto_at (tendstoLocallyUniformlyOn_univ.2 hg) (mem_univ (cT ℓ a s))
  simp only [h0, Nat.cast_zero, mul_zero] at h1
  have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
  rw [show ℓ a (cT ℓ a s) = s from (S08I.invR_spec hc s).1] at h2
  exact hs.ne' (NNReal.coe_eq_zero.1 h2)

/-- A nonempty initial part of a family with positive labels has all entries with small label. -/
theorem init_small {r : RawChain HField} {Λ : ℝ≥0} {J : Set ℕ} (hJ : Initial r Λ J) (hne : J.Nonempty) (hp : ∀ i, (r i).isSome → 0 < lab r i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, (r n).isSome → lab r n < δ → n ∈ J := by
  obtain ⟨m, hm⟩ := hne
  have h1 : (r m).isSome ∧ ENNReal.ofReal (lab r m) ≤ Λ := by
    rcases hJ with h | h <;> rw [h] at hm
    · exact ⟨hm.1, hm.2.le⟩
    · exact hm
  have h2 : (0 : ℝ) < Λ := by
    have := (ENNReal.ofReal_pos.2 (hp m h1.1)).trans_le h1.2
    exact_mod_cast this
  refine ⟨Λ, h2, fun n hn hl => ?_⟩
  have h3 : ENNReal.ofReal (lab r n) < Λ := by
    rw [← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_lt_ofReal_iff h2).2 hl
  rcases hJ with h | h <;> rw [h]
  · exact ⟨hn, h3⟩
  · exact ⟨hn, h3.le⟩

/-- **The contact with label `s`, coupled to the labelled family of the thin wedge** (Corollary 8.2). -/
theorem coupling (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hℓ : ContactClock γ w ℓ) (L : ℝ) {s : ℝ≥0} (hs : 0 < s) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (q : Ω' → Stage × HField) (r : Ω' → RawChain HField),
      MeasurePreserving q P' ((fwdLaw γ w).prod (modelH (w / γ))) ∧ HasLawOn P' r (thinRaw γ w) ∧
      ∀ᵐ ω' ∂P', ∃ c : ℝ, ∀ᶠ b in atTop, tall γ ℓ L (((s, (q ω').1), (q ω').2), b) = recf γ L (r ω', b + c) := by
  have := prob_fwd hγ hw
  obtain ⟨ρ, -, hρ⟩ := SRO3.exists_unit_test
  obtain ⟨Ω', mΩ', P', q, r, Λ, e, hq, hr, -, h⟩ := (MoT.Sk08.join_8_2 hγ hw hw').1 _ _ _ (chord_pair hγ hw hℓ) s ρ hs hρ
  refine ⟨Ω', mΩ', P', addLog (w / γ) ∘ q, r, (addLog_mp hγ hw _).comp hq, hr, ?_⟩
  have h1 := (MoT.GEN.ae_thin hγ hw hw').and (tot_large hγ hw hw')
  rw [← hr.2] at h1
  have h2 := hq.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae ((fwd_chord hγ hw).and hℓ.clock))
  filter_upwards [h, ae_of_ae_map hr.1 h1, h2] with ω' ⟨hI, _, hS⟩ ⟨hr1, hr2⟩ ⟨hc, hcl⟩
  obtain ⟨hT0, hT⟩ := label_pos hcl.1 hs
  obtain ⟨g⟩ := gap_exists hcl.1 hcl.2 hs
  obtain ⟨δ, hδ, hJ⟩ := init_small hI ⟨_, mem_range_self g⟩ fun i hi => (hr1.1 i hi).1
  set c : ℝ := chg γ hWin (QuantumZipper.fwdMapInv (q ω').1.realDriver (Lev.invR (ℓ (q ω').1) s)) (addLog (w / γ) (q ω')).2 ρ with hc'
  refine ⟨c, ?_⟩
  have hb := (tendsto_atTop_add_const_right atTop c tendsto_id).eventually (hr2 δ hδ L)
  filter_upwards [hb] with b hb
  have h3 := contact_eq (γ := γ) hc hT0 hT (fun F x y hF => (hS F x y hF).1) (b + c)
  have h4 := record_small (J := univ) (fun n _ _ => mem_univ n) hb
  rw [restr_univ] at h4
  have h5 : shift (pinIn γ (QuantumZipper.fwdMapInv (q ω').1.realDriver (Lev.invR (ℓ (q ω').1) s)) ρ (addLog (w / γ) (q ω')).2) (b + c) =
      shift (addLog (w / γ) (q ω')).2 b := by
    unfold pinIn
    rw [S11T.shift_shift, ← hc']
    exact congrArg (shift _) (by ring)
  rw [h5] at h3
  exact (congrArg (record γ L) h3).trans ((record_small hJ hb).trans h4.symm)

end MoT.S15A6
