import IGBlueprint.Lib.N48_2FinSlc
import IGBlueprint.Lib.N48_3FinDefs
import IGBlueprint.Lib.N49_2FinTop
import IGBlueprint.Lib.N30_4FinCap
import IGBlueprint.Lib.N29_9FinCore

/-!
# Node 48.2: the marks in one slice

`bas_std`: the data off the disk are standard. `slice_ae`: a sure property in the slices. `slice_mark`: the law of the surviving field at a mark, in
almost every slice.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N36_2Fin.Fie (bas)
open IGBlueprint.Lib.N48_1Fin (pairG)
open IGBlueprint.Lib.N48_3Fin (JJ)
open IGBlueprint.Lib.N22_1Fin (StdAe)

/-- The data off the disk. -/
abbrev Dat := Walls × Curve × Patch

/-- The disk of the data. -/
def dk (K : ℝ) (b : ℕ) (q : ℕ → ℂ) (i : ℕ) (y : Dat) : Lens := diskAt (dual K) y.1 .right (q b - q i)

/-- The label of the mark `m`. -/
def lm (K : ℝ) (b : ℕ) (q : ℕ → ℂ) (i m : ℕ) (y : Dat) : ℂ := lb (dk K b q i y) (q i) (q m)

/-- The curve up to a label. -/
def Ap (K : ℝ) (G : HGraph) (ℓ : ℂ) (g : HField) : Curve := (pairG K G g).byLabel ℓ

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

theorem dk_bas (b i : ℕ) (h : PlaneField) : dk K b q i (bas (dual K) (q b) q L R i h) = lE K b q L R i h := rfl

theorem aa_ap (b i m : ℕ) (h : PlaneField) : AA K G b q L R i m h = Ap K G (lm K b q i m (bas (dual K) (q b) q L R i h)) (gG K b q L R i h) := rfl

/-- A record in another order. -/
theorem given_perm {Ω X X' Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y] {P : Measure Ω} {f : Ω → X} {g : Ω → Y}
    {κ : X → Measure Y} (e : X ≃ᵐ X') (h : Given P f g κ) : Given P (fun ω => e (f ω)) g fun x => κ (e.symm x) :=
  (N14_4.given_comp_iff e.measurable e.symm.measurable e.symm_apply_apply).2 h

/-- The two orders of the record. -/
def prm : ((Dat × Curve × Patch) × Dt) ≃ᵐ Dat × (Curve × Patch) × Dt := MeasurableEquiv.prodAssoc

/-- The code of a record. -/
def cdr (z : (Curve × Patch) × Dt) : (Curve × N2_3.PCode) × Dt := ((z.1.1, N2_3.pcode z.1.2), z.2)
def ucr (z : (Curve × N2_3.PCode) × Dt) : (Curve × Patch) × Dt := ((z.1.1, N2_3.pdec z.1.2), z.2)

theorem cdr_meas : Measurable cdr :=
  ((measurable_fst.comp measurable_fst).prodMk (N2_3.measurable_pcode.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd
theorem ucr_meas : Measurable ucr :=
  ((measurable_fst.comp measurable_fst).prodMk (N2_3.measurable_pdec.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd
theorem ucr_cdr (z : (Curve × Patch) × Dt) : ucr (cdr z) = z := Prod.ext (Prod.ext rfl (N2_3.pdec_pcode _)) rfl

theorem std_dat {μ : Measure Dat} (h : ∀ᵐ y ∂μ, (∀ n, y.1.1 n ∈ N22_1Fin.Good) ∧ ∀ n, y.1.2 n ∈ N22_1Fin.Good) : StdAe μ := by
  have := N2_3.standardBorelSpace_pcode
  refine ⟨(N28_2Fin.RayStd × N28_2Fin.RayStd) × Curve × N2_3.PCode, inferInstance, inferInstance,
    fun y => ((N28_2Fin.encR y.1.1, N28_2Fin.encR y.1.2), y.2.1, N2_3.pcode y.2.2), fun s => ((N28_2Fin.decR s.1.1, N28_2Fin.decR s.1.2), s.2.1, N2_3.pdec s.2.2), ?_, ?_, ?_⟩
  · exact ((N28_2Fin.measurable_encR.comp (measurable_fst.comp measurable_fst)).prodMk (N28_2Fin.measurable_encR.comp (measurable_snd.comp measurable_fst))).prodMk
      ((measurable_fst.comp measurable_snd).prodMk (N2_3.measurable_pcode.comp (measurable_snd.comp measurable_snd)))
  · exact ((N28_2Fin.measurable_decR.comp (measurable_fst.comp measurable_fst)).prodMk (N28_2Fin.measurable_decR.comp (measurable_snd.comp measurable_fst))).prodMk
      ((measurable_fst.comp measurable_snd).prodMk (N2_3.measurable_pdec.comp (measurable_snd.comp measurable_snd)))
  · exact h.mono fun y hy => Prod.ext (Prod.ext (N28_2Fin.decR_encR hy.1) (N28_2Fin.decR_encR hy.2)) (Prod.ext rfl (N2_3.pdec_pcode _))

namespace Env
variable (E : Env K G F q L R)
include E

theorem bas_std (b i m : ℕ) : StdAe ((PE K b q L R i m).map (bas (dual K) (q b) q L R i)) := by
  have hb : AEMeasurable (bas (dual K) (q b) q L R i) (PE K b q L R i m) := (N36_2Fin.Fie.cell (E.base b) i).1.mono_ac (pe_ac b i m)
  have h1 : MeasurableSet {w : Walls | (∀ n, w.1 n ∈ N22_1Fin.Good) ∧ ∀ n, w.2 n ∈ N22_1Fin.Good} := N40_4Fin.meas_good
  refine std_dat ((ae_map_iff hb (measurable_fst h1)).2 ((pe_ac' b i m).ae_le (E.wal_good i)))

omit E in
theorem _root_.IGBlueprint.Lib.N48_2Fin.pe_std (b i m : ℕ) : StdAe (PE K b q L R i m) := by
  obtain ⟨S, x, y, c, d, h1, h2, h3⟩ := N32_3Fin.std_plaw (dual K)
  exact ⟨S, x, y, c, d, h1, h2, (pe_ac' (K := K) (q := q) (L := L) (R := R) b i m).ae_le h3⟩

/-- The field of the disk on the event of a mark. -/
theorem given_pe (b i m : ℕ) : Given (PE K b q L R i m) (bas (dual K) (q b) q L R i) (gG K b q L R i) fun _ => JJ K := by
  have := E.prob
  have h1 := E.given_gG b i
  obtain ⟨a1, f, hf, hfe⟩ := E.ee_read b i m
  have hac : lawAt (dual K) (q b) q i ≪ plaw (sd (dual K)) := law_ac i
  have h2 := N37_3Kl.given_restrictK h1 (A₀ := {y : Dat | f y.1 = true}) ((hf.comp measurable_fst) (measurableSet_singleton true))
    (E := EE K b q L R i m) ((E.ee_null b i m).mono_ac hac) (by
      filter_upwards [hac.ae_le hfe] with h h3
      show _ ↔ f (wal L R i h) = true
      rw [h3]; simp)
  have e : (lawAt (dual K) (q b) q i).restrict (EE K b q L R i m) = PE K b q L R i m := by
    unfold lawAt PE
    rw [Measure.restrict_restrict_of_subset fun h h1 => h1.1]
  rwa [e] at h2

/-- **A sure property holds in almost every slice.** -/
theorem slice_ae (b i m : ℕ) {p : Dat → HField → Prop} (h : ∀ᵐ h ∂PE K b q L R i m, p (bas (dual K) (q b) q L R i h) (gG K b q L R i h)) :
    ∀ᵐ h ∂PE K b q L R i m, ∀ᵐ g ∂JJ K, p (bas (dual K) (q b) q L R i h) g := by
  have := E.prob
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have h1 := E.given_pe b i m
  exact ae_of_ae_map h1.1 (N40_4Fin.trans_ae h1 (pe_std b i m) (E.bas_std b i m) h)

/-- **The law of the surviving field at a mark, in a slice.** -/
theorem slice_mark (hq : ∀ a, q a ∈ dyadicSeeds ⊤) (b i m : ℕ) : ∃ ρ : Dat × Curve → Dt, Measurable ρ ∧
    (∀ᵐ h ∂PE K b q L R i m, ρ (bas (dual K) (q b) q L R i h, AA K G b q L R i m h) = RR K G b q L R i m h) ∧
    ∀ᵐ h ∂PE K b q L R i m, let y := bas (dual K) (q b) q L R i h; let A := Ap K G (lm K b q i m y)
      Given (JJ K) (fun g => ((A g, (A g).swept g), ρ (y, A g))) (fun g => -(A g).hydroField K g) fun t => kap K t.2 := by
  have := E.prob
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have := N2_3.standardBorelSpace_pcode
  have : MeasurableSpace.CountablyGenerated Patch := N30_4FinCap.countablyGenerated_patch
  have : IsProbabilityMeasure (JJ K) := N7_1F.isProb_word K _
  obtain ⟨-, ρ, hρ, hρe⟩ := E.rr_read hq b i m (E.mark_rr b i m).1
  refine ⟨ρ, hρ, hρe, ?_⟩
  have h1 := E.given_pe b i m
  have h2 := given_perm prm (E.mark_law hq b i m)
  have h3 := slice h1 (pe_std b i m) (E.bas_std b i m) cdr_meas ucr_meas ucr_cdr (a' := id) (b' := id) measurable_id measurable_id (fun _ => rfl)
    (Z₂ := fun y g => ((Ap K G (lm K b q i m y) g, (Ap K G (lm K b q i m y) g).swept g), ρ (y, Ap K G (lm K b q i m y) g)))
    (F₂ := fun y g => -(Ap K G (lm K b q i m y) g).hydroField K g) (κ := fun t => kap K t.2) ((kap_meas K).comp measurable_snd) (fun t => kap_prob K _)
    (RMk.given_congr h2 (hρe.mono fun h h4 => Prod.ext rfl (Prod.ext rfl h4.symm)) (ae_of_all _ fun _ => rfl))
  exact ae_of_ae_map h1.1 h3

end Env
end IGBlueprint.Lib.N48_2Fin
