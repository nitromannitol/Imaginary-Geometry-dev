import IGBlueprint.Lib.Stm27_6
import IGBlueprint.Lib.N43_3Fin
import IGBlueprint.Lib.N43_5FinArM
import IGBlueprint.Lib.N43_5FinDefs
import IGBlueprint.Lib.N43_5FinArT
import IGBlueprint.Lib.N7_4FinMK

/-!
# Node 43.5: the second stage of an arm, its data

The ray of the positive colour is read as a code `cod h`; the slit chart, the outgoing word and the event of a wrong landing are
functions of the code. `ae_facts`: what is known of the slit on this event. `exists_rep`: measurable versions of the stage, of the
word, of the hitting time and of the field in the slit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR measurable_encR measurable_decR decR_encR)

/-- The code of the ray of the positive colour. -/
def cod (K : ℝ) (w : Word) (z : ℂ) (h : HField) : RayStd := encR (Rst.ray K w z h)
/-- The slit chart of a code. -/
def lS (z : ℂ) (s : RayStd) : ArmSlit := Rst.slitOf z (decR s)
/-- The landing point. -/
def yS (z : ℂ) (s : RayStd) : ℝ := (value (Ray.limitPath hWin z (decR s)).finish).re
/-- The codes with a wrong landing. -/
def ES (w : Word) (z : ℂ) : Set RayStd := {s | 0 < yS z s ∧ w.cum .right (yS z s) < 0}
/-- The chart. -/
def US (z : ℂ) (s : RayStd) : ℂ → ℂ := Rst.cmp (lS z s)
/-- The summand. -/
def mS (K : ℝ) (z : ℂ) (s : RayStd) : ℂ → ℝ := Rst.add (lS z s) (dual K)
/-- The outgoing word. -/
def vS (K : ℝ) (w : Word) (z : ℂ) (s : RayStd) : Word := Rst.wordOf K w z (decR s)
/-- The first hit of the matching shore, or the time `t`. -/
def TS (z : ℂ) (t : ℝ≥0∞) (s : RayStd) : Stage → ℝ≥0∞ := fun a => min t (hitT (lS z s).q a)
/-- What the first arc leaves open. -/
def BS (z : ℂ) (s : RayStd) : Set ℂ := off (Ray.limitPath hWin z (decR s))
/-- The stage in the slit. -/
def stS (K : ℝ) (w : Word) (z : ℂ) : HField → Stage := stgF (dual K) (cod K w z) (US z) (mS K z) (vS K w z)

theorem ownT_TS (z : ℂ) (t : ℝ≥0∞) (s : RayStd) : N42_1Fin.OwnT (TS z t s) := ownT_min (ownT_hit _) t

variable {K : ℝ} {w : Word} {z : ℂ}

theorem mea_cod (hK : 8 ≤ K) (hz : z ∈ H) : Measurable (cod K w z) := measurable_encR.comp (mea_incoming (w := w) hK hz .left)

/-- What is known at a field `h`. -/
structure Facts (K : ℝ) (w : Word) (z : ℂ) (h : HField) : Prop where
  dec : decR (cod K w z h) = Rst.ray K w z h
  run : Rst.Run z (Rst.ray K w z h) (inp K w z h).first (inp K w z h).x
  arc : cod K w z h ∈ ES w z → Arc (inp K w z h)
  sec : cod K w z h ∈ ES w z → Second (inp K w z h) ∅

namespace Facts

variable {h : HField} (f : Facts K w z h)
include f

theorem slit : lS z (cod K w z h) = (inp K w z h).slit := by unfold lS; rw [f.dec]; rfl
theorem wrong : cod K w z h ∈ ES w z ↔ Wrong (inp K w z h) := by
  show (0 < yS z _ ∧ w.cum .right (yS z _) < 0) ↔ _
  unfold yS; rw [f.dec]; rfl
theorem word : vS K w z (cod K w z h) = (inp K w z h).slit.word (inp K w z h) := by unfold vS; rw [f.dec]; rfl
theorem dom : BS z (cod K w z h) = off (inp K w z h).first := by unfold BS; rw [f.dec]; rfl
theorem conf (hE : cod K w z h ∈ ES w z) : N42_1Fin.Conf (US z (cod K w z h)) ∧ US z (cod K w z h) '' H = off (inp K w z h).first := by
  unfold US; rw [f.slit]; exact Rst.conf_cmp (f.arc hE) (f.sec hE).valid
theorem cont (hE : cod K w z h ∈ ES w z) : ContinuousOn (mS K z (cod K w z h)) H := by
  unfold mS; rw [f.slit]; exact Rst.add_cont (f.sec hE).valid _
theorem ready (hE : cod K w z h ∈ ES w z) : (vS K w z (cod K w z h)).ready := by rw [f.word]; exact (f.sec hE).ready
theorem field (hE : cod K w z h ∈ ES w z) :
    pullAdd hWin (US z (cod K w z h)) (mS K z (cod K w z h)) h = (inp K w z h).slit.actual (inp K w z h) := by
  rw [Rst.actual_eq (f.arc hE) (f.sec hE).valid]; unfold US mS; rw [f.slit]; rfl
theorem stage (hE : cod K w z h ∈ ES w z) : stS K w z h = (inp K w z h).slit.stage (inp K w z h) := by
  show sampleStage (dual K, vS K w z _, pullAdd hWin _ _ h) = sampleStage _
  rw [f.field hE, f.word]; rfl

end Facts

/-- **The facts hold almost surely.** -/
theorem ae_facts (h25 : R25.Repaired25_6) (h27 : IGBlueprint.Lib.Stm.n27_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) :
    ∀ᵐ h ∂(w.unsigned K).law, Facts K w z h := by
  have hk := dual_flowing hK
  have hb := steps_valid K w
  have hR : RestartStep := restartStep_of h25 (gapStep h27) Rst.valueStep
  filter_upwards [(N43_2Fin.ae_rg_half (θ := Side.θ .left) hk.1 hb hz).mono fun h hh => decR_encR fun n => (hh.adm n).good,
    Rst.ae_arc (vertexStep h25) hK hw hz, positiveStep h25 hR K w z ∅ hK hw hz] with h h1 h2 h3
  have h1' : decR (cod K w z h) = Rst.ray K w z h := h1
  have hw' : cod K w z h ∈ ES w z → Wrong (inp K w z h) := fun h4 => by
    have h5 : 0 < yS z (cod K w z h) ∧ w.cum .right (yS z (cod K w z h)) < 0 := h4
    unfold yS at h5; rw [h1'] at h5; exact h5
  exact ⟨h1', h2.1, fun h4 => h2.2 (hw' h4), fun h4 => h3 (hw' h4)⟩

theorem null_ES (hK : 8 ≤ K) (hz : z ∈ H) (hf : ∀ᵐ h ∂(w.unsigned K).law, Facts K w z h) :
    NullMeasurableSet {h | cod K w z h ∈ ES w z} (w.unsigned K).law := by
  refine (N43_3Fin.null_wrong hK w hz).congr ?_
  filter_upwards [hf] with h f
  exact propext f.wrong.symm

/-- **Measurable versions** of the stage, the word, the hitting time and the field. -/
structure Rep (K : ℝ) (w : Word) (z : ℂ) (Y : HField → Stage) (V : HField → Word) (τ : HField → ℝ≥0∞) (G : HField → HField) :
    Prop where
  mY : Measurable Y
  mV : Measurable V
  mτ : Measurable τ
  mG : Measurable G
  eq : ∀ᵐ h ∂(w.unsigned K).law, cod K w z h ∈ ES w z → Y h = stS K w z h ∧ V h = vS K w z (cod K w z h) ∧
    τ h = hitT (lS z (cod K w z h)).q (stS K w z h) ∧ G h = pullAdd hWin (US z (cod K w z h)) (mS K z (cod K w z h)) h

theorem exists_rep (h25 : R25.Repaired25_6) (h27 : IGBlueprint.Lib.Stm.n27_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) :
    ∃ Y V τ G, Rep K w z Y V τ G := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hk := dual_flowing hK
  have hb := steps_valid K w
  have hprob : IsProbabilityMeasure (w.unsigned K).law := N43_2Fin.isProb_law hk.1 hb
  have hF := ae_facts h25 h27 hK hw hz
  have hE := N43_3Fin.null_wrong hK w hz
  obtain ⟨W, T, hG, hWT⟩ := restartStep_of h25 (gapStep h27) Rst.valueStep K w z hK hw hz
  have hF' : ∀ᵐ h ∂(w.unsigned K).law.restrict {h | Wrong (inp K w z h)}, Facts K w z h ∧ cod K w z h ∈ ES w z := by
    filter_upwards [ae_restrict_of_ae hF, ae_restrict_mem₀ hE] with h a b using ⟨a, a.wrong.2 b⟩
  have hfst := (aem_initial (w := w) hK hz .left).mono_measure (Measure.restrict_le_self (s := {h | Wrong (inp K w z h)}))
  have key : ∀ (a : HField → ArmInput), (∀ h, a h = inp K w z h) → ∀ Q : Measure HField,
      Q = (w.unsigned K).law.restrict {h | Wrong (inp K w z h)} →
      ∃ (Y : HField → Stage) (V : HField → Word) (τ : HField → ℝ≥0∞) (G : HField → HField), Measurable Y ∧ Measurable V ∧ Measurable τ ∧
        Measurable G ∧ ∀ᵐ h ∂Q, Y h = (a h).slit.stage (a h) ∧ V h = (a h).slit.word (a h) ∧
          τ h = hitT (a h).slit.q ((a h).slit.stage (a h)) ∧ G h = (a h).slit.actual (a h) := by
    intro a ha Q hQ
    have hfin : IsFiniteMeasure Q := by rw [hQ]; infer_instance
    have e1 : ∀ h, (a h).K = K := fun h => by rw [ha]; rfl
    have e2 : ∀ h, (a h).w = w := fun h => by rw [ha]; rfl
    have e3 : ∀ h, (a h).z = z := fun h => by rw [ha]; rfl
    have hsec : ∀ᵐ h ∂Q, Arc (a h) ∧ Second (a h) ∅ ∧ decR (encR (Rst.ray K w z h)) = Rst.ray K w z h := by
      rw [hQ]; exact hF'.mono fun h hh => by rw [ha]; exact ⟨hh.1.arc hh.2, hh.1.sec hh.2, hh.1.dec⟩
    have hfst' : AEMeasurable (fun h => (a h).first) Q := by
      rw [hQ]; exact hfst.congr (ae_of_all _ fun h => by show _ = (a h).first; rw [ha]; rfl)
    have hA : ∀ᵐ h ∂Q, Arc (a h) ∧ (a h).slit.valid (a h) := hsec.mono fun h hh => ⟨hh.1, hh.2.1.valid⟩
    have hword : AEMeasurable (fun h => (a h).slit.word (a h)) Q :=
      aem_slitWord (l := fun h => (a h).slit) (inp K w z 0) e1 e2 e3 hfst' hA (hsec.mono fun _ h => h.2.1.steps)
    obtain ⟨L, hL, hag⟩ := exists_nice (l := fun h => (a h).slit) e3 hfst' hA
    have hst := aem_slitStage (Q := Q) (a := a) (l := fun h => (a h).slit) hk.1 (fun h => by
        show dual (a h).K = _; rw [e1]) (hQ ▸ hG) hword (hsec.mono fun _ h => h.2.2) (hsec.mono fun _ h => h.2.1.ready) (by
      rw [hQ]
      refine hWT.mono fun h hh => ⟨?_, ?_⟩
      · rw [ha]; exact hh.2
      · rw [ha]; exact congrArg (fun l : ArmSlit => l.actual (inp K w z h)) hh.1)
    obtain ⟨Z, hZ, hZe⟩ := exists_stop hst.1.measurable_mk (mea_q hL.o)
    have hact : AEMeasurable (fun h => (a h).slit.actual (a h)) Q := by
      have h1 := hG.2.1
      rw [hQ]
      refine h1.congr (hWT.mono fun h hh => ?_)
      show _ = (a h).slit.actual (a h)
      rw [ha]; exact congrArg (fun l : ArmSlit => l.actual (inp K w z h)) hh.1
    refine ⟨hst.1.mk _, hword.mk _, fun h => (Z h).life, hact.mk _, hst.1.measurable_mk, hword.measurable_mk,
      PathMeasurable.measurable_life.comp hZ, hact.measurable_mk, ?_⟩
    filter_upwards [hst.1.ae_eq_mk, hst.2, hword.ae_eq_mk, hact.ae_eq_mk, hag, hsec] with h a1 a2 a3 a4 a5 a6
    refine ⟨a1.symm, a3.symm, ?_, a4.symm⟩
    have h7 := a6.2.1.least
    have h8 := hZe h (a1 ▸ a2) ((a h).slit.hit (a h)) (by rw [← a1, ← a5.q]; exact h7)
    rw [h8, hitT_eq a2.2.1.1 h7]
    rfl
  obtain ⟨Y, V, τ, G, h1, h2, h3, h4, h5⟩ := key (inp K w z) (fun _ => rfl) _ rfl
  refine ⟨Y, V, τ, G, h1, h2, h3, h4, ?_⟩
  filter_upwards [(ae_restrict_iff'₀ hE).1 h5, hF] with h a1 f hh
  obtain ⟨b1, b2, b3, b4⟩ := a1 (f.wrong.1 hh)
  rw [f.stage hh, f.word, f.slit, f.field hh]
  exact ⟨b1, b2, b3, b4⟩

end IGBlueprint.Lib.N43_5Fin
