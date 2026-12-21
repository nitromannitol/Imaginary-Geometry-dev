import IGBlueprint.Lib.N3_2BankPrefix
import InteractingSLE.Spec.Sec7.PocketCoupling
import InteractingSLE.Spec.Sec7.PocketPhaseMeans

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open scoped Classical
open IGBlueprint InteractingSLE Supp9B N5_3 Sec6
open Sec7.Lemma71C Sec7.PocketCoupling Sec7.PocketAdapt

/-- The completed holder is retained in the first history slot,
with the second slot cut at the actual relative capacity stop. -/
def bankRelativeStop {Ω : Type*} (G : (ℚ≥0→ℂ)→Curve) (s : Side) (x : ℝ)
    (L R : Ω→ℝ≥0→ℂ) (q : ℝ≥0) : Fin 2→Ω→ℝ≥0∞ :=
  fun i ω=>if i=0 then ⊤ else if q=0 then 0 else
    bankCutStop G s x q (fun i=>if i=0 then (⊤,pathCoord (L ω)) else (0,0)) (pathCoord (R ω))

def bankRelativePaths {Ω : Type*} (L R : Ω→ℝ≥0→ℂ) : Fin 2→Ω→ℝ≥0→ℂ :=
  fun i=>if i=0 then L else R

/-- All positive relative prefix events, and the deterministic
zero-time event, are read from the stopped physical histories. -/
theorem bank_relative_history_le {Ω : Type*} {mΩ 𝓦 : MeasurableSpace Ω}
    {A : Set Ω} {L R : Ω→ℝ≥0→ℂ} {G : (ℚ≥0→ℂ)→Curve}
    (hG : Measurable G) (hGa : ∀ R : ℝ≥0→ℂ,IsProperCurve R→G (pathCoord R)=completedTrace R ⊤)
    {s : Side} {x : ℝ} (hx : x∈s.ray) {p : Ω→Pocket} {c y : Ω→Curve} {γ : Ω→ℝ→ℂ} (q : ℝ≥0)
    (h𝓦 : 𝓦≤stoppedHistSigma (bankRelativePaths L R) (bankRelativeStop G s x L R q))
    (hA : MeasurableSet[𝓦] A)
    (hGeo : ∀ ω∈A,IsProperCurve (L ω) ∧ IsProperCurve (R ω) ∧
      Sec7.Lemma71I.NoCommonArc (L ω) (R ω) ∧ (c ω).Simple ∧ halfChord (c ω) ∧
      c ω=completedTrace (L ω) ⊤ ∧ y ω=completedTrace (R ω) ⊤ ∧
      N9_8.ispec (c ω) x (p ω) ∧ Pasted (c ω) (y ω) (p ω).side ∧
      SideThin (p ω).side (y ω) ∧ γ ω=(fun u : ℝ=>properParam ((p ω).branch (y ω)) u.toNNReal)) :
    locPrefixSigma 𝓦 A γ q≤stoppedHistSigma (bankRelativePaths L R) (bankRelativeStop G s x L R q) := by
  let τ := bankRelativeStop G s x L R q
  let η := bankRelativePaths L R
  let 𝓗 := stoppedHistSigma η τ
  let Z : Ω→Fin 2→Hist := fun ω i=>histOf (pathCoord (η i ω)) (τ i ω)
  have hZ : Measurable[𝓗] Z := Measurable.of_comap_le le_rfl
  refine sup_le h𝓦 (MeasurableSpace.generateFrom_le ?_)
  rintro _ ⟨r,hr,n,k,rfl⟩
  have hAm : MeasurableSet[𝓗] A := h𝓦 _ hA
  by_cases hr0 : r=0
  · subst r
    have he : A∩prefixEvent γ 0 n k=if (0:ℂ)∈Restart.dyadicSquare n k then A else ∅ := by
      ext ω
      by_cases hω : ω∈A
      · obtain ⟨hL,hR,hNo,hcs,hch,hc,hy,hp,hPaste,hthin,hγ⟩:=hGeo ω hω
        have hfollow := hPaste.2.2.2.1 (p ω) hp.1 rfl
        obtain ⟨hBs,hB0,hB1,hBsub,-⟩ := N6_6Branch.branch_geometry hp.1 hPaste.2.1 hfollow
        have hseg := isSegCurve_of_properParam ⟨hBs,hB0,hB1,hBsub⟩
          (branch_real_time_interior_empty hL hR hNo ⟨hcs,hch⟩ hPaste.2.1 hc hy hp.1 hfollow hthin)
        have hd := actual_branch_isDrivenCurve hL hR hNo ⟨hcs,hch⟩ hPaste.2.1 hc hy hp.1 hfollow hthin
        have hzero : capInv (γ ω) 0=0 := by rw [hγ,←hseg.capClock_zero,hseg.capInv_eq le_rfl]
        have hpos : 0<capLife (γ ω) := by rw [hγ];exact Sec7.PocketPhaseMeans.capLife_pos hd
        have hγ0 : γ ω 0=0 := by rw [hγ];simpa using (properParam_proper ⟨hBs,hB0,hB1,hBsub⟩).2
        simp [prefixEvent,hω,hzero,hpos,hγ0]
      · simp [hω]
    rw [he];split <;> simp_all
  · have hrp : 0<r := bot_lt_iff_ne_bot.2 hr0
    have hqp : 0<q := hrp.trans_le hr
    let Q := Restart.dyadicSquare n k
    let B := bankPrefixSet G s x r Q
    have hB : MeasurableSet B := measurableSet_bankPrefixSet hG s x r Q
    have he : A∩prefixEvent γ r n k=A∩Z ⁻¹' B := by
      ext ω
      by_cases hω : ω∈A
      · obtain ⟨hL,hR,hNo,hcs,hch,hc,hy,hp,hPaste,hthin,hγ⟩:=hGeo ω hω
        have h := actual_bank_prefix_event hGa hL hR hNo ⟨hcs,hch⟩ hc hy hx hp hPaste hthin
          hrp hr (Restart.isCompact_dyadicSquare n k) (Sec7.Lemma71E.nonempty_dyadicSquare n k)
        have hZeq : Z ω=(fun i : Fin 2=>if i=0 then (⊤,pathCoord (L ω)) else
            histOf (pathCoord (R ω)) (bankCutStop G s x q
              (fun i=>if i=0 then (⊤,pathCoord (L ω)) else (0,0)) (pathCoord (R ω)))) := by
          funext i
          fin_cases i
          · simp [Z,η,τ,bankRelativePaths,bankRelativeStop,histOf,show stopCoord (pathCoord (L ω)) ⊤=pathCoord (L ω) from funext fun a=>stopCoord_of_le le_top]
          · simp [Z,η,τ,bankRelativePaths,bankRelativeStop,hqp.ne']
        simp only [mem_inter_iff,hω,true_and,mem_preimage,hZeq,prefixEvent,hγ]
        exact h
      · simp [hω]
    rw [he]
    exact hAm.inter (hB.preimage hZ)

end IGBlueprint.Lib.N3_2
