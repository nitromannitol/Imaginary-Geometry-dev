import IGBlueprint.Lib.N62_6FinWst
import IGBlueprint.Lib.N62_6FinHel

/-!
# Node 62.6: the kernel and the stages for one index

`WSt`: the stage of the root `v` for one index. `west_kernel`: the kernel of the index `i`, the held stages, and the events, almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf ext)

variable {k θ φ l : ℝ} {d : Steps} {z : ℂ} {G : Set HField} {ρ : HField → Rec} {p : Side → Rec → ℝ} {x : Rec → ℝ} {t : ℚ → Rec → ℝ} {Z : HField → HField}
  {Φ : Curve × ℂ → ℂ} {T : Rec × ℝ → ℝ} {i : Idx} {U : Set (Word × (Curve × HField))} {E : Set (Word × (Stage × HField))} {d₀ : ℕ → ℂ} {f : Rec → ℕ → ℝ} {e : Rec → ℝ}

/-- The probes of the stage: the places of the points `f` in the frame. -/
def wpr (p : Side → Rec → ℝ) (T : Rec × ℝ → ℝ) (f : Rec → ℕ → ℝ) (v : ℝ) (r : Rec) (n : ℕ) : ℝ := (p .left r - T (r, f r n))⁻¹ - xi p T v r

theorem meas_wpr (hp : ∀ s, Measurable (p s)) (hT : Measurable T) (hf : Measurable f) (v : ℝ) : Measurable (wpr p T f v) :=
  measurable_pi_iff.2 fun n => (((hp .left).sub (hT.comp (measurable_id.prodMk ((measurable_pi_apply n).comp hf)))).inv).sub (meas_xi hp hT v)

/-- The stage of the root `v`. -/
def WSt (k φ l c₀ : ℝ) (ρ : HField → Rec) (p : Side → Rec → ℝ) (T : Rec × ℝ → ℝ) (f : Rec → ℕ → ℝ) (e : Rec → ℝ) (v : ℝ) (q : HField × HField) : HeldStage :=
  heldAt k e (wrd k φ l c₀ p T v) (wpr p T f v) (fldU k φ p T v) (ρ q.1, q.2)

/-- **The kernel of one index.** -/
theorem west_kernel (hk : flowing k) (hR : Read k θ d z G ρ p x t Z) (hd : d.valid) (hΦm : Measurable Φ)
    (hΦ : ∀ (A : Curve) (z : ℂ) (x p : ℝ) (e : Side → ℝ), Slit A z x e p → ∀ w : ℂ, 0 ≤ w.im → Φ (A, w) = hf A w) (hU : Marked k U) (hd₀ : denseList hWin d₀)
    (hEc : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (w, p) ∈ E) (hTm : Measurable T) (hT : Inv G ρ p x T) (hfm : Measurable f) (he : MeasurableEmbedding e)
    (hl : l = wallH k θ i.1 .left + period k) (h1 : l + φ * chi k < lam k) (h2 : |d.value i.2.1 + φ * chi k| < lam k) (hEnv : ∀ᵐ h ∂d.law, Env k θ φ d z E U d₀ i h) :
    ∃ K : Kernel HField HField, IsMarkovKernel K ∧ (∀ v : ℚ, heldLaw k (d.law ⊗ₘ K) (WSt k φ l (d.value i.2.1) ρ p T f e v)) ∧
      ∀ᵐ h ∂d.law, h ∈ Gam d Φ G ρ p x .left i → ∀ᵐ g ∂K h, restrictField (capW (i.2.2.2/2)) g = cFld k θ p .left (i.2.2.2/2) (ρ h, Z h) ∧
        (h, g) ∈ Runs Φ k φ l (d.value i.2.1) ρ p x T (fun v => d.line k v φ) i ∧ (h, g) ∈ Lies k φ l (d.value i.2.1) ρ p x T ∧
          ∀ v : ℚ, (h, g) ∈ Mks k φ l (d.value i.2.1) U ρ p T v := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hsb' : StandardBorelSpace (Fld (capW (i.2.2.2/2))) := LQGMetric.standardBorelSpace_distOn _
  have hne : Nonempty HField := ⟨0⟩
  have hP := N42_1Fin.prob_law hk hd
  obtain ⟨K, k1, k2, k3, k4⟩ := corner_ext hk hR hd hΦm hΦ .left i
  have hPν : IsProbabilityMeasure (cLaw k θ d .left i) := N42_1Fin.prob_law hk (cdat_valid _ _ _)
  have hready : ∀ (v : ℚ) (r : Rec), (wrd k φ l (d.value i.2.1) p T v r).ready := fun v r => by
    have h0 : 0 < xi p T v r := xi_pos _ _
    exact N5_2.ready_of_legal (two_legal hk.1 h1 (fun _ => (abs_lt.1 h2).2) (fun h => absurd h (not_lt.2 h0.le)) (abs_lt.1 h2).1)
  refine ⟨K, k1, fun v => ?_, ?_⟩
  · exact held_of_ac hk (hR.mr.comp measurable_fst) measurable_snd k2 he (meas_wrd hR.mp hTm v) (hready v) (meas_wpr hR.mp hTm hfm v) (meas_fldU hR.mp hTm v)
      (fldU_law hk hl v)
  · have hLm : ∀ v : ℚ, Measurable (d.line k v φ) := fun v => by
      have h3 : Measurable (fun h => (chd d k v φ h).map (translate ((v:ℝ):ℂ))) := (N27_5Fin.measurable_tr ((v:ℝ):ℂ)).comp (meas_chd hk)
      exact (funext fun h => line_chd d k v φ h : d.line k v φ = _) ▸ h3
    have hmE : MeasurableSet (Runs Φ k φ l (d.value i.2.1) ρ p x T (fun v => d.line k v φ) i ∩ (Lies k φ l (d.value i.2.1) ρ p x T ∩ ⋂ v : ℚ, Mks k φ l (d.value i.2.1) U ρ p T v)) :=
      (meas_runs hΦm hR.mr hR.mp hR.mx hTm hLm i).inter ((meas_lies hR.mr hR.mp hR.mx hTm).inter (.iInter fun v => meas_mks hU hR.mr hR.mp hTm v))
    have hGm : MeasurableSet (Gam d Φ G ρ p x .left i) := hR.ev.inter (hR.mr (meas_loc hΦm hR.mp hR.mx .left i))
    have hW1 : ∀ᵐ w ∂d.law ⊗ₘ K, w.1 ∈ Gam d Φ G ρ p x .left i → restrictField (capW (i.2.2.2/2)) w.2 = cFld k θ p .left (i.2.2.2/2) (ρ w.1, Z w.1) := by
      refine Measure.ae_compProd_of_ae_ae ?_ ?_
      · refine (measurable_fst hGm).imp ?_
        exact measurableSet_eq_fun ((meas_near _).comp measurable_snd) ((meas_cFld hR.mp .left _).comp ((hR.mr.prodMk hR.mZ).comp measurable_fst))
      · filter_upwards [k3] with h hh
        by_cases h1 : h ∈ Gam d Φ G ρ p x .left i
        · exact (hh h1).mono fun g hg _ => hg
        · exact Eventually.of_forall fun g h2 => absurd h2 h1
    have hW2 : ∀ᵐ w ∂d.law ⊗ₘ K, Env k θ φ d z E U d₀ i w.1 :=
      ae_of_ae_map measurable_fst.aemeasurable (by rw [show (d.law ⊗ₘ K).map Prod.fst = d.law from Measure.fst_compProd _ _]; exact hEnv)
    have a2 := k4 (Wok k θ φ d z E U d₀ Φ G ρ p x Z i) _ hmE.nullMeasurableSet (hW2.and hW1) fun r => by
      filter_upwards [fib_runs hk hR hU hd₀ hEc hΦ hT hl h1 h2 r, fib_lies hk hR hT hl h1 h2 r, ae_all_iff.2 fun v : ℚ => fib_marks (p := p) (T := T) (ρ := ρ) hk hU hl h1 h2 v r]
        with g g1 g2 g3 h hh he hW
      exact ⟨g1 h hh he hW, g2 h hh.1 he, mem_iInter.2 fun v => g3 v h he⟩
    filter_upwards [Measure.ae_ae_of_ae_compProd (hW1.and a2)] with h hh hG
    filter_upwards [hh] with g hg
    have h4 := hg.2 hG
    exact ⟨hg.1 hG, h4.1, h4.2.1, mem_iInter.1 h4.2.2⟩

end IGBlueprint.Lib.N62_6Fin
