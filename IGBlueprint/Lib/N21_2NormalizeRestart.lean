import IGBlueprint.Lib.N21_2InwardRest
import IGBlueprint.Lib.N21_2TurnRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N20_1R N21_3

def normalTurn (w : ℝ) := -fracTurn (-w)-w
def normalHeight (p : Seed) (w : ℝ) := -(normalTurn w/(2*π))*p.r

theorem normalTurn_int (w : ℝ) : ∃ k : ℤ,normalTurn w=2*π*k := by
  have h : cis (-fracTurn (-w))=cis w := by
    have h := congrArg Inv.inv (cis_fracTurn' (-w))
    have hc (u : ℝ) : cis (-u)=(cis u)⁻¹ := by unfold cis;rw [Complex.ofReal_neg,neg_mul,Complex.exp_neg]
    rw [← hc,← hc,neg_neg] at h
    exact h
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hh := congrArg Complex.im hk
  norm_num [Complex.mul_re,Complex.mul_im] at hh
  exact ⟨k,by unfold normalTurn;linarith⟩

theorem measurable_normalTurn : Measurable normalTurn := by
  unfold normalTurn fracTurn
  exact ((Complex.measurable_arg.comp (continuous_cis.measurable.comp measurable_neg)).neg).sub measurable_id

theorem measurable_normalHeight (p : Seed) : Measurable (normalHeight p) :=
  ((measurable_normalTurn.div_const _).neg).mul_const _

theorem measurable_turnRadial_eval : Measurable (fun x : ℝ×Radial=>turnRadial x.1 x.2) := by
  have hm := RadTransfer.measurable_obs.comp (measurable_snd : Measurable (Prod.snd : ℝ × Radial → Radial))
  apply measurable_comap_iff.2
  have hcont (c : ℝ) (r : Radial) : (Continuous (turnRadial c r).W ∧ ∀ i,Continuous ((turnRadial c r).V i)) ↔
      (Continuous r.W ∧ ∀ i,Continuous (r.V i)) := by
    constructor
    · intro h
      have he := turnRadial_inverse c r
      refine ⟨?_,?_⟩
      · have hh : Continuous (turnRadial (-c) (turnRadial c r)).W := h.1.add continuous_const
        rwa [he] at hh
      · intro i
        have hh : Continuous ((turnRadial (-c) (turnRadial c r)).V i) := by
          by_cases hi : i=0
          · subst i
            exact (h.2 0).add continuous_const
          · simpa only [turnRadial,Sh,if_neg hi] using h.2 i
        rwa [he] at hh
    · intro h
      refine ⟨h.1.add continuous_const,fun i=>?_⟩
      by_cases hi : i=0
      · subst i
        exact (h.2 0).add continuous_const
      · simpa only [turnRadial,Sh,if_neg hi] using h.2 i
  change Measurable (fun x : ℝ×Radial=>((turnRadial x.1 x.2).W,(turnRadial x.1 x.2).V,(turnRadial x.1 x.2).life,
    decide (Continuous (turnRadial x.1 x.2).W∧∀ i,Continuous ((turnRadial x.1 x.2).V i))))
  simp only [hcont]
  have hV (i : ℕ) (t : ℝ≥0) : Measurable (fun x : ℝ×Radial=>(turnRadial x.1 x.2).V i t) := by
    by_cases hi : i=0
    · subst i
      change Measurable (fun x : ℝ×Radial=>x.2.V 0 t+x.1)
      exact ((RadTransfer.measurable_V 0 t).comp measurable_snd).add measurable_fst
    · simp only [turnRadial,Sh,if_neg hi]
      exact (RadTransfer.measurable_V i t).comp measurable_snd
  exact (Measurable.of_eval fun t=>((RadTransfer.measurable_W t).comp measurable_snd).add measurable_fst).prodMk
    ((Measurable.of_eval fun i=>Measurable.of_eval (hV i)).prodMk hm.snd.snd)

theorem measurable_shift_eval {U : Window} : Measurable (fun x : ℝ×Fld U=>shift x.2 x.1) := by
  apply LQGMetric.measurable_distOn_iff.2
  intro φ
  simp only [shift_apply_window]
  exact ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).add (measurable_fst.mul_const _)

def normalizePair (p : Seed) (x : ℝ×DiskPair) : DiskPair :=
  turnPair (normalTurn x.1) (normalHeight p x.1) x.2

theorem measurable_normalizePair (p : Seed) : Measurable (normalizePair p) :=
  (measurable_turnRadial_eval.comp ((measurable_normalTurn.comp measurable_fst).prodMk measurable_snd.fst)).prodMk
    (measurable_shift_eval.comp ((measurable_normalHeight p |>.comp measurable_fst).prodMk measurable_snd.snd))

theorem normalize_kernel (p : Seed) (hp : p.good) {L : CircleWord→Measure DiskPair}
    (hL : DiskKernels p.q p.b p.C L) {w v : ℝ} (hw : w-v∈Icc 0 (2*π)) :
    (L (CircleWord.reciprocal w v p.ρ)).map (fun x=>normalizePair p (w,x))=
      L (CircleWord.reciprocal (w+normalTurn w) (v+normalTurn w) p.ρ) := by
  obtain ⟨k,hk⟩ := normalTurn_int w
  have hheight : normalHeight p w=-(k:ℝ)*p.r := by unfold normalHeight;rw [hk];field_simp [Real.pi_ne_zero]
  simp only [normalizePair,Prod.fst,Prod.snd]
  rw [hk,hheight]
  exact diskKernel_reciprocal_turn p hp hL hw k

end IGBlueprint.Lib.N21_2
