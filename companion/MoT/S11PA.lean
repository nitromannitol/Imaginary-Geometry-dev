import MoT.S03F4
import MoT.S11ZAC
import MoT.S11S4B

/-!
# 11.P1, part A: one half-disk

`hd x r`: the half-disk of radius `r` about the real point `x`. The field near the root `x` is a Borel function (`mv`) of the field on `hd x r`.
`one_cell`: adding a harmonic part, a constant and a smooth function to the mixed field of a larger half-disk gives equivalent laws on `hd x r`,
jointly with everything independent of the mixed field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11P

open MoT.Anc MoT.S03F2 MoT.S03F4

variable {γ x r ρ θ : ℝ}

/-- The half-disk of radius `r` about `x`. -/
abbrev hd (x r : ℝ) : Window := (Cell.half x r).dom

theorem mem_hd {z : ℂ} : z ∈ points (hd x r) ↔ ‖z - x‖ < r ∧ 0 < z.im := by
  rw [← dist_eq_norm]; exact Iff.rfl

theorem hd_le (x r : ℝ) : hd x r ≤ hWin := fun _ hz => hz.2

theorem hd_mono (x : ℝ) (h : r ≤ ρ) : hd x r ≤ hd x ρ := fun _ hz => ⟨Metric.ball_subset_ball h hz.1, hz.2⟩

theorem conf_hd (x r : ℝ) : Conf (fun z : ℂ => z + x) (Anc.ballWin hWin r) (hd x r) where
  diff := (differentiable_id.add_const (x : ℂ)).differentiableOn
  inj := (add_left_injective (x : ℂ)).injOn
  maps z hz := by
    obtain ⟨h1, h2⟩ := S11ZA.mem_ballWin.1 hz
    have h3 : 0 < z.im := h2
    exact mem_hd.2 ⟨by simpa using h1, by simpa using h3⟩

/-- A field on the half-disk about `x`, seen from `x`. -/
def mv (γ x r : ℝ) (k : Fld (hd x r)) : Fld (Anc.ballWin hWin r) := chg γ (Anc.ballWin hWin r) (fun z : ℂ => z + x) k

theorem measurable_mv (γ x r : ℝ) : Measurable (mv γ x r) := measurable_chg γ (conf_hd x r)

theorem near_root (γ x r : ℝ) (h : HField) : near r (atRoot γ x h) = mv γ x r (restrictField (hd x r) h) :=
  (S03S2.rest_chg γ (S11S4.conf_add x) (S11ZG.ballWin_le hWin r) h).trans (S03S2.chg_rest γ (conf_hd x r) (hd_le x r) h).symm

theorem meas_addF {W : Window} (g : Fld W) : Measurable fun h : Fld W => h + g :=
  S03S2.meas_add measurable_id measurable_const

theorem cont_logx (θ x : ℝ) : ContinuousOn (fun z : ℂ => -θ * Real.log ‖z - x‖) (points hWin) := by
  have := (S11S4.cont_log (-θ) (-x) (J := ∅) (by simp)).mono (subset_union_left (s := points hWin))
  simpa [sub_eq_add_neg] using this

/-- The same after the insertion `-θ log|z-x|`. -/
def mvL (γ θ x r : ℝ) (k : Fld (hd x r)) : Fld (Anc.ballWin hWin r) :=
  mv γ x r (k + regular (hd x r) fun z => -θ * Real.log ‖z - x‖)

theorem measurable_mvL (γ θ x r : ℝ) : Measurable (mvL γ θ x r) := (measurable_mv γ x r).comp (meas_addF _)

theorem mvL_eq (k : Fld (hd x r)) :
    mvL γ θ x r k = mv γ x r k + regular (Anc.ballWin hWin r) fun z => -θ * Real.log ‖z‖ := by
  unfold mvL mv
  rw [S03S2.chg_add γ (conf_hd x r) k ((cont_logx θ x).mono (hd_le x r))]
  simp

/-- The added part: harmonic part, constant, smooth function. -/
def addP (x ρ : ℝ) (v : ℂ → ℝ) (k : HField) (c : ℝ) : Fld (hd x ρ) :=
  restrictField (hd x ρ) k + regular (hd x ρ) fun z => c + v z

theorem measurable_addP (x ρ : ℝ) {v : ℂ → ℝ} (hv : Measurable v) (hl : LocallyIntegrableOn v (points (hd x ρ))) :
    Measurable fun q : HField × ℝ => addP x ρ v q.1 q.2 := by
  refine S03S2.meas_add ((Lib.N2_3R.measurable_restrictField (hd_le x ρ)).comp measurable_fst) ?_
  refine S03S2.meas_reg (u := fun (q : HField × ℝ) z => q.2 + v z) (by fun_prop) fun q => ?_
  exact (S03S2.loc_cont continuousOn_const).add hl

theorem reg_v {v : ℂ → ℝ} (hv : (Cell.half x ρ).Reg v) : LocallyIntegrableOn v (points (hd x ρ)) := S03F4.reg_loc (.half x ρ) hv

/-- The field near the root, written with the local field `Z` and the remainder `R`. -/
theorem rep {φ R : HField} {Z : Fld (hd x ρ)} (hr : r ≤ ρ) (hi : restrictField (hd x ρ) φ = Z + restrictField (hd x ρ) R)
    {m v : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin)) (hv : LocallyIntegrableOn v (points (hd x ρ)))
    (hmv : ∀ z ∈ points (hd x ρ), m z = -θ * Real.log ‖z - x‖ + v z) (c : ℝ) :
    near r (atRoot γ x (shift φ c + regular hWin m)) = mvL γ θ x r (restrictField (hd x r) (Z + addP x ρ v R c)) := by
  have hl : LocallyIntegrableOn (fun z : ℂ => -θ * Real.log ‖z - x‖) (points (hd x ρ)) := S03S2.loc_cont ((cont_logx θ x).mono (hd_le x ρ))
  have hc : LocallyIntegrableOn (fun _ : ℂ => c) (points (hd x ρ)) := S03S2.loc_cont continuousOn_const
  have hc' : LocallyIntegrableOn (fun _ : ℂ => c) (points hWin) := S03S2.loc_cont continuousOn_const
  have e1 : restrictField (hd x ρ) (shift φ c + regular hWin m) =
      Z + addP x ρ v R c + regular (hd x ρ) fun z => -θ * Real.log ‖z - x‖ := by
    unfold shift addP
    rw [S03S2.rest_add (hd_le x ρ), S03S2.rest_add (hd_le x ρ), S03S2.rest_reg (hd_le x ρ) hm, S03S2.rest_reg (hd_le x ρ) hc', hi,
      S03S2.reg_congr hmv, S03S2.reg_add hl hv, S03S2.reg_add hc hv]
    abel
  rw [near_root, mvL, ← S03S2.rest_rest (hd_mono x hr) (hd_le x ρ), e1, S03S2.rest_add (hd_mono x hr), S03S2.rest_reg (hd_mono x hr) hl]

/-- **One half-disk.** -/
theorem one_cell (hr : 0 < r) (hrρ : r < ρ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fld (hd x ρ)}
    (hZ : (Cell.half x ρ).IsLocal P Z) {R : Ω → HField} (hR : Measurable R) {β : Type} [MeasurableSpace β] {W : Ω → β} (hW : Measurable W)
    (hi : IndepFun Z (fun ω => (R ω, W ω)) P)
    (hh : ∀ᵐ ω ∂P, ∃ g : ℂ → ℝ, (Cell.half x ρ).Harm g ∧ restrictField (hd x ρ) (R ω) = regular (hd x ρ) g)
    {K : HField → ℝ} (hK : Measurable K) {v : ℂ → ℝ} (hvm : Measurable v) (hv : (Cell.half x ρ).Reg v) :
    Equi (P.map fun ω => (W ω, restrictField (hd x r) (Z ω + addP x ρ v (R ω) (K (R ω)))))
      (P.map fun ω => (W ω, restrictField (hd x r) (Z ω))) := by
  have hZm : Measurable Z := isLocal_measurable hZ
  have hA : Measurable fun k : HField => addP x ρ v k (K k) := (measurable_addP x ρ hvm (reg_v hv)).comp (measurable_id.prodMk hK)
  have hf : Measurable fun q : HField × β => (addP x ρ v q.1 (K q.1), q.2) := (hA.comp measurable_fst).prodMk measurable_snd
  have H := (S03F4.local_equiv_cond (.half x ρ) hr hrρ hZ (H := fun ω => addP x ρ v (R ω) (K (R ω))) (W := W) (hA.comp hR).aemeasurable
    hW.aemeasurable (hi.comp measurable_id hf) (hh.mono fun ω ⟨g, hg, e⟩ => by
      have hg1 : (Cell.half x ρ).Reg g := S03F4.reg_of_contDiffOn (.half x ρ) fun w hw =>
        ((hg.1 w hw.1).1.of_le (by norm_num)).contDiffWithinAt
      have h2 : (Cell.half x ρ).Reg fun z => K (R ω) + v z := (LocallyLipschitz.const (K (R ω))).locallyLipschitzOn.add hv
      refine ⟨fun z => g z + (K (R ω) + v z), hg1.add h2, ?_⟩
      rw [addP, e]
      exact (S03S2.reg_add (S03F4.reg_loc (.half x ρ) hg1) (S03F4.reg_loc (.half x ρ) h2)).symm)).2
  have hr1 : Measurable (restrictField (hd x r) : Fld (hd x ρ) → _) := Lib.N2_3R.measurable_restrictField (hd_mono x hrρ.le)
  have hq : Measurable fun q : (Fld (hd x ρ) × β) × Fld (hd x r) => (q.1.2, q.2) := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have m1 : Measurable fun ω => ((addP x ρ v (R ω) (K (R ω)), W ω), restrictField (hd x r) (Z ω + addP x ρ v (R ω) (K (R ω)))) :=
    ((hA.comp hR).prodMk hW).prodMk (hr1.comp (S03S2.meas_add hZm (hA.comp hR)))
  have m2 : Measurable fun ω => ((addP x ρ v (R ω) (K (R ω)), W ω), restrictField (hd x r) (Z ω)) :=
    ((hA.comp hR).prodMk hW).prodMk (hr1.comp hZm)
  have h3 := S03F4.Equi.map H hq
  have e1 := Measure.map_map (μ := P) hq m1
  have e2 := Measure.map_map (μ := P) hq m2
  show Equi (P.map ((fun q : (Fld (hd x ρ) × β) × Fld (hd x r) => (q.1.2, q.2)) ∘ fun ω =>
    ((addP x ρ v (R ω) (K (R ω)), W ω), restrictField (hd x r) (Z ω + addP x ρ v (R ω) (K (R ω))))))
    (P.map ((fun q : (Fld (hd x ρ) × β) × Fld (hd x r) => (q.1.2, q.2)) ∘ fun ω =>
      ((addP x ρ v (R ω) (K (R ω)), W ω), restrictField (hd x r) (Z ω))))
  rw [← e1, ← e2]
  exact h3

end MoT.S11P
