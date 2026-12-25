import MoT.S11PC
import MoT.Sk11Def

/-!
# 11.P1: the field seen from a point chosen by its length, near `-1` and near that point (text `13-roots.tex` 256 to 277)

A field pinned far away is split into the mixed fields of two disjoint half-disks about `-1` and `u`
and a remainder (3.F2); the pin at `σ` only changes it by a constant which is a function of the remainder. All additions besides the insertions
`α` at `-1` and `γ` at `u` are regular in the half-disks, so 3.F4 removes them, first at `-1` jointly with the other half-disk, then at `u`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11P

open MoT.Anc MoT.S03F2 MoT.S03F4 MoT.Sk11

variable {γ w u ρ : ℝ} {σ : Test hWin}

/-- The two roots, their insertions, and what is left of the mean at each root. -/
def rootA (u : ℝ) (b : Bool) : ℝ := cond b u (-1)
def insA (γ w : ℝ) (b : Bool) : ℝ := cond b γ (alphaS γ w)
def potA (γ : ℝ) (σ : Test hWin) (u : ℝ) (z : ℂ) : ℝ :=
  γ / 2 * (-S03F1.potT S03F1.kerH σ z - S03F1.potT S03F1.kerH σ u + S03F1.pair S03F1.kerH σ σ)
def restA (γ w : ℝ) (σ : Test hWin) (u : ℝ) : Bool → ℂ → ℝ
  | false => fun z => 2 / γ * Real.log ‖z - (0 : ℝ)‖ + -γ * Real.log ‖z - u‖ + potA γ σ u z
  | true => fun z => 2 / γ * Real.log ‖z - (0 : ℝ)‖ + -alphaS γ w * Real.log ‖z - (-1 : ℝ)‖ + potA γ σ u z

/-- The whole mean of the rooted field. -/
def meanR (γ w : ℝ) (σ : Test hWin) (u : ℝ) (z : ℂ) : ℝ := meanS γ w z + γ / 2 * S03F1.pinT S03F1.kerH σ z (u : ℂ)

theorem potA_smooth (γ : ℝ) (σ : Test hWin) (u : ℝ) : ContDiff ℝ 1 (potA γ σ u) :=
  contDiff_const.mul (((potT_smooth σ).neg.sub contDiff_const).add contDiff_const)

theorem meanR_eq (γ w : ℝ) (σ : Test hWin) (u : ℝ) (b : Bool) (z : ℂ) :
    meanR γ w σ u z = -insA γ w b * Real.log ‖z - rootA u b‖ + restA γ w σ u b z := by
  have h1 : star (u : ℂ) = u := Complex.conj_ofReal u
  cases b <;> simp only [meanR, meanS, S03F1.pinT, S03F1.kerH, h1, insA, rootA, restA, potA, Bool.cond_true, Bool.cond_false, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_zero, sub_neg_eq_add, sub_zero] <;> ring

theorem restA_meas (γ w : ℝ) (σ : Test hWin) (u : ℝ) (b : Bool) : Measurable (restA γ w σ u b) := by
  have h := (potA_smooth γ σ u).continuous.measurable
  cases b <;> simp only [restA] <;> fun_prop

theorem restA_reg (hu : 0 < u) (h2 : ρ ≤ 1 / 2) (hρu : ρ ≤ u) (b : Bool) : (Cell.half (rootA u b) ρ).Reg (restA γ w σ u b) := by
  have hp : ∀ x : ℝ, (Cell.half x ρ).Reg (potA γ σ u) := fun x => S03F4.reg_of_contDiffOn (.half x ρ) (potA_smooth γ σ u).contDiffOn
  cases b
  · refine ((reg_log (2 / γ) 0 ?_).add (reg_log (-γ) u ?_)).add (hp _)
    · simp only [rootA, Bool.cond_false]; norm_num; linarith
    · simp only [rootA, Bool.cond_false]; rw [abs_of_neg (by linarith)]; linarith
  · refine ((reg_log (2 / γ) 0 ?_).add (reg_log (-alphaS γ w) (-1) ?_)).add (hp _)
    · simp only [rootA, Bool.cond_true]; rw [sub_zero, abs_of_pos hu]; exact hρu
    · simp only [rootA, Bool.cond_true]; rw [abs_of_pos (by linarith)]; linarith

theorem meanR_loc (γ w : ℝ) (σ : Test hWin) (u : ℝ) : LocallyIntegrableOn (meanR γ w σ u) (points hWin) := by
  have h1 := (S03S2.loc_cont (cont_logx (alphaS γ w) (-1))).add (S03S2.loc_cont ((cont_logx (-(2 / γ)) 0).add (cont_logx γ u)))
  refine (h1.add (S03S2.loc_cont (potA_smooth γ σ u).continuous.continuousOn)).congr (ae_of_all _ fun z => ?_)
  rw [meanR_eq γ w σ u false z]
  simp [insA, rootA, restA]; ring

theorem meanS_loc (γ w : ℝ) : LocallyIntegrableOn (meanS γ w) (points hWin) :=
  (S03S2.loc_cont ((cont_logx (-(2 / γ)) 0).add (cont_logx (alphaS γ w) (-1)))).congr (ae_of_all _ fun z => by simp [meanS]; ring)

theorem rooted_eq (hS : LocallyIntegrableOn (meanS γ w) (points hWin)) (h : HField) :
    rooted γ σ u (h + regular hWin (meanS γ w)) = h + regular hWin (meanR γ w σ u) := by
  have h2 : LocallyIntegrableOn (fun z => γ / 2 * S03F1.pinT S03F1.kerH σ z (u : ℂ)) (points hWin) := by
    refine ((meanR_loc γ w σ u).sub hS).congr (ae_of_all _ fun z => ?_)
    show meanR γ w σ u z - meanS γ w z = _
    unfold meanR; ring
  have e : regular hWin (meanR γ w σ u) = _ := S03S2.reg_add hS h2
  rw [rooted, e, add_assoc]

/-- **11.P1.** -/
theorem local_two : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) {σ : Test hWin} (h0 : ∀ z, 0 ≤ σ z) (h1 : ∫ z, σ z = 1)
    (h4 : tsupport σ ⊆ {z : ℂ | 4 < z.im}) {u : ℝ} (hu : 0 < u),
    ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀,
      ((lawS γ w σ).map fun h => (near r (atRoot γ (-1) (MoT.Sk11.rooted γ σ u h)), near r (atRoot γ u (MoT.Sk11.rooted γ σ u h)))) ≪
        ((modelH (alphaS γ w)).map (near r)).prod ((modelH γ).map (near r)) := by
  intro γ w hγ σ h0 h1 h4 u hu
  set ρ := min (1 / 2) (u / 2) with hρd
  have hρ : 0 < ρ := lt_min (by norm_num) (by linarith)
  have hρ2 : ρ ≤ 1 / 2 := min_le_left _ _
  have hρu : ρ ≤ u := (min_le_right _ _).trans (by linarith)
  refine ⟨ρ / 2, by linarith, fun r hr => ?_⟩
  have hr0 : 0 < r := hr.1
  have hrρ : r < ρ := lt_of_le_of_lt hr.2 (by linarith)
  set C : Bool → Cell := fun b => Cell.half (rootA u b) ρ with hC
  obtain ⟨τ, hτ, hτ0⟩ := S03F2.exists_far .half C
  obtain ⟨hG, hF⟩ := S03S2.free_pinned .half hτ
  set μ := gaussField hWin (S03F1.pinKer S03F1.kerH τ) with hμ
  have hdis : ∀ z, z ∈ points (C false).dom → z ∈ points (C true).dom → False := fun z hz hz' => by
    have a1 : dist z ((-1 : ℝ) : ℂ) < ρ := hz.1
    have a2 : dist z (u : ℂ) < ρ := hz'.1
    have a3 := dist_triangle_left (u : ℂ) ((-1 : ℝ) : ℂ) z
    rw [Complex.dist_of_im_eq (by simp)] at a3
    simp only [Complex.ofReal_re, Real.dist_eq] at a3
    have := le_abs_self (u - -1)
    linarith
  obtain ⟨Z, R, H⟩ := S03F2.split .half hτ hG C (fun _ => rfl) (fun i j hij => disjoint_left.2 fun z hz hz' => by
    cases i <;> cases j
    · exact hij rfl
    · exact hdis z hz hz'
    · exact hdis z hz' hz
    · exact hij rfl) hτ0
  have hZ : ∀ b, Measurable (Z b) := fun b => isLocal_measurable (H.loc b)
  set K : HField → ℝ := fun k => -(k σ) with hK
  have hKm : Measurable K := (S03F1.measurable_eval σ).neg
  set v := restA γ w σ u with hv
  have hvr : ∀ b, (Cell.half (rootA u b) ρ).Reg (v b) := restA_reg hu hρ2 hρu
  have hvm : ∀ b, Measurable (v b) := restA_meas γ w σ u
  have hrest : ∀ b, Measurable (restrictField (hd (rootA u b) r) : Fld (hd (rootA u b) ρ) → _) := fun b =>
    Lib.N2_3R.measurable_restrictField (hd_mono _ hrρ.le)
  -- the shifted local field as a function of `(R, Z b)`
  set B : ∀ b, HField × Fld (hd (rootA u b) ρ) → Fld (hd (rootA u b) r) := fun b q =>
    restrictField (hd (rootA u b) r) (q.2 + addP (rootA u b) ρ (v b) q.1 (K q.1)) with hB
  have hBm : ∀ b, Measurable (B b) := fun b => (hrest b).comp (S03S2.meas_add measurable_snd
    ((measurable_addP _ ρ (hvm b) (reg_v (hvr b))).comp (measurable_fst.prodMk (hKm.comp measurable_fst))))
  set X : ∀ b, HField → Fld (hd (rootA u b) r) := fun b h => B b (R h, Z b h) with hX
  set Y : ∀ b, HField → Fld (hd (rootA u b) r) := fun b h => restrictField (hd (rootA u b) r) (Z b h) with hY
  have hXm : ∀ b, Measurable (X b) := fun b => (hBm b).comp (H.meas.prodMk (hZ b))
  have hYm : ∀ b, Measurable (Y b) := fun b => (hrest b).comp (hZ b)
  set T : ∀ b, Fld (hd (rootA u b) r) → Fld (Anc.ballWin hWin r) := fun b => mvL γ (insA γ w b) (rootA u b) r with hT
  have hTm : ∀ b, Measurable (T b) := fun b => measurable_mvL _ _ _ _
  -- independence
  have hZZ : IndepFun (Z false) (Z true) μ := H.indep.indepFun (by decide)
  have hZR : IndepFun (fun h => (Z false h, Z true h)) R μ :=
    H.rest.comp ((measurable_pi_apply false).prodMk (measurable_pi_apply true)) measurable_id
  have hi0 : IndepFun (Z false) (fun h => (R h, Z true h)) μ := indep_shuffle (hZ false) (hZ true) H.meas hZZ hZR
  have hi1 : IndepFun (Z false) (fun h => (R h, X true h)) μ := hi0.comp measurable_id (measurable_fst.prodMk (hBm true))
  -- 3.F4 at `-1`, jointly with the other half-disk, and at `u`
  have E0 : Equi (μ.map fun h => (X true h, X false h)) (μ.map fun h => (X true h, Y false h)) :=
    one_cell hr0 hrρ (H.loc false) H.meas (hXm true) hi1 (H.harm false) hKm (hvm false) (hvr false)
  have E1 : Equi (μ.map fun h => ((), X true h)) (μ.map fun h => ((), Y true h)) :=
    one_cell (β := Unit) hr0 hrρ (H.loc true) H.meas measurable_const (indep_one H true) (H.harm true) hKm (hvm true) (hvr true)
  have E1' : μ.map (X true) ≪ μ.map (Y true) := by
    have := E1.1.map (measurable_snd (α := Unit) (β := Fld (hd (rootA u true) r)))
    rwa [Measure.map_map measurable_snd (measurable_const.prodMk (hXm true)),
      Measure.map_map measurable_snd (measurable_const.prodMk (hYm true))] at this
  have hi2 : IndepFun (X true) (Y false) μ := (hi1.comp (hrest false) measurable_snd).symm
  have e2 : (μ.map fun h => (X true h, Y false h)) = (μ.map (X true)).prod (μ.map (Y false)) :=
    (indepFun_iff_map_prod_eq_prod_map_map (hXm true).aemeasurable (hYm false).aemeasurable).1 hi2
  have A1 : (μ.map fun h => (X true h, X false h)) ≪ (μ.map (Y true)).prod (μ.map (Y false)) :=
    (e2 ▸ E0.1).trans (E1'.prod .rfl)
  have hFm : Measurable fun q : Fld (hd (rootA u true) r) × Fld (hd (rootA u false) r) => (T false q.2, T true q.1) :=
    ((hTm false).comp measurable_snd).prodMk ((hTm true).comp measurable_fst)
  have A2 := A1.map hFm
  rw [Measure.map_map hFm ((hXm true).prodMk (hXm false))] at A2
  have e3 : ((μ.map (Y true)).prod (μ.map (Y false))).map (fun q => (T false q.2, T true q.1)) =
      ((μ.map (Y false)).map (T false)).prod ((μ.map (Y true)).map (T true)) := by
    rw [Measure.map_prod_map _ _ (hTm false) (hTm true), ← Measure.prod_swap, Measure.map_map hFm measurable_swap]
    rfl
  rw [e3, Measure.map_map (hTm false) (hYm false), Measure.map_map (hTm true) (hYm true)] at A2
  have M : ∀ b, μ.map (T b ∘ Y b) ≪ (modelH (insA γ w b)).map (near r) := fun b =>
    (cell_model (γ := γ) (θ := insA γ w b) hF h1 h4 hr0 hrρ hρ2 H b).1
  refine Measure.AbsolutelyContinuous.trans (Measure.absolutelyContinuous_of_eq ?_) (A2.trans ((M false).prod (M true)))
  -- the law of the rooted field on the space of the splitting
  have hS : LocallyIntegrableOn (meanS γ w) (points hWin) := meanS_loc γ w
  have hP := S03F1.free_pin_smooth .half σ h1 hF
  have hn := S11ZG.measurable_near (U := hWin) r
  have hrt : ∀ x, Measurable fun h : HField => near r (atRoot γ x (rooted γ σ u h)) := fun x =>
    hn.comp ((measurable_chg γ (S11S4.conf_add x)).comp (meas_addF _))
  have hpm := (hrt (-1)).prodMk (hrt u)
  rw [lawS, ← hP.map_eq, Measure.map_map hpm (meas_addF _), AEMeasurable.map_map_of_aemeasurable (hpm.comp (meas_addF _)).aemeasurable hP.meas]
  refine Measure.map_congr ?_
  filter_upwards [H.outside, H.inside false, H.inside true] with h ho hi hi'
  have hs : h σ = R h σ := ho σ fun i => far_cell hρ2 (h4.trans fun z hz => show 1 ≤ z.im from by
    have : 4 < z.im := hz
    linarith)
  have key : ∀ b, restrictField (hd (rootA u b) ρ) h = Z b h + restrictField (hd (rootA u b) ρ) (R h) →
      near r (atRoot γ (rootA u b) (rooted γ σ u (shift h (-(h σ)) + regular hWin (meanS γ w)))) = T b (X b h) := fun b hb => by
    rw [rooted_eq hS, hs]
    exact rep hrρ.le hb (meanR_loc γ w σ u) (reg_v (hvr b)) (fun z _ => meanR_eq γ w σ u b z) _
  exact Prod.ext (key false hi) (key true hi')

end MoT.S11P
