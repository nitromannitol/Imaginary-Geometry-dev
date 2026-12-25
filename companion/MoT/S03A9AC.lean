import MoT.S03A9AA
import MoT.S03A9AB
import MoT.S03S2C

/-!
# A9a, part C: a mass functional of the zero boundary field with all negative moments

`neg_of_low`: `F` is a functional of the field on the disk `B = B_r(z)`; `B_s(ζ₀)`, `B_s(ζ₁)` are two disjoint disks in `B`. If
`F(Z) ≥ c e^{-λ sup|g|} F(Z_i ∘ ψ_i)` whenever `Z = Z_i + g` on `B_s(ζ_i)`, with `ψ_i` the similarity of `B` onto `B_s(ζ_i)`, then
`E F(Z)^{-p} < ∞` for all `p > 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric
open InteractingSLE.GFF (IsMarkovDecomposition IsHarmRep restrictDist)
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A9A

open MoT.Anc

/-- The similarity which carries `B_r(z)` onto `B_s(ζ)`. -/
def sim (z ζ : ℂ) (r s : ℝ) (w : ℂ) : ℂ := ζ + ((s / r : ℝ) : ℂ) * (w - z)

theorem sim_norm {z ζ : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (w : ℂ) : ‖sim z ζ r s w - ζ‖ = s / r * ‖w - z‖ := by
  unfold sim
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem sim_mem {z ζ : ℂ} {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (w : ℂ) :
    sim z ζ r s w ∈ Metric.ball ζ (s * t) ↔ w ∈ Metric.ball z (r * t) := by
  rw [mem_ball_iff_norm, mem_ball_iff_norm, sim_norm hr hs, div_mul_eq_mul_div, div_lt_iff₀ hr, mul_assoc, mul_lt_mul_iff_right₀ hs, mul_comm t r]

theorem sim_surj {z ζ : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (w : ℂ) : sim z ζ r s (sim ζ z s r w) = w := by
  unfold sim
  have h1 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h2 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  push_cast
  field_simp
  ring

theorem sim_image {z ζ : ℂ} {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) : sim z ζ r s '' Metric.ball z (r * t) = Metric.ball ζ (s * t) := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩; exact (sim_mem hr hs v).2 hv
  · intro hw
    exact ⟨sim ζ z s r w, (sim_mem hs hr w).2 hw, sim_surj hr hs w⟩

theorem sim_deriv (z ζ : ℂ) (r s : ℝ) (w : ℂ) : HasDerivAt (sim z ζ r s) ((s / r : ℝ) : ℂ) w := by
  unfold sim
  simpa using (((hasDerivAt_id w).sub_const z).const_mul ((s / r : ℝ) : ℂ)).const_add ζ

theorem sim_conf {z ζ : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : Conf (sim z ζ r s) (ballW z r) (ballW ζ s) := by
  refine ⟨fun w _ => (sim_deriv z ζ r s w).differentiableAt.differentiableWithinAt, fun a _ b _ h => ?_, fun w hw => ?_⟩
  · have h1 := congrArg (sim ζ z s r) h
    rwa [sim_surj hs hr, sim_surj hs hr] at h1
  · have := (sim_mem (ζ := ζ) (t := 1) hr hs w).2 (by rw [mul_one]; exact hw)
    rwa [mul_one] at this

theorem sim_onto {z ζ : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    sim z ζ r s '' points (ballW z r) = points (ballW ζ s) := by
  have := sim_image (z := z) (ζ := ζ) (t := 1) hr hs
  rwa [mul_one, mul_one] at this

/-- The two centres are `z ± r/4`. -/
def off (i : Fin 2) : ℝ := if i = 0 then -(1 / 4) else 1 / 4

theorem geom {z : ℂ} {r : ℝ} (hr : 0 < r) {ζ : Fin 2 → ℂ} (h : ∀ i, ζ i = z + ((r * off i : ℝ) : ℂ)) :
    (∀ i, dist (ζ i) z = r / 4) ∧ Disjoint (Metric.ball (ζ 0) (r / 8)) (Metric.ball (ζ 1) (r / 8)) := by
  have ha : ∀ i, |off i| = 1 / 4 := fun i => by
    unfold off; split_ifs
    · rw [abs_neg, abs_of_pos (by norm_num)]
    · rw [abs_of_pos (by norm_num)]
  refine ⟨fun i => ?_, Metric.ball_disjoint_ball ?_⟩
  · rw [dist_eq_norm, h, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_mul, ha, abs_of_pos hr]; ring
  · have e : ζ 0 - ζ 1 = ((-(r / 2) : ℝ) : ℂ) := by
      rw [h, h, add_sub_add_left_eq_sub, ← Complex.ofReal_sub]
      congr 1
      simp only [off, ↓reduceIte, one_ne_zero]
      ring
    rw [dist_eq_norm, e, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]; linarith

/-- **All negative moments from two copies in two disjoint disks.** -/
theorem neg_of_low {z : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {ζ : Fin 2 → ℂ} (hsub : ∀ i, ballW (ζ i) s ≤ ballW z r)
    (hd : Disjoint (Metric.ball (ζ 0) s) (Metric.ball (ζ 1) s)) {F : Fld (ballW z r) → ℝ≥0∞} (hF : Measurable F) {p c lam : ℝ}
    (hp : 0 < p) (hc : 0 < c)
    (hpos : ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld (ballW z r)), GFF P Z (fun _ => 0) → ∀ᵐ ω ∂P, F (Z ω) ≠ 0)
    (hlow : ∀ (i : Fin 2) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld (ballW z r)) (Z' : Ω → Fld (ballW (ζ i) s)),
      GFF P Z (fun _ => 0) → GFF P Z' (fun _ => 0) → ∀ᵐ ω ∂P, ∀ (g : ℂ → ℝ) (M : ℝ), ContinuousOn g (Metric.ball (ζ i) s) →
        restrictField (ballW (ζ i) s) (Z ω) = Z' ω + regular (ballW (ζ i) s) g → (∀ w ∈ Metric.closedBall (ζ i) (s / 2), |g w| ≤ M) →
          ENNReal.ofReal (c * Real.exp (-lam * M)) * F (S03F1.comp (ballW z r) (sim z (ζ i) r s) (Z' ω)) ≤ F (Z ω))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fld (ballW z r)} (hZ : GFF P Z fun _ => 0) :
    ∫⁻ ω, F (Z ω) ^ (-p) ∂P < ⊤ := by
  obtain ⟨hP, hz⟩ := S03S2.gff_iff_zb.1 hZ
  let B := ballW z r
  have hB : Bornology.IsBounded (B : Set ℂ) := Metric.isBounded_ball
  -- pass to the law
  let μ : Measure (Fld B) := P.map Z
  have hμ : IsProbabilityMeasure μ := by change IsProbabilityMeasure (P.map Z); infer_instance
  have hh : IsZeroBoundaryGFF B (id : Fld B → Fld B) μ := S03F2.zb_of_map_eq hz measurable_id Measure.map_id
  rw [← lintegral_map (hF.pow_const (-p)) hz.measurable]
  change ∫⁻ T, F T ^ (-p) ∂μ < ⊤
  have hhG : GFF μ (id : Fld B → Fld B) fun _ => 0 := S03S2.gff_iff_zb.2 ⟨hμ, hh⟩
  -- the two disks
  let D : Fin 2 → Window := fun i => ballW (ζ i) s
  let V : Window := D 0 ⊔ D 1
  have hVB : V ≤ B := sup_le (hsub 0) (hsub 1)
  have hVb : Bornology.IsBounded (V : Set ℂ) := hB.subset hVB
  have hDV : ∀ i, D i ≤ V := fun i => by fin_cases i; exacts [le_sup_left, le_sup_right]
  have hVe : (V : Set ℂ) = (D 0 : Set ℂ) ∪ D 1 := rfl
  have hdD : Pairwise fun i j => Disjoint (D i : Set ℂ) (D j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij
  have hop : ∀ i, IsOpen ((V : Set ℂ) \ D i) := by
    intro i
    fin_cases i
    · have : (V : Set ℂ) \ D 0 = D 1 := by rw [hVe, union_sdiff_left]; exact hd.symm.sdiff_eq_left
      exact this ▸ (D 1).isOpen
    · have : (V : Set ℂ) \ D 1 = D 0 := by rw [hVe, union_sdiff_right]; exact hd.sdiff_eq_left
      exact this ▸ (D 0).isOpen
  obtain ⟨G, hGm, hG⟩ := InteractingSLE.GFF.exists_markovMap hVB (LQGMetric.zbAdmissible_of_isBounded hB)
  have hM := hG hh
  let hV : Fld B → Fld B := fun T => G T
  have hW : IsZeroBoundaryGFF V (fun T => restrictDist V (hV T)) μ := hM.isZeroBoundaryGFF
  let Z' : (i : Fin 2) → Fld B → Fld (D i) := fun i T => restrictField (D i) (restrictDist V (hV T))
  have hZ' : ∀ i, IsZeroBoundaryGFF (D i) (Z' i) μ := fun i => comp_zb' (hDV i) (hop i) hW
  have hZ'i := comp_indep hVb hDV hdD hop hW
  let c' : (i : Fin 2) → Fld (D i) → Fld B := fun i => S03F1.comp B (sim z (ζ i) r s)
  have hc'm : ∀ i, Measurable (c' i) := fun i => S03F1.measurable_comp (sim_conf hr hs)
  have hY : ∀ i, IsZeroBoundaryGFF B (fun T => c' i (Z' i T)) μ := fun i =>
    (S03S2.gff_iff_zb.1 (S03S2.comp_zb (sim_conf hr hs) (sim_onto hr hs) (S03S2.gff_iff_zb.2 ⟨hμ, hZ' i⟩))).2
  -- the harmonic part
  let K : Set ℂ := Metric.closedBall (ζ 0) (s / 2) ∪ Metric.closedBall (ζ 1) (s / 2)
  have hKi : ∀ i, Metric.closedBall (ζ i) (s / 2) ⊆ K := fun i => by
    fin_cases i; exacts [subset_union_left, subset_union_right]
  have hKs : ∀ i, Metric.closedBall (ζ i) (s / 2) ⊆ Metric.ball (ζ i) s := fun i => Metric.closedBall_subset_ball (by linarith)
  obtain ⟨E, hEm, hEf, hE⟩ := harm_sup hB hVB hh hM (K := K) ((isCompact_closedBall _ _).union (isCompact_closedBall _ _))
    (union_subset ((hKs 0).trans (hDV 0)) ((hKs 1).trans (hDV 1))) (p * lam)
  have hRm : Measurable fun T : Fld B => T - hV T := measurable_distOn_iff.2 fun φ =>
    (measurable_distOn_apply φ).sub ((measurable_distOn_apply φ).comp hGm)
  have hlow' : ∀ i, ∀ᵐ T ∂μ, ∃ b : ℝ, 0 < b ∧ ENNReal.ofReal (b ^ (-p)) ≤ ENNReal.ofReal (c ^ (-p)) * E (T - hV T) ∧
      ENNReal.ofReal b * F (c' i (Z' i T)) ≤ F T := by
    intro i
    filter_upwards [hE, hM.ae_harmonic, hlow i _ _ μ id (Z' i) hhG (S03S2.gff_iff_zb.2 ⟨hμ, hZ' i⟩)] with T h1 ⟨g, hg, hgφ⟩ h3
    have hgc : ContinuousOn g (Metric.ball (ζ i) s) := fun w hw => (hg w (hDV i hw)).1.continuousAt.continuousWithinAt
    obtain ⟨w₀, hw₀, hmax⟩ := (isCompact_closedBall (ζ i) (s / 2)).exists_isMaxOn ⟨ζ i, Metric.mem_closedBall_self (by positivity)⟩
      (hgc.mono (hKs i)).abs
    have h4 : restrictField (D i) T = Z' i T + regular (D i) g := by
      have e : restrictField V T = restrictDist V (hV T) + regular V g := by
        rw [← S03F2.eq_regular hgφ, ← Lib.N25_2.restrictField_eq hVB, ← Lib.N25_2.restrictField_eq hVB, ← S03S2.rest_add hVB]
        congr 1
        exact (add_sub_cancel (hV T) T).symm
      rw [← S03S2.rest_rest (hDV i) hVB, e, S03S2.rest_add (hDV i)]
      congr 1
      exact S03S2.rest_reg (hDV i) (S03S2.loc_cont fun w hw => (hg w hw).1.continuousAt.continuousWithinAt)
    refine ⟨c * Real.exp (-lam * |g w₀|), by positivity, ?_, h3 g _ hgc h4 fun w hw => hmax hw⟩
    rw [Real.mul_rpow hc.le (Real.exp_pos _).le, ← Real.exp_mul, ENNReal.ofReal_mul (by positivity),
      show -lam * |g w₀| * -p = p * lam * |g w₀| by ring]
    gcongr
    exact h1 g ⟨hg, hgφ⟩ w₀ (hKi i hw₀)
  have hFY : ∀ i, Measurable fun T => F (c' i (Z' i T)) := fun i => hF.comp (hY i).measurable
  have hlaw : ∀ i, μ.map (fun T => F (c' i (Z' i T))) = μ.map F := fun i => by
    have h1 : μ.map (fun T => c' i (Z' i T)) = μ.map (id : Fld B → Fld B) := (hY i).map_eq hh
    calc μ.map (fun T => F (c' i (Z' i T))) = (μ.map fun T => c' i (Z' i T)).map F := (Measure.map_map hF (hY i).measurable).symm
      _ = μ.map F := by rw [h1, Measure.map_id]
  have hf : ∀ i, Measurable fun T : Fld (D i) => F (c' i T) := fun i => hF.comp (hc'm i)
  refine neg_moment hp hF (hFY 0) (hFY 1) ((hEm.comp hRm).const_mul (ENNReal.ofReal (c ^ (-p)))) (hlaw 0) (hlaw 1) ?_ ?_ ?_
    (hpos _ _ μ id hhG) (hlow' 0) (hlow' 1)
  · exact (hZ'i.indepFun (show (0 : Fin 2) ≠ 1 by decide)).comp (hf 0) (hf 1)
  · have hm : ∀ i, Measurable fun T : Fld B => F (c' i (restrictField (D i) (restrictDist V T))) := fun i =>
      (hf i).comp ((Lib.N2_3R.measurable_restrictField (hDV i)).comp (InteractingSLE.GFF.measurable_restrictDist V))
    exact hM.indepFun.comp ((hm 0).prodMk (hm 1)) (hEm.const_mul (ENNReal.ofReal (c ^ (-p))))
  · have hEr : Measurable fun T : Fld B => E (T - hV T) := hEm.comp hRm
    change ∫⁻ T, ENNReal.ofReal (c ^ (-p)) * E (T - hV T) ∂μ ≠ ⊤
    rw [lintegral_const_mul _ hEr]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEf

end MoT.S03A9A
