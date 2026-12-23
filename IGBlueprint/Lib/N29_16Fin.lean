import IGBlueprint.Lib.Stm29_16
import IGBlueprint.Lib.N29_16FinPhase
import IGBlueprint.Lib.N29_16FinOpp
import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.S28Returns

/-!
# Node 29.16: randomization at an off-pole seed

`n29_16`: the exact frozen statement, with no hypotheses. `exists_joint`: one Borel map of the field
and the height gives the continuation at every height, and is periodic. `rule_of`: a law of phases
which is invariant under the section changes gives a phase rule.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_16Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin

variable {p : Seed} {b : Background} {u : ℂ}

theorem period_pos (hk : flowing p.q) : 0 < period p.q := by
  have := chi_pos' hk
  unfold period; positivity

/-- For each height almost every shifted field carries good plane fields on all discs. -/
theorem ae_carries (hp : p.good) (hk : flowing p.q) (hb : b.fits p) {B : Set PlaneField}
    (hB : ∀ᵐ g ∂plaw (sd p.q), g ∈ B) (v : ℝ) : ∀ᵐ h ∂b.law, Carries p B (shift h v) := by
  have hr := N21_2.seed_r_pos (good hk)
  have h1 : ∀ᵐ g ∂plaw (sd p.q), (reduceField (sd p.q).r (shift g v)).rep ∈ B := by
    rw [← law_rep_nf (good hk) 0 v] at hB
    have h2 := ae_of_ae_map ((N21_2.measurable_rep hr).comp (measurable_nf _ _ _)).aemeasurable hB
    filter_upwards [h2] with g hg
    have e : moveField (⊤ : Window) 0 v g = shift g v := by
      refine N25_2.fld_ext fun φ => ?_
      rw [N25_2Pin.shift_apply, moveField_apply (maps_top 0)]
      have : bk 0 (maps_top 0) φ = φ := by ext w; rw [bk_apply, sub_zero]
      rw [this]
    have hg' : (reduceField (sd p.q).r (moveField ⊤ 0 v g)).rep ∈ B := hg
    rwa [e] at hg'
  filter_upwards [ae_lift hk hp hb h1] with h hh L hL
  obtain ⟨g, hg, j, hj⟩ := hh L hL
  obtain ⟨m, hm⟩ := rep_reduce_ex hr (shift g v)
  refine ⟨_, hg, j + m, ?_⟩
  rw [hm, restrict_shift le_top, restrict_shift le_top, hj, field_shift hL.le]
  simp only [N25_2Pin.shift_shift]
  congr 1; push_cast; ring

/-- **One Borel map of the field and the height.** -/
theorem exists_joint (hp : p.good) (hk : p.q < 4) (hb : b.fits p)
    (hw : Complex.exp u ∈ points b.U) : ∃ F : Fld b.U × ℝ → OffRay, Measurable F ∧
      (∀ v, OffGraph b p u v fun h => F (h, v)) ∧
      ∀ h v, F (h, v) = F (h, modHeight (period p.q) v) := by
  have hf := flowing_of hp hk
  have h28 : Frozen28_2 := IGBlueprint.n28_2
  obtain ⟨hG, ⟨Φ, hΦ⟩, -⟩ := graph28_3 frozen27_5 h28 hf
  have hP := period_pos hf
  have hrP : (sd p.q).r = period p.q := sd_r hf
  obtain ⟨B, hB, hBm, hBg⟩ := ((ae_gd frozen27_3 frozen27_5 h28 hf hG hΦ 0 (Complex.exp u)).and
    (ae_gr hf hG hΦ 0 (Complex.exp u))).exists_measurable_mem
  obtain ⟨G, hGm, hGe⟩ := exists_map hf hG b.U hw hBm hBg
  have hm : Measurable fun x : Fld b.U × ℝ => G (shift x.1 (modHeight (period p.q) x.2)) :=
    hGm.comp (N25_2.measurable_shiftMap.comp (measurable_fst.prodMk
      ((measurable_modHeight _).comp measurable_snd)))
  let F : Fld b.U × ℝ → OffRay := fun x => ⟨G (shift x.1 (modHeight (period p.q) x.2))⟩
  have hF : Measurable F := by
    have h1 : Measurable fun x : Fld b.U × ℝ =>
        ((F x).u, @decide (Continuous (F x).u) (Classical.propDecidable _)) := by
      refine Measurable.prodMk (measurable_pi_iff.2 fun t => ?_) ?_
      · exact (continuous_eval_const t).measurable.comp hm
      · have : (fun x : Fld b.U × ℝ => @decide (Continuous (F x).u) (Classical.propDecidable _)) =
            fun _ => true := by
          funext x
          exact @decide_eq_true _ (Classical.propDecidable _) (G _).continuous
        rw [this]; exact measurable_const
    exact measurable_comap_iff.2 h1
  refine ⟨F, hF, fun v => ⟨hF.comp (measurable_id.prodMk measurable_const), ?_⟩, fun h v => ?_⟩
  · obtain ⟨n, hn⟩ := modHeight_spec (period p.q) v
    have key : ∀ (h : Fld b.U) (a : OffRay),
        a.continuation p u 0 (shift h (modHeight (period p.q) v)) ↔ a.continuation p u v h :=
      fun h a => by rw [cont_shift, hn, ← hrP, cont_period]
    filter_upwards [ae_carries hp hf hb hB (modHeight (period p.q) v)] with h hh
    have h1 := hGe _ hh
    have hgh : Gh hf hG Φ 0 (Complex.exp u) (shift h (modHeight (period p.q) v)) := fun L hL => by
      obtain ⟨g, hg, hfit⟩ := hh L hL; exact ⟨g, hBg g hg, hfit⟩
    exact ⟨(key h _).1 h1, fun a ha => same_of_cont (zero_mul _) hgh hw h1 ((key h a).2 ha)⟩
  · show (⟨_⟩ : OffRay) = ⟨_⟩
    rw [modHeight_of_mem hP (modHeight_mem hP v)]

/-- **Invariant phases give a rule.** -/
theorem rule_of (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (hw : Complex.exp u ∈ points b.U)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ∀ n : ℤ,
      μ.map (fun v => modHeight (period p.q) (v + modHeight (period p.q) (n * p.r))) = μ) :
    PhaseRule b p u μ := by
  obtain ⟨F, hF, h1, h2⟩ := exists_joint hp hk hb hw
  have hP := period_pos (flowing_of hp hk)
  have := isProb_bg hp hb
  refine ⟨F, hF, h1, h2, fun j hj v => ?_⟩
  set P := period p.q
  let g : Fld b.U → ℝ → ℝ := fun h x => modHeight P (x + modHeight P (j h * p.r))
  have hj' : Measurable fun h => (j h : ℝ) := measurable_from_top.comp hj
  have hg : Measurable (Function.uncurry g) := (measurable_modHeight P).comp
    (measurable_snd.add ((measurable_modHeight P).comp ((hj'.comp measurable_fst).mul_const _)))
  have hT := (MeasurePreserving.id b.law).skew_product hg (μc := μ) (μd := μ)
    (ae_of_all _ fun h => hμ (j h))
  have hΦ : ∀ i : Fld b.U → ℤ, Measurable i →
      Measurable fun x : Fld b.U × ℝ => (x.1, F (x.1, v + x.2 + i x.1 * p.r)) := fun i hi =>
    measurable_fst.prodMk (hF.comp (measurable_fst.prodMk ((measurable_snd.const_add v).add
      (((measurable_from_top.comp hi : Measurable fun h => (i h : ℝ)).comp measurable_fst).mul_const _))))
  have he : (fun x : Fld b.U × ℝ => (x.1, F (x.1, v + x.2 + j x.1 * p.r))) =
      (fun x : Fld b.U × ℝ => (x.1, F (x.1, v + x.2 + ((fun _ => 0 : Fld b.U → ℤ) x.1 : ℤ) * p.r))) ∘
        fun x => (id x.1, g x.1 x.2) := by
    funext x
    refine Prod.ext rfl ?_
    show F (x.1, _) = F (x.1, v + modHeight P (x.2 + modHeight P (j x.1 * p.r)) + ((0 : ℤ) : ℝ) * p.r)
    rw [h2 x.1 (v + x.2 + _), h2 x.1 (v + modHeight P _ + _), Int.cast_zero, zero_mul, add_zero,
      modHeight_add_right hP, ← add_assoc, modHeight_add_right hP]
  show (b.law.prod μ).map _ = (b.law.prod μ).map _
  rw [he, ← Measure.map_map (hΦ _ measurable_const) hT.measurable, hT.map_eq]

/-- **Node 29.16.** The exact frozen statement. -/
theorem n29_16 : IGBlueprint.Lib.Stm.n29_16 := by
  intro p b u hp hk hb h₀ hw P
  have hf := flowing_of hp hk
  have h28 : Frozen28_2 := IGBlueprint.n28_2
  have hP : 0 < P := period_pos hf
  have hr : 0 < p.r := r_pos hp
  have hft : 0 < fullTurn := by unfold fullTurn; positivity
  have hPσ : P = fullTurn * p.σ := rfl
  have hA : p.r = fullTurn * (p.A + p.σ) := by
    unfold Seed.A; field_simp; ring
  refine ⟨exists_unique_haar hP p.r, fun μ hμ => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := hμ.1
    exact rule_of hp hk hb hw fun n => hμ.2.2 _ (mem_generated hP p.r n)
  · have e : p.r = 2 * P := by rw [hA, hPσ, h]; ring
    refine ⟨e, rule_of hp hk hb hw fun n => ?_⟩
    rw [Measure.map_dirac' (measurable_turn _ _)]
    congr 1
    show modHeight P (0 + modHeight P (n * p.r)) = 0
    rw [modHeight_add_right hP, e, show (0 : ℝ) + n * (2 * P) = 0 + ((2 * n : ℤ) : ℝ) * P by
      push_cast; ring, modHeight_add_int hP, modHeight_of_mem hP ⟨le_rfl, hP⟩]
  · have e : p.r = P / 2 := by rw [hA, hPσ, h]; ring
    refine ⟨e, generated_half hr (by linarith), fun v => ?_⟩
    obtain ⟨hG, ⟨Φ, hΦ⟩, -⟩ := graph28_3 frozen27_5 h28 hf
    have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hf) hk
    set φ := v / (sd p.q).σ with hφ
    have hv : φ * (sd p.q).σ = v := div_mul_cancel₀ v hσ
    have hv' : (φ + π) * (sd p.q).σ = v + p.r := by
      rw [add_mul, hv, e, hPσ]
      show v + π * p.σ = _
      unfold fullTurn; ring
    have gd := fun ψ => (ae_gd frozen27_3 frozen27_5 h28 hf hG hΦ ψ (Complex.exp u)).and
      (ae_gr hf hG hΦ ψ (Complex.exp u))
    filter_upwards [(part_one frozen27_3 frozen27_5 h28 hp hk hb v hw).2,
      (part_one frozen27_3 frozen27_5 h28 hp hk hb (v + p.r) hw).2,
      ae_lift hf hp hb ((gd φ).and ((gd (φ + π)).and
        (ae_opp frozen27_5 h28 hf hΦ φ (Complex.exp u))))] with h a1 a2 a3
    exact not_starts hv hv' hw a3 a1.1 a2.1
  · exact ⟨haar_uniform hP h, reduced_not_invariant hP hr h, fourier_reduced hP hr⟩

end IGBlueprint.Lib.N29_16Fin
