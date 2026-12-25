import MoT.S03A9AD

/-!
# A9a, part E: the length of the middle half of the diameter

The same as part D for the mixed field `(Z + Z ∘ conj)/√2` on a half-disk: the two disks have their centres on the diameter.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A9A

open MoT.Anc MoT.Sk03

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {x y r s : ℝ}

theorem mem_half {z : ℂ} : z ∈ points (halfBallW x r) ↔ z ∈ Metric.ball (x : ℂ) r ∧ 0 < z.im := Iff.rfl

theorem real_ball {t : ℝ} : (t : ℂ) ∈ Metric.ball (x : ℂ) r ↔ t ∈ Ioo (x - r) (x + r) := by
  rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, ← Real.ball_eq_Ioo, mem_ball_iff_norm]

theorem flat_half (x r : ℝ) : FlatEdge (halfBallW x r) (Ioo (x - r) (x + r)) := by
  refine ⟨isOpen_Ioo, fun t ht => ?_⟩
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball (t : ℂ) (real_ball.2 ht)
  refine ⟨ρ, hρ, ?_⟩
  ext z
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hb h.1, h.2⟩, h.1⟩⟩

theorem line_sub (x r : ℝ) : points (halfBallW x r) ∪ onLine (Ioo (x - r) (x + r)) ⊆ Metric.ball (x : ℂ) r := by
  rintro z (hz | ⟨t, ht, rfl⟩)
  · exact hz.1
  · exact real_ball.2 ht

theorem dom_even {Z : Ω → Fld (ballW x r)} (hZ : GFF P Z fun _ => 0) :
    DomMixed x r (P.map fun ω => S03F1.evenFld (halfBallW x r) (Z ω)) := by
  have hm := (S03F1.measurable_evenFld S03S2.ball_star (S03S2.half_le x r)).comp (S03S2.gff_iff_zb.1 hZ).2.measurable
  refine ⟨Ω, _, P, Z, fun _ _ => 0, hZ, fun _ => continuousOn_const, ?_, ?_⟩
  · simp only [add_zero_reg]; exact hm.aemeasurable
  · simp only [add_zero_reg]; exact Measure.AbsolutelyContinuous.rfl

theorem loc_even {Z : Ω → Fld (ballW x r)} (hZ : GFF P Z fun _ => 0) :
    LocGFFEdge (halfBallW x r) (Ioo (x - r) (x + r)) (P.map fun ω => S03F1.evenFld (halfBallW x r) (Z ω)) := by
  refine S03S2.locGFFEdge_of fun t ht => ?_
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball (t : ℂ) (real_ball.2 ht)
  have hle : halfBallW t ρ ≤ halfBallW x r := fun z hz => ⟨hb hz.1, hz.2⟩
  refine ⟨ρ, hρ, hle, ?_⟩
  have h1 := S03S2.domMixed_chg 1 (Ψ := id) (y := t) (s := ρ) (S03S2.conf_incl hb) (fun z hz => ⟨hb hz.1, hz.2⟩) hle (fun _ _ => rfl) (dom_even hZ)
  rwa [show chg 1 (halfBallW t ρ) id = restrictField (U := halfBallW x r) (halfBallW t ρ) from funext fun k => S03S2.chg_incl 1 hle k] at h1

theorem meas_even {Z : Ω → Fld (ballW x r)} (hZ : GFF P Z fun _ => 0) : Measurable fun ω => S03F1.evenFld (halfBallW x r) (Z ω) :=
  (S03F1.measurable_evenFld S03S2.ball_star (S03S2.half_le x r)).comp (S03S2.gff_iff_zb.1 hZ).2.measurable

theorem ae_edge {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Z : Ω → Fld (ballW x r)} (hZ : GFF P Z fun _ => 0) :
    ∀ᵐ ω ∂P, EdgeGood γ (Ioo (x - r) (x + r)) (S03F1.evenFld (halfBallW x r) (Z ω)) :=
  ae_of_ae_map (meas_even hZ).aemeasurable (edge_good hγ (flat_half x r) (loc_even hZ))

theorem half_sub (hr : 0 < r) : Ioo (x - r / 2) (x + r / 2) ⊆ Ioo (x - r) (x + r) := Ioo_subset_Ioo (by linarith) (by linarith)

theorem edge_pos {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hr : 0 < r) {Z : Ω → Fld (ballW x r)} (hZ : GFF P Z fun _ => 0) :
    ∀ᵐ ω ∂P, edgeLen γ (Ioo (x - r) (x + r)) (S03F1.evenFld (halfBallW x r) (Z ω)) (Ioo (x - r / 2) (x + r / 2)) ≠ 0 := by
  have h := ae_of_ae_map (meas_even hZ).aemeasurable ((S03A5.diffuse_support hγ).2 _ _ _ (flat_half x r) (loc_even hZ))
  filter_upwards [h] with ω hω
  exact (hω.2 _ (half_sub hr) isOpen_Ioo ⟨x, by constructor <;> linarith⟩).ne'

/-- The even part is local. -/
theorem even_rest (hle : ballW y s ≤ ballW x r) (T : Fld (ballW x r)) :
    restrictField (halfBallW y s) (S03F1.evenFld (halfBallW x r) T) = S03F1.evenFld (halfBallW y s) (restrictField (ballW y s) T) := by
  have hle' : halfBallW y s ≤ halfBallW x r := fun z hz => ⟨hle hz.1, hz.2⟩
  refine S03S2.fext fun φ => ?_
  rw [S03F1.restrict_eval hle', S03F1.evenFld_eval S03S2.ball_star (S03S2.half_le x r),
    S03F1.evenFld_eval S03S2.ball_star (S03S2.half_le y s), S03F1.restrict_eval hle]
  congr 1
  refine DFunLike.ext _ _ fun z => ?_
  rw [S03S2.evenTest_app S03S2.ball_star (S03S2.half_le x r), S03F1.asTest_apply hle, S03S2.evenTest_app S03S2.ball_star (S03S2.half_le y s),
    S03F1.asTest_apply hle', S03F1.asTest_apply hle']

theorem chart_incl (hle : ballW y s ≤ ballW x r) :
    EdgeChart id (halfBallW y s) (halfBallW x r) (Ioo (y - s) (y + s)) (Ioo (x - r) (x + r)) id :=
  ⟨S03S2.conf_incl fun _ hz => ⟨hle hz.1, hz.2⟩, flat_half y s, fun _ ht => ⟨real_ball.1 (hle (real_ball.2 ht)), nhdsWithin_le_nhds⟩⟩

theorem sim_real (t : ℝ) : sim (x : ℂ) y r s (t : ℂ) = ((y + s / r * (t - x) : ℝ) : ℂ) := by
  unfold sim; push_cast; ring

theorem sim_im (hr : 0 < r) (hs : 0 < s) (z : ℂ) : 0 < (sim (x : ℂ) y r s z).im ↔ 0 < z.im := by
  have : (sim (x : ℂ) y r s z).im = s / r * z.im := by
    unfold sim
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, sub_zero]
  rw [this]
  exact mul_pos_iff_of_pos_left (by positivity)

theorem sim_half (hr : 0 < r) (hs : 0 < s) : Conf (sim (x : ℂ) y r s) (halfBallW x r) (halfBallW y s) := by
  have h := sim_conf (z := (x : ℂ)) (ζ := y) hr hs
  exact ⟨h.diff.mono (S03S2.half_le x r), h.inj.mono (S03S2.half_le x r), fun z hz => ⟨h.maps hz.1, (sim_im hr hs z).2 hz.2⟩⟩

theorem sim_chart (hr : 0 < r) (hs : 0 < s) : EdgeChart (sim (x : ℂ) y r s) (halfBallW x r) (halfBallW y s) (Ioo (x - r) (x + r))
    (Ioo (y - s) (y + s)) fun t => y + s / r * (t - x) := by
  refine ⟨sim_half hr hs, flat_half x r, fun t ht => ⟨?_, ?_⟩⟩
  · rw [← real_ball, ← sim_real]
    exact (sim_conf (z := (x : ℂ)) (ζ := y) hr hs).maps (real_ball.2 ht)
  · rw [← sim_real]
    exact ((sim_deriv (x : ℂ) y r s t).continuousAt.tendsto).mono_left nhdsWithin_le_nhds

theorem sim_Ioo (hr : 0 < r) (hs : 0 < s) :
    (fun t => y + s / r * (t - x)) '' Ioo (x - r / 2) (x + r / 2) = Ioo (y - s / 2) (y + s / 2) := by
  have h := sim_image (z := (x : ℂ)) (ζ := y) (t := 1 / 2) hr hs
  have e1 : s * (1 / 2) = s / 2 := by ring
  have e2 : r * (1 / 2) = r / 2 := by ring
  rw [e1, e2] at h
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [← real_ball, ← sim_real, ← h]
    exact mem_image_of_mem _ (real_ball.2 hu)
  · intro ht
    refine ⟨x + r / s * (t - y), ?_, by field_simp; ring⟩
    have h' := sim_image (z := (y : ℂ)) (ζ := x) (t := 1 / 2) hs hr
    rw [e1, e2] at h'
    rw [← real_ball, ← sim_real, ← h']
    exact mem_image_of_mem _ (real_ball.2 ht)

/-- **The mass of the interval against the mass of the copy.** -/
theorem low_edge {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hr : 0 < r) (hs : 0 < s) (hle : ballW y s ≤ ballW x r)
    (hhalf : Ioo (y - s / 2) (y + s / 2) ⊆ Ioo (x - r / 2) (x + r / 2)) {T : Fld (ballW x r)} {T' : Fld (ballW y s)}
    (hT : EdgeGood γ (Ioo (x - r) (x + r)) (S03F1.evenFld (halfBallW x r) T))
    (hT' : EdgeGood γ (Ioo (y - s) (y + s)) (S03F1.evenFld (halfBallW y s) T')) {g : ℂ → ℝ} {M : ℝ}
    (hg : ContinuousOn g (Metric.ball (y : ℂ) s)) (he : restrictField (ballW y s) T = T' + regular (ballW y s) g)
    (hM : ∀ w ∈ Metric.closedBall (y : ℂ) (s / 2), |g w| ≤ M) :
    ENNReal.ofReal (Real.exp (γ / 2 * (Q γ * Real.log (s / r))) * Real.exp (-(γ / 2 * ((√2)⁻¹ * 2)) * M)) *
      edgeLen γ (Ioo (x - r) (x + r)) (S03F1.evenFld (halfBallW x r) (S03F1.comp (ballW x r) (sim x y r s) T')) (Ioo (x - r / 2) (x + r / 2)) ≤
        edgeLen γ (Ioo (x - r) (x + r)) (S03F1.evenFld (halfBallW x r) T) (Ioo (x - r / 2) (x + r / 2)) := by
  have hψ := sim_half (x := x) (y := y) hr hs
  have hst : ∀ z ∈ Metric.ball (x : ℂ) r, sim (x : ℂ) y r s (star z) = star (sim (x : ℂ) y r s z) := fun z _ => by
    have hc : ∀ t : ℝ, star (t : ℂ) = t := Complex.conj_ofReal
    unfold sim
    rw [star_add, star_mul', star_sub, hc, hc, hc]
  obtain ⟨-, -, a1, a2⟩ := S03A4.edge_chart hγ (flat_half y s) hT' (sim_chart (x := x) hr hs)
  have b2 := edge_add (flat_half x r) a1 (u := fun _ => -(Q γ * Real.log (s / r))) continuousOn_const
  have hev : ContinuousOn (S03S2.evenFn g) (Metric.ball (y : ℂ) s) := S03S2.evenFn_cont S03S2.ball_star hg
  have c2 := edge_add (flat_half y s) hT' (u := S03S2.evenFn g) (hev.mono (line_sub y s))
  obtain ⟨-, -, -, d2⟩ := S03A4.edge_chart hγ (flat_half x r) hT (chart_incl hle)
  have e1 : edgeLen γ (Ioo (x - r) (x + r)) (S03F1.evenFld (halfBallW x r) (S03F1.comp (ballW x r) (sim x y r s) T')) (Ioo (x - r / 2) (x + r / 2)) =
      ENNReal.ofReal (Real.exp (-(γ / 2 * (Q γ * Real.log (s / r))))) *
        edgeLen γ (Ioo (y - s) (y + s)) (S03F1.evenFld (halfBallW y s) T') (Ioo (y - s / 2) (y + s / 2)) := by
    rw [← S03S2.even_comp (sim_conf hr hs) hψ hst, comp_eq γ hr hs hψ, b2, withDensity_const, Measure.smul_apply, smul_eq_mul,
      a2 _ (half_sub hr) measurableSet_Ioo, sim_Ioo hr hs, mul_neg]
  have e2 : edgeLen γ (Ioo (x - r) (x + r)) (S03F1.evenFld (halfBallW x r) T) (Ioo (y - s / 2) (y + s / 2)) =
      edgeLen γ (Ioo (y - s) (y + s)) (S03F1.evenFld (halfBallW y s) T' + regular (halfBallW y s) (S03S2.evenFn g)) (Ioo (y - s / 2) (y + s / 2)) := by
    have hle' : halfBallW y s ≤ halfBallW x r := fun z hz => ⟨hle hz.1, hz.2⟩
    have := d2 _ (half_sub hs) measurableSet_Ioo
    rw [S03S2.chg_incl γ hle', even_rest hle, he, S03S2.even_add S03S2.ball_star (S03S2.half_le y s),
      S03S2.even_reg S03S2.ball_star (S03S2.half_le y s) hg, image_id] at this
    exact this.symm
  refine le_trans ?_ (measure_mono hhalf)
  rw [e1, e2, c2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  refine dens_ge measurableSet_Ioo fun t ht => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h1 := neg_abs_le (g t)
  have h2 := hM t (Metric.ball_subset_closedBall (real_ball.2 ht))
  have h3 : S03S2.evenFn g t = (√2)⁻¹ * 2 * g t := by
    unfold S03S2.evenFn
    rw [show star (t : ℂ) = t from Complex.conj_ofReal t]; ring
  have h4 : 0 ≤ γ / 2 * ((√2)⁻¹ * 2) := mul_nonneg (by linarith [hγ.1]) (by positivity)
  calc -(γ / 2 * ((√2)⁻¹ * 2)) * M = γ / 2 * ((√2)⁻¹ * 2) * -M := by ring
    _ ≤ γ / 2 * ((√2)⁻¹ * 2) * g t := mul_le_mul_of_nonneg_left (by linarith) h4
    _ = _ := by rw [h3]; ring

/-- **A9a for the length.** -/
theorem edge_neg {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {p : ℝ} (hp : 0 < p) (hr : 0 < r) {Z : Ω → Fld (ballW x r)} (hZ : GFF P Z fun _ => 0) :
    ∫⁻ ω, edgeLen γ (Ioo (x - r) (x + r)) (S03F1.evenFld (halfBallW x r) (Z ω)) (Ioo (x - r / 2) (x + r / 2)) ^ (-p) ∂P < ⊤ := by
  have hs : 0 < r / 8 := by positivity
  let y : Fin 2 → ℝ := fun i => x + r * off i
  obtain ⟨hζ, hd⟩ := geom hr (z := (x : ℂ)) (ζ := fun i => (y i : ℂ)) fun i => Complex.ofReal_add _ _
  have hle : ∀ i, ballW (y i) (r / 8) ≤ ballW x r := fun i => Metric.ball_subset_ball' (by rw [hζ i]; linarith)
  have hh : ∀ i, Ioo (y i - r / 8 / 2) (y i + r / 8 / 2) ⊆ Ioo (x - r / 2) (x + r / 2) := fun i t ht =>
    real_ball.1 (Metric.ball_subset_ball' (by rw [hζ i]; linarith) (real_ball.2 ht))
  refine neg_of_low (lam := γ / 2 * ((√2)⁻¹ * 2)) hr hs hle hd
    (F := fun T => edgeLen γ (Ioo (x - r) (x + r)) (S03F1.evenFld (halfBallW x r) T) (Ioo (x - r / 2) (x + r / 2)))
    ((Measure.measurable_coe measurableSet_Ioo).comp (((S03A2M.choice_borel γ).2 _ _ (flat_half x r)).1.comp
      (S03F1.measurable_evenFld S03S2.ball_star (S03S2.half_le x r)))) hp (Real.exp_pos (γ / 2 * (Q γ * Real.log (r / 8 / r))))
    (fun Ω _ P Z h => edge_pos hγ hr h) (fun i Ω _ P Z Z' h h' => ?_) hZ
  filter_upwards [ae_edge hγ h, ae_edge hγ h'] with ω h1 h2 g M hg he hM
  exact low_edge hγ hr hs (hle i) (hh i) h1 h2 hg he hM

end MoT.S03A9A
