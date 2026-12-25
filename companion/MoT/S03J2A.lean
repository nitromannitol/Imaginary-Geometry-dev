import MoT.S03F4K
import MoT.Anc_3_textDef
import MoT.Anc3Def

/-!
# 3.J2, part A: the cutoff at the arc of a function which is zero on the diameter, and its energy

`u` is Lipschitz near the smaller half-disk and zero on the diameter. Cut off at the arc and extended by zero below the diameter it is a
Lipschitz function `v` on the plane which is zero off the open half-disk `D`. No reflection is needed: `v` is a limit in energy of the
Lipschitz functions `max (-c_n) (min c_n v)`, `c_n(z) = 2L (dist(z, Dᶜ) - 1/n)₊`, which have compact support in `D`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03J2

open MoT.S03F1 MoT.S03F2 MoT.S03F4 MoT.Anc

/-- The height of the truncation. -/
def cap (D : Window) (L : ℝ≥0) (n : ℕ) (z : ℂ) : ℝ := max 0 (2 * L * (Metric.infDist z (points D)ᶜ - 1 / ((n : ℝ) + 1)))

/-- `v`, truncated so that it vanishes near the boundary of `D`. -/
def trunc (D : Window) (L : ℝ≥0) (v : ℂ → ℝ) (n : ℕ) (z : ℂ) : ℝ := max (-cap D L n z) (min (cap D L n z) (v z))

variable {D : Window} {L : ℝ≥0} {v : ℂ → ℝ}

theorem cap_nonneg (n : ℕ) (z : ℂ) : 0 ≤ cap D L n z := le_max_left _ _

theorem cap_lip (n : ℕ) : LipschitzWith (2 * L) (cap D L n) := by
  refine LipschitzWith.const_max (LipschitzWith.of_dist_le_mul fun x y => ?_) 0
  have h := (Metric.lipschitz_infDist_pt (points D)ᶜ).dist_le_mul x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
  rw [Real.dist_eq, ← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg (by positivity)]
  push_cast
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem cap_zero {n : ℕ} {z : ℂ} (h : Metric.infDist z (points D)ᶜ ≤ 1 / ((n : ℝ) + 1)) : cap D L n z = 0 :=
  max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))

theorem trunc_lip (hL : LipschitzWith L v) (n : ℕ) : LipschitzWith (2 * L) (trunc D L v n) := by
  have h1 : LipschitzWith (2 * L) v := hL.weaken (by rw [two_mul]; exact le_add_self)
  have := (cap_lip (D := D) (L := L) n).neg.max ((cap_lip (D := D) (L := L) n).min h1)
  rwa [max_self, max_self] at this

theorem trunc_zero {n : ℕ} {z : ℂ} (h : cap D L n z = 0 ∨ v z = 0) : trunc D L v n z = 0 := by
  have h1 := cap_nonneg (D := D) (L := L) n z
  unfold trunc
  rcases h with h | h
  · rw [h]; simp
  · rw [h, min_eq_right h1, max_eq_right (by linarith)]

/-- Away from the boundary nothing is changed. -/
theorem trunc_eq (hL : LipschitzWith L v) (hv : ∀ z ∉ points D, v z = 0) (hne : (points D)ᶜ.Nonempty) {n : ℕ} {z : ℂ}
    (h : 2 / ((n : ℝ) + 1) ≤ Metric.infDist z (points D)ᶜ) : trunc D L v n z = v z := by
  have h1 : |v z| ≤ L * Metric.infDist z (points D)ᶜ := by
    obtain ⟨w, hw, hd⟩ := D.isOpen.isClosed_compl.exists_infDist_eq_dist hne z
    have := hL.dist_le_mul z w
    rwa [hv w hw, Real.dist_eq, sub_zero, ← hd] at this
  have h2 : |v z| ≤ cap D L n z := by
    refine le_trans (h1.trans ?_) (le_max_right _ _)
    have e : 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
    rw [e] at h
    nlinarith [mul_nonneg L.coe_nonneg (sub_nonneg.2 h)]
  unfold trunc
  rw [min_eq_right (abs_le.1 h2).2, max_eq_right (abs_le.1 h2).1]

theorem ev_dist {z : ℂ} {δ : ℝ} (h : δ < Metric.infDist z (points D)ᶜ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ w in 𝓝 z, 2 / ((n : ℝ) + 1) ≤ Metric.infDist w (points D)ᶜ := by
  have h1 : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (2 * 0)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (gt_mem_nhds hδ)] with n hn
  filter_upwards [(Metric.continuous_infDist_pt (points D)ᶜ).continuousAt.eventually (lt_mem_nhds h)] with w hw
  have e : 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
  rw [e]; linarith

theorem dist_pos (hne : (points D)ᶜ.Nonempty) {z : ℂ} (hz : z ∈ points D) : 0 < Metric.infDist z (points D)ᶜ :=
  (D.isOpen.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h => h hz

/-- **A Lipschitz function which is zero off `D` has finite energy in the sense of the zero boundary field of `D`.** -/
theorem finE_zero (hb : Bornology.IsBounded (points D)) (hfr : volume (frontier (points D)) = 0) (hL : LipschitzWith L v)
    (hv : ∀ z ∉ points D, v z = 0) : FinE (lipDir D) D v (gradient v) := by
  have hne : (points D)ᶜ.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    rw [h] at hb
    exact (NormedSpace.unbounded_univ ℝ ℂ) hb
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  have hsub : ∀ {f : ℂ → ℝ}, (∀ z ∉ points D, f z = 0) → HasCompactSupport f := fun {f} hf =>
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) R) fun z hz =>
      mem_closedBall_zero_iff.2 (hR z (by by_contra h; exact hz (hf z h)))
  have hL2 : LipschitzWith (2 * L) v := hL.weaken (by rw [two_mul]; exact le_add_self)
  have h0 : ∀ n, ∀ z ∉ points D, trunc D L v n z = 0 := fun n z hz => trunc_zero (.inr (hv z hz))
  refine finE_of_lim hL2 (hsub hv) (f := trunc D L v) (fun n => ⟨⟨_, trunc_lip hL n⟩, hsub (h0 n), ?_⟩) (trunc_lip hL) (R := R)
    (fun n z hz => h0 n z fun h => absurd (hR z h) (not_le.2 hz)) (fun z => ?_) ?_
  · have h1 : tsupport (trunc D L v n) ⊆ {z | 1 / ((n : ℝ) + 1) ≤ Metric.infDist z (points D)ᶜ} := by
      refine closure_minimal (fun z hz => ?_) (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
      by_contra h
      exact hz (trunc_zero (.inl (cap_zero (not_le.1 h).le)))
    intro z hz
    by_contra h
    have h2 : 1 / ((n : ℝ) + 1) ≤ Metric.infDist z (points D)ᶜ := h1 hz
    rw [Metric.infDist_zero_of_mem (show z ∈ (points D)ᶜ from h)] at h2
    exact absurd h2 (not_le.2 (by positivity))
  · by_cases hz : z ∈ points D
    · have hp := dist_pos hne hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ev_dist (half_lt_self hp) (half_pos hp)] with n hn
      exact (trunc_eq hL hv hne hn.self_of_nhds).symm
    · simp only [h0 _ z hz, hv z hz]; exact tendsto_const_nhds
  · have hae : ∀ᵐ z : ℂ, z ∉ frontier (points D) := by
      rw [ae_iff]; simpa using hfr
    filter_upwards [hae] with z hz
    by_cases hd : z ∈ points D
    · have hp := dist_pos hne hd
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ev_dist (half_lt_self hp) (half_pos hp)] with n hn
      unfold gradient
      congr 1
      exact (Filter.EventuallyEq.fderiv_eq (hn.mono fun w hw => trunc_eq hL hv hne hw)).symm
    · have hc : z ∉ closure (points D) := fun h => hz ⟨h, fun h' => hd (interior_subset h')⟩
      have key : ∀ {f : ℂ → ℝ}, (∀ z ∉ points D, f z = 0) → gradient f z = 0 := fun {f} hf =>
        gradient_zero_off fun h => hc (closure_mono (fun w hw => by by_contra h; exact hw (hf w h)) h)
      simp only [key (h0 _), key hv]
      exact tendsto_const_nhds

/-! ## The cutoff in the half-disk -/

/-- The push of the lower half-plane to the real line. -/
def lift (z : ℂ) : ℂ := ⟨z.re, max 0 z.im⟩

theorem lift_lip : LipschitzWith 1 lift := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Complex.dist_eq_re_im, Complex.dist_eq_re_im]
  refine Real.sqrt_le_sqrt (add_le_add le_rfl (sq_le_sq.2 ?_))
  show |max 0 x.im - max 0 y.im| ≤ |x.im - y.im|
  rw [max_comm 0, max_comm 0]
  exact abs_max_sub_max_le_abs x.im y.im 0

theorem half_bdd (x r : ℝ) : Bornology.IsBounded (points (halfBallW x r)) :=
  Metric.isBounded_ball.subset fun _ hz => hz.1

theorem half_front (x r : ℝ) : volume (frontier (points (halfBallW x r))) = 0 :=
  ((convex_ball (x : ℂ) r).inter (convex_halfSpace_im_gt 0)).addHaar_frontier _

/-- **The cutoff.** -/
theorem exists_cut_zero {x r r' : ℝ} (hr : r' < r) {g : ℂ → ℝ} (hg : (Cell.half x r).Reg g)
    (h0 : ∀ y : ℝ, |y - x| < r → g y = 0) :
    ∃ v : ℂ → ℝ, (∃ L, LipschitzWith L v) ∧ (∀ z ∉ points (halfBallW x r), v z = 0) ∧
      ∀ z ∈ points (halfBallW x r'), v z = g z := by
  obtain ⟨w, ⟨⟨L, hL⟩, -, hs⟩, hw⟩ := exists_cut (Cell.half x r) (s := (r' + r) / 2) (by show _ < r; linarith) hg
  obtain ⟨f, ⟨L', hL'⟩, hf1, hf2, hf3⟩ := cut_lip hL (x : ℂ) (s := r') (t := (3 * r' + r) / 4) (by linarith)
  have hoff : ∀ z : ℂ, (3 * r' + r) / 4 < dist z x → f z = 0 := fun z hz => by
    by_contra h
    exact absurd (Metric.mem_closedBall.1 (hf1 (subset_tsupport _ h))) (not_le.2 hz)
  have hd : ∀ y : ℝ, dist (y : ℂ) (x : ℂ) = |y - x| := fun y => by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hreal : ∀ y : ℝ, f y = 0 := by
    intro y
    by_cases h : |y - x| < (r' + r) / 2
    · refine hf3 _ ?_
      have hy : (y : ℂ) ∈ (Cell.half x r).body := ⟨by rw [Metric.mem_ball, hd]; linarith, by simp⟩
      rw [hw _ hy (by show dist (y : ℂ) (x : ℂ) < _; rw [hd]; exact h)]
      exact h0 y (by linarith)
    · exact hoff _ (by rw [hd]; linarith [not_lt.1 h])
  have hlift : ∀ {z : ℂ}, 0 < z.im → lift z = z := fun {z} hz => by
    apply Complex.ext
    · rfl
    · exact max_eq_right hz.le
  refine ⟨fun z => f (lift z), ⟨L' * 1, hL'.comp lift_lip⟩, fun z hz => ?_, fun z hz => ?_⟩
  · show f (lift z) = 0
    by_cases h : 0 < z.im
    · rw [hlift h]
      refine hoff z ?_
      have h1 : ¬ dist z x < r := fun h1 => hz ⟨h1, h⟩
      linarith [not_lt.1 h1]
    · have e : lift z = (z.re : ℂ) := by
        apply Complex.ext
        · rfl
        · show max 0 z.im = 0
          exact max_eq_left (not_lt.1 h)
      rw [e, hreal]
  · have h1 : dist z x < r' := hz.1
    have h2 : 0 < z.im := hz.2
    show f (lift z) = g z
    rw [hlift h2, hf2 z h1]
    exact hw z ⟨by rw [Metric.mem_ball]; linarith, h2.le⟩ (by show dist z (x : ℂ) < _; linarith)

/-! ## The equivalence -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem zb_of_gff {Z : Ω → Fld D} (hZ : GFF P Z (fun _ => 0)) : LQGMetric.IsZeroBoundaryGFF D Z P := by
  refine ⟨hZ.2.1, ?_⟩
  simpa using hZ.2.2

/-- One Lipschitz function which is zero off a bounded `D`. -/
theorem equi_zero (hb : Bornology.IsBounded (points D)) (hfr : volume (frontier (points D)) = 0) {Z : Ω → Fld D}
    (hZ : LQGMetric.IsZeroBoundaryGFF D Z P) (hL : LipschitzWith L v) (hv : ∀ z ∉ points D, v z = 0) :
    Equi (P.map fun ω => Z ω + regular D v) (P.map Z) := by
  have H := zb_cg hZ
  obtain ⟨X, hX, -⟩ := dir_lip_whole (base_disk hb) H (fun φ _ => (zb_sq hZ φ).trans (zbForm_apply _ φ φ).symm)
    (finE_zero hb hfr hL hv)
  exact equi_of_tilt hX.meas H.meas (law_field H (hL.continuous.locallyIntegrable.locallyIntegrableOn _) hX)

/-- **3.J2 for one function.** -/
theorem equi_edge {x r r' : ℝ} (hr : r' < r) {Z : Ω → Fld (halfBallW x r)} (hZ : GFF P Z (fun _ => 0)) {g : ℂ → ℝ}
    (hg : (Cell.half x r).Reg g) (h0 : ∀ y : ℝ, |y - x| < r → g y = 0) :
    Equi (P.map fun ω => restrictField (halfBallW x r') (Z ω + regular (halfBallW x r) g))
      (P.map fun ω => restrictField (halfBallW x r') (Z ω)) := by
  obtain ⟨v, ⟨L, hL⟩, hv, hvg⟩ := exists_cut_zero hr hg h0
  have hle : halfBallW x r' ≤ halfBallW x r := fun w hw => ⟨Metric.ball_subset_ball hr.le hw.1, hw.2⟩
  have hR := Lib.N2_3R.measurable_restrictField hle
  have h1 := (equi_zero (half_bdd x r) (half_front x r) (zb_of_gff hZ) hL hv).map hR
  have hZa : Measurable fun ω => Z ω + regular (halfBallW x r) v := (Lib.N25_2.measurable_add_fld _).comp hZ.2.1
  rw [Measure.map_map hR hZa, Measure.map_map hR hZ.2.1] at h1
  have hgl : LocallyIntegrableOn g (points (halfBallW x r)) := reg_loc (Cell.half x r) hg
  have e : (fun ω => restrictField (halfBallW x r') (Z ω + regular (halfBallW x r) g)) =
      restrictField (halfBallW x r') ∘ fun ω => Z ω + regular (halfBallW x r) v := by
    funext ω
    refine DFunLike.ext _ _ fun φ => ?_
    show restrictField (halfBallW x r') (Z ω + regular (halfBallW x r) g) φ =
      restrictField (halfBallW x r') (Z ω + regular (halfBallW x r) v) φ
    rw [restrict_eval hle, restrict_eval hle]
    show Z ω _ + regular (halfBallW x r) g _ = Z ω _ + regular (halfBallW x r) v _
    rw [regular_eval hgl, regular_eval (hL.continuous.locallyIntegrable.locallyIntegrableOn _)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [asTest_apply hle]
    by_cases hz : z ∈ points (halfBallW x r')
    · rw [hvg z hz]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h), mul_zero, mul_zero]
  rw [e]
  exact h1

/-- **An independent parameter**: if for every value `t` the laws of `F(t, Z)` and `G(t, Z)` are equivalent, so are the joint laws with `T`. -/
theorem equi_param {E A B : Type} [MeasurableSpace E] [MeasurableSpace A] [MeasurableSpace B] [IsProbabilityMeasure P] {T : Ω → E}
    {Z : Ω → A} (hT : AEMeasurable T P) (hZ : Measurable Z) (hi : IndepFun Z T P) {F G : E × A → B} (hF : Measurable F)
    (hG : Measurable G) (h : ∀ t, P.map (fun ω => F (t, Z ω)) ≪ P.map fun ω => G (t, Z ω)) :
    P.map (fun ω => (T ω, F (T ω, Z ω))) ≪ P.map fun ω => (T ω, G (T ω, Z ω)) := by
  have hj : P.map (fun ω => (T ω, Z ω)) = (P.map T).prod (P.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hT hZ.aemeasurable).1 hi.symm
  have key : ∀ {K : E × A → B}, Measurable K → ∀ {S : Set (E × B)}, MeasurableSet S →
      (P.map fun ω => (T ω, K (T ω, Z ω))) S = ∫⁻ t, (P.map fun ω => K (t, Z ω)) (Prod.mk t ⁻¹' S) ∂(P.map T) := by
    intro K hK S hS
    have hm : Measurable fun q : E × A => (q.1, K q) := measurable_fst.prodMk hK
    have e : P.map (fun ω => (T ω, K (T ω, Z ω))) = (P.map fun ω => (T ω, Z ω)).map fun q => (q.1, K q) :=
      (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (hT.prodMk hZ.aemeasurable)).symm
    rw [e, hj, Measure.map_apply hm hS, Measure.prod_apply (hm hS)]
    refine lintegral_congr fun t => ?_
    have hKt : Measurable fun ω => K (t, Z ω) := (hK.comp measurable_prodMk_left).comp hZ
    rw [Measure.map_apply hZ (measurable_prodMk_left (hm hS)), Measure.map_apply hKt (measurable_prodMk_left hS)]
    rfl
  have hms : ∀ {K : E × A → B}, Measurable K → ∀ {S : Set (E × B)}, MeasurableSet S →
      Measurable fun t => (P.map fun ω => K (t, Z ω)) (Prod.mk t ⁻¹' S) := by
    intro K hK S hS
    have hm : Measurable fun q : E × A => (q.1, K q) := measurable_fst.prodMk hK
    have h1 : Measurable fun t => (P.map Z) (Prod.mk t ⁻¹' ((fun q : E × A => (q.1, K q)) ⁻¹' S)) :=
      measurable_measure_prodMk_left (hm hS)
    convert h1 using 2 with t
    have hKt : Measurable fun ω => K (t, Z ω) := (hK.comp measurable_prodMk_left).comp hZ
    rw [Measure.map_apply hZ (measurable_prodMk_left (hm hS)), Measure.map_apply hKt (measurable_prodMk_left hS)]
    rfl
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
  rw [key hG hS, lintegral_eq_zero_iff (hms hG hS)] at h0
  rw [key hF hS, lintegral_eq_zero_iff (hms hF hS)]
  exact h0.mono fun t ht => h t ht

theorem edge_aux {E : Type} [MeasurableSpace E] {T : Ω → E} {u : E → ℂ → ℝ} {r' r : ℝ} (hr : r' < r) (hT : AEMeasurable T P) {x : ℝ}
    {Z : Ω → Fld (halfBallW x r)} (hZ : GFF P Z (fun _ => 0)) (hi : IndepFun Z T P)
    (hu : ∀ t, SmoothOn (u t) (Metric.ball (x : ℂ) r ∩ {z | 0 ≤ z.im})) (h0 : ∀ (t : E) (y : ℝ), |y - x| < r → u t y = 0)
    (hm : Measurable fun t => regular (halfBallW x r) (u t)) :
    EquivLaw (P.map fun ω => (T ω, restrictField (halfBallW x r') (Z ω + regular (halfBallW x r) (u (T ω)))))
      (P.map fun ω => (T ω, restrictField (halfBallW x r') (Z ω))) := by
  have hP := hZ.1
  have hle : halfBallW x r' ≤ halfBallW x r := fun w hw => ⟨Metric.ball_subset_ball hr.le hw.1, hw.2⟩
  have hR := Lib.N2_3R.measurable_restrictField hle
  have h1 : ∀ t, Equi (P.map fun ω => restrictField (halfBallW x r') (Z ω + regular (halfBallW x r) (u t)))
      (P.map fun ω => restrictField (halfBallW x r') (Z ω)) := fun t =>
    equi_edge hr hZ (reg_aux (Cell.half x r) ((hu t).of_le (by simp))) (h0 t)
  have hF : Measurable fun q : E × Fld (halfBallW x r) => restrictField (halfBallW x r') (q.2 + regular (halfBallW x r) (u q.1)) :=
    hR.comp (measurable_add_two.comp (measurable_snd.prodMk (hm.comp measurable_fst)))
  have hG : Measurable fun q : E × Fld (halfBallW x r) => restrictField (halfBallW x r') q.2 := hR.comp measurable_snd
  exact ⟨equi_param hT hZ.2.1 hi hF hG fun t => (h1 t).1, equi_param hT hZ.2.1 hi hG hF fun t => (h1 t).2⟩

end MoT.S03J2
