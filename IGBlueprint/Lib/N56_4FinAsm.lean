import IGBlueprint.Lib.N56_4FinDsk
import IGBlueprint.Lib.N56_1FinRst
import IGBlueprint.Lib.N24_5D
import IGBlueprint.S20

/-!
# Node 56.4: the assembly

`dl_inward`: from the lifted path to the reciprocal path of the ray at the cut `0`. `n56_4_of_steps`: the node from the thirteen steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_6Fin (Vis le_visits_disk cis_mul)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N45_1Fin (drv)
open IGBlueprint.Lib.N56_1Fin (Col cis_ne)

variable {K ρ : ℝ}

theorem lv_period (W : Angle) (k : ℤ) (j : ℕ) : Lv (fun t => W t + fullTurn * k) j = Lv W j := by
  unfold Lv Vis
  rw [N45_1Fin.radialTip_turn, N45_1Fin.cis_turn]

theorem cis_dist (x y : ℝ) : dist (cis x) (cis y) = 2 * |Real.sin ((x - y) / 2)| := by
  have h1 : cis x - cis y = cis y * (cis (x - y) - 1) := by
    rw [mul_sub, ← cis_mul, mul_one, add_sub_cancel]
  rw [dist_eq_norm, h1, norm_mul, norm_cis, one_mul, ← N45_1Fin.cis_eq, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]

theorem cis_lip : LipschitzWith 1 cis := LipschitzWith.of_dist_le_mul fun x y => by
  rw [cis_dist, Real.dist_eq, NNReal.coe_one, one_mul]
  have := Real.abs_sin_le_abs (x := (x - y) / 2)
  rw [abs_div, abs_two] at this
  linarith

/-- On a short interval the angle does not change the dimension. -/
theorem dim_cis {S : Set ℝ} {p q : ℝ} (hS : S ⊆ Ioo p q) (hpq : q - p ≤ π) : dimH (cis '' S) = dimH S := by
  refine le_antisymm (cis_lip.dimH_image_le S) ?_
  have hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ (π / 2) * dist (cis x) (cis y) := fun x hx y hy => by
    have h1 : |x - y| ≤ π := by rw [abs_le]; constructor <;> linarith [(hS hx).1, (hS hx).2, (hS hy).1, (hS hy).2]
    have h2 := Real.mul_abs_le_abs_sin (x := (x - y) / 2) (by rw [abs_div, abs_two]; linarith)
    rw [cis_dist, Real.dist_eq]
    rw [abs_div, abs_two] at h2
    have hπ := Real.pi_pos
    have h3 : |x - y| / π ≤ |Real.sin ((x - y) / 2)| := by
      refine le_trans (le_of_eq ?_) h2
      field_simp
    rw [div_le_iff₀ hπ] at h3
    linarith
  have hinj : InjOn cis S := fun x hx y hy h => dist_le_zero.1 (by have := hd x hx y hy; rwa [h, dist_self, mul_zero] at this)
  have h3 : LipschitzOnWith (Real.toNNReal (π / 2)) (Function.invFunOn cis S) (cis '' S) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hinj.leftInvOn_invFunOn hx, hinj.leftInvOn_invFunOn hy, Real.coe_toNNReal _ (by positivity)]
    exact hd x hx y hy
  have h4 := h3.dimH_image_le
  rwa [hinj.leftInvOn_invFunOn.image_image] at h4

/-- From local dimensions in the angle to local dimensions in the plane. -/
theorem dim_of {L : Set ℂ} {D : ℝ} (hL : ∀ z ∈ L, ∃ (θ : ℝ) (I : Set ℝ), IsOpen I ∧ θ ∈ I ∧ cis θ = z ∧ ∀ I' ⊆ I, IsOpen I' →
    dimH {x ∈ I' | cis x ∈ L} ≤ ENNReal.ofReal D ∧ ({x ∈ I' | cis x ∈ L}.Nonempty → dimH {x ∈ I' | cis x ∈ L} = ENNReal.ofReal D))
    {U : Set ℂ} (hU : IsOpen U) (hne : (L ∩ U).Nonempty) : dimH (L ∩ U) = ENNReal.ofReal D := by
  have hpi := Real.pi_pos
  have key : ∀ z ∈ L ∩ U, ∃ p q : ℚ, ∃ θ ∈ Ioo (p : ℝ) q, cis θ = z ∧ cis '' {x ∈ Ioo (p : ℝ) q | cis x ∈ L} ⊆ L ∩ U ∧
      dimH (cis '' {x ∈ Ioo (p : ℝ) q | cis x ∈ L}) = ENNReal.ofReal D := by
    rintro z ⟨hz, hzU⟩
    obtain ⟨θ, I, hI, hθ, rfl, h⟩ := hL z hz
    have h1 : I ∩ cis ⁻¹' U ∩ Ioo (θ - 1) (θ + 1) ∈ 𝓝 θ := inter_mem (inter_mem (hI.mem_nhds hθ)
      (cis_lip.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hzU))) (Ioo_mem_nhds (by linarith) (by linarith))
    obtain ⟨l, u, h2, h3⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn h2.1
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h2.2
    have h4 : Ioo (p : ℝ) q ⊆ I ∩ cis ⁻¹' U ∩ Ioo (θ - 1) (θ + 1) := (Ioo_subset_Ioo hp1.le hq2.le).trans h3
    refine ⟨p, q, θ, ⟨hp2, hq1⟩, rfl, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨hx.2, (h4 hx.1).1.2⟩
    · rw [dim_cis (p := θ - 1) (q := θ + 1) (fun x hx => (h4 hx.1).2) (by linarith [Real.pi_gt_three])]
      exact (h _ (fun x hx => (h4 hx).1.1) isOpen_Ioo).2 ⟨θ, ⟨hp2, hq1⟩, hz⟩
  refine le_antisymm ?_ ?_
  · have h1 : L ∩ U ⊆ ⋃ i ∈ {i : ℚ × ℚ | dimH (cis '' {x ∈ Ioo (i.1 : ℝ) i.2 | cis x ∈ L}) ≤ ENNReal.ofReal D},
        cis '' {x ∈ Ioo (i.1 : ℝ) i.2 | cis x ∈ L} := fun z hz => by
      obtain ⟨p, q, θ, h2, h3, -, h4⟩ := key z hz
      exact mem_iUnion₂.2 ⟨(p, q), h4.le, θ, ⟨h2, h3 ▸ hz.1⟩, h3⟩
    refine (dimH_mono h1).trans ?_
    rw [dimH_bUnion (to_countable _)]
    exact iSup₂_le fun i hi => hi
  · obtain ⟨z, hz⟩ := hne
    obtain ⟨p, q, θ, -, -, h3, h4⟩ := key z hz
    exact h4 ▸ dimH_mono h3

/-- The reciprocal path of the ray at the cut `0` is the driver, up to full turns. -/
theorem inward_drv (e : PlaneRay) (j : ℤ) : ∃ n : ℤ, (e.inward 0).W = fun t => drv (fun s => -e.U s + j*fullTurn) 0 t + fullTurn * ((n - j : ℤ) : ℝ) := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, e.w 0 + e.U 0 = fullTurn * n := by
    have h : cis (e.U 0) = cis (cis (e.U 0)).arg := N45_1Fin.eq_cis_arg (norm_cis _)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((N45_1Fin.cis_eq _).trans (h.trans (N45_1Fin.cis_eq _).symm))
    refine ⟨n, ?_⟩
    have h5 : (e.U 0 : ℂ) = (cis (e.U 0)).arg + n * (2 * π) := by
      have : Complex.I * (e.U 0 : ℂ) = Complex.I * ((cis (e.U 0)).arg + n * (2 * π)) := by rw [hn]; ring
      exact mul_left_cancel₀ Complex.I_ne_zero this
    have h6 : e.U 0 = (cis (e.U 0)).arg + n * (2 * π) := by exact_mod_cast h5
    show -(cis (e.U 0)).arg + e.U 0 = 2 * π * n
    linarith
  refine ⟨n, funext fun t => ?_⟩
  show e.w 0 - (e.U (0 + t) - e.U 0) = -e.U (0 + t) + j*fullTurn + fullTurn * ((n - j : ℤ) : ℝ)
  push_cast
  linarith

theorem lv_inward (e : PlaneRay) (j : ℤ) (i : ℕ) : Lv (e.inward 0).W i = Lv (drv (fun s => -e.U s + j*fullTurn) 0) i := by
  obtain ⟨n, hW⟩ := inward_drv e j
  rw [hW]; exact lv_period _ _ _

theorem dl_inward (s1 : ColStep) (s2 : LocStep) {e : PlaneRay} {a c : Passage} {j : ℤ} (h1 : Lf K ρ a c (e.logInward j))
    (h2 : Dr (e.logInward j) fun s => -e.U s + j*fullTurn)
    (h3 : (e.logInward j).separator (fun s => -e.U s + j*fullTurn) (fun s => -e.V s + j*fullTurn)) (h4 : ¬ (e.logInward j).openEnd)
    (h5 : Acc (e.logInward j) fun s => -e.U s + j*fullTurn) :
    Dl K ρ (e.inward 0) := by
  have hL := lv_inward e j
  obtain ⟨n, hW⟩ := inward_drv e j
  set w : ℝ → ℝ := fun s => -e.U s + j*fullTurn with hw
  refine ⟨fun t ht => ?_, fun i h7 h6 U hU hne => ?_⟩
  · rw [hL] at ht
    have e1 : (e.inward 0).tip t = radialTip (drv w 0) t := by
      show radialTip (e.inward 0).W t = _; rw [hW, N45_1Fin.radialTip_turn]
    rw [e1] at ht
    have h7 := s1 K ρ a c _ w _ h1 h2 h3 h4 t ht
    have h8 : (e.inward 0).V 0 t = (-e.V t + j*fullTurn) + fullTurn * ((n - j : ℤ) : ℝ) := by
      have h9 : (e.inward 0).V 0 t = (e.inward 0).W t - e.X (0 + t) := by simp [PlaneRay.inward]
      rw [h9, hW]
      show -e.U (0 + t) + j*fullTurn + fullTurn * ((n - j : ℤ) : ℝ) - e.X (0 + t) = _
      unfold PlaneRay.V; rw [zero_add]; ring
    unfold Col
    rw [h8, N45_1Fin.cis_turn, h7, hW, N45_1Fin.cis_turn]
    show cis (w t) = cis (w (0 + t)); rw [zero_add]
  · rw [hL] at hne ⊢
    exact dim_of (s2 K ρ a c _ w h1 h2 h5 i h7 h6) hU hne

/-- A ray with a point of `m + 1` visits has a rational cut with a circle point of `m` visits. -/
theorem rich (s13 : VisStep) {e : PlaneRay} {m : ℕ} (hg : e.generated) (hl : Tendsto e.η atTop (Bornology.cobounded ℂ)) (hm : 2 ≤ m)
    (hJ : bankJ K ρ = m + 1) (hM : planeMultiplicity e (bankJ K ρ))
    (h : ∀ q : ℚ, ∃ (a c : Passage) (j : ℤ), Lf K ρ a c ((e.viewedAt q).logInward j) ∧
      Dr ((e.viewedAt q).logInward j) (fun s => -(e.viewedAt q).U s + j*fullTurn) ∧
      Acc ((e.viewedAt q).logInward j) (fun s => -(e.viewedAt q).U s + j*fullTurn)) :
    ∃ q : ℚ, (Lv ((e.viewedAt q).inward 0).W m).Nonempty := by
  obtain ⟨-, x, hx, hx'⟩ := hM
  induction x using OnePoint.rec with
  | infty => exact absurd (Or.inr rfl) hx
  | coe z =>
    have hz : z ≠ 0 := fun h => hx (by rw [h]; exact .inl rfl)
    rw [hJ] at hx'
    obtain ⟨t, ht, htz⟩ := (N38_6Fin.le_visits_plane hg hl hz (m + 1)).1 hx'.ge
    have h2 : ¬ N38_6Fin.VisP e (m + 2) z := fun h => by
      have h3 := ((N38_6Fin.le_visits_plane hg hl hz (m + 2)).2 h).trans hx'.le
      have : m + 2 ≤ m + 1 := by exact_mod_cast h3
      omega
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (ht (show (0 : Fin (m+1)) < ⟨1, by omega⟩ from by simp [Fin.lt_def]))
    have hqz : e.η q ≠ z := fun hq => h2 (by
      have h3 : (q:ℝ) ∉ Finset.univ.image t := fun h => by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
        rw [← hi] at hq1 hq2
        have a1 := ht.lt_iff_lt.1 hq1
        have a2 := ht.lt_iff_lt.1 hq2
        rw [Fin.lt_def] at a1 a2
        simp at a1 a2; omega
      have h4 : (insert (q:ℝ) (Finset.univ.image t)).card = m + 2 := by
        rw [Finset.card_insert_of_notMem h3, Finset.card_image_of_injective _ ht.injective, Finset.card_univ, Fintype.card_fin]
      refine ⟨_, (Finset.orderEmbOfFin _ h4).strictMono, fun i => ?_⟩
      rcases Finset.mem_insert.1 (Finset.orderEmbOfFin_mem _ h4 i) with e1 | e1
      · rw [e1]; exact hq
      · obtain ⟨i', -, hi⟩ := Finset.mem_image.1 e1
        rw [← hi]; exact htz i')
    obtain ⟨a, c, j, h3, h4, h5⟩ := h q
    refine ⟨q, ?_⟩
    rw [lv_inward _ j]
    have hX : ∀ s, ((e.viewedAt q).logInward j).X s = ((Real.exp (-q) : ℂ) * e.η (s + q))⁻¹ := fun s => rfl
    have hpos : ∀ i : Fin m, 0 < t i.succ - q := fun i => by
      have : t ⟨1, by omega⟩ ≤ t i.succ := ht.monotone (by rw [Fin.le_def]; simp)
      linarith
    refine s13 K ρ a c _ _ h3 h4 h5 (by omega) m (t 0 - q) (fun i => NNReal.mk (t i.succ - q) (hpos i).le) hm (by linarith) (fun i i' h => ?_)
      (fun i => ⟨hpos i, ?_⟩) ?_
    · rw [← NNReal.coe_lt_coe]; show t i.succ - q < t i'.succ - q
      linarith [ht (Fin.succ_lt_succ_iff.2 h)]
    · rw [hX, hX, NNReal.coe_mk, sub_add_cancel, sub_add_cancel, htz, htz]
    · rw [hX, hX, zero_add, sub_add_cancel, htz]
      intro h
      exact hqz (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (inv_injective h))

theorem sided_Icc {v : ℝ} (hv : sidedStart v) : v ∈ Icc (0 : ℝ) (2 * π) := by
  rcases hv with rfl | rfl
  · exact ⟨by unfold fullTurn; positivity, le_rfl⟩
  · exact ⟨le_rfl, by positivity⟩

/-- **The assembly.** -/
theorem n56_4_of_steps (s1 : ColStep) (s2 : LocStep) (s3 : RayStep) (s4 : RimStep) (s5 : GapStep) (s6 : DenStep) (s7 : BackStep)
    (s8 : MirStep) (s9 : DriftStep) (s10 : TurnStep) (s11 : HitStep) (s12 : PlnStep) (s13 : VisStep) (h : Inw) : Shared56_4 := by
  intro K r₀ μ hK hr₀ w v hv P
  have hK4 := hK.1
  have hK0 : 0 < K := by linarith
  have hl := N55_1Fin.lam_pos hK4
  set ρ := r₀ / lam K - 2 with hρd
  have hr : crit K < ρ := by
    have h1 := hr₀.1
    rw [N55_1Fin.period_dual hK4, ← lt_div_iff₀ hl] at h1
    unfold crit; linarith
  have h0 : ρ < 0 := by
    have h1 := hr₀.2
    rw [← div_lt_iff₀ hl] at h1
    linarith
  have hρ : -2 < ρ := by unfold crit at hr; linarith
  have hdl : ∀ μ w, ∀ x ∈ Icc (0:ℝ) (2 * π), ∀ᵐ r ∂OneRadial K ρ μ w x, Dl K ρ r := fun μ w x hx => by
    have h1 : ∀ᵐ e ∂wpLaw K ρ (-μ), Dl K ρ (e.inward 0) := by
      filter_upwards [s3 h K ρ (-μ) hK hr h0] with e ⟨a, c, j, h1, h2, h3, h4, h5⟩ using dl_inward s1 s2 h1 h2 h3 h4 h5
    have h2 := s6 _ dl_inv K ρ (- -μ) hK0 hρ (s5 _ dl_inv K ρ (-μ) hK0 hρ h1) w x hx
    rw [neg_neg] at h2
    filter_upwards [h2, N23_1Fin.ae_allGen (w := w) (μ := μ) hK0 hρ hx] with r a1 a2
    exact s7 K ρ r a2 fun ε hε => by
      exact a1 ε hε
  have hrim : ∀ w, ∀ x ∈ Icc (0:ℝ) (2 * π), ∀ᵐ r ∂OneRadial K ρ μ w x, diskMultiplicity r (bankJ K ρ) := by
    have h1 := (N38_6Fin.n38_6 K ρ (-μ) _ hK4 hr (s4 h K ρ (-μ) hK hr h0)).1
    rw [neg_neg] at h1
    exact h1
  have hJ0 : ∀ {r : Radial}, AllGen r.W → Tendsto r.tip atTop (𝓝 0) → diskMultiplicity r (bankJ K ρ) → Lv r.W (bankJ K ρ) = ∅ := fun {r} hA ht hM =>
    eq_empty_iff_forall_notMem.2 fun z hz => by
      have h1 := hM.2 (pt z) ⟨z, hz.1, rfl⟩ fun e => hz.2.1 (OnePoint.coe_injective e)
      have h2 := ((le_visits_disk hA ht (circle_ne hz.1) _).2 hz.2.2).trans h1
      have h3 : bankJ K ρ ≤ bankJ K ρ - 1 := by exact_mod_cast h2
      have := two_le_J hr hK4 h0
      omega
  refine ⟨?_, fun j h1 h2 => ?_⟩
  · filter_upwards [hdl μ w v (sided_Icc hv), hrim w v (sided_Icc hv), s8 K ρ μ w v hK hr h0 hv,
      N23_1Fin.ae_allGen (w := w) (μ := μ) hK0 hρ (sided_Icc hv), (n20_1 K ρ μ hK0 hρ).1 w v (sided_Icc hv),
      N38_6Fin.gap_moves (w := w) (μ := μ) hK0 hρ (sided_Icc hv)] with r a1 a2 a3 a4 a5 a6
    exact alm_of a4 a5.1 hr hK4 h0 a6.2.2.1 a1 a2 a3.1 a3.2
  · by_contra hn
    have hn0 : P {a | (a.originalLevel j).Nonempty} = 0 := le_antisymm (not_lt.1 hn) bot_le
    set m := bankJ K ρ - 1 with hm
    have hJm : bankJ K ρ = m + 1 := by omega
    have e1 : ∀ᵐ r ∂OneRadial K ρ μ w v, Lv r.W m = ∅ := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hn0, hdl μ w v (sided_Icc hv), hrim w v (sided_Icc hv),
        N23_1Fin.ae_allGen (w := w) (μ := μ) hK0 hρ (sided_Icc hv), (n20_1 K ρ μ hK0 hρ).1 w v (sided_Icc hv)] with r a1 a2 a3 a4 a5
      have := empty_of a4 a5.1 hr hK4 a2 (hJ0 a4 a5.1 a3) h1 h2 (not_nonempty_iff_eq_empty.1 a1)
      exact subset_empty_iff.1 (this ▸ lv_mono (by omega))
    obtain ⟨e2, e3⟩ := s10 K ρ μ w v m hK0 hρ (sided_Icc hv) e1
    have hv2 : 2 * π - v ∈ Icc (0:ℝ) (2 * π) := ⟨by linarith [(sided_Icc hv).2], by linarith [(sided_Icc hv).1]⟩
    have e4 : ∀ w', ∀ᵐ r ∂OneRadial K ρ μ w' (2 * π - v), Lv r.W m = ∅ := fun w' => s9 K ρ (-μ) μ w' _ m hK0 hρ hv2 (e3 w')
    have e5 : ∀ v', sidedStart v' → ∀ w, ∀ᵐ r ∂OneRadial K ρ μ w v', Lv r.W m = ∅ := fun v' hv' w' => by
      by_cases hvv : v' = v
      · rw [hvv]; exact e2 w'
      · have : v' = 2 * π - v := by
          rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl
          · exact absurd rfl hvv
          · unfold fullTurn; ring
          · unfold fullTurn; ring
          · exact absurd rfl hvv
        rw [this]; exact e4 w'
    have e6 : ∀ w, ∀ x ∈ Icc (0:ℝ) (2 * π), ∀ᵐ r ∂OneRadial K ρ μ w x, Lv r.W m = ∅ := fun w x hx =>
      s11 K ρ μ m hK0 hρ (by omega) (by omega) (dim_pos hr hK4 (by omega) (by omega)) e5 w x hx (hdl μ w x hx)
    have e7 := s12 K ρ (-μ) m hK0 hρ (by rw [neg_neg]; exact e6)
    have hP := N38_6Fin.wp_law' (-μ) hK0 hρ
    have := hP.1
    have e8 : ∀ᵐ e ∂wpLaw K ρ (-μ), ∀ q : ℚ, ∃ (a c : Passage) (j : ℤ), Lf K ρ a c ((e.viewedAt q).logInward j) ∧
        Dr ((e.viewedAt q).logInward j) (fun s => -(e.viewedAt q).U s + j*fullTurn) ∧
        Acc ((e.viewedAt q).logInward j) (fun s => -(e.viewedAt q).U s + j*fullTurn) := by
      refine ae_all_iff.2 fun q => ?_
      have h3 := (hP.2.2 q).1
      refine (ae_of_ae_map (N24_5.measurable_viewedAt q).aemeasurable (by rw [h3]; exact s3 h K ρ (-μ) hK hr h0)).mono fun e he => ?_
      obtain ⟨a, c, j, h1, h2, -, -, h5⟩ := he
      exact ⟨a, c, j, h1, h2, h5⟩
    obtain ⟨e, a1, a2, a3, a4⟩ := (e7.and (e8.and ((s4 h K ρ (-μ) hK hr h0).and (N38_6Fin.wp_reg (-μ) hK0 hρ)))).exists
    obtain ⟨q, hq⟩ := rich s13 a4.1 a4.2.1 (by omega) hJm a3 a2
    exact not_nonempty_empty (a1 q ▸ hq)

end IGBlueprint.Lib.N56_4Fin
