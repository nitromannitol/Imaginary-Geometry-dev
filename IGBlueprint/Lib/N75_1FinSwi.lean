import IGBlueprint.Lib.N75_1FinRd
import IGBlueprint.Lib.N75_1FinMs

/-!
# Node 75.1: the switched law is a weighted law

`switch_path`: a law which has drift `μ` on `[-n,n]` and drift zero before and after gives the path the same law as the stationary law at drift
zero, weighted by the density of Cameron and Martin of the noise on `[-n,n]`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N75_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N73_1Fin

variable {q ρ μ : ℝ}

/-- The inward view, measurable in the ray. -/
def iv (s : ℝ) (e : PlaneRay) : Radial := (planeContinuous e).inward s

theorem measurable_iv (s : ℝ) : Measurable (iv s) :=
  measurable_inward_of_cont measurable_planeContinuous planeContinuous_cont measurable_const

theorem iv_eq {e : PlaneRay} (h : e.generated ∧ Continuous e.X) (s : ℝ) : iv s e = e.inward s := by
  have hc : e ∈ planeCont := ⟨continuous_of_generated h.1, h.2⟩
  unfold iv
  rw [planeContinuous, if_pos hc]

/-- The noise at drift zero. -/
def ns (q ρ : ℝ) (e : PlaneRay) (t : ℝ) : ℝ := readNoise q ρ 0 e t

/-- The density of the drift `μ` on `[-n,n]`. -/
def zn (q ρ μ : ℝ) (n : ℕ) (e : PlaneRay) : ℝ :=
  Real.exp (Real.sqrt q*μ*(ns q ρ e n-ns q ρ e (-(n : ℝ))) - (Real.sqrt q*μ)^2*(2*n)/2)

theorem nr_inward (e : PlaneRay) (s : ℝ) (t : ℝ≥0) : nr q ρ (e.inward s) t - nr q ρ (e.inward s) 0 = ns q ρ e (s+t) - ns q ρ e s := by
  simp only [nr, ns, readNoise, PlaneRay.inward, ite_true, NNReal.coe_zero, add_zero]
  ring

theorem len (n : ℕ) : (((n : ℝ) - -(n : ℝ)).toNNReal : ℝ) = 2*n := by
  rw [Real.coe_toNNReal _ (by linarith [Nat.cast_nonneg (α := ℝ) n])]; ring

theorem wr_inward (n : ℕ) (e : PlaneRay) :
    wr q ρ (Real.sqrt q*μ) ((n : ℝ) - -(n : ℝ)).toNNReal (e.inward (-(n : ℝ))) = zn q ρ μ n e := by
  unfold wr zn
  rw [nr_inward, len, show -(n : ℝ)+2*n = n by ring]

/-- The density read from the past at `n`. -/
def zp (q ρ μ : ℝ) (n : ℕ) (p : PastP) : ℝ :=
  Real.exp (Real.sqrt q*μ*(((ρ+2)/2*(liftM (fun r => (p r).1) n - liftM (fun r => (p r).1) (-(n : ℝ)))
    + ρ/2*((p n).2.1-(p (-(n : ℝ))).2.1))/Real.sqrt q) - (Real.sqrt q*μ)^2*(2*n)/2)

theorem measurable_zp (n : ℕ) : Measurable (zp q ρ μ n) := by
  have h1 : Measurable fun p : PastP => fun r => (p r).1 := Measurable.of_eval fun r => measurable_fst.comp (measurable_pi_apply r)
  have h2 (t : ℝ) : Measurable fun p : PastP => (p t).2.1 := measurable_fst.comp (measurable_snd.comp (measurable_pi_apply t))
  exact Real.measurable_exp.comp ((((((((measurable_liftM _).comp h1).sub ((measurable_liftM _).comp h1)).const_mul _).add
    (((h2 _).sub (h2 _)).const_mul _)).div_const _).const_mul _).sub_const _)

theorem zp_past {e : PlaneRay} (hU : Continuous e.U) (n : ℕ) : zp q ρ μ n (e.past n) = zn q ρ μ n e := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h := fun t => liftM_eq (U := fun r => e.U (min r n)) (hU.comp (continuous_id.min continuous_const)) t
  unfold zp zn ns readNoise
  simp only [PlaneRay.past]
  rw [h, h, min_self, min_eq_left (show -(n : ℝ) ≤ n by linarith)]
  congr 2
  ring

theorem measurable_zn (n : ℕ) : Measurable (zn q ρ μ n) :=
  Real.measurable_exp.comp ((((measurable_readNoise q ρ 0 _).sub (measurable_readNoise q ρ 0 _)).const_mul _).sub_const _)

/-! ### Laws of rays from laws of their angles and tips -/

open scoped Classical in
theorem ray_law_eq {P Q : Measure PlaneRay} (hP : ∀ᵐ a ∂P, a ∈ planeCont) (hQ : ∀ᵐ a ∂Q, a ∈ planeCont)
    (h : P.map (fun a => (a.U, a.X, a.η)) = Q.map (fun a => (a.U, a.X, a.η))) : P = Q := by
  have hT := measurable_planeTuple
  have h3 : Measurable fun a : PlaneRay => (a.U, a.X, a.η) := measurable_planeU.prodMk (measurable_planeX.prodMk measurable_planeη)
  let c (x : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ)) := (x.1, x.2.1, x.2.2, true, true)
  have hc : Measurable c := measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_snd.comp measurable_snd).prodMk measurable_const))
  have key (M : Measure PlaneRay) (hM : ∀ᵐ a ∂M, a ∈ planeCont) :
      M.map (fun a : PlaneRay => (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X))) =
        (M.map fun a => (a.U, a.X, a.η)).map c := by
    rw [Measure.map_map hc h3]
    refine Measure.map_congr (hM.mono fun a ha => ?_)
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext (decide_eq_true ha.1) (decide_eq_true ha.2))))
  ext S hS
  obtain ⟨B, hB, rfl⟩ := hS
  have h4 := congrArg (fun M => M B) ((key P hP).trans ((congrArg (fun M => M.map c) h).trans (key Q hQ).symm))
  simpa only [Measure.map_apply hT hB] using h4

/-- The ray with the normalized driver. -/
def nm (t : ℝ) (e : PlaneRay) : PlaneRay := rdA t (e.past t, two (iv t e))

theorem nm_ae {b : Prop} {M : Measure PlaneRay} (hM : ∀ᵐ r ∂M, Good b r ∧ Continuous r.X) (t : ℝ) :
    ∀ᵐ r ∂M, (nm t r).path = r.path ∧ nm t r ∈ N24_5.RegSet ∧ nm t r ∈ planeCont := by
  filter_upwards [hM] with r hr
  unfold nm
  rw [iv_eq ⟨hr.1.gen,hr.2⟩]
  exact rd_path hr.1.gen hr.1.trans hr.2

theorem nm_meas {b : Prop} {M : Measure PlaneRay} (hM : ∀ᵐ r ∂M, Good b r ∧ Continuous r.X) (t : ℝ) : AEMeasurable (nm t) M := by
  have hE : Measurable fun e : PlaneRay => (e.past t, two (iv t e)) := (measurable_past t).prodMk (measurable_two.comp (measurable_iv t))
  refine aemeasurable_plane_of_paths ((measurable_rdU t).comp hE) ((measurable_rdX t).comp hE)
    ((Measurable.of_eval fun r => (measurable_exteriorTipM r).comp (measurable_rdU t)).comp hE) ?_
  exact (nm_ae hM t).mono fun r hr => hr.2.2

theorem path_law {b : Prop} {M : Measure PlaneRay} (hM : ∀ᵐ r ∂M, Good b r ∧ Continuous r.X) {t : ℝ} :
    M.map PlaneRay.path = (M.map (nm t)).map N24_5.pathM := by
  rw [AEMeasurable.map_map_of_aemeasurable N24_5.measurable_pathM.aemeasurable (nm_meas hM t)]
  refine Measure.map_congr ((nm_ae hM t).mono fun r hr => ?_)
  rw [← hr.1]
  exact N24_5.path_eq_pathM hr.2.1

theorem nm_law {b : Prop} {P Q : Measure PlaneRay} (hP : ∀ᵐ r ∂P, Good b r ∧ Continuous r.X) (hQ : ∀ᵐ r ∂Q, Good b r ∧ Continuous r.X) {t : ℝ}
    (h : P.map (fun e => (e.past t, two (iv t e))) = Q.map (fun e => (e.past t, two (iv t e)))) : P.map (nm t) = Q.map (nm t) := by
  have hE : Measurable fun e : PlaneRay => (e.past t, two (iv t e)) := (measurable_past t).prodMk (measurable_two.comp (measurable_iv t))
  have h3 : Measurable fun a : PlaneRay => (a.U, a.X, a.η) := measurable_planeU.prodMk (measurable_planeX.prodMk measurable_planeη)
  let g (y : PastP × Two) := (rdU t y, rdX t y, exteriorTipM (rdU t y))
  have hg : Measurable g := (measurable_rdU t).prodMk ((measurable_rdX t).prodMk
    (Measurable.of_eval fun r => (measurable_exteriorTipM r).comp (measurable_rdU t)))
  have hc (M : Measure PlaneRay) (hM : ∀ᵐ r ∂M, Good b r ∧ Continuous r.X) : ∀ᵐ a ∂M.map (nm t), a ∈ planeCont :=
    (ae_map_iff (nm_meas hM t) measurableSet_planeCont).2 ((nm_ae hM t).mono fun _ h => h.2.2)
  have key (M : Measure PlaneRay) (hM : ∀ᵐ r ∂M, Good b r ∧ Continuous r.X) :
      (M.map (nm t)).map (fun a => (a.U, a.X, a.η)) = (M.map fun e => (e.past t, two (iv t e))).map g := by
    rw [AEMeasurable.map_map_of_aemeasurable h3.aemeasurable (nm_meas hM t), Measure.map_map hg hE]
    rfl
  exact ray_law_eq (hc P hP) (hc Q hQ) (by rw [key P hP, key Q hQ, h])

section
variable (hq : 0 < q) (hρ : -2 < ρ)
include hq hρ

/-- The joint law of the past and the view for a law with a restart at `s`. -/
theorem joint_restart {P : Measure PlaneRay} [IsProbabilityMeasure P] (hg : ∀ᵐ a ∂P, a.generated ∧ Continuous a.X) {s : ℝ}
    (h : PlaneRestart q ρ μ P (fun _ => s)) : P.map (fun e => (e.past s, iv s e)) =
      (P.map fun e => e.past s) ⊗ₘ ker ((measurable_fut (μ := μ) hq hρ).comp (measurable_stP s)) := by
  have h1 := given_past_of_restart hq hρ (hg.mono fun _ h => h.1) h
  have h2 : Given P (fun a => a.past s) (iv s) (fun p => fut q ρ μ (stP s p)) :=
    RMk.given_congr h1 (EventuallyEq.refl _ _) (hg.mono fun a ha => (iv_eq ha s).symm)
  exact given_joint h2 _ fun _ => fut_prob hq hρ _

/-- **The law of the path under a switch.** -/
theorem switch_path {P : Measure PlaneRay} {n : ℕ} (hn : 0 < n) (hS : switchedPlaneLaw q ρ 0 ρ μ n P)
    (hP : ∀ᵐ r ∂P, Good (avoid q ≤ ρ) r ∧ Continuous r.X) (h0 : ∀ᵐ r ∂wpLaw q ρ 0, Good (avoid q ≤ ρ) r) :
    IsProbabilityMeasure (weight (wpLaw q ρ 0) (zn q ρ μ n)) ∧
    P.map PlaneRay.path = (weight (wpLaw q ρ 0) (zn q ρ μ n)).map PlaneRay.path := by
  obtain ⟨hPp,-,h1,h2,h3⟩ := hS
  haveI := hPp
  haveI := wp_prob (μ := 0) hq hρ
  have hnn : -(n : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnl : -(n : ℝ) < n := by have : (0 : ℝ) < n := Nat.cast_pos.2 hn; linarith
  set P₀ := wpLaw q ρ 0
  set s : ℝ := -(n : ℝ) with hs
  set z : ℝ≥0 := ((n : ℝ)-s).toNNReal with hz
  have g0 : ∀ᵐ a ∂P₀, a.generated ∧ Continuous a.X := wp_gen hq hρ
  have gP : ∀ᵐ a ∂P, a.generated ∧ Continuous a.X := hP.mono fun _ h => ⟨h.1.gen,h.2⟩
  have hgp : Measurable fun r : Radial => r.past z := measurable_radialPast z
  -- the window
  let k' : PastP → Measure (Angle × (ℕ → Angle) × ℝ≥0∞) := fun p => (fut q ρ μ (stP s p)).map fun r => r.past z
  have hk' : Measurable k' := (Measure.measurable_map _ hgp).comp ((measurable_fut hq hρ).comp (measurable_stP s))
  have hp' (p) : IsProbabilityMeasure (k' p) := haveI := fut_prob (μ := μ) hq hρ (stP s p); prob_map hgp.aemeasurable
  have hw : weight P₀ (wr q ρ (Real.sqrt q*μ) z ∘ iv s) = weight P₀ (zn q ρ μ n) := by
    refine withDensity_congr_ae ?_
    filter_upwards [g0] with a ha
    simp only [Function.comp_apply]
    rw [iv_eq ha, wr_inward]
  have hz' : weight P₀ (zp q ρ μ n ∘ fun e => e.past n) = weight P₀ (zn q ρ μ n) := by
    refine withDensity_congr_ae ?_
    filter_upwards [g0] with a ha
    simp only [Function.comp_apply]
    rw [zp_past (continuous_of_generated ha.1).1]
  have hst : ∀ (M : Measure PlaneRay), (∀ᵐ a ∂M, a.generated ∧ Continuous a.X) → ∀ u, ∀ᵐ p ∂M.map (fun e => e.past u), (stP u p).2 ∈ Icc 0 (2*π) := by
    intro M hM u
    have hSm : MeasurableSet {b : PastP | (stP u b).2 ∈ Icc 0 (2 * π)} := (measurable_snd.comp (measurable_stP u)) measurableSet_Icc
    refine (ae_map_iff (measurable_past u).aemeasurable hSm).2 ?_
    filter_upwards [hM] with e he
    rw [stP_past e le_rfl]
    exact mem_Icc_of_generated he.1 u
  have a1 := joint_restart hq hρ g0 (((wp_law 0 hq hρ).2.2 s).2.2)
  have a2 := weight_snd (measurable_past s).aemeasurable (measurable_iv s).aemeasurable (fun _ => fut_prob hq hρ _) a1
    (measurable_wr (q := q) (ρ := ρ) (b := Real.sqrt q*μ) (z := z)) hgp hk' hp' ((hst P₀ g0 s).mono fun p hp => tilt_state hq hρ hp z)
  rw [hw] at a2
  have a3 : P.map (fun e => (e.past s, (iv s e).past z)) = (P₀.map fun e => e.past s) ⊗ₘ ker hk' := by
    have b1 := h2 s ⟨le_rfl,hnl⟩
    have b2 : Given P (fun e => e.past s) (fun e => (iv s e).past z) k' := by
      refine given_kernel_congr (RMk.given_congr b1 (EventuallyEq.refl _ _) (gP.mono fun a ha => ?_)) ?_
      · show (a.inward s).past _ = (iv s a).past z
        rw [iv_eq ha]
      · filter_upwards [hst P gP s] with p hp
        show _ = (fut q ρ μ (stP s p)).map _
        rw [fut_radial hq hρ hp]
        rfl
    rw [given_joint b2 hk' hp', h1.2]
  have hPw : IsProbabilityMeasure (weight P₀ (zn q ρ μ n)) := by
    have hm : AEMeasurable (fun e => (e.past s, (iv s e).past z)) (weight P₀ (zn q ρ μ n)) :=
      ((measurable_past s).prodMk (hgp.comp (measurable_iv s))).aemeasurable
    refine (Measure.isProbabilityMeasure_map_iff hm).1 ?_
    rw [a2, ← a3]
    exact prob_map ((measurable_past s).prodMk (hgp.comp (measurable_iv s))).aemeasurable
  refine ⟨hPw, ?_⟩
  haveI := hPw
  set Pz := weight P₀ (zn q ρ μ n)
  have hac : Pz ≪ P₀ := withDensity_absolutelyContinuous _ _
  have gz : ∀ᵐ a ∂Pz, a.generated ∧ Continuous a.X := hac.ae_le g0
  -- the past at `n`
  have read (M : Measure PlaneRay) (hM : ∀ᵐ a ∂M, a.generated ∧ Continuous a.X) : (M.map fun e => e.past n) =
      (M.map fun e => (e.past s, (iv s e).past z)).map fun y => rdP s n (y.1, twoP y.2) := by
    have hr : Measurable fun y : PastP × (Angle × (ℕ → Angle) × ℝ≥0∞) => rdP s n (y.1, twoP y.2) :=
      (measurable_rdP s n).comp (measurable_fst.prodMk (measurable_twoP.comp measurable_snd))
    have hm : Measurable fun e : PlaneRay => (e.past s, (iv s e).past z) := (measurable_past s).prodMk (hgp.comp (measurable_iv s))
    rw [Measure.map_map hr hm]
    refine Measure.map_congr (hM.mono fun a ha => ?_)
    show a.past n = rdP s n (a.past s, twoP ((iv s a).past z))
    rw [iv_eq ha, rdP_eq ha.1 hnn]
  have c1 : (P.map fun e => e.past n) = Pz.map fun e => e.past n := by rw [read P gP, read Pz gz, a3, a2]
  -- the view from `n`
  have d1 := joint_restart hq hρ g0 (((wp_law 0 hq hρ).2.2 n).2.2)
  haveI : IsFiniteMeasure (weight P₀ (zp q ρ μ n ∘ fun e => e.past n)) := by rw [hz']; infer_instance
  have d2 := weight_fst (measurable_past n).aemeasurable (measurable_iv n).aemeasurable (fun _ => fut_prob hq hρ _) d1 (measurable_zp (q := q) (ρ := ρ) (μ := μ) n)
  rw [hz'] at d2
  have d3 := joint_restart hq hρ gP (h3 n le_rfl)
  have d4 : P.map (fun e => (e.past n, iv n e)) = Pz.map (fun e => (e.past n, iv n e)) := by rw [d3, d2, c1]
  -- the path
  have hE : Measurable fun e : PlaneRay => (e.past n, two (iv n e)) := (measurable_past n).prodMk (measurable_two.comp (measurable_iv n))
  have hY : P.map (fun e => (e.past n, two (iv n e))) = Pz.map (fun e => (e.past n, two (iv n e))) := by
    have ht : Measurable fun y : PastP × Radial => (y.1, two y.2) := measurable_fst.prodMk (measurable_two.comp measurable_snd)
    have hm := (measurable_past (n : ℝ)).prodMk (measurable_iv (n : ℝ))
    have h := congrArg (fun M => M.map fun y : PastP × Radial => (y.1, two y.2)) d4
    simp only [Measure.map_map ht hm] at h
    exact h
  have gz' : ∀ᵐ r ∂Pz, Good (avoid q ≤ ρ) r ∧ Continuous r.X := (show ∀ᵐ r ∂Pz, Good (avoid q ≤ ρ) r from hac.ae_le h0).and (gz.mono fun _ h => h.2)
  rw [path_law (t := n) hP, path_law (t := n) gz', nm_law hP gz' hY]

end

end IGBlueprint.Lib.N75_1Fin
