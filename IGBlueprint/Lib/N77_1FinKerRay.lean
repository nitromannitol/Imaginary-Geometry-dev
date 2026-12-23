import IGBlueprint.Lib.N21_2FinAll
import IGBlueprint.Lib.RepDisk
import IGBlueprint.Lib.N20_0Density

/-!
# Node 77.1: the law of the plane ray is measurable in the coefficient

The seed `sd q ρ β` has the coefficient `β`. The law of the driver and of the separator of its ray is a measurable function of
`β` (`meas_rayUX`). At the time `-n` the initial word has an explicit law, and the inward path is the radial path of the disk
kernel, which is Borel in the word and in `β` together; the driver and the separator after the time `-n` are read from it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N77_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N21_2Fin

/-- The seed with the coefficient `β`. -/
abbrev sd (q ρ β : ℝ) : Seed := ⟨q,ρ,β⟩

variable {q ρ : ℝ}

theorem sd_good (hq : 0 < q) (hρ : -2 < ρ) (β : ℝ) : (sd q ρ β).good := ⟨hq,hρ⟩

/-- A family of images under one jointly measurable map. -/
theorem meas_map {Θ X Y : Type} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y] {μ : Θ → Measure X}
    (hμ : Measurable μ) (hp : ∀ t, IsProbabilityMeasure (μ t)) {f : Θ × X → Y} (hf : Measurable f) :
    Measurable fun t => (μ t).map fun x => f (t,x) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  let κ : Kernel Θ X := ⟨μ,hμ⟩
  have : IsMarkovKernel κ := ⟨hp⟩
  have h : (fun t => ((μ t).map fun x => f (t,x)) E) = fun t => κ t (Prod.mk t ⁻¹' (f ⁻¹' E)) := funext fun t =>
    Measure.map_apply (hf.comp measurable_prodMk_left) hE
  rw [h]
  exact Kernel.measurable_kernel_prodMk_left (hf hE)

/-- The disk kernels, Borel in the word and in the coefficient together. -/
theorem exists_disk (hq : 0 < q) (C : ℝ) : ∃ K : Kernel (ℝ × CircleWord) DiskPair, IsMarkovKernel K ∧
    ∀ β a, a.ordered → K (β,a) = diskK q β C a := by
  obtain ⟨K,hK,h⟩ := exists_fibre RepDisk.probKernelOn_diskK
  have hm : Measurable fun x : ℝ × CircleWord => (x.2,q,x.1,C) := by fun_prop
  exact ⟨K.comap _ hm,inferInstance,fun β a ha => h (a,q,β,C) ⟨hq,ha⟩⟩

/-- The kernel for one coefficient. -/
def at' (K : Kernel (ℝ × CircleWord) DiskPair) (β : ℝ) : Kernel CircleWord DiskPair := K.comap (Prod.mk β) measurable_prodMk_left

instance {K : Kernel (ℝ × CircleWord) DiskPair} [IsMarkovKernel K] (β : ℝ) : IsMarkovKernel (at' K β) := by
  unfold at'; infer_instance

/-! ### The gap law -/

theorem meas_gapLaw (q ρ : ℝ) : Measurable fun β : ℝ => gapLaw q ρ (-β/Real.sqrt q) := by
  let ν : Measure ℝ := volume.restrict (Ioo 0 (2*π))
  let d : ℝ × ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (gapDensity q ρ (-x.1/Real.sqrt q) x.2)
  have hd : Measurable d := by
    unfold d gapDensity
    have h1 : Measurable fun x : ℝ × ℝ => Real.exp (-2*(-x.1/Real.sqrt q)*x.2) := by fun_prop
    have h2 : Measurable fun x : ℝ × ℝ => Real.sin (x.2/2) ^ (2*(ρ+2)/q) :=
      (Real.measurable_sin.comp (measurable_snd.div_const 2)).pow_const _
    exact (h1.mul h2).ennreal_ofReal
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have hw : ∀ (β : ℝ) (A : Set ℝ), MeasurableSet A → weight ν (gapDensity q ρ (-β/Real.sqrt q)) A = ∫⁻ x in A, d (β,x) ∂ν :=
    fun β A hA => withDensity_apply _ hA
  have h : (fun β : ℝ => gapLaw q ρ (-β/Real.sqrt q) E) = fun β => (∫⁻ x in univ, d (β,x) ∂ν)⁻¹ * ∫⁻ x in E, d (β,x) ∂ν := by
    funext β
    unfold gapLaw normalize
    rw [Measure.smul_apply,smul_eq_mul,hw β _ MeasurableSet.univ,hw β _ hE]
  rw [h]
  exact (hd.lintegral_prod_right').inv.mul hd.lintegral_prod_right'

/-! ### The initial word -/

theorem uniform_prob : IsProbabilityMeasure uniformPhase := by
  have := circleAngleLaw_probability
  exact circleAngleLaw_map_phase ▸ (Measure.isProbabilityMeasure_map_iff measurable_circlePhase.aemeasurable).2 inferInstance

/-- The initial word from the phase and the gap. -/
def wordOf (ρ : ℝ) (x : ℂ × ℝ) : CircleWord :=
  let w := -(x.1*cis (-(ρ*x.2/(ρ+2)))).arg
  CircleWord.reciprocal w (w-x.2) ρ

theorem meas_wordOf (ρ : ℝ) : Measurable (wordOf ρ) := by
  have hc : Measurable cis := (by unfold cis; fun_prop)
  have hw : Measurable fun x : ℂ × ℝ => -(x.1*cis (-(ρ*x.2/(ρ+2)))).arg :=
    (Complex.measurable_arg.comp (measurable_fst.mul (hc.comp ((measurable_snd.const_mul ρ).div_const _).neg))).neg
  exact (N21_3.measurable_reciprocal ρ).comp (hw.prodMk (hw.sub measurable_snd))

theorem wordOf_eq (e : PlaneRay) (ρ t : ℝ) : wordOf ρ (e.phase ρ t,e.X t) = e.initial ρ t := by
  have h : e.phase ρ t * cis (-(ρ*e.X t/(ρ+2))) = cis (e.U t) := by
    unfold PlaneRay.phase cis
    rw [←Complex.exp_add]; congr 1; push_cast; ring
  unfold wordOf PlaneRay.initial PlaneRay.v PlaneRay.w fracTurn
  simp only [h]

/-- The law of the initial word at any time. -/
theorem word_law (hq : 0 < q) (hρ : -2 < ρ) (β t : ℝ) : (sd q ρ β).rayLaw.map (fun e => e.initial ρ t) =
    (uniformPhase.prod (gapLaw q ρ (-β/Real.sqrt q))).map (wordOf ρ) := by
  have h : HasLawOn (sd q ρ β).rayLaw (fun e => (e.phase ρ t,e.X t)) (uniformPhase.prod (gapLaw q ρ (-β/Real.sqrt q))) :=
    ((planeLaw (sd_good hq hρ β)).2.2 t).2.1
  have hm := meas_wordOf ρ
  rw [←h.2,AEMeasurable.map_map_of_aemeasurable hm.aemeasurable h.1]
  exact Measure.map_congr (.of_forall fun e => (wordOf_eq e ρ t).symm)

/-! ### The paths after the time `-n` -/

/-- The driver and the separator after the time `-n`, from the inward path. -/
def readUX (n : ℕ) (r : Radial) : (ℝ → ℝ) × (ℝ → ℝ) :=
  let u := fun t : ℝ => (max t (-(n:ℝ)) + n).toNNReal
  (fun t => -r.W (u t) + r.W (u 0) + (cis (-r.W (u 0))).arg,fun t => r.W (u t) - r.V 0 (u t))

theorem meas_readUX (n : ℕ) : Measurable (readUX n) := by
  have hW : ∀ s, Measurable fun r : Radial => r.W s := fun s => (measurable_pi_apply s).comp N20_1T.measurable_W
  have hV : ∀ s, Measurable fun r : Radial => r.V 0 s := fun s =>
    (measurable_pi_apply s).comp ((measurable_pi_apply 0).comp N20_1Z.measurable_V)
  have hc : Measurable cis := by unfold cis; fun_prop
  exact (Measurable.of_eval fun t => ((hW _).neg.add (hW _)).add (Complex.measurable_arg.comp (hc.comp (hW _).neg))).prodMk
    (Measurable.of_eval fun t => (hW _).sub (hV _))

/-- Stop at the time `-n` from below. -/
def clampUX (n : ℕ) (x : (ℝ → ℝ) × (ℝ → ℝ)) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun t => x.1 (max t (-(n:ℝ))),fun t => x.2 (max t (-(n:ℝ))))

theorem meas_clampUX (n : ℕ) : Measurable (clampUX n) :=
  (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk
    (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd)

theorem readUX_inward {e : PlaneRay} (he : e.U 0 = fracTurn (e.U 0)) (n : ℕ) :
    readUX n (e.inward (-(n:ℝ))) = clampUX n (e.U,e.X) := by
  have h (t : ℝ) : -(n:ℝ) + ((max t (-(n:ℝ)) + n).toNNReal : ℝ) = max t (-(n:ℝ)) := by
    rw [Real.coe_toNNReal _ (by linarith [le_max_right t (-(n:ℝ))])]; ring
  have h0 : max 0 (-(n:ℝ)) = 0 := max_eq_left (neg_nonpos.2 n.cast_nonneg)
  have hc : ∀ x y : ℝ, cis (x+y) = cis x * cis y := fun x y => by
    unfold cis; rw [←Complex.exp_add]; congr 1; push_cast; ring
  have hW : ∀ t, (e.inward (-(n:ℝ))).W (max t (-(n:ℝ)) + n).toNNReal =
      e.w (-(n:ℝ)) - (e.U (max t (-(n:ℝ))) - e.U (-(n:ℝ))) := fun t => by
    show e.w _ - (e.U (-(n:ℝ) + _) - _) = _
    rw [h t]
  have hk : cis (-(e.w (-(n:ℝ)) - (e.U 0 - e.U (-(n:ℝ))))) = cis (e.U 0) := by
    have h1 : -(e.w (-(n:ℝ)) - (e.U 0 - e.U (-(n:ℝ)))) = (e.U 0 + -e.U (-(n:ℝ))) + fracTurn (e.U (-(n:ℝ))) := by
      unfold PlaneRay.w; ring
    rw [h1,hc,hc,show cis (fracTurn (e.U (-(n:ℝ)))) = cis (e.U (-(n:ℝ))) from cis_arg_cis _,mul_assoc,←hc]
    simp [cis]
  refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
  · show -(e.inward _).W _ + (e.inward _).W _ + (cis (-(e.inward _).W _)).arg = e.U _
    rw [hW,hW,h0,hk,show (cis (e.U 0)).arg = e.U 0 from he.symm]; ring
  · show (e.inward _).W _ - (e.inward _).V 0 _ = e.X _
    show (e.inward _).W _ - ((e.inward _).W _ - e.X (-(n:ℝ) + _)) = e.X _
    rw [h t]; ring

/-- The law of the initial word at the time `t`, as a kernel in the coefficient. -/
def wordKer (q ρ t : ℝ) (hq : 0 < q) (hρ : -2 < ρ) : Kernel ℝ CircleWord :=
  ⟨fun β => (sd q ρ β).rayLaw.map fun e => e.initial ρ t,by
    simp only [word_law hq hρ]
    have := uniform_prob
    have : ∀ β, IsProbabilityMeasure (gapLaw q ρ (-β/Real.sqrt q)) := fun β => (gapLaw_probability hq hρ).1
    let κ : Kernel ℝ ℝ := ⟨_,meas_gapLaw q ρ⟩
    have : IsMarkovKernel κ := ⟨this⟩
    have hp : Measurable fun β : ℝ => uniformPhase.prod (gapLaw q ρ (-β/Real.sqrt q)) := by
      have h := (Kernel.const ℝ uniformPhase ×ₖ κ).measurable
      have he : ⇑(Kernel.const ℝ uniformPhase ×ₖ κ) = fun β => uniformPhase.prod (gapLaw q ρ (-β/Real.sqrt q)) :=
        funext fun β => Kernel.prod_apply _ _ _
      rwa [he] at h
    exact (Measure.measurable_map _ (meas_wordOf ρ)).comp hp⟩


end IGBlueprint.Lib.N77_1Fin
