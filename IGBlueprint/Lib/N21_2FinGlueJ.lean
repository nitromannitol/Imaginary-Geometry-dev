import IGBlueprint.Lib.N21_2FinWP
import IGBlueprint.Lib.N21_2FinLim
import IGBlueprint.Lib.N21_2Unique

/-! # Node 21.2: the coupling of the entrance ray and the whole-plane field

`exists_glue`: there is a law `J` of a plane ray and a whole-plane field modulo `r` whose
restrictions to the windows `farWin n` are the plane fields read at the times `-n`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N20_0

/-! ## Uniqueness of a consistent sequence -/

section Seq

variable {Y : ℕ → Type} [∀ n, MeasurableSpace (Y n)]

/-- Go down from `N` to `n ≤ N`. -/
def down (pr : ∀ n, Y (n + 1) → Y n) (n : ℕ) : ∀ N, n ≤ N → Y N → Y n :=
  fun _ h => Nat.leRecOn (C := fun m => Y m → Y n) h (fun {m} f => f ∘ pr m) id

omit [∀ n, MeasurableSpace (Y n)] in
theorem down_self (pr : ∀ n, Y (n + 1) → Y n) (n : ℕ) (y : Y n) : down pr n n le_rfl y = y := by
  unfold down; rw [Nat.leRecOn_self]; rfl

omit [∀ n, MeasurableSpace (Y n)] in
theorem down_succ (pr : ∀ n, Y (n + 1) → Y n) {n N : ℕ} (h : n ≤ N) (y : Y (N + 1)) :
    down pr n (N + 1) (h.trans (Nat.le_succ N)) y = down pr n N h (pr N y) := by
  unfold down; rw [Nat.leRecOn_succ h]; rfl

theorem measurable_down {pr : ∀ n, Y (n + 1) → Y n} (hpr : ∀ n, Measurable (pr n)) (n : ℕ) :
    ∀ N (h : n ≤ N), Measurable (down pr n N h) := by
  intro N h
  induction N, h using Nat.le_induction with
  | base =>
    have : down pr n n le_rfl = id := funext fun y => down_self pr n y
    rw [this]; exact measurable_id
  | succ N h ih =>
    have : down pr n (N + 1) (h.trans (Nat.le_succ N)) = down pr n N h ∘ pr N :=
      funext fun y => down_succ pr h y
    rw [this]; exact ih.comp (hpr N)

omit [∀ n, MeasurableSpace (Y n)] in
theorem down_eq {pr : ∀ n, Y (n + 1) → Y n} {y : ∀ n, Y n} (hy : ∀ n, pr n (y (n + 1)) = y n) (n : ℕ) :
    ∀ N (h : n ≤ N), down pr n N h (y N) = y n := by
  intro N h
  induction N, h using Nat.le_induction with
  | base => exact down_self pr n _
  | succ N h ih => rw [down_succ pr h, hy, ih]

/-- Two consistent sequences with the same marginals have the same law. -/
theorem seq_law {μ ν : Measure (∀ n, Y n)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {pr : ∀ n, Y (n + 1) → Y n} (hpr : ∀ n, Measurable (pr n))
    (hμ : ∀ᵐ y ∂μ, ∀ n, pr n (y (n + 1)) = y n) (hν : ∀ᵐ y ∂ν, ∀ n, pr n (y (n + 1)) = y n)
    (h : ∀ n, μ.map (fun y => y n) = ν.map (fun y => y n)) : μ = ν := by
  have hproj : IsProjectiveLimit μ fun I => ν.map I.restrict := fun I => by
    have h1 : μ.map I.restrict = (μ.map (fun y => y (I.sup id))).map
        (fun z (i : I) => down pr i (I.sup id) (Finset.le_sup (f := id) i.2) z) := by
      rw [Measure.map_map (measurable_pi_iff.2 fun i : I => measurable_down hpr i _ _)
        (measurable_pi_apply _)]
      exact Measure.map_congr (hμ.mono fun y hy => funext fun i => (down_eq hy _ _ _).symm)
    have h2 : ν.map I.restrict = (ν.map (fun y => y (I.sup id))).map
        (fun z (i : I) => down pr i (I.sup id) (Finset.le_sup (f := id) i.2) z) := by
      rw [Measure.map_map (measurable_pi_iff.2 fun i : I => measurable_down hpr i _ _)
        (measurable_pi_apply _)]
      exact Measure.map_congr (hν.mono fun y hy => funext fun i => (down_eq hy _ _ _).symm)
    show μ.map I.restrict = ν.map I.restrict
    rw [h1, h2, h]
  have : ∀ I : Finset ℕ, IsFiniteMeasure (ν.map I.restrict) := fun I => inferInstance
  exact hproj.unique fun I => rfl

end Seq

section Glue

variable {p : Seed} [hg : Fact p.good]
variable {L : CircleWord → Measure DiskPair} (K : Kernel CircleWord DiskPair) [IsMarkovKernel K]

theorem r_pos : 0 < p.r := N21_2.seed_r_pos hg.out

/-- The plane field on `farWin n`, in canonical form, read at the time `-n`. -/
def winField (p : Seed) (n : ℕ) (x : PlaneRay × DiskField) : Fld (farWin n) :=
  canon p.r (planeField (farWin n) x.1 p (-(n : ℝ)) x.2)

theorem aem_winField (n : ℕ) : AEMeasurable (winField p n) (jt K p (-(n : ℝ))) :=
  (measurable_canon p.r).comp_aemeasurable (aem_planeField K (farWin_subset n))

/-- The canonical form of a whole-plane field on `farWin n`. -/
def winRestr (p : Seed) (n : ℕ) (g : PlaneField) : Fld (farWin n) :=
  canon p.r (restrictField (farWin n) g)

omit hg in
theorem measurable_winRestr (n : ℕ) : Measurable (winRestr p n) :=
  (measurable_canon p.r).comp (measurable_restrict le_top)

theorem wpField_spec : IsWPField (wpField p.r) :=
  Classical.epsilon_spec (N21_2.existsUnique_isWPField_seed hg.out).exists

instance : IsProbabilityMeasure (wpField p.r) := wpField_spec.1

omit hg in
theorem cis_canon {V : Window} {φ : Test V} (hφ : resonant p.r φ) (g : Fld V) :
    cis (canon p.r g φ) = cis (g φ) :=
  (cis_respects hφ g _ (canon_rel p.r g)).symm

/-- The restriction of the whole-plane field has the law of the window field. -/
theorem winRestr_law (hL : DiskKernels p.q p.b p.C L) (hK : ∀ a : CircleWord, a.ordered → K a = L a)
    (n : ℕ) : (wpField p.r).map (fun h => winRestr p n h.rep) =
      (jt K p (-(n : ℝ))).map (winField p n) := by
  have hr := r_pos (p := p)
  have hrep : Measurable fun h : WPField p.r => h.rep := measurable_rep hr
  have h1 : Measurable fun h : WPField p.r => winRestr p n h.rep := (measurable_winRestr n).comp hrep
  have h2 := aem_winField K (p := p) n
  -- compare after reduction
  have hred : ((wpField p.r).map (fun h => winRestr p n h.rep)).map (reduceField p.r) =
      ((jt K p (-(n : ℝ))).map (winField p n)).map (reduceField p.r) := by
    have hm := measurable_reduce (V := farWin n) p.r
    have : IsProbabilityMeasure ((jt K p (-(n : ℝ))).map (winField p n)) :=
      (Measure.isProbabilityMeasure_map_iff h2).2 inferInstance
    refine finite_law hr fun φ hφ => ?_
    have hc := measurable_character hr hφ
    have hcis : Measurable fun g : Fld (farWin n) => cis (g φ) :=
      N21_2.continuous_cis.measurable.comp (LQGMetric.measurable_distOn_iff.1 measurable_id φ)
    rw [integral_map hm.aemeasurable hc.aestronglyMeasurable,
      integral_map hm.aemeasurable hc.aestronglyMeasurable]
    simp only [character_reduce hr hφ]
    rw [integral_map h1.aemeasurable hcis.aestronglyMeasurable,
      integral_map h2 hcis.aestronglyMeasurable]
    unfold winRestr winField
    simp only [cis_canon hφ]
    rw [jt_char K hL hK n hφ]
    obtain ⟨ψ, hψ⟩ := restrict_test (le_top : farWin n ≤ ⊤) φ
    have hmass : mass ψ = mass φ := by unfold mass; rw [hψ]
    have hψr : resonant p.r ψ := by obtain ⟨j, hj⟩ := hφ; exact ⟨j, by rw [hmass, hj]⟩
    simp only [restrict_eval (le_top : farWin n ≤ ⊤) _ φ ψ hψ]
    refine (wpField_spec.2 ψ hψr).trans ?_
    unfold planeChar
    rw [hmass]
    congr 2
    unfold planeCov LQGMetric.logCov
    rw [hψ]
    exact integral_congr_ae (Eventually.of_forall fun z => integral_congr_ae
      (Eventually.of_forall fun w => by show _ * _ * _ = _ * _ * _; ring))
  -- the canonical lift undoes the reduction
  have hback : ∀ (ξ : Measure (Fld (farWin n))), (∀ᵐ g ∂ξ, canon p.r g = g) →
      (ξ.map (reduceField p.r)).map (fun x : ModField (farWin n) p.r => x.rep) = ξ := fun ξ hξ => by
    rw [Measure.map_map (measurable_rep hr) (measurable_reduce p.r)]
    refine (Measure.map_congr (hξ.mono fun g hg => ?_)).trans Measure.map_id
    show (reduceField p.r g).rep = g
    rw [rep_reduce hr, hg]
  have hcc : ∀ g : Fld (farWin n), canon p.r (canon p.r g) = canon p.r g := fun g =>
    canon_congr hr ((fieldCongr_equivalence p.r).symm (canon_rel p.r g))
  have hms : MeasurableSet {g : Fld (farWin n) | canon p.r g = g} :=
    measurableSet_eq_fun (measurable_canon p.r) measurable_id
  rw [← hback _ ((ae_map_iff h1.aemeasurable hms).2 (Eventually.of_forall fun h => hcc _)), hred,
    hback _ ((ae_map_iff h2 hms).2 (Eventually.of_forall fun h => hcc _))]

/-- The step from one window to the previous one. -/
def winDown (p : Seed) (n : ℕ) (g : Fld (farWin (n + 1))) : Fld (farWin n) :=
  canon p.r (restrictField (farWin n) g)

omit hg in
theorem measurable_winDown (n : ℕ) : Measurable (winDown p n) :=
  (measurable_canon p.r).comp (measurable_restrict (farWin_mono (Nat.le_succ n)))

theorem winDown_winRestr (n : ℕ) (g : PlaneField) :
    winDown p n (winRestr p (n + 1) g) = winRestr p n g := by
  unfold winDown winRestr
  rw [canon_restrict_canon r_pos (farWin_mono (Nat.le_succ n)),
    restrict_restrict (farWin_mono (Nat.le_succ n)) le_top]

/-- The law of the coded ray and the window field. -/
def winLaw (p : Seed) [Fact p.good] (n : ℕ) : Measure (RayCode × Fld (farWin n)) :=
  (jt K p (-(n : ℝ))).map fun x => (encodeRay x.1, winField p n x)

theorem aem_winPair (n : ℕ) : AEMeasurable (fun x : PlaneRay × DiskField => (encodeRay x.1, winField p n x))
    (jt K p (-(n : ℝ))) :=
  (measurable_encodeRay.comp measurable_fst).aemeasurable.prodMk (aem_winField K n)

instance (n : ℕ) : IsProbabilityMeasure (winLaw K p n) :=
  (Measure.isProbabilityMeasure_map_iff (aem_winPair K n)).2 inferInstance

theorem winLaw_down (hL : DiskKernels p.q p.b p.C L) (hK : ∀ a : CircleWord, a.ordered → K a = L a)
    (n : ℕ) : (winLaw K p (n + 1)).map (Prod.map id (winDown p n)) = winLaw K p n := by
  have hst : -((n + 1 : ℕ) : ℝ) ≤ -(n : ℝ) := neg_le_neg (Nat.cast_le.2 (Nat.le_succ n))
  have hm := measurable_fst.aemeasurable.prodMk (aem_moved (p := p) K hL hK hst)
  unfold winLaw
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap (measurable_winDown n)).aemeasurable
    (aem_winPair K (n + 1))]
  conv_rhs => rw [← jt_step K hL hK hst]
  rw [AEMeasurable.map_map_of_aemeasurable (by rw [jt_step K hL hK hst]; exact aem_winPair K n) hm]
  refine Measure.map_congr ((ae_jt K _ (ae_fine hg.out)).mono fun x hx => ?_)
  show (encodeRay x.1, _) = (encodeRay x.1, _)
  congr 1
  show canon p.r (restrictField (farWin n) (canon p.r (planeField (farWin (n + 1)) x.1 p _ x.2))) =
    canon p.r (planeField (farWin n) x.1 p (-(n : ℝ)) (moved p (-((n + 1 : ℕ) : ℝ)) (-(n : ℝ)) x.1 x.2))
  rw [canon_restrict_canon r_pos (farWin_mono (Nat.le_succ n)),
    planeField_restrict (farWin_mono (Nat.le_succ n)) hx.1 p (farWin_subset (n + 1) _ hx.1),
    planeField_moved hx.1 p hst (farWin_subset n _ hx.1)]
  exact canon_congr r_pos ⟨-turnsAt x.1 _ _, by push_cast; rw [neg_mul]⟩

/-- **The coupling of the ray and the whole-plane field.** -/
structure IsGlue (p : Seed) [Fact p.good] (J : Measure (PlaneRay × WPField p.r)) : Prop where
  prob : IsProbabilityMeasure J
  fst : J.map Prod.fst = p.rayLaw
  snd : J.map Prod.snd = wpField p.r
  win : ∀ n : ℕ, J.map (fun x => (x.1, winRestr p n x.2.rep)) =
    (jt K p (-(n : ℝ))).map (fun x => (x.1, winField p n x))

theorem exists_glue (hL : DiskKernels p.q p.b p.C L) (hK : ∀ a : CircleWord, a.ordered → K a = L a) :
    ∃ J, IsGlue K p J := by
  have hr := r_pos (p := p)
  obtain ⟨M, hM, hMm, hMc⟩ := exists_invLimit (fun n => winLaw K p n)
    (fun n => Prod.map id (winDown p n)) (fun n => measurable_id.prodMap (measurable_winDown n))
    (winLaw_down K hL hK)
  -- the law of the lifted field
  let ν : Measure PlaneField := (wpField p.r).map fun h => h.rep
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_rep hr).aemeasurable).2 inferInstance
  let S : PlaneField → ∀ n, Fld (farWin n) := fun g n => winRestr p n g
  have hS : Measurable S := measurable_pi_iff.2 fun n => measurable_winRestr n
  let sq : (∀ n, RayCode × Fld (farWin n)) → ∀ n, Fld (farWin n) := fun x n => (x n).2
  have hsq : Measurable sq := measurable_pi_iff.2 fun n => (measurable_pi_apply n).snd
  have hlaw : M.map sq = ν.map S := by
    have : IsProbabilityMeasure (M.map sq) :=
      (Measure.isProbabilityMeasure_map_iff hsq.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (ν.map S) :=
      (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance
    have hms : MeasurableSet {y : ∀ n, Fld (farWin n) | ∀ n, winDown p n (y (n + 1)) = y n} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun n => measurableSet_eq_fun
        ((measurable_winDown n).comp (measurable_pi_apply _)) (measurable_pi_apply _)
    refine seq_law (pr := winDown p) measurable_winDown ?_ ?_ fun n => ?_
    · refine (ae_map_iff hsq.aemeasurable hms).2 (hMc.mono fun x hx n => ?_)
      exact congrArg Prod.snd (hx n)
    · exact (ae_map_iff hS.aemeasurable hms).2 (Eventually.of_forall fun g n => winDown_winRestr n g)
    · rw [Measure.map_map (measurable_pi_apply n) hsq, Measure.map_map (measurable_pi_apply n) hS]
      have e1 : M.map ((fun y : ∀ n, Fld (farWin n) => y n) ∘ sq) =
          (M.map fun x => x n).map Prod.snd :=
        (Measure.map_map measurable_snd (measurable_pi_apply n)).symm
      have e2 : ν.map ((fun y : ∀ n, Fld (farWin n) => y n) ∘ S) =
          (wpField p.r).map fun h => winRestr p n h.rep :=
        Measure.map_map (measurable_winRestr n) (measurable_rep hr)
      rw [e1, e2, hMm, winRestr_law K hL hK n]
      unfold winLaw
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (aem_winPair K n)]
      rfl
  -- the joint law
  let κ : Kernel (∀ n, Fld (farWin n)) PlaneField := condDistrib (fun g => g) S ν
  let J₀ : Measure ((∀ n, RayCode × Fld (farWin n)) × PlaneField) := M ⊗ₘ κ.comap sq hsq
  have hκ : IsMarkovKernel κ := by show IsMarkovKernel (condDistrib _ _ _); infer_instance
  have hκc : IsMarkovKernel (κ.comap sq hsq) := inferInstance
  have hpair : J₀.map (fun x => (sq x.1, x.2)) = ν.map fun g => (S g, g) := by
    rw [show J₀.map (fun x => (sq x.1, x.2)) = (M.map sq) ⊗ₘ κ from map_comp_kernel hsq κ, hlaw]
    exact compProd_map_condDistrib (Y := fun g : PlaneField => g) hS.aemeasurable aemeasurable_id
  have hsqm : Measurable fun x : (∀ n, RayCode × Fld (farWin n)) × PlaneField => (sq x.1, x.2) :=
    (hsq.comp measurable_fst).prodMk measurable_snd
  have hfit : ∀ᵐ x ∂J₀, S x.2 = sq x.1 := by
    have h1 : ∀ᵐ y ∂J₀.map (fun x => (sq x.1, x.2)), S y.2 = y.1 := by
      rw [hpair]
      exact (ae_map_iff (hS.prodMk measurable_id).aemeasurable
        (measurableSet_eq_fun (hS.comp measurable_snd) measurable_fst)).2 (Eventually.of_forall fun g => rfl)
    exact ae_of_ae_map hsqm.aemeasurable h1
  have hfst : J₀.map Prod.fst = M := Measure.fst_compProd _ _
  have hsnd : J₀.map Prod.snd = ν := by
    have h1 := congrArg (Measure.map Prod.snd) hpair
    rw [Measure.map_map measurable_snd hsqm,
      Measure.map_map (f := fun g : PlaneField => (S g, g)) measurable_snd
        (hS.prodMk measurable_id)] at h1
    exact h1.trans Measure.map_id
  have hcode : ∀ᵐ x ∂J₀, ∀ n, (x.1 n).1 = (x.1 0).1 := by
    have h1 : ∀ᵐ x ∂M, ∀ n, (x n).1 = (x 0).1 := hMc.mono fun x hx n => by
      induction n with
      | zero => rfl
      | succ n ih => exact (congrArg Prod.fst (hx n)).trans ih
    rw [← hfst] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  let G : (∀ n, RayCode × Fld (farWin n)) × PlaneField → PlaneRay × WPField p.r :=
    fun x => (decodeRay (x.1 0).1, reduceField p.r x.2)
  have hG : Measurable G := ((measurable_decodeRay.comp measurable_fst).comp
    ((measurable_pi_apply 0).comp measurable_fst)).prodMk ((measurable_reduce p.r).comp measurable_snd)
  have hwin : ∀ n : ℕ, (J₀.map G).map (fun x => (x.1, winRestr p n x.2.rep)) =
      (jt K p (-(n : ℝ))).map (fun x => (x.1, winField p n x)) := fun n => by
    have h1 : Measurable fun x : PlaneRay × WPField p.r => (x.1, winRestr p n x.2.rep) :=
      measurable_fst.prodMk ((measurable_winRestr n).comp ((measurable_rep hr).comp measurable_snd))
    have h2 : Measurable fun y : RayCode × Fld (farWin n) => (decodeRay y.1, y.2) :=
      (measurable_decodeRay.comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_map h1 hG]
    have e1 : J₀.map ((fun x : PlaneRay × WPField p.r => (x.1, winRestr p n x.2.rep)) ∘ G) =
        J₀.map ((fun y : RayCode × Fld (farWin n) => (decodeRay y.1, y.2)) ∘ (fun x => x n) ∘ Prod.fst) := by
      refine Measure.map_congr ((hfit.and hcode).mono fun x hx => ?_)
      show (decodeRay (x.1 0).1, winRestr p n (reduceField p.r x.2).rep) = (decodeRay (x.1 n).1, (x.1 n).2)
      rw [hx.2 n, rep_reduce hr]
      congr 1
      have h3 : winRestr p n x.2 = (x.1 n).2 := congrFun hx.1 n
      rw [← h3]
      unfold winRestr
      exact canon_restrict_canon hr le_top x.2
    rw [e1, ← Measure.map_map h2 ((measurable_pi_apply n).comp measurable_fst),
      ← Measure.map_map (measurable_pi_apply n) measurable_fst, hfst, hMm]
    unfold winLaw
    rw [AEMeasurable.map_map_of_aemeasurable h2.aemeasurable (aem_winPair K n)]
    refine Measure.map_congr ((ae_jt K _ (ae_cont hg.out)).mono fun x hx => ?_)
    show (decodeRay (encodeRay x.1), _) = _
    rw [decode_encode hx]
  have hGp : IsProbabilityMeasure (J₀.map G) :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 inferInstance
  refine ⟨J₀.map G, hGp, ?_, ?_, hwin⟩
  · have h1 := congrArg (Measure.map Prod.fst) (hwin 0)
    have h2 : Measurable fun x : PlaneRay × WPField p.r => (x.1, winRestr p 0 x.2.rep) :=
      measurable_fst.prodMk ((measurable_winRestr 0).comp ((measurable_rep hr).comp measurable_snd))
    rw [Measure.map_map measurable_fst h2, AEMeasurable.map_map_of_aemeasurable
      measurable_fst.aemeasurable (measurable_fst.aemeasurable.prodMk (aem_winField K 0))] at h1
    exact h1.trans (jt_fst K _)
  · rw [Measure.map_map measurable_snd hG]
    have e1 : J₀.map (Prod.snd ∘ G) = (J₀.map Prod.snd).map (reduceField p.r) :=
      (Measure.map_map (measurable_reduce p.r) measurable_snd).symm
    rw [e1, hsnd]
    show ((wpField p.r).map fun h => h.rep).map (reduceField p.r) = _
    rw [Measure.map_map (measurable_reduce p.r) (measurable_rep hr)]
    refine (Measure.map_congr (Eventually.of_forall fun h => ?_)).trans Measure.map_id
    exact reduce_rep hr h

end Glue

end IGBlueprint.Lib.N21_2Fin
