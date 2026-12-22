import IGBlueprint.Lib.N34_3_CodeWalls
import IGBlueprint.Lib.N34_3_SepTools
import IGBlueprint.Lib.N34_3_SepRays
import IGBlueprint.Lib.N22_1PrefixRead
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N29_7Recover
import IGBlueprint.Lib.N27_1TurnShift
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N7_1Flow

/-!
# The walls are a measurable function of the marked chart (`wallsOfCode` of 34.3)

The chart of the opening carries the two banks. The banks give back the two log paths as sets,
the log paths give the stopped sequences of the two curves, and those give the two ground rays.
The inverse is measurable by Lusin and Souslin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N34_3

open IGBlueprint IGBlueprint.Lib N29_7 N29_7.Recover

variable {Ω : Type} [MeasurableSpace Ω]

/-- The ground ray of one sampled curve is recovered from its stopped geometry. -/
theorem recover_sampled_ray {p : Seed} (hp : p.good) (hk : p.q < 4) {P : Measure Ω} [IsProbabilityMeasure P]
    {z : ℂ} {θ : ℝ} {h : Ω → PlaneField} {γ : Ω → Ray}
    (hS : RaySample (.plane p.r) p P z θ h γ) :
    Recovers P (fun x => Ray.geometry ⊤ 0 (γ x)) (fun x => (γ x).ground) := by
  simp only [RaySample, Background.plane, ↓reduceIte] at hS
  obtain ⟨-, -, e, hlaw, hseq⟩ := hS
  have hrec : ∀ k : ℕ, Recovers P (fun x => Ray.geometry ⊤ 0 (γ x))
      (fun x => (e x).record p.ρ (k : ℝ)) := fun k =>
    N26_3.plane_sample hp hlaw (hseq.mono fun x ⟨i, _, hi⟩ => ⟨i, hi⟩) 0 k
  choose hXm f hf hfe using hrec
  have hE : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
  have hsrc : ∀ᵐ a ∂p.rayLaw, N29_1.LogProps a := N29_1.ae_logProps hp hk
  have hlog : ∀ᵐ y ∂entrance p, N29_1.LogProps y.1 :=
    ae_of_ae_map (p := fun a : PlaneRay => N29_1.LogProps a)
      measurable_fst.aemeasurable (by rw [N24_5.map_fst_entrance hp]; exact hsrc)
  have hent : ∀ᵐ y ∂entrance p, N29_1.LogProps y.1 ∧ y.1.admissible := hlog.and hE.2.1.2.2.1
  have he : ∀ᵐ x ∂P, N29_1.LogProps (e x) ∧ (e x).admissible :=
    ae_of_ae_map hlaw.1 (hlaw.2.symm ▸ hent)
  obtain ⟨extC, hextC, hextC'⟩ := exists_continuous_ext ℂ
  obtain ⟨extR, hextR, hextR'⟩ := exists_continuous_ext ℝ
  -- the coordinates of the ray, read from the records at later integer times
  have hpast : ∀ s : ℝ, Measurable fun Z : OpenPath => (f ⌈s⌉₊ Z).2.1 s := fun s =>
    (measurable_pi_apply s).comp (measurable_fst.comp (measurable_snd.comp (hf _)))
  let cc : OpenPath → C(ℝ, ℂ) := fun Z => extC fun q => ((f ⌈(q : ℝ)⌉₊ Z).2.1 q).1
  let XX : OpenPath → C(ℝ, ℝ) := fun Z => extR fun q => ((f ⌈(q : ℝ)⌉₊ Z).2.1 q).2.1
  let EE : OpenPath → C(ℝ, ℂ) := fun Z => extC fun q => ((f ⌈(q : ℝ)⌉₊ Z).2.1 q).2.2
  let UU : OpenPath → C(ℝ, ℝ) := fun Z => extR fun q => unwrap (cc Z) q
  have hcc : Measurable cc :=
    hextC.comp (measurable_pi_iff.2 fun q => measurable_fst.comp (hpast _))
  have hXX : Measurable XX := hextR.comp
    (measurable_pi_iff.2 fun q => measurable_fst.comp (measurable_snd.comp (hpast _)))
  have hEE : Measurable EE := hextC.comp
    (measurable_pi_iff.2 fun q => measurable_snd.comp (measurable_snd.comp (hpast _)))
  have hUU : Measurable UU := hextR.comp
    (measurable_pi_iff.2 fun q => (measurable_unwrap _).comp hcc)
  let R : OpenPath → PlaneRay := fun Z => ⟨UU Z, XX Z, EE Z⟩
  have hgood : ∀ Z, R Z ∈ N24_5.Good := fun Z =>
    ⟨(UU Z).continuous, (EE Z).continuous, (XX Z).continuous⟩
  have heval : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
      (F : OpenPath → C(ℝ, E)), Measurable F → ∀ t, Measurable fun Z => F Z t :=
    fun F hF t => (continuous_eval_const t).measurable.comp hF
  have hR : Measurable R := by
    refine N29_2Seq.measurable_planeRay_of (heval UU hUU) (heval XX hXX) (heval EE hEE) ?_ ?_
    · have : (fun Z => decide (Continuous (R Z).U ∧ Continuous (R Z).η)) = fun _ => true :=
        funext fun Z => decide_eq_true ⟨(hgood Z).1, (hgood Z).2.1⟩
      rw [this]
      exact measurable_const
    · have : (fun Z => decide (Continuous (R Z).X)) = fun _ => true :=
        funext fun Z => decide_eq_true (hgood Z).2.2
      rw [this]
      exact measurable_const
  refine ⟨hXm 0, fun Z => (R Z).sequence,
    N29_2Seq.measurable_sequence.comp (hR.subtype_mk (h := hgood)), ?_⟩
  filter_upwards [he, hseq, ae_all_iff.2 hfe] with x hx hsq hall
  obtain ⟨i, -, hγ⟩ := hsq
  have htp : N29_1.TipProps (e x) := hx.1.toTipProps
  have hcont := N21_3.admissible_cont hx.2
  have hUc : Continuous (e x).U := hcont.1.1
  have hXc : Continuous (e x).X := hcont.2
  have hηc : Continuous (e x).η := hcont.1.2
  set X := Ray.geometry ⊤ 0 (γ x) with hXdef
  have hrd : ∀ s : ℝ, (f ⌈s⌉₊ X).2.1 s = (cis ((e x).U s), (e x).X s, (e x).η s) := by
    intro s
    have h1 : (f ⌈s⌉₊ X) = (e x).record p.ρ (⌈s⌉₊ : ℝ) := hall ⌈s⌉₊
    rw [h1]
    show (cis ((e x).U (min s _)), (e x).X (min s _), (e x).η (min s _)) = _
    rw [min_eq_left (Nat.le_ceil s)]
  have hccx : cc X = ⟨fun t => cis ((e x).U t), by unfold cis; fun_prop⟩ := by
    refine Eq.trans (congrArg extC (funext fun q => ?_)) (hextC' _)
    exact congrArg Prod.fst (hrd q)
  have hXXx : XX X = ⟨(e x).X, hXc⟩ := by
    refine Eq.trans (congrArg extR (funext fun q => ?_)) (hextR' _)
    exact congrArg (fun z => z.2.1) (hrd q)
  have hEEx : EE X = ⟨(e x).η, hηc⟩ := by
    refine Eq.trans (congrArg extC (funext fun q => ?_)) (hextC' _)
    exact congrArg (fun z => z.2.2) (hrd q)
  set n : ℤ := (e x).index 0 with hn
  have hUUx : UU X = ⟨fun t => (e x).U t + ((-n : ℤ) : ℝ) * fullTurn,
      hUc.add continuous_const⟩ := by
    refine Eq.trans (congrArg extR (funext fun q => ?_)) (hextR' _)
    rw [hccx, unwrap_eq ⟨(e x).U, hUc⟩ _ (fun _ => rfl)]
    show (e x).U q - ((e x).U 0 - fracTurn ((e x).U 0)) = (e x).U q + ((-n : ℤ) : ℝ) * fullTurn
    rw [N22_1.index_spec (e x) 0, ← hn]
    push_cast
    ring
  have hRx : R X = (e x).addIndex (-n) := by
    show (⟨UU X, XX X, EE X⟩ : PlaneRay) = _
    rw [hUUx, hXXx, hEEx]
    rfl
  -- the grounding index of the sampled sequence
  have habs : ∀ (a : PlaneRay) (T : ℝ), 0 ≤ T → (a.absolute T).index 0 = a.index 0 :=
    fun a T hT => by
      unfold PlaneRay.index
      simp only [PlaneRay.absolute, Function.comp, min_eq_right hT]
  have hat : (Ray.atClock ⊤ (γ x) 0).index 0 = n + i := by
    rw [hγ]
    set a := ((e x).addIndex i).sequence with ha
    set m := sInf {m | (0 : ℝ) ≤ Ray.endTime ⊤ a m} with hm
    have hne : {m | (0 : ℝ) ≤ Ray.endTime ⊤ a m}.Nonempty := by
      obtain ⟨m', hm'⟩ := N29_1.exists_lt_exitTime htp 0
      exact ⟨m', by rw [mem_setOf_eq, ha, N29_1.endTime_sequence htp]; exact hm'.le⟩
    have hmem : (0 : ℝ) ≤ Ray.endTime ⊤ a m := Nat.sInf_mem hne
    rw [ha, N29_1.endTime_sequence htp] at hmem
    show (((((e x).addIndex i).absolute
      (((e x).addIndex i).exitTime (exhauster ⊤ m))).absolute 0).index 0) = n + i
    rw [habs _ 0 le_rfl, habs _ _ (by exact hmem), N26_1.index_addIndex]
  have hground : (γ x).ground = ((e x).addIndex (-n)).sequence := by
    unfold Ray.ground Ray.groundIndex
    rw [hat, hγ, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex,
      show i + -(n + i) = -n by ring]
  show (R X).sequence = (γ x).ground
  rw [hRx, hground]

/-! ## A plane ray from its values at the rationals -/

abbrev Vals := ℚ → ℝ × ℝ × ℂ

def valsOf (e : PlaneRay) : Vals := fun q => (e.U q, e.X q, e.η q)

def realExt : (ℚ → ℝ) → C(ℝ, ℝ) := (exists_continuous_ext ℝ).choose

def complexExt : (ℚ → ℂ) → C(ℝ, ℂ) := (exists_continuous_ext ℂ).choose

def rayOfVals (v : Vals) : PlaneRay :=
  ⟨realExt fun q => (v q).1, realExt fun q => (v q).2.1, complexExt fun q => (v q).2.2⟩

theorem rayOfVals_good (v : Vals) : rayOfVals v ∈ N24_5.Good :=
  ⟨(realExt _).continuous, (complexExt _).continuous, (realExt _).continuous⟩

theorem rayOfVals_planeCont (v : Vals) : rayOfVals v ∈ N20_0.planeCont :=
  ⟨⟨(realExt _).continuous, (complexExt _).continuous⟩, (realExt _).continuous⟩

theorem measurable_rayOfVals : Measurable rayOfVals := by
  have h1 : Measurable fun v : Vals => realExt fun q => (v q).1 :=
    (exists_continuous_ext ℝ).choose_spec.1.comp
      (measurable_pi_iff.2 fun q => (measurable_pi_apply q).fst)
  have h2 : Measurable fun v : Vals => realExt fun q => (v q).2.1 :=
    (exists_continuous_ext ℝ).choose_spec.1.comp
      (measurable_pi_iff.2 fun q => (measurable_pi_apply q).snd.fst)
  have h3 : Measurable fun v : Vals => complexExt fun q => (v q).2.2 :=
    (exists_continuous_ext ℂ).choose_spec.1.comp
      (measurable_pi_iff.2 fun q => (measurable_pi_apply q).snd.snd)
  have heval : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
      (F : Vals → C(ℝ, E)), Measurable F → ∀ t, Measurable fun v => F v t :=
    fun F hF t => (continuous_eval_const t).measurable.comp hF
  refine N29_2Seq.measurable_planeRay_of (heval _ h1) (heval _ h2) (heval _ h3) ?_ ?_
  · have : (fun v => decide (Continuous (rayOfVals v).U ∧ Continuous (rayOfVals v).η))
        = fun _ => true :=
      funext fun v => decide_eq_true ⟨(rayOfVals_good v).1, (rayOfVals_good v).2.1⟩
    rw [this]
    exact measurable_const
  · have : (fun v => decide (Continuous (rayOfVals v).X)) = fun _ => true :=
      funext fun v => decide_eq_true (rayOfVals_good v).2.2
    rw [this]
    exact measurable_const

theorem rayOfVals_valsOf {e : PlaneRay} (he : e ∈ N24_5.Good) : rayOfVals (valsOf e) = e := by
  obtain ⟨U, X, η⟩ := e
  have hU : Continuous U := he.1
  have hη : Continuous η := he.2.1
  have hX : Continuous X := he.2.2
  have h1 : realExt (fun q : ℚ => U q) = ⟨U, hU⟩ :=
    (exists_continuous_ext ℝ).choose_spec.2 ⟨U, hU⟩
  have h2 : realExt (fun q : ℚ => X q) = ⟨X, hX⟩ :=
    (exists_continuous_ext ℝ).choose_spec.2 ⟨X, hX⟩
  have h3 : complexExt (fun q : ℚ => η q) = ⟨η, hη⟩ :=
    (exists_continuous_ext ℂ).choose_spec.2 ⟨η, hη⟩
  show PlaneRay.mk (realExt fun q : ℚ => U q) (realExt fun q : ℚ => X q)
    (complexExt fun q : ℚ => η q) = ⟨U, X, η⟩
  rw [h1, h2, h3]
  rfl

theorem measurable_valsOf : Measurable valsOf :=
  measurable_pi_iff.2 fun q =>
    (N24_5.measurable_rayU q).prodMk ((N24_5.measurable_rayX q).prodMk (N24_5.measurable_rayη q))

def seqOfVals (v : Vals) : Ray := (rayOfVals v).sequence

theorem measurable_seqOfVals : Measurable seqOfVals :=
  N29_2Seq.measurable_sequence.comp (measurable_rayOfVals.subtype_mk (h := rayOfVals_good))

def rayVals (a : Ray) : ℕ → Vals := fun n => valsOf (a n)

theorem measurable_rayVals : Measurable rayVals :=
  measurable_pi_iff.2 fun n => measurable_valsOf.comp (measurable_pi_apply n)

def shiftVals (m : ℤ) (v : Vals) : Vals := fun q => ((v q).1 + m * fullTurn, (v q).2)

theorem valsOf_addIndex (e : PlaneRay) (i : ℤ) :
    valsOf (e.addIndex i) = shiftVals i (valsOf e) := rfl

/-! ## The stopped geometry -/

theorem exhauster_exit (n : ℕ) :
    (0 : ℂ) ∈ points (exhauster ⊤ n) ∧ Bornology.IsBounded (points (exhauster ⊤ n)) :=
  ⟨(N26_3.plane_levels.1 n).1.1,
    (N26_3.plane_levels.1 n).1.2.2.1.isBounded.subset subset_closure⟩

private theorem ofFun_congr {f g : ℝ → Sph} (h : ∀ u : unitInterval, f u = g u) :
    Curve.ofFun f = Curve.ofFun g := by
  unfold Curve.ofFun
  simp only [h]

theorem geometry_sequence {e : PlaneRay} (he : N29_1.TipProps e) :
    Ray.geometry ⊤ 0 e.sequence = fun n => e.prefixTo (e.exitTime (exhauster ⊤ n)) := by
  funext n
  obtain ⟨h0, hb⟩ := exhauster_exit n
  have h1 : (e.sequence n).exitTime (exhauster ⊤ n) = e.exitTime (exhauster ⊤ n) :=
    N29_1.exitTime_absolute he h0 hb
  have h2 : (e.sequence n).prefixTo (e.exitTime (exhauster ⊤ n))
      = e.prefixTo (e.exitTime (exhauster ⊤ n)) := by
    refine ofFun_congr fun t => ?_
    split
    · rfl
    · have ht : Real.log (t : ℝ) ≤ 0 := Real.log_nonpos t.2.1 t.2.2
      change pt (e.η (min (e.exitTime (exhauster ⊤ n))
        (e.exitTime (exhauster ⊤ n) + Real.log t))) = _
      rw [min_eq_right (by linarith)]
  have ha : around ⊤ 0 = ⊤ := if_pos rfl
  have ht : translate (0 : ℂ) = id := by simpa using N7_1L.translate_zero
  change ((e.sequence n).exitPath (exhauster (around ⊤ 0) n)).map (translate 0) = _
  rw [ha, ht, N1_1.map_id]
  change (e.sequence n).prefixTo ((e.sequence n).exitTime (exhauster ⊤ n)) = _
  rw [h1, h2]

theorem rawPrefix_apply {e : PlaneRay} (hr : e ∈ N22_1.PrefixRegular) (s : ℝ) (t : unitInterval) :
    N22_1.rawPrefix (s, e) t = N22_1.prefixFun e s t := by
  simp [N22_1.rawPrefix, hr]

theorem injective_rawPrefix {e : PlaneRay} (hr : e ∈ N22_1.PrefixRegular)
    (hinj : Function.Injective e.η) (hne : ∀ t, e.η t ≠ 0) (s : ℝ) :
    Function.Injective (N22_1.rawPrefix (s, e)) := by
  intro a b h
  rw [rawPrefix_apply hr, rawPrefix_apply hr] at h
  unfold N22_1.prefixFun at h
  apply Subtype.ext
  split_ifs at h with ha hb hb
  · linarith [a.2.1, b.2.1]
  · exact absurd (pt_injective h).symm (hne _)
  · exact absurd (pt_injective h) (hne _)
  · have h1 := hinj (pt_injective h)
    exact Real.log_injOn_pos (not_le.1 ha) (not_le.1 hb) (by linarith)

theorem range_rawPrefix {e : PlaneRay} (hr : e ∈ N22_1.PrefixRegular) (s : ℝ) :
    range (N22_1.rawPrefix (s, e)) = insert (pt 0) (pt '' (e.η '' Iic s)) := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    rw [rawPrefix_apply hr]
    unfold N22_1.prefixFun
    split_ifs with h
    · exact mem_insert _ _
    · have ht : Real.log (t : ℝ) ≤ 0 := Real.log_nonpos t.2.1 t.2.2
      exact mem_insert_of_mem _ ⟨_, ⟨s + Real.log t, by simpa using ht, rfl⟩, rfl⟩
  · rintro (rfl | ⟨_, ⟨u, hu, rfl⟩, rfl⟩)
    · refine ⟨0, ?_⟩
      rw [rawPrefix_apply hr]
      simp [N22_1.prefixFun]
    · have h1 : Real.exp (u - s) ≤ 1 := Real.exp_le_one_iff.2 (by simpa using hu)
      refine ⟨⟨Real.exp (u - s), (Real.exp_pos _).le, h1⟩, ?_⟩
      rw [rawPrefix_apply hr]
      simp [N22_1.prefixFun, not_le.2 (Real.exp_pos (u - s))]

theorem prefix_reparam {e e' : PlaneRay} (he : N29_1.TipProps e) (hec : e ∈ N20_0.planeCont)
    (he' : N29_1.TipProps e') (hec' : e' ∈ N20_0.planeCont)
    (hinj : Function.Injective e.η) (hne : ∀ t, e.η t ≠ 0)
    (φ : ℝ ≃o ℝ) (hφ : ∀ t, e'.η t = e.η (φ t)) {W : Window} (h0 : (0 : ℂ) ∈ points W)
    (hb : Bornology.IsBounded (points W)) :
    e'.prefixTo (e'.exitTime W) = e.prefixTo (e.exitTime W) := by
  obtain ⟨h1, h2⟩ := N29_1.exitTime_spec he h0 hb
  have hne' : {s | e.η s ∉ points W}.Nonempty := ⟨_, h1⟩
  have hbdd : BddBelow {s | e.η s ∉ points W} :=
    ⟨e.exitTime W, fun s hs => le_of_not_gt fun h => hs (h2 s h)⟩
  have hS : {s | e'.η s ∉ points W} = φ.symm '' {s | e.η s ∉ points W} := by
    ext s
    constructor
    · intro h
      exact ⟨φ s, by rwa [mem_setOf_eq, ← hφ], φ.symm_apply_apply s⟩
    · rintro ⟨u, hu, rfl⟩
      rwa [mem_setOf_eq, hφ, φ.apply_symm_apply]
  have hσ : e'.exitTime W = φ.symm (e.exitTime W) := by
    change sInf {s | e'.η s ∉ points W} = φ.symm (sInf {s | e.η s ∉ points W})
    rw [hS, φ.symm.map_csInf' hne' hbdd]
  have hr : e ∈ N22_1.PrefixRegular := N22_1.prefixRegular_of_cont hec he.zero
  have hr' : e' ∈ N22_1.PrefixRegular := N22_1.prefixRegular_of_cont hec' he'.zero
  have hinj' : Function.Injective e'.η := fun a b h => by
    rw [hφ, hφ] at h
    exact φ.injective (hinj h)
  have hne'' : ∀ t, e'.η t ≠ 0 := fun t => by
    rw [hφ]
    exact hne _
  rw [hσ, ← N22_1.prefixRead_eq hr, ← N22_1.prefixRead_eq hr']
  change Curve.ofRaw (N22_1.rawPrefix (φ.symm (e.exitTime W), e'))
    = Curve.ofRaw (N22_1.rawPrefix (e.exitTime W, e))
  refine N7_1C.ofRaw_eq_of_range (injective_rawPrefix hr' hinj' hne'' _)
    (injective_rawPrefix hr hinj hne _) ?_ ?_ ?_
  · rw [range_rawPrefix hr', range_rawPrefix hr]
    have : e'.η = e.η ∘ φ := funext hφ
    rw [this, image_comp e.η φ, φ.image_Iic, φ.apply_symm_apply]
  · rw [rawPrefix_apply hr', rawPrefix_apply hr]
    simp [N22_1.prefixFun]
  · rw [rawPrefix_apply hr', rawPrefix_apply hr]
    simp [N22_1.prefixFun, not_le.2 (zero_lt_one' ℝ), hφ]

/-! ## Paths with the same range -/

theorem isClosedEmbedding_path {γ : ℝ → ℂ} (hc : Continuous γ) (hi : Function.Injective γ)
    (hb : Tendsto (fun t => (γ t).re) atBot atBot) (ht : Tendsto (fun t => (γ t).re) atTop atTop) :
    Topology.IsClosedEmbedding γ := by
  have hlim : Tendsto γ (cocompact ℝ) (cocompact ℂ) := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded, ← tendsto_norm_atTop_iff_cobounded]
    exact ⟨tendsto_atTop_mono (fun t => Complex.abs_re_le_norm (γ t))
        (tendsto_abs_atBot_atTop.comp hb),
      tendsto_atTop_mono (fun t => Complex.abs_re_le_norm (γ t))
        (tendsto_abs_atTop_atTop.comp ht)⟩
  exact Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hc hi
    (isProperMap_iff_tendsto_cocompact.2 ⟨hc, hlim⟩).isClosedMap

theorem exists_reparam {γ γ' : ℝ → ℂ} (hc : Continuous γ) (hc' : Continuous γ')
    (hi : Function.Injective γ) (hi' : Function.Injective γ')
    (hb : Tendsto (fun t => (γ t).re) atBot atBot) (ht : Tendsto (fun t => (γ t).re) atTop atTop)
    (hb' : Tendsto (fun t => (γ' t).re) atBot atBot) (hr : range γ = range γ') :
    ∃ φ : ℝ ≃o ℝ, ∀ t, γ' t = γ (φ t) := by
  have hemb := isClosedEmbedding_path hc hi hb ht
  have hex : ∀ t, ∃ s, γ s = γ' t := fun t => by
    have : γ' t ∈ range γ := hr ▸ mem_range_self t
    exact this
  choose φ hφ using hex
  have hφc : Continuous φ := by
    rw [hemb.isEmbedding.continuous_iff, show γ ∘ φ = γ' from funext hφ]
    exact hc'
  have hφi : Function.Injective φ := fun a b h => hi' (by rw [← hφ a, ← hφ b, h])
  have hφs : Function.Surjective φ := fun s => by
    have : γ s ∈ range γ' := hr ▸ mem_range_self s
    obtain ⟨t, ht⟩ := this
    exact ⟨t, hi (by rw [hφ t, ht])⟩
  rcases hφc.strictMono_of_inj hφi with hm | ha
  · exact ⟨StrictMono.orderIsoOfSurjective φ hm hφs, fun t => (hφ t).symm⟩
  · exfalso
    obtain ⟨T, hT⟩ := eventually_atTop.1 (ht.eventually_ge_atTop 0)
    obtain ⟨m, hm⟩ := (isCompact_Icc (a := φ 0) (b := T)).bddBelow_image
      (Complex.continuous_re.comp hc).continuousOn
    have : ∀ t ≤ 0, min m 0 ≤ (γ' t).re := by
      intro t ht0
      have hle : φ 0 ≤ φ t := ha.antitone ht0
      rw [← hφ t]
      rcases le_total (φ t) T with h | h
      · exact (min_le_left _ _).trans (hm ⟨φ t, ⟨hle, h⟩, rfl⟩)
      · exact (min_le_right _ _).trans (hT _ h)
    obtain ⟨t, h1, h2⟩ :=
      ((hb'.eventually_lt_atBot (min m 0)).and (eventually_le_atBot (0 : ℝ))).exists
    exact absurd (this t h2) (not_le.2 h1)

/-- The tip of the ray is the exponential of a proper simple path. -/
structure Lifts (e : PlaneRay) (γ : ℝ → ℂ) : Prop where
  cont : Continuous γ
  bot : Tendsto (fun t => (γ t).re) atBot atBot
  top : Tendsto (fun t => (γ t).re) atTop atTop
  inj : Function.Injective (fun t => Complex.exp (γ t))
  eq : ∀ t, e.η t = Complex.exp (γ t)

namespace Lifts

variable {e : PlaneRay} {γ : ℝ → ℂ}

theorem path_injective (h : Lifts e γ) : Function.Injective γ :=
  fun a b hab => h.inj (by simp only [hab])

theorem tip (h : Lifts e γ) : N29_1.TipProps e := by
  have he : e.η = fun t => Complex.exp (γ t) := funext h.eq
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    exact Complex.continuous_exp.comp h.cont
  · rw [he]
    exact Complex.tendsto_exp_comap_re_atBot.comp (tendsto_comap_iff.2 h.bot)
  · rw [he, ← tendsto_norm_atTop_iff_cobounded]
    simp only [Complex.norm_exp]
    exact Real.tendsto_exp_atTop.comp h.top

theorem eta_injective (h : Lifts e γ) : Function.Injective e.η := fun a b hab => by
  rw [h.eq, h.eq] at hab
  exact h.inj hab

theorem eta_ne (h : Lifts e γ) (t : ℝ) : e.η t ≠ 0 := by
  rw [h.eq]
  exact Complex.exp_ne_zero _

end Lifts

theorem geometry_eq_of_range {e e' : PlaneRay} {γ γ' : ℝ → ℂ} (h : Lifts e γ) (h' : Lifts e' γ')
    (hec : e ∈ N20_0.planeCont) (hec' : e' ∈ N20_0.planeCont) (hr : range γ = range γ') (n : ℕ) :
    e'.prefixTo (e'.exitTime (exhauster ⊤ n)) = e.prefixTo (e.exitTime (exhauster ⊤ n)) := by
  obtain ⟨φ, hφ⟩ := exists_reparam h.cont h'.cont h.path_injective h'.path_injective
    h.bot h.top h'.bot hr
  have hη : ∀ t, e'.η t = e.η (φ t) := fun t => by rw [h'.eq, h.eq, hφ]
  obtain ⟨h0, hb⟩ := exhauster_exit n
  exact prefix_reparam h.tip hec h'.tip hec' h.eta_injective h.eta_ne φ hη h0 hb

/-! ## The banks of the chart -/

theorem closure_range_rat {g : ℝ → Sph} (hg : Continuous g) :
    closure (range fun q : ℚ => g q) = closure (range g) := by
  refine subset_antisymm (closure_mono ?_) (closure_minimal ?_ isClosed_closure)
  · rintro _ ⟨q, rfl⟩
    exact mem_range_self _
  · rintro _ ⟨x, rfl⟩
    exact map_mem_closure hg (Rat.denseRange_cast x) fun _ ⟨q, hq⟩ => ⟨q, by simp [hq]⟩

theorem closure_rat_bank {f : SphereMap} (hf : ContinuousOn f (closure half)) (s : Side) :
    closure (range fun q : {q : ℚ // 0 < s.sign * (q : ℝ)} => f (pt ((q : ℚ) : ℝ)))
      = closure (f '' s.physicalRay) := by
  have hmem : ∀ x : ℝ, pt x ∈ closure half := fun x => by
    refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨x, ?_, rfl⟩
    show (x : ℂ) ∈ closure {z : ℂ | 0 < z.im}
    rw [Complex.closure_setOf_lt_im]
    simp
  have hg : Continuous fun x : ℝ => f (pt x) :=
    hf.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) hmem
  have hopen : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  refine subset_antisymm (closure_mono ?_) (closure_minimal ?_ isClosed_closure)
  · rintro _ ⟨q, rfl⟩
    exact ⟨pt ((q : ℚ) : ℝ), ⟨((q : ℚ) : ℝ), q.2, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine map_mem_closure (f := fun x : ℝ => f (pt x)) hg (Rat.denseRange_cast.open_subset_closure_inter hopen hx) ?_
    rintro _ ⟨hy, q, rfl⟩
    exact ⟨⟨q, hy⟩, rfl⟩

theorem translate_eq_pt {z : ℂ} {x : Sph} (h : translate z x = pt z) : x = pt 0 := by
  induction x using OnePoint.rec with
  | infty => exact absurd h.symm (OnePoint.coe_ne_infty _)
  | coe w =>
    have h1 : w + z = z := pt_injective h
    have h2 : w = 0 := by linear_combination h1
    rw [h2]
    rfl

theorem translate_eq_pole {z : ℂ} {x : Sph} (h : translate z x = pole) : x = pole := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe w => exact absurd h (OnePoint.coe_ne_infty _)

theorem expPacked_eq_zero {x : Sph} (h : expPacked x = pt 0) : x = pt (-1) := by
  unfold expPacked at h
  split_ifs at h with h1 h2
  · exact h1
  · exact absurd h.symm (OnePoint.coe_ne_infty _)
  · exact absurd (pt_injective h) (Complex.exp_ne_zero _)

theorem expPacked_eq_pole {x : Sph} (h : expPacked x = pole) : x = pt 1 := by
  unfold expPacked at h
  split_ifs at h with h1 h2
  · exact absurd h (OnePoint.coe_ne_infty _)
  · exact h2
  · exact absurd h (OnePoint.coe_ne_infty _)

/-- A chart which is a strip chart shows the two whole walls on its two banks. -/
theorem banks_of_lens {l : Lens} {k : ℝ} {d : Walls} (hl : l.atWalls k d .right) {z : ℂ} {V : Window}
    (hs : StripChart (l.chartAt z) (onSphere V) (pt z) pole)
    (h1 : ProperLine (incidentPair k d .right).1) (h2 : ProperLine (incidentPair k d .right).2) :
    ContinuousOn l.chart (closure half) ∧
      l.chart '' Side.right.physicalRay = packed '' range (incidentPair k d .right).1.pos ∧
      l.chart '' Side.left.physicalRay = packed '' range (incidentPair k d .right).2.pos := by
  obtain ⟨⟨hv, -, hw⟩, -⟩ := hl
  obtain ⟨⟨-, h0, hinf⟩, -⟩ := hs
  have he : l.entry = pt (-1) := expPacked_eq_zero (translate_eq_pt h0)
  have hx : l.exit = pt 1 := expPacked_eq_pole (translate_eq_pole hinf)
  obtain ⟨-, -, hr, hlft⟩ := hw
  have hwhole : ∀ a : Passage, ProperLine a →
      (a.packedLine.between l.entry l.exit).openTrace = packed '' range a.pos := by
    intro a ha
    rw [he, hx, ← packedLine_start ha, ← packedLine_finish ha,
      between_ends (packedLine_simple ha), packedLine_openTrace ha]
  exact ⟨hv.2.2.1, hr.symm.trans (hwhole _ h1), hlft.symm.trans (hwhole _ h2)⟩

/-! ## The set of sampled codes -/

def geomV (v : Vals) : ℕ → Curve := fun n =>
  N22_1.prefixRead ((N20_0.planeContinuous (rayOfVals v)).exitTime (exhauster ⊤ n), rayOfVals v)

theorem measurable_geomV : Measurable geomV :=
  measurable_pi_iff.2 fun n => N22_1.measurable_prefixRead.comp
    (((N22_1.measurable_exitTime_version (exhauster ⊤ n)).comp measurable_rayOfVals).prodMk
      measurable_rayOfVals)

theorem geomV_eq {v : Vals} (he : N29_1.TipProps (rayOfVals v)) :
    geomV v = Ray.geometry ⊤ 0 (rayOfVals v).sequence := by
  have hec := rayOfVals_planeCont v
  have h : N20_0.planeContinuous (rayOfVals v) = rayOfVals v := if_pos hec
  rw [geometry_sequence he]
  funext n
  unfold geomV
  rw [h]
  exact N22_1.prefixRead_eq (N22_1.prefixRegular_of_cont hec he.zero) _

theorem measurableSet_closure_range_eq {X ι κ : Type} [MeasurableSpace X] [Countable ι]
    [Countable κ] {s : X → ι → Sph} {t : X → κ → Sph} (hs : ∀ i, Measurable fun x => s x i)
    (ht : ∀ j, Measurable fun x => t x j) :
    MeasurableSet {x | closure (range (s x)) = closure (range (t x))} := by
  haveI : BorelSpace Sph := ⟨rfl⟩
  letI : MetricSpace Sph := CurveBorel.sphMetric
  haveI : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have key : ∀ {α β : Type} [Countable α] [Countable β] (a : X → α → Sph) (b : X → β → Sph),
      (∀ i, Measurable fun x => a x i) → (∀ j, Measurable fun x => b x j) →
      MeasurableSet {x | ∀ i, a x i ∈ closure (range (b x))} := by
    intro α β _ _ a b ha hb
    have e : {x | ∀ i, a x i ∈ closure (range (b x))}
        = ⋂ i, ⋂ n : ℕ, ⋃ j, {x | dist (a x i) (b x j) < 1 / (n + 1)} := by
      ext x
      simp only [mem_setOf_eq, mem_iInter, mem_iUnion, Metric.mem_closure_range_iff_nat]
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun n => MeasurableSet.iUnion
      fun j => measurableSet_lt ((ha i).dist (hb j)) measurable_const
  have e : {x | closure (range (s x)) = closure (range (t x))}
      = {x | ∀ i, s x i ∈ closure (range (t x))} ∩ {x | ∀ j, t x j ∈ closure (range (s x))} := by
    ext x
    constructor
    · intro h
      exact ⟨fun i => h ▸ subset_closure (mem_range_self i),
        fun j => h.symm ▸ subset_closure (mem_range_self j)⟩
    · rintro ⟨h1, h2⟩
      exact subset_antisymm (closure_minimal (range_subset_iff.2 h1) isClosed_closure)
        (closure_minimal (range_subset_iff.2 h2) isClosed_closure)
  rw [e]
  exact (key s t hs ht).inter (key t s ht hs)

theorem measurableSet_eq' {X Y : Type} [MeasurableSpace X] [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {f g : X → Y}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | f x = g x} :=
  (hf.prodMk hg) isClosed_diagonal.measurableSet

abbrev CodeSpace := (Vals × Vals) × (ℚ → Sph)

def codeSet (G : Set Ray) (Λ : ℚ → Ray → ℂ) (fL fR : (ℕ → Curve) → Ray) : Set CodeSpace :=
  {s | (valsOf (rayOfVals s.1.1) = s.1.1 ∧ valsOf (rayOfVals s.1.2) = s.1.2) ∧
    (seqOfVals s.1.1 ∈ G ∧ seqOfVals s.1.2 ∈ G) ∧
    (∀ q : ℚ, (rayOfVals s.1.1).η q = Complex.exp (Λ q (seqOfVals s.1.1)) ∧
      (rayOfVals s.1.2).η q = Complex.exp (Λ q (seqOfVals s.1.2))) ∧
    (∀ q : ℚ, (∃ N, ∀ n ≥ N, rayVals (seqOfVals s.1.1) n q = s.1.1 q) ∧
      (∃ N, ∀ n ≥ N, rayVals (seqOfVals s.1.2) n q = s.1.2 q)) ∧
    rayVals (fL (geomV s.1.1)) = rayVals (seqOfVals s.1.1) ∧
    (∃ m : ℤ, rayVals (seqOfVals s.1.2) = fun n => shiftVals m (rayVals (fR (geomV s.1.2)) n)) ∧
    closure (range fun q : {q : ℚ // 0 < Side.right.sign * (q : ℝ)} => s.2 q)
      = closure (range fun t : ℚ => packed (Λ t (seqOfVals s.1.2))) ∧
    closure (range fun q : {q : ℚ // 0 < Side.left.sign * (q : ℝ)} => s.2 q)
      = closure (range fun t : ℚ => packed (Λ t (seqOfVals s.1.1)))}

theorem measurable_shiftVals (m : ℤ) : Measurable (shiftVals m) :=
  measurable_pi_iff.2 fun q =>
    ((measurable_pi_apply q).fst.add_const _).prodMk (measurable_pi_apply q).snd

theorem measurableSet_codeSet {G : Set Ray} {Λ : ℚ → Ray → ℂ} {fL fR : (ℕ → Curve) → Ray}
    (hG : MeasurableSet G) (hΛ : ∀ q, Measurable (Λ q)) (hL : Measurable fL) (hR : Measurable fR) :
    MeasurableSet (codeSet G Λ fL fR) := by
  haveI : BorelSpace Sph := ⟨rfl⟩
  have h1 : Measurable fun s : CodeSpace => s.1.1 := measurable_fst.fst
  have h2 : Measurable fun s : CodeSpace => s.1.2 := measurable_fst.snd
  have hr1 := measurable_rayOfVals.comp h1
  have hr2 := measurable_rayOfVals.comp h2
  have ha1 := measurable_seqOfVals.comp h1
  have ha2 := measurable_seqOfVals.comp h2
  have hv : ∀ {f : CodeSpace → Ray}, Measurable f → Measurable fun s => rayVals (f s) :=
    fun hf => measurable_rayVals.comp hf
  have hpk : ∀ (t : ℚ) {f : CodeSpace → Ray}, Measurable f →
      Measurable fun s => packed (Λ t (f s)) :=
    fun t f hf => continuous_packed.measurable.comp ((hΛ t).comp hf)
  have hval : ∀ (q : ℚ) {f : CodeSpace → Ray}, Measurable f → ∀ n,
      Measurable fun s => rayVals (f s) n q :=
    fun q f hf n => (measurable_pi_apply q).comp ((measurable_pi_apply n).comp (hv hf))
  have hw : ∀ q : ℚ, Measurable fun s : CodeSpace => s.2 q :=
    fun q => (measurable_pi_apply q).comp measurable_snd
  unfold codeSet
  refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) (MeasurableSet.inter
    (MeasurableSet.inter ?_ ?_) (MeasurableSet.inter ?_ (MeasurableSet.inter ?_
    (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))))))
  · exact measurableSet_eq' (measurable_valsOf.comp hr1) h1
  · exact measurableSet_eq' (measurable_valsOf.comp hr2) h2
  · exact ha1 hG
  · exact ha2 hG
  · exact measurableSet_setOfPred.2 (Measurable.forall fun q => Measurable.and
      (measurableSet_setOfPred.1 (measurableSet_eq' ((N24_5.measurable_rayη q).comp hr1)
        (Complex.measurable_exp.comp ((hΛ q).comp ha1))))
      (measurableSet_setOfPred.1 (measurableSet_eq' ((N24_5.measurable_rayη q).comp hr2)
        (Complex.measurable_exp.comp ((hΛ q).comp ha2)))))
  · exact measurableSet_setOfPred.2 (Measurable.forall fun q => Measurable.and
      (Measurable.exists fun N => Measurable.forall fun n => Measurable.imp measurable_const
        (measurableSet_setOfPred.1 (measurableSet_eq' (hval q ha1 n)
          ((measurable_pi_apply q).comp h1))))
      (Measurable.exists fun N => Measurable.forall fun n => Measurable.imp measurable_const
        (measurableSet_setOfPred.1 (measurableSet_eq' (hval q ha2 n)
          ((measurable_pi_apply q).comp h2)))))
  · exact measurableSet_eq' (hv (hL.comp (measurable_geomV.comp h1))) (hv ha1)
  · have hb := hv (hR.comp (measurable_geomV.comp h2))
    exact measurableSet_setOfPred.2 (Measurable.exists fun m => measurableSet_setOfPred.1
      (measurableSet_eq' (hv ha2) (measurable_pi_iff.2 fun n =>
        (measurable_shiftVals m).comp ((measurable_pi_apply n).comp hb))))
  · exact measurableSet_closure_range_eq (ι := {q : ℚ // 0 < Side.right.sign * (q : ℝ)})
      (fun q => hw q.1) (fun t => hpk t ha2)
  · exact measurableSet_closure_range_eq (ι := {q : ℚ // 0 < Side.left.sign * (q : ℝ)})
      (fun q => hw q.1) (fun t => hpk t ha1)

/-! ## The second coordinate determines the set's points -/

theorem range_eq_of_packed {γ γ' : ℝ → ℂ} (hc : IsClosed (range γ)) (hc' : IsClosed (range γ'))
    (h : closure (range fun t => packed (γ t)) = closure (range fun t => packed (γ' t))) :
    range γ = range γ' := by
  have key : ∀ {a b : ℝ → ℂ}, IsClosed (range b) →
      closure (range fun t => packed (a t)) = closure (range fun t => packed (b t)) →
      range a ⊆ range b := by
    rintro a b hb h _ ⟨t, rfl⟩
    have e : (range fun t => packed (b t)) = (fun w : ℂ => packed w) '' range b :=
      range_comp (fun w : ℂ => packed w) b
    have h1 : packed (a t) ∈ closure ((fun w : ℂ => packed w) '' range b) := by
      rw [← e, ← h]
      exact subset_closure ⟨t, rfl⟩
    exact hb.closure_subset (mem_closure_of_packed h1)
  exact subset_antisymm (key hc' h) (key hc h.symm)

theorem lifts_of {v : Vals} {a : Ray} (hN : NiceRay a)
    (h : ∀ q : ℚ, (rayOfVals v).η q = Complex.exp (Ray.logPath ⊤ a q)) :
    Lifts (rayOfVals v) (Ray.logPath ⊤ a) := by
  obtain ⟨hc, hb, ht, hi, -, -, -⟩ := hN
  refine ⟨hc, hb, ht, hi, fun t => ?_⟩
  exact congrFun (Rat.denseRange_cast.equalizer (rayOfVals_good v).2.1
    (Complex.continuous_exp.comp hc) (funext h)) t

theorem shiftVals_shiftVals (m n : ℤ) (v : Vals) :
    shiftVals m (shiftVals n v) = shiftVals (m + n) v := by
  funext q
  refine Prod.ext ?_ rfl
  simp only [shiftVals]
  push_cast
  ring

theorem codeSet_injOn {G : Set Ray} {Λ : ℚ → Ray → ℂ} {fL fR : (ℕ → Curve) → Ray}
    (hG : ∀ a ∈ G, NiceRay a ∧ ∀ q : ℚ, Λ q a = Ray.logPath ⊤ a q) :
    InjOn Prod.snd (codeSet G Λ fL fR) := by
  rintro ⟨⟨v1, v2⟩, w⟩ hs ⟨⟨u1, u2⟩, w'⟩ hs' (h : w = w')
  subst h
  obtain ⟨⟨k01, k02⟩, ⟨g1, g2⟩, k3, k4, hB, ⟨m, hC⟩, D2, D1⟩ := hs
  obtain ⟨⟨k01', k02'⟩, ⟨g1', g2'⟩, k3', k4', hB', ⟨m', hC'⟩, D2', D1'⟩ := hs'
  dsimp only at *
  have hlift : ∀ {v : Vals}, seqOfVals v ∈ G → (∀ q : ℚ, (rayOfVals v).η q
      = Complex.exp (Λ q (seqOfVals v))) → Lifts (rayOfVals v) (Ray.logPath ⊤ (seqOfVals v)) := by
    intro v hv h3
    exact lifts_of (hG _ hv).1 fun q => by rw [h3 q, (hG _ hv).2 q]
  have l1 := hlift g1 fun q => (k3 q).1
  have l2 := hlift g2 fun q => (k3 q).2
  have l1' := hlift g1' fun q => (k3' q).1
  have l2' := hlift g2' fun q => (k3' q).2
  have hrange : ∀ {a a' : Vals}, seqOfVals a ∈ G → seqOfVals a' ∈ G →
      Lifts (rayOfVals a) (Ray.logPath ⊤ (seqOfVals a)) →
      Lifts (rayOfVals a') (Ray.logPath ⊤ (seqOfVals a')) →
      (closure (range fun t : ℚ => packed (Λ t (seqOfVals a)))
        = closure (range fun t : ℚ => packed (Λ t (seqOfVals a')))) →
      range (Ray.logPath ⊤ (seqOfVals a)) = range (Ray.logPath ⊤ (seqOfVals a')) := by
    intro a a' ha ha' l l' he
    have e1 : ∀ {b : Vals}, seqOfVals b ∈ G → Lifts (rayOfVals b) (Ray.logPath ⊤ (seqOfVals b)) →
        closure (range fun t : ℚ => packed (Λ t (seqOfVals b)))
          = closure (range fun t : ℝ => packed (Ray.logPath ⊤ (seqOfVals b) t)) := by
      intro b hb lb
      have : (fun t : ℚ => packed (Λ t (seqOfVals b)))
          = fun t : ℚ => packed (Ray.logPath ⊤ (seqOfVals b) t) := by
        funext t
        rw [(hG _ hb).2 t]
      rw [this]
      exact closure_range_rat (g := fun t : ℝ => packed (Ray.logPath ⊤ (seqOfVals b) t))
        (continuous_packed.comp lb.cont)
    rw [e1 ha l, e1 ha' l'] at he
    exact range_eq_of_packed
      (isClosedEmbedding_path l.cont l.path_injective l.bot l.top).isClosed_range
      (isClosedEmbedding_path l'.cont l'.path_injective l'.bot l'.top).isClosed_range he
  have r1 := hrange g1 g1' l1 l1' (D1.symm.trans D1')
  have r2 := hrange g2 g2' l2 l2' (D2.symm.trans D2')
  have geo : ∀ {a a' : Vals}, Lifts (rayOfVals a) (Ray.logPath ⊤ (seqOfVals a)) →
      Lifts (rayOfVals a') (Ray.logPath ⊤ (seqOfVals a')) →
      range (Ray.logPath ⊤ (seqOfVals a)) = range (Ray.logPath ⊤ (seqOfVals a')) → geomV a = geomV a' := by
    intro a a' l l' hr
    rw [geomV_eq l.tip, geomV_eq l'.tip, geometry_sequence l.tip, geometry_sequence l'.tip]
    funext n
    exact (geometry_eq_of_range l l' (rayOfVals_planeCont a) (rayOfVals_planeCont a') hr n).symm
  have h1 : v1 = u1 := by
    have e : rayVals (seqOfVals v1) = rayVals (seqOfVals u1) := by
      rw [← hB, ← hB', geo l1 l1' r1]
    funext q
    obtain ⟨N, hN⟩ := (k4 q).1
    obtain ⟨N', hN'⟩ := (k4' q).1
    rw [← hN _ (le_max_left N N'), ← hN' _ (le_max_right N N'), e]
  have h2 : v2 = u2 := by
    have eg : geomV v2 = geomV u2 := geo l2 l2' r2
    have e : rayVals (seqOfVals v2) = fun n => shiftVals (m - m') (rayVals (seqOfVals u2) n) := by
      rw [hC, hC', eg]
      funext n
      rw [shiftVals_shiftVals, sub_add_cancel]
    have hv : v2 = shiftVals (m - m') u2 := by
      funext q
      obtain ⟨N, hN⟩ := (k4 q).2
      obtain ⟨N', hN'⟩ := (k4' q).2
      rw [← hN _ (le_max_left N N'), e]
      show (((rayVals (seqOfVals u2) (max N N') q).1 + ((m - m' : ℤ) : ℝ) * fullTurn,
        (rayVals (seqOfVals u2) (max N N') q).2) : ℝ × ℝ × ℂ) = _
      rw [hN' _ (le_max_right N N')]
      rfl
    set j := m - m' with hj
    set e' := rayOfVals u2 with he'
    have hgood : e'.addIndex j ∈ N24_5.Good :=
      ⟨(rayOfVals_good u2).1.add continuous_const, (rayOfVals_good u2).2.1,
        (rayOfVals_good u2).2.2⟩
    have hray : rayOfVals v2 = e'.addIndex j := by
      conv_lhs => rw [hv, ← k02']
      rw [← valsOf_addIndex, rayOfVals_valsOf hgood]
    have hA : seqOfVals v2 = Ray.addIndex (seqOfVals u2) j := by
      unfold seqOfVals
      rw [hray, ← he', PlaneTurn.sequence_addIndex]
    have h0 : deck j (Ray.logPath ⊤ (seqOfVals u2) 0) ∈ range (Ray.logPath ⊤ (seqOfVals u2)) := by
      rw [← r2, hA]
      exact ⟨0, N27_1.TurnShift.logPath_addIndex _ _ _ _⟩
    obtain ⟨t, ht⟩ := h0
    have ht0 : t = 0 := l2'.inj (by
      show Complex.exp _ = Complex.exp _
      rw [ht, exp_deck])
    have hj0 : j = 0 := by
      rw [ht0] at ht
      unfold deck at ht
      have h3 : (fullTurn : ℂ) * (j : ℂ) * Complex.I = 0 :=
        add_left_cancel (ht.symm.trans (add_zero _).symm)
      have h4 : (fullTurn : ℂ) ≠ 0 := by
        have : (fullTurn : ℝ) ≠ 0 := by
          unfold fullTurn
          positivity
        exact_mod_cast this
      simpa [h4, Complex.I_ne_zero] using h3
    rw [hv, hj0]
    funext q
    simp [shiftVals]
  rw [h1, h2]

/-! ## The two walls are a measurable function of the chart code -/

theorem tip_on_path {E : PlaneRay} (hN : NiceRay E.sequence) (q : ℚ) :
    E.η q = Complex.exp (Ray.logPath ⊤ E.sequence q) := by
  obtain ⟨-, -, -, hinj, -, h6, -⟩ := hN
  obtain ⟨n, hn⟩ := h6 ((q : ℝ) + 1)
  set σ := E.exitTime (exhauster ⊤ n) with hσ
  have key : ∀ r : ℚ, (r : ℝ) ≤ q + 1 →
      E.η (min σ r) = Complex.exp (Ray.logPath ⊤ E.sequence r) := fun r hr => hn r hr
  have hq : (q : ℝ) ≤ σ := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 := key q (by linarith)
    have h2 := key (q + 1) (by push_cast; linarith)
    rw [min_eq_left hlt.le] at h1
    rw [min_eq_left (by push_cast; linarith)] at h2
    have h3 : ((q : ℚ) : ℝ) = ((q + 1 : ℚ) : ℝ) := hinj (h1.symm.trans h2)
    push_cast at h3
    linarith
  have h1 := key q (by linarith)
  rwa [min_eq_right hq] at h1

theorem vals_eventually {E : PlaneRay}
    (hT : Tendsto (fun n => E.exitTime (exhauster ⊤ n)) atTop atTop) (q : ℚ) :
    ∃ N, ∀ n ≥ N, rayVals E.sequence n q = valsOf E q := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hT.eventually_ge_atTop (q : ℝ))
  refine ⟨N, fun n hn => ?_⟩
  change ((E.U (min (E.exitTime (exhauster ⊤ n)) q), E.X (min (E.exitTime (exhauster ⊤ n)) q),
    E.η (min (E.exitTime (exhauster ⊤ n)) q)) : ℝ × ℝ × ℂ) = (E.U q, E.X q, E.η q)
  rw [min_eq_right (hN n hn)]

theorem wallsOfCode (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, (ordinaryContour k (h x)).singleDisk k (wallData L R x) z)
    (w : ℂ) :
    ∃ Φ : Window × SphereMap × ℝ → Walls, Measurable Φ ∧
      ∀ᵐ x ∂P, w ∈ points ((ordinaryContour k (h x)).openSide z .right) →
        Φ ((diskAt k (wallData L R x) .right (w-z)).chartCode) = wallData L R x := by
  haveI := hp
  obtain ⟨hflow, -, hper, -, havoid, hm2, -⟩ := Parameters k hk hu
  set p := Seed.flow k 0 0 with hpd
  have hgood : p.good := PlaneTurn.flow_good hflow
  have hpq : p.q = k := rfl
  have hq : p.q < 4 := by rw [hpq]; linarith
  have hav : avoid p.q ≤ p.ρ := by
    show avoid k ≤ 2-k+fullTurn*0/lam k
    rw [mul_zero, zero_div, add_zero]; linarith
  have hsl : RaySample (.plane p.r) p P z (π/2) h L := by rw [hper]; exact hl.2.2
  have hsr : RaySample (.plane p.r) p P z (-π/2) h R := by rw [hper]; exact hr.2.2
  obtain ⟨G, Λ, hGm, hΛ, hG1, hGae⟩ := exists_reader_all hgood hq hav
  have hQ : ∀ᵐ e ∂p.rayLaw, (e.generated ∧ Continuous e.X ∧ N29_1.TipProps e) ∧
      ∀ i : ℤ, (e.addIndex i).sequence ∈ G := by
    filter_upwards [(N21_3.rayLaw_planeLaw _ hgood).2.1, N29_1.ae_logProps hgood hq, hGae]
      with e h1 h2 h3
    exact ⟨⟨h1.1, h1.2.1, h2.toTipProps⟩, h3⟩
  obtain ⟨fL, hfL, haeL⟩ := (recover_sampled_ray hgood hq hsl).2
  obtain ⟨fR, hfR, haeR⟩ := (recover_sampled_ray hgood hq hsr).2
  have hSm : MeasurableSet (codeSet G Λ fL fR) := measurableSet_codeSet hGm hΛ hfL hfR
  haveI : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  haveI : BorelSpace Sph := ⟨rfl⟩
  have : PolishSpace Sph := CurveBorel.vec_isClosedEmbedding.polishSpace
  have : StandardBorelSpace Sph := standardBorel_of_polish
  have : StandardBorelSpace (ℚ → Sph) := StandardBorelSpace.pi_countable
  have : StandardBorelSpace Vals := inferInstanceAs (StandardBorelSpace (ℚ → ℝ × ℝ × ℂ))
  have : StandardBorelSpace (Vals × Vals) := StandardBorelSpace.prod
  have : StandardBorelSpace CodeSpace := StandardBorelSpace.prod
  haveI : StandardBorelSpace (codeSet G Λ fL fR) := hSm.standardBorel
  have hπ : MeasurableEmbedding fun s : codeSet G Λ fL fR => (s : CodeSpace).2 :=
    (measurable_snd.comp measurable_subtype_coe).measurableEmbedding
      fun a b hab => Subtype.ext (codeSet_injOn hG1 a.2 b.2 hab)
  have hgm : Measurable fun s : codeSet G Λ fL fR =>
      ((seqOfVals (s : CodeSpace).1.1, seqOfVals (s : CodeSpace).1.2) : Walls) :=
    (measurable_seqOfVals.comp (measurable_fst.comp (measurable_fst.comp measurable_subtype_coe))).prodMk
      (measurable_seqOfVals.comp (measurable_snd.comp (measurable_fst.comp measurable_subtype_coe)))
  obtain ⟨Φ0, hΦ0, hΦg⟩ := hπ.exists_measurable_extend hgm
    (fun _ => ⟨(seqOfVals fun _ => 0, seqOfVals fun _ => 0)⟩)
  refine ⟨fun c => Φ0 fun q => c.2.1 (pt ((q : ℝ) : ℂ)), hΦ0.comp (measurable_pi_iff.2 fun q =>
    (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)), ?_⟩
  filter_upwards [hg, ae_sample hgood hsl hQ, ae_sample hgood hsr hQ, haeL, haeR] with x hx hS1
    hS2 hfl hfr hw
  obtain ⟨e1, ⟨⟨g1, X1, t1⟩, G1⟩, i1, hi1⟩ := hS1
  obtain ⟨e2, ⟨⟨g2, X2, t2⟩, G2⟩, i2, hi2⟩ := hS2
  obtain ⟨j, hj⟩ : ∃ j, Ray.groundIndex (L x) = j := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, Ray.groundIndex (R x) = m := ⟨_, rfl⟩
  have good : ∀ {e : PlaneRay}, e.generated → Continuous e.X → ∀ i : ℤ,
      e.addIndex i ∈ N24_5.Good := fun {e} hge hXe i =>
    ⟨(show Continuous e.U from N24_5.continuous_U_of_generated hge).add continuous_const,
      (show Continuous e.η from N24_5.continuous_η_of_generated hge), hXe⟩
  have tip : ∀ {e : PlaneRay}, N29_1.TipProps e → ∀ i : ℤ, N29_1.TipProps (e.addIndex i) :=
    fun t i => ⟨t.cont, t.zero, t.infty⟩
  set E1 := e1.addIndex (i1 + j) with hE1
  set E2 := e2.addIndex (i2 + j) with hE2
  have hd1 : (wallData L R x).1 = E1.sequence := by
    change Ray.addIndex (L x) (Ray.groundIndex (L x)) = _
    rw [hj, hi1, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
  have hd2 : (wallData L R x).2 = E2.sequence := by
    change Ray.addIndex (R x) (Ray.groundIndex (L x)) = _
    rw [hj, hi2, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
  have G1' : E1.sequence ∈ G := G1 _
  have G2' : E2.sequence ∈ G := G2 _
  have N1 := (hG1 _ G1').1
  have N2 := (hG1 _ G2').1
  have good1 : E1 ∈ N24_5.Good := good g1 X1 _
  have good2 : E2 ∈ N24_5.Good := good g2 X2 _
  have tip1 : N29_1.TipProps E1 := tip t1 _
  have tip2 : N29_1.TipProps E2 := tip t2 _
  have hA1 : seqOfVals (valsOf E1) = E1.sequence := by
    unfold seqOfVals
    rw [rayOfVals_valsOf good1]
  have hA2 : seqOfVals (valsOf E2) = E2.sequence := by
    unfold seqOfVals
    rw [rayOfVals_valsOf good2]
  have hgeo1 : geomV (valsOf E1) = Ray.geometry ⊤ 0 (L x) := by
    rw [geomV_eq (by rw [rayOfVals_valsOf good1]; exact tip1), rayOfVals_valsOf good1, hi1,
      geometry_sequence tip1, geometry_sequence (tip t1 i1)]
    rfl
  have hgeo2 : geomV (valsOf E2) = Ray.geometry ⊤ 0 (R x) := by
    rw [geomV_eq (by rw [rayOfVals_valsOf good2]; exact tip2), rayOfVals_valsOf good2, hi2,
      geometry_sequence tip2, geometry_sequence (tip t2 i2)]
    rfl
  have hB : fL (geomV (valsOf E1)) = E1.sequence := by
    rw [hgeo1, hfl, ← hd1]
    rfl
  have hC : rayVals E2.sequence
      = fun n => shiftVals (j - m) (rayVals (fR (geomV (valsOf E2))) n) := by
    have hground : (R x).ground = (e2.addIndex (i2 + m)).sequence := by
      change Ray.addIndex (R x) (Ray.groundIndex (R x)) = _
      rw [hm, hi2, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
    rw [hgeo2, hfr, hground]
    funext n q
    refine Prod.ext ?_ rfl
    change e2.U (min (E2.exitTime (exhauster ⊤ n)) q) + ((i2 + j : ℤ) : ℝ) * fullTurn
      = e2.U (min (E2.exitTime (exhauster ⊤ n)) q) + ((i2 + m : ℤ) : ℝ) * fullTurn
        + ((j - m : ℤ) : ℝ) * fullTurn
    push_cast
    ring
  -- the disk
  obtain ⟨⟨l0, hl0, hs0⟩, hall⟩ := hx
  have hz0 : w - z ∈ l0.physical := by
    rw [← (hall l0 hl0).1] at hw
    obtain ⟨y, hy, hyz⟩ := interior_subset (s := (fun x => x + z) '' l0.physical) hw
    rw [← hyz, add_sub_cancel_right]
    exact hy
  have hdisk : (diskAt k (wallData L R x) .right (w-z)).atWalls k (wallData L R x) .right ∧
      (diskAt k (wallData L R x) .right (w-z)).scaled ∧
      w - z ∈ (diskAt k (wallData L R x) .right (w-z)).physical :=
    Classical.epsilon_spec (p := fun l : Lens => l.atWalls k (wallData L R x) .right ∧ l.scaled ∧
      w - z ∈ l.physical) ⟨l0, hl0, hs0, hz0⟩
  obtain ⟨l, hle⟩ : ∃ l, diskAt k (wallData L R x) .right (w-z) = l := ⟨_, rfl⟩
  rw [hle] at hdisk ⊢
  have P1 : ProperLine (incidentPair k (wallData L R x) .right).1 := by
    refine properLine_of (y := (wallData L R x).2) (by rw [hd2]; exact N2) 0 fun t => rfl
  have P2 : ProperLine (incidentPair k (wallData L R x) .right).2 := by
    refine properLine_of (y := (wallData L R x).1) (by rw [hd1]; exact N1) 0 fun t => rfl
  obtain ⟨hc, hright, hleft⟩ := banks_of_lens hdisk.1 (hall l hdisk.1).2.1 P1 P2
  have hmem : ∀ q : ℚ, pt ((q : ℝ) : ℂ) ∈ closure half := fun q => by
    refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨((q : ℝ) : ℂ), ?_, rfl⟩
    show ((q : ℝ) : ℂ) ∈ closure {z : ℂ | 0 < z.im}
    rw [Complex.closure_setOfPred_lt_im]
    simp
  obtain ⟨wq, hwq⟩ : ∃ wq : ℚ → Sph, (fun q : ℚ => l.chartCode.2.1 (pt ((q : ℝ) : ℂ))) = wq :=
    ⟨_, rfl⟩
  have hwq' : ∀ q : ℚ, wq q = l.chart (pt ((q : ℝ) : ℂ)) := fun q => by
    rw [← hwq]
    exact if_pos (hmem q)
  have bank : ∀ (s : Side) (a : Passage) (y : Ray), y ∈ G → (∀ t, a.pos t = Ray.logPath ⊤ y t) →
      l.chart '' s.physicalRay = packed '' range a.pos →
      closure (range fun q : {q : ℚ // 0 < s.sign * (q : ℝ)} => wq q)
        = closure (range fun t : ℚ => packed (Λ t y)) := by
    intro s a y hy hpos himg
    have h1 : (fun q : {q : ℚ // 0 < s.sign * (q : ℝ)} => wq q)
        = fun q : {q : ℚ // 0 < s.sign * (q : ℝ)} => l.chart (pt ((q : ℚ) : ℝ)) :=
      funext fun q => hwq' q
    have h2 : (fun t : ℚ => packed (Λ t y)) = fun t : ℚ => packed (Ray.logPath ⊤ y t) :=
      funext fun t => by rw [(hG1 _ hy).2 t]
    have h3 : packed '' range a.pos = range fun t : ℝ => packed (Ray.logPath ⊤ y t) := by
      rw [show a.pos = Ray.logPath ⊤ y from funext hpos, ← range_comp]
      rfl
    have h4 : Continuous fun t : ℝ => packed (Ray.logPath ⊤ y t) :=
      continuous_packed.comp (hG1 _ hy).1.1
    rw [h1, h2, closure_rat_bank hc s, himg, h3]
    exact (closure_range_rat (g := fun t : ℝ => packed (Ray.logPath ⊤ y t)) h4).symm
  have hmemS : (((valsOf E1, valsOf E2), wq) : CodeSpace) ∈ codeSet G Λ fL fR := by
    refine ⟨⟨by rw [rayOfVals_valsOf good1], by rw [rayOfVals_valsOf good2]⟩,
      ⟨hA1 ▸ G1', hA2 ▸ G2'⟩, fun t => ?_, fun t => ?_, ?_, ⟨j - m, ?_⟩, ?_, ?_⟩
    · dsimp only
      rw [rayOfVals_valsOf good1, rayOfVals_valsOf good2, hA1, hA2, (hG1 _ G1').2,
        (hG1 _ G2').2]
      exact ⟨tip_on_path N1 t, tip_on_path N2 t⟩
    · dsimp only
      rw [hA1, hA2]
      exact ⟨vals_eventually (E := E1) (show Tendsto (fun n => e1.exitTime (exhauster ⊤ n)) atTop atTop from
          N28_4.tendsto_exitTime g1 t1.cont t1.zero) t,
        vals_eventually (E := E2) (show Tendsto (fun n => e2.exitTime (exhauster ⊤ n)) atTop atTop from
          N28_4.tendsto_exitTime g2 t2.cont t2.zero) t⟩
    · dsimp only
      rw [hA1, hB]
    · dsimp only
      rw [hA2]
      exact hC
    · dsimp only
      rw [hA2]
      refine bank .right _ E2.sequence G2' (fun t => ?_) hright
      show deck 0 (Ray.logPath ⊤ (wallData L R x).2 t) = _
      rw [hd2]
      simp [deck]
    · dsimp only
      rw [hA1]
      refine bank .left _ E1.sequence G1' (fun t => ?_) hleft
      show deck 0 (Ray.logPath ⊤ (wallData L R x).1 t) = _
      rw [hd1]
      simp [deck]
  have hfinal := congrFun hΦg ⟨_, hmemS⟩
  change Φ0 wq = (seqOfVals (valsOf E1), seqOfVals (valsOf E2)) at hfinal
  change Φ0 (fun q : ℚ => l.chartCode.2.1 (pt ((q : ℝ) : ℂ))) = _
  rw [hwq, hfinal, hA1, hA2, ← hd1, ← hd2]

end IGBlueprint.Lib.N34_3
