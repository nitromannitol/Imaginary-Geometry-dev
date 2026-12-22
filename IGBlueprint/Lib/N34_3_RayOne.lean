import IGBlueprint.Lib.N29_7Recover

/-! The ground ray of either ray of a conic pair is read from its exit paths: the
argument of `N29_7.recover`, for both rays. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7 IGBlueprint.Lib.N29_7.Recover

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}

theorem recover_ray (j : Fin 2) (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) :
    Recovers P (Ray.geometry ⊤ 0 ∘ (fun x => γ x j)) (fun x => (γ x j).ground) := by
  have : IsProbabilityMeasure P := hg.2.1
  have hS := hg.2.2.2.1 j
  simp only [RaySample, Background.plane, ↓reduceIte] at hS
  obtain ⟨-, -, e, hlaw, hseq⟩ := hS
  have hrec : ∀ k : ℕ, Recovers P (fun x => Ray.geometry ⊤ 0 (γ x j))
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
  set X := Ray.geometry ⊤ 0 (γ x j) with hXdef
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
  have hat : (Ray.atClock ⊤ (γ x j) 0).index 0 = n + i := by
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
  have hground : (γ x j).ground = ((e x).addIndex (-n)).sequence := by
    unfold Ray.ground Ray.groundIndex
    rw [hat, hγ, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex,
      show i + -(n + i) = -n by ring]
  show (R X).sequence = (γ x j).ground
  rw [hRx, hground]

end IGBlueprint.Lib.N34_3

end
