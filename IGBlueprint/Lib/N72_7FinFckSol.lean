import IGBlueprint.Lib.N72_7FinFckRel
import IGBlueprint.Lib.N62_8FinStMea

/-!
# Node 72.7, the foot, `TestStep` and `ReadStep`: the clock lemma, measurable

`solver`: the stage of a matched path is a Borel function of `e`, `κ`, the last time and the code of the path, and the matched paths form a Borel set.
This is the theorem of Lusin and Souslin for the relation `Rl`, which is `Mt` read at the dyadic times; the uniqueness is `Mt.unique`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Fck

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_7Fin.Fot.Tu IGBlueprint.Lib.N2_3
open IGBlueprint.Lib.N42_1Fin (Reg Cont cont_decode)
open InteractingSLE.Sec2.Assembly (dyad enc flr dyad_flr_le tendsto_dyad_flr exists_dyad_btwn)

/-! ### A Borel relation which is a function -/

theorem exists_solver {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {R : Set (X × Y)}
    (hR : MeasurableSet R) (hu : ∀ x y y', (x, y) ∈ R → (x, y') ∈ R → y = y') :
    ∃ (S : Set X) (f : X → Y), MeasurableSet S ∧ Measurable f ∧ ∀ x, (x ∈ S ↔ ∃ y, (x, y) ∈ R) ∧ ∀ y, (x, y) ∈ R → f x = y := by
  have hi : InjOn (Prod.fst : X × Y → X) R := fun a ha b hb e => by
    obtain ⟨x, y⟩ := a
    obtain ⟨x', y'⟩ := b
    have e' : x = x' := e
    subst e'
    rw [hu x y y' ha hb]
  have : StandardBorelSpace R := hR.standardBorel
  have hE : MeasurableEmbedding fun r : R => r.1.1 :=
    (measurable_fst.comp measurable_subtype_coe).measurableEmbedding fun a b e => Subtype.ext (hi a.2 b.2 e)
  obtain ⟨f, hf, he⟩ := hE.exists_measurable_extend (g := fun r : R => r.1.2) (measurable_snd.comp measurable_subtype_coe) fun _ => inferInstance
  refine ⟨Prod.fst '' R, f, hR.image_of_measurable_injOn measurable_fst hi, hf, fun x => ⟨?_, fun y hy => congrFun he ⟨(x, y), hy⟩⟩⟩
  exact ⟨fun ⟨⟨a, y⟩, h, e⟩ => ⟨y, by rw [← show a = x from e]; exact h⟩, fun ⟨y, h⟩ => ⟨_, h, rfl⟩⟩

/-! ### Codes of paths -/

/-- Codes of real paths. -/
abbrev Pc : Type := InteractingSLE.Sec2.Assembly.PCode

/-- The code of a path in the plane. -/
def ec (p : ℝ≥0 → ℂ) : Pc × Pc := (enc fun t => (p t).re, enc fun t => (p t).im)

/-- The path of a code. -/
def pth (c : Pc × Pc) (t : ℝ≥0) : ℂ := ⟨regC c.1 t, regC c.2 t⟩

theorem cont_pth (c : Pc × Pc) : Continuous (pth c) :=
  Complex.equivRealProdCLM.symm.continuous.comp ((continuous_regC c.1).prodMk (continuous_regC c.2))

theorem pth_ec {p : ℝ≥0 → ℂ} (hp : Continuous p) : pth (ec p) = p := funext fun t =>
  Complex.ext (congrFun (regC_enc (Complex.continuous_re.comp hp)) t) (congrFun (regC_enc (Complex.continuous_im.comp hp)) t)

theorem measurable_mk {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) : Measurable fun a => (⟨f a, g a⟩ : ℂ) :=
  Complex.measurableEquivRealProd.symm.measurable.comp (hf.prodMk hg)

theorem measurable_pth {α : Type*} [MeasurableSpace α] {c : α → Pc × Pc} (hc : Measurable c) {t : α → ℝ≥0} (ht : Measurable t) :
    Measurable fun a => pth (c a) (t a) := by
  have h : Measurable (Function.uncurry fun (t : ℝ≥0) (c : Pc × Pc) => pth c t) :=
    measurable_uncurry_of_continuous_of_measurable (fun c => cont_pth c) fun t =>
      measurable_mk ((measurable_pi_iff.1 measurable_regC t).comp measurable_fst) ((measurable_pi_iff.1 measurable_regC t).comp measurable_snd)
  exact h.comp (ht.prodMk hc)

theorem measurable_ec {α : Type*} [MeasurableSpace α] {p : α → ℝ≥0 → ℂ} (hp : ∀ n k, Measurable fun a => p a (dyad n k)) :
    Measurable fun a => ec (p a) :=
  (measurable_pi_iff.2 fun n => measurable_pi_iff.2 fun k => Complex.measurable_re.comp (hp n k)).prodMk
    (measurable_pi_iff.2 fun n => measurable_pi_iff.2 fun k => Complex.measurable_im.comp (hp n k))

theorem measurable_reg {α : Type*} [MeasurableSpace α] {c : α → Pc} (hc : Measurable c) {t : α → ℝ≥0} (ht : Measurable t) :
    Measurable fun a => regC (c a) (t a) := by
  have h : Measurable (Function.uncurry fun (t : ℝ≥0) (c : Pc) => regC c t) :=
    measurable_uncurry_of_continuous_of_measurable (fun c => continuous_regC c) fun t => measurable_pi_iff.1 measurable_regC t
  exact h.comp (ht.prodMk hc)

/-! ### The relation at the dyadic times -/

/-- The data: `e`, `κ`, the last time, the code of the path. -/
abbrev Dat := (ℝ × ℝ) × ℝ≥0 × (Pc × Pc)

/-- The codes of the stage and of the clock. -/
abbrev Ans := StageCode × Pc

/-- The clock of a code. -/
def ck (c : Pc) (t : ℝ≥0) : ℝ≥0 := (regC c t).toNNReal

theorem cont_ck (c : Pc) : Continuous (ck c) := continuous_real_toNNReal.comp (continuous_regC c)

theorem ck_enc {σ : ℝ≥0 → ℝ≥0} (h : Continuous σ) : ck (enc fun t => (σ t : ℝ)) = σ := funext fun t => by
  unfold ck
  have h1 : regC (enc fun t => (σ t : ℝ)) = fun t => (σ t : ℝ) := regC_enc (NNReal.continuous_coe.comp h)
  rw [h1, Real.toNNReal_coe]

/-- `Mt`, read at the dyadic times. -/
def Rl (z : Dat × Ans) : Prop :=
  let e := z.1.1.1; let κ := z.1.1.2; let T := z.1.2.1; let p := pth z.1.2.2; let A := decode z.2.1; let σ := ck z.2.2
  (0 < e ∧ 0 < κ) ∧ (code A = z.2.1 ∧ enc (fun t => (σ t : ℝ)) = z.2.2) ∧ (A ∈ N4_6Gen.Gen ∧ A ∈ N2_8Transfer.G8 ∧ A.toDrive.frozen Word.bare) ∧
    σ 0 = 0 ∧ (∀ n k n' k' : ℕ, dyad n k < dyad n' k' → dyad n' k' ≤ T → σ (dyad n k) < σ (dyad n' k')) ∧
    (∀ n k : ℕ, σ (dyad n k) = σ (min (dyad n k) T)) ∧ A.life = σ T ∧
    ∀ n k : ℕ, A.η (σ (min (dyad n k) T)) * (e + κ * p (min (dyad n k) T)) = e * (κ * p (min (dyad n k) T))

theorem good_reg {A : Stage} (h : Reg Word.bare A) : Regular Word.bare A := ⟨h.fr, h.gen, h.zero, fun i => i.elim0, fun i => i.elim0⟩

theorem reg_iff {A : Stage} : (A ∈ N4_6Gen.Gen ∧ A ∈ N2_8Transfer.G8 ∧ A.toDrive.frozen Word.bare) ↔ Reg Word.bare A := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h3, N4_6Gen.generated_of_mem h1, h2.2.1, fun _ _ => ⟨fun i => i.elim0, fun i => i.elim0⟩,
      N2_8Transfer.injOn_of_injCond (of_decide_eq_true h2.2.2.1) h2.2.2.2.2.2.2⟩
  · intro h
    exact ⟨N4_6Gen.mem_gen_of_regular (good_reg h), N2_8Transfer.mem_G8 h.fr h.gen h.zero h.inj, h.fr⟩

/-- Two continuous functions which agree at the dyadic times are equal. -/
theorem dense_eq {Z : Type} [TopologicalSpace Z] [T2Space Z] {f g : ℝ≥0 → Z} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ n k : ℕ, f (dyad n k) = g (dyad n k)) (t : ℝ≥0) : f t = g t :=
  tendsto_nhds_unique (((hf.tendsto t).comp (tendsto_dyad_flr t)).congr fun n => h n _) ((hg.tendsto t).comp (tendsto_dyad_flr t))

theorem mt_of_rl {z : Dat × Ans} (h : Rl z) : Mt z.1.1.1 z.1.1.2 z.1.2.1 (pth z.1.2.2) (decode z.2.1) (ck z.2.2) := by
  obtain ⟨⟨h1, h2⟩, -, h3, h4, h5, h6, h7, h8⟩ := h
  have hc := cont_ck z.2.2
  have hm : Continuous fun t : ℝ≥0 => min t z.1.2.1 := continuous_id.min continuous_const
  have hst : ∀ t, ck z.2.2 t = ck z.2.2 (min t z.1.2.1) := dense_eq hc (hc.comp hm) h6
  refine ⟨h1, h2, reg_iff.1 h3, hc, h4, ?_, hst, h7, fun t ht => ?_⟩
  · have key : ∀ s t : ℝ≥0, s < t → t ≤ z.1.2.1 → ck z.2.2 s ≤ ck z.2.2 t := by
      intro s t hst' ht
      have g1 := (hc.tendsto s).comp (tendsto_dyad_flr s)
      have g2 := (hc.tendsto t).comp (tendsto_dyad_flr t)
      refine le_of_tendsto_of_tendsto g1 g2 ?_
      filter_upwards [(tendsto_dyad_flr t).eventually (lt_mem_nhds hst')] with n hn
      exact (h5 _ _ _ _ ((dyad_flr_le n s).trans_lt hn) ((dyad_flr_le n t).trans ht)).le
    intro s hs t ht hst'
    obtain ⟨n, k, a1, a2⟩ := exists_dyad_btwn (ENNReal.coe_lt_coe.2 hst')
    obtain ⟨n', k', b1, b2⟩ := exists_dyad_btwn a2
    have a2' := ENNReal.coe_lt_coe.1 b2
    exact (key _ _ a1 ((b1.trans a2').le.trans ht.2)).trans_lt ((h5 _ _ _ _ b1 (a2'.le.trans ht.2)).trans_le (key _ _ a2' ht.2))
  · have hη := (cont_decode z.2.1).2
    have hp := (cont_pth z.1.2.2).comp hm
    have h9 := dense_eq (f := fun t => (decode z.2.1).η (ck z.2.2 (min t z.1.2.1)) * (z.1.1.1 + z.1.1.2 * pth z.1.2.2 (min t z.1.2.1)))
      (g := fun t => (z.1.1.1 : ℂ) * (z.1.1.2 * pth z.1.2.2 (min t z.1.2.1)))
      ((hη.comp (hc.comp hm)).mul (continuous_const.add (continuous_const.mul hp))) (continuous_const.mul (continuous_const.mul hp)) h8 t
    simpa only [min_eq_left ht] using h9

theorem rl_of_mt {e κ : ℝ} {T : ℝ≥0} {c : Pc × Pc} {A : Stage} {σ : ℝ≥0 → ℝ≥0} (h : Mt e κ T (pth c) A σ) :
    Rl (((e, κ), T, c), (code A, enc fun t => (σ t : ℝ))) := by
  have e1 : decode (code A) = A := decode_code (good_of_regular (good_reg h.reg))
  have e2 := ck_enc h.cont
  show _ ∧ (code (decode (code A)) = code A ∧ enc (fun t => (ck (enc fun t => (σ t : ℝ)) t : ℝ)) = _) ∧ (decode (code A) ∈ _ ∧ _) ∧ _
  simp only [e1, e2]
  refine ⟨⟨h.pe, h.pk⟩, ⟨trivial, trivial⟩, reg_iff.2 h.reg, h.zero, fun n k n' k' h1 h2 => ?_, fun n k => h.stop _, h.life, fun n k => ?_⟩
  · exact h.mono ⟨bot_le, h1.le.trans h2⟩ ⟨bot_le, h2⟩ h1
  · exact h.eqn _ (min_le_right _ _)

theorem rl_unique (x : Dat) (y y' : Ans) (h : Rl (x, y)) (h' : Rl (x, y')) : y = y' := by
  have h0 : Mt x.1.1 x.1.2 x.2.1 (pth x.2.2) (decode y'.1) (ck y'.2) := mt_of_rl h'
  have h1 := Mt.unique (mt_of_rl h) h0
  have h2 := h.2.1
  have h3 := h'.2.1
  refine Prod.ext (h2.1.symm.trans ((congrArg code h1.1).trans h3.1)) (h2.2.symm.trans (Eq.trans ?_ h3.2))
  have h4 : ck y.2 = ck y'.2 := h1.2
  show enc (fun t => (ck y.2 t : ℝ)) = enc fun t => (ck y'.2 t : ℝ)
  rw [h4]

theorem measurable_ck {α : Type*} [MeasurableSpace α] {c : α → Pc} (hc : Measurable c) {t : α → ℝ≥0} (ht : Measurable t) :
    Measurable fun a => ck (c a) (t a) := (measurable_reg hc ht).real_toNNReal

theorem measurable_eta {α : Type*} [MeasurableSpace α] {G : α → Stage} (hG : Measurable G) (hc : ∀ a, Cont (G a)) {t : α → ℝ≥0} (ht : Measurable t) :
    Measurable fun a => (G a).η (t a) := by
  have h : Measurable (Function.uncurry fun (t : ℝ≥0) a => (G a).η t) :=
    measurable_uncurry_of_continuous_of_measurable (fun a => (hc a).2) fun t => (PathMeasurable.measurable_eta_at t).comp hG
  exact h.comp (ht.prodMk measurable_id)

theorem measurableSet_rl : MeasurableSet {z | Rl z} := by
  have m1 : Measurable fun z : Dat × Ans => z.1.1.1 := measurable_fst.fst.fst
  have m2 : Measurable fun z : Dat × Ans => z.1.1.2 := measurable_fst.fst.snd
  have mT : Measurable fun z : Dat × Ans => z.1.2.1 := measurable_fst.snd.fst
  have mc : Measurable fun z : Dat × Ans => z.1.2.2 := measurable_fst.snd.snd
  have mA : Measurable fun z : Dat × Ans => decode z.2.1 := measurable_decode.comp measurable_snd.fst
  have ms : Measurable fun z : Dat × Ans => z.2.2 := measurable_snd.snd
  have mt : ∀ n k : ℕ, Measurable fun z : Dat × Ans => min (dyad n k) z.1.2.1 := fun n k => measurable_const.min mT
  have : StandardBorelSpace StageCode := standardBorelSpace_stageCode
  have q1 : MeasurableSet {z : Dat × Ans | 0 < z.1.1.1 ∧ 0 < z.1.1.2} := (measurableSet_lt measurable_const m1).inter (measurableSet_lt measurable_const m2)
  have q2 : MeasurableSet {z : Dat × Ans | code (decode z.2.1) = z.2.1 ∧ enc (fun t => (ck z.2.2 t : ℝ)) = z.2.2} :=
    (measurableSet_eq_fun (measurable_code.comp mA) measurable_snd.fst).inter
      (measurableSet_eq_fun (measurable_enc_comp fun t => (measurable_ck ms measurable_const).coe_nnreal_real) ms)
  have q3 : MeasurableSet {z : Dat × Ans | decode z.2.1 ∈ N4_6Gen.Gen ∧ decode z.2.1 ∈ N2_8Transfer.G8 ∧ (decode z.2.1).toDrive.frozen Word.bare} :=
    (mA N4_6Gen.measurableSet_gen).inter ((mA N2_8Transfer.measurableSet_G8).inter
      (((N4_5FrozenObserve.measurableSet_frozen Word.bare).preimage measurable_toDrive).preimage mA))
  have q4 : MeasurableSet {z : Dat × Ans | ck z.2.2 0 = 0} := measurableSet_eq_fun (measurable_ck ms measurable_const) measurable_const
  have q5 : MeasurableSet {z : Dat × Ans | ∀ n k n' k' : ℕ, dyad n k < dyad n' k' → dyad n' k' ≤ z.1.2.1 → ck z.2.2 (dyad n k) < ck z.2.2 (dyad n' k')} := by
    refine measurableSet_setOfPred.2 (Measurable.forall fun n => Measurable.forall fun k => Measurable.forall fun n' => Measurable.forall fun k' =>
      measurable_const.imp (Measurable.imp (measurableSet_setOfPred.1 (measurableSet_le measurable_const mT)) (measurableSet_setOfPred.1 ?_)))
    exact measurableSet_lt (measurable_ck ms measurable_const) (measurable_ck ms measurable_const)
  have q6 : MeasurableSet {z : Dat × Ans | ∀ n k : ℕ, ck z.2.2 (dyad n k) = ck z.2.2 (min (dyad n k) z.1.2.1)} := by
    refine measurableSet_setOfPred.2 (Measurable.forall fun n => Measurable.forall fun k => measurableSet_setOfPred.1 ?_)
    exact measurableSet_eq_fun (measurable_ck ms measurable_const) (measurable_ck ms (mt n k))
  have q7 : MeasurableSet {z : Dat × Ans | (decode z.2.1).life = ck z.2.2 z.1.2.1} :=
    measurableSet_eq_fun (PathMeasurable.measurable_life.comp mA) (measurable_ck ms mT).coe_nnreal_ennreal
  have q8 : MeasurableSet {z : Dat × Ans | ∀ n k : ℕ, (decode z.2.1).η (ck z.2.2 (min (dyad n k) z.1.2.1)) *
      (z.1.1.1 + z.1.1.2 * pth z.1.2.2 (min (dyad n k) z.1.2.1)) = z.1.1.1 * (z.1.1.2 * pth z.1.2.2 (min (dyad n k) z.1.2.1))} := by
    refine measurableSet_setOfPred.2 (Measurable.forall fun n => Measurable.forall fun k => measurableSet_setOfPred.1 ?_)
    have k1 := measurable_eta mA (fun z => cont_decode z.2.1) (measurable_ck ms (mt n k))
    have k2 := measurable_pth mc (mt n k)
    have k3 := Complex.measurable_ofReal.comp m1
    have k4 := Complex.measurable_ofReal.comp m2
    exact measurableSet_eq_fun (k1.mul (k3.add (k4.mul k2))) (k3.mul (k4.mul k2))
  exact q1.inter (q2.inter (q3.inter (q4.inter (q5.inter (q6.inter (q7.inter q8))))))

/-- **The clock lemma, measurable.** -/
theorem solver : ∃ (S : Set Dat) (F : Dat → Stage), MeasurableSet S ∧ Measurable F ∧ (∀ x, Cont (F x)) ∧
    ∀ (e κ : ℝ) (T : ℝ≥0) (c : Pc × Pc), (((e, κ), T, c) ∈ S ↔ ∃ A σ, Mt e κ T (pth c) A σ) ∧
      ∀ A σ, Mt e κ T (pth c) A σ → F ((e, κ), T, c) = A := by
  have h1 : StandardBorelSpace StageCode := standardBorelSpace_stageCode
  have : StandardBorelSpace Pc := StandardBorelSpace.pi_countable
  obtain ⟨S, f, hS, hf, h⟩ := exists_solver measurableSet_rl rl_unique
  refine ⟨S, fun x => decode (f x).1, hS, measurable_decode.comp hf.fst, fun x => cont_decode _, fun e κ T c => ⟨?_, fun A σ hA => ?_⟩⟩
  · rw [(h _).1]
    exact ⟨fun ⟨y, hy⟩ => ⟨_, _, mt_of_rl hy⟩, fun ⟨A, σ, hA⟩ => ⟨_, rl_of_mt hA⟩⟩
  · show decode (f _).1 = A
    rw [(h _).2 _ (rl_of_mt hA)]
    exact decode_code (good_of_regular (good_reg hA.reg))

end IGBlueprint.Lib.N72_7Fin.Fot.Fck
