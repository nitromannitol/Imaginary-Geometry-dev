/-!
79.1: `DiscMarkov` with the conditional variance between two Green values, and the Markov property at the grown cut from it.
`QMarkov.disc_markov` (line of the final theorem below) proves this `DiscMarkov` from `CutAdmissible`; the mathematics is in
`Lib/N79_1DiscMarkov.lean`. `QMarkov.markov_of` proves `QRoot.Markov p` from CutAdmissible, CutMeasurable, CutLocal, CutMean.
The text follows the definitions of `Steps79.lean`; it is a part of a longer file and has no import lines of its own.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.QMarkov

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1Cross IGBlueprint.Lib.N79_1Field
open scoped Topology ENNReal Distributions Classical

variable {p : PairParameters}

/-! ### Discs inside a window -/

/-- The open discs of a finite list. -/
def coreSet (l : List Disc) : Set ℂ := ⋃ d ∈ l, Lib.N79_1Cross.inner d

def dsc (n : ℕ) : Disc := (Denumerable.eqv Disc).symm n

/-- Among the first `n` rational discs, those lying in the window of `J`. -/
def inside (J : AnnularCut) (n : ℕ) : List Disc :=
  ((List.range n).map dsc).filter fun d => decide (Lib.N79_1Cross.disc d ⊆ points J.window)

/-- The field of the window of `I` outside the closed discs of `l`. -/
def outside (I : AnnularCut) (l : List Disc) : MeasurableSpace (Fld I.window) :=
  observed fun (h : Fld I.window)
    (ψ : {ψ : Test I.window // Disjoint (tsupport (ψ : ℂ → ℝ)) (block l : Set ℂ)}) => h ψ.1

/-- The characteristic value of the field of the cut `J`. -/
def charInt (p : PairParameters) (J : AnnularCut) (f : ℂ → ℝ) : ℂ :=
  ∫ k, cis (k (asTest J.window f)) ∂J.gaussian p

def meanPair (p : PairParameters) (J : AnnularCut) (f : ℂ → ℝ) : ℝ := ∫ z, J.physicalMean p z * f z

/-- The hypotheses of `Markov`. -/
def Grown (p : PairParameters) (I : AnnularCut) (s : ℝ) (F : Fld I.window → AnnularCut) : Prop :=
  I.marked ∧ I.separated ∧ s ∈ Ioo 0 I.modulus ∧ AEMeasurable F (I.gaussian p) ∧
    ∀ᵐ h ∂I.gaussian p, I.grownIn p h s (F h)

/-! ### The pieces -/

/-- PIECE `CutLaw`. SUPPLIER the author, `QLines.gaussian_prob`. -/
def CutLaw (p : PairParameters) : Prop :=
  ∀ J : AnnularCut, J.marked → IsProbabilityMeasure (J.gaussian p)

/-- PIECE `CutMeasurable`. SUPPLIER the author (`joint_law_measurable`): the grown cut may be conditioned on. -/
def CutMeasurable (p : PairParameters) : Prop :=
  ∀ (I : AnnularCut) (s : ℝ) (F : Fld I.window → AnnularCut), Grown p I s F →
    (∀ C : Set ℂ, IsCompact C →
      NullMeasurableSet {J : AnnularCut | C ⊆ points J.window} ((I.gaussian p).map F)) ∧
    ∀ f : Test (⊤ : Window), AEMeasurable (fun J => charInt p J f)
      (((I.gaussian p).map F).restrict {J | tsupport (f : ℂ → ℝ) ⊆ points J.window})

/-- PIECE `CutLocal` (IG.tex, proof of lem:matchkernel: the avoidance tests and the stopped codes are functions of the
field off a compact set): that the grown cut is in `B` and leaves the discs `l` in its window is read off the field
outside the discs. -/
def CutLocal (p : PairParameters) : Prop :=
  ∀ (I : AnnularCut) (s : ℝ) (F : Fld I.window → AnnularCut), Grown p I s F →
    ∀ B : Set AnnularCut, MeasurableSet B → ∀ l : List Disc, (block l : Set ℂ) ⊆ points I.window →
      ∃ E : Set (Fld I.window), MeasurableSet[outside I l] E ∧
        ∀ᵐ h ∂I.gaussian p, h ∈ E ↔ F h ∈ B ∧ (block l : Set ℂ) ⊆ points (F h).window

/-- `DiscMarkov` (Gaussian field theory, no lines; proved below as `disc_markov`): the Markov property of the field of
`I` in finitely many discs, the harmonic part being the conditional mean of the pairing. The conditional variance `v` lies
between the Green forms of the windows inside the discs and around them. -/
def DiscMarkov (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → ∀ l : List Disc, (block l : Set ℂ) ⊆ points I.window →
    ∀ f : Test (⊤ : Window), tsupport (f : ℂ → ℝ) ⊆ coreSet l → ∃ v : ℝ,
      (((I.gaussian p)[fun h => cis (h (asTest I.window f)) | outside I l])
        =ᵐ[I.gaussian p]
      fun h => cis (((I.gaussian p)[fun h' => h' (asTest I.window f) | outside I l]) h) *
        Complex.exp (-(v : ℂ) / 2)) ∧
      (∀ W : Window, W ≤ I.window → (W : Set ℂ) ⊆ block l → tsupport (f : ℂ → ℝ) ⊆ W →
        QuantumZipper.zeroGFFTestCov W f f ≤ v) ∧
      (∀ V : Window, (block l : Set ℂ) ⊆ V → V ≤ I.window → tsupport (f : ℂ → ℝ) ⊆ V →
        v ≤ QuantumZipper.zeroGFFTestCov V f f)

/-- PIECE `CutMean` (IG.tex, "Harmonic uniqueness ... identifies the Gaussian laws"): the harmonic part of the field off
the grown cut is the mean of the grown cut. Its values at the lines and at the outer edge both enter; the comparison
with the radial field stops before the outer edge, so the latter come from the annular side. -/
def CutMean (p : PairParameters) : Prop :=
  ∀ (I : AnnularCut) (s : ℝ) (F : Fld I.window → AnnularCut), Grown p I s F →
    ∀ f : Test (⊤ : Window), ∀ᵐ h ∂I.gaussian p, tsupport (f : ℂ → ℝ) ⊆ points (F h).window →
      Tendsto (fun n => ((I.gaussian p)[fun h' => h' (asTest I.window f) | outside I (inside (F h) n)]) h)
        atTop (𝓝 (meanPair p (F h) f))

/-! ### Tests and discs -/

lemma asTest_coe {U : Window} {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hU : tsupport f ⊆ points U) : ⇑(asTest U f) = f := by
  have h : ∃ φ : Test U, ∀ z, φ z = f z := ⟨⟨f, hf, hc, hU⟩, fun _ => rfl⟩
  exact funext (Classical.epsilon_spec h)

lemma asTest_coe' {U : Window} (f : Test (⊤ : Window)) (hU : tsupport (f : ℂ → ℝ) ⊆ points U) :
    ⇑(asTest U f) = f :=
  asTest_coe f.contDiff f.hasCompactSupport hU

lemma mem_inside {J : AnnularCut} {n : ℕ} {d : Disc} :
    d ∈ inside J n ↔ d ∈ (List.range n).map dsc ∧ Lib.N79_1Cross.disc d ⊆ points J.window := by
  simp [inside, List.mem_filter]

lemma block_inside (J : AnnularCut) (n : ℕ) : (block (inside J n) : Set ℂ) ⊆ points J.window :=
  iUnion₂_subset fun _ hd => (mem_inside.1 hd).2

lemma core_sub_block (l : List Disc) : coreSet l ⊆ (block l : Set ℂ) :=
  iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall

lemma cover (J : AnnularCut) {C : Set ℂ} (hC : IsCompact C) (hCJ : C ⊆ points J.window) :
    ∀ᶠ n in atTop, C ⊆ coreSet (inside J n) := by
  have h : ∀ x : C, ∃ i : Disc, (x : ℂ) ∈ Lib.N79_1Cross.inner i ∧ Lib.N79_1Cross.disc i ⊆ points J.window :=
    fun x => exists_disc J.window.isOpen (hCJ x.2)
  choose i hi hiJ using h
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x : C => Lib.N79_1Cross.inner (i x))
    (fun x => Metric.isOpen_ball) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hi _⟩)
  filter_upwards [eventually_ge_atTop (t.sup (fun x => Denumerable.eqv Disc (i x) + 1))] with n hn
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
  refine mem_biUnion (x := i y) (mem_inside.2 ⟨?_, hiJ y⟩) hxy
  refine List.mem_map.2 ⟨Denumerable.eqv Disc (i y), List.mem_range.2 ?_, ?_⟩
  · exact lt_of_lt_of_le (Nat.lt_succ_self _)
      (le_trans (Finset.le_sup (f := fun x => Denumerable.eqv Disc (i x) + 1) hy) hn)
  · simp [dsc]

lemma inside_sublist (J : AnnularCut) {a b : ℕ} (h : a ≤ b) : (inside J a).Sublist (inside J b) :=
  (((List.range_sublist.2 h).map dsc).filter _)

lemma outside_le (I : AnnularCut) (l : List Disc) :
    outside I l ≤ (inferInstance : MeasurableSpace (Fld I.window)) :=
  Measurable.comap_le (measurable_pi_iff.2 fun _ => LQGMetric.measurable_distOn_apply _)

lemma window_le {I J : AnnularCut} {h : Fld I.window} {s : ℝ} (hg : I.grownIn p h s J) :
    J.window ≤ I.window := by
  obtain ⟨A, -, ho, -, -, -, ⟨⟨t, ht, e⟩, -⟩, -⟩ := hg
  have htr : I.stub.trace ⊆ J.stub.trace := by
    rw [← e, IGBlueprint.Lib.N15_1.trace_part J.stub le_rfl ht.1 ht.2]
    exact image_mono (Icc_subset_Icc le_rfl ht.2)
  have hfill : I.fill ⊆ J.fill :=
    compl_subset_compl.2 (connectedComponentIn_mono _ (compl_subset_compl.2 htr))
  have hreg : J.region ⊆ I.region := by
    unfold AnnularCut.region
    rw [ho]
    exact diff_subset_diff_right hfill
  exact interior_mono (preimage_mono hreg)

lemma npre {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {F : α → β}
    (hF : AEMeasurable F μ) {S : Set β} (hS : NullMeasurableSet S (μ.map F)) :
    NullMeasurableSet (F ⁻¹' S) μ := by
  obtain ⟨T, hT, e⟩ : ∃ T, MeasurableSet T ∧ T =ᵐ[μ.map F] S :=
    ⟨toMeasurable (μ.map F) S, measurableSet_toMeasurable _ _, hS.toMeasurable_ae_eq⟩
  exact (hF.nullMeasurable hT).congr (eventuallyEq_set.2 (ae_of_ae_map hF e.mem_iff))

lemma nm_filter {α β : Type*} [MeasurableSpace α] [DecidableEq β] {μ : Measure α} (Q : β → α → Prop)
    [∀ b a, Decidable (Q b a)] (hQ : ∀ b, NullMeasurableSet {a | Q b a} μ) (L : List β) :
    ∀ l : List β, NullMeasurableSet {a | L.filter (fun b => decide (Q b a)) = l} μ := by
  induction L with
  | nil =>
      intro l
      by_cases h : l = []
      · subst h
        simp
      · have h' : ¬([] : List β) = l := fun e => h e.symm
        simp [h']
  | cons b L ih =>
      intro l
      have e : {a | (b :: L).filter (fun c => decide (Q c a)) = l} =
          ({a | Q b a} ∩ {a | b :: L.filter (fun c => decide (Q c a)) = l}) ∪
            ({a | Q b a}ᶜ ∩ {a | L.filter (fun c => decide (Q c a)) = l}) := by
        ext a
        by_cases h : Q b a <;> simp [h]
      rw [e]
      refine ((hQ b).inter ?_).union ((hQ b).compl.inter (ih l))
      cases l with
      | nil => simp
      | cons c t =>
          by_cases h : b = c
          · subst h
            simpa using ih t
          · simp [h]

lemma norm_cis' (x : ℝ) : ‖cis x‖ = 1 := by
  simp [cis, Complex.norm_exp_ofReal_mul_I]

lemma measurable_cis_apply {U : Window} (φ : Test U) : Measurable fun k : Fld U => cis (k φ) := by
  have h : Continuous cis := by
    unfold cis
    fun_prop
  exact h.measurable.comp (LQGMetric.measurable_distOn_apply φ)

/-! ### Admissible windows, `DiscMarkov` and the limit of the variances -/

/-- PIECE `CutAdmissible`. SUPPLIER the author (`cut_window_admissible`, `physicalMean_harmonic`). -/
def CutAdmissible (p : PairParameters) : Prop :=
  ∀ J : AnnularCut, J.marked →
    LQGMetric.ZBAdmissible J.window ∧ LocallyIntegrableOn (J.physicalMean p) (points J.window)

lemma cutLaw_of (h : CutAdmissible p) : CutLaw p := fun J hJ =>
  IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw (h J hJ).1 (h J hJ).2

theorem disc_markov (hadm : CutAdmissible p) : DiscMarkov p := by
  intro I hI l hbl f hf
  obtain ⟨hU, hm⟩ := hadm I hI
  have hP := IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw hU hm
  have hfU : tsupport (f : ℂ → ℝ) ⊆ points I.window := hf.trans ((core_sub_block l).trans hbl)
  have e := asTest_coe' f hfU
  have hz := IGBlueprint.Lib.N25_2.isZeroBoundaryGFF_gffLaw hU hm
  obtain ⟨v, h1, h2, h3⟩ := IGBlueprint.Lib.N79_1Markov.condExp_cis I.window hU hz (fun T => T)
    (fun φ => regular I.window (I.physicalMean p) φ) (fun T φ => by simp) (block l) (block l).isCompact
    (asTest I.window f)
  rw [e] at h2 h3
  exact ⟨v, h1, h2, h3⟩

/-- Variances squeezed between the Green forms of the discs inside `J` and of `J` give the field of `J`. -/
lemma var_limit (hadm : CutAdmissible p) (J : AnnularCut) (hJ : J.marked) (f : Test (⊤ : Window))
    (hf : tsupport (f : ℂ → ℝ) ⊆ points J.window) (v : ℕ → ℝ)
    (hb : ∀ᶠ n in atTop, QuantumZipper.zeroGFFTestCov (points (win (block (inside J n) : Set ℂ))) f f ≤ v n ∧
      v n ≤ QuantumZipper.zeroGFFTestCov (points J.window) f f) :
    Tendsto (fun n => Complex.exp (-(v n : ℂ) / 2) * cis (meanPair p J f)) atTop (𝓝 (charInt p J f)) := by
  have eW := asTest_coe' f hf
  have hex : ∀ C, IsCompact C → C ⊆ points J.window →
      ∀ᶠ n in atTop, C ⊆ points (win (block (inside J n) : Set ℂ)) := fun C hC hCJ =>
    (cover J hC hCJ).mono fun n hn => hn.trans
      (interior_maximal (core_sub_block _) (isOpen_biUnion fun _ _ => Metric.isOpen_ball))
  have hlim := IGBlueprint.Lib.N79_1Disc.tendsto_zeroGFFTestCov
    (V := fun n => points (win (block (inside J n) : Set ℂ))) (W := J.window)
    (fun a b h => interior_mono (iUnion₂_subset fun d hd =>
      subset_biUnion_of_mem (u := fun d => (Lib.N79_1Cross.disc d : Set ℂ)) ((inside_sublist J h).subset hd)))
    (fun n => interior_subset.trans (block_inside J n)) hex (hadm J hJ).1 (asTest J.window f) (asTest J.window f)
  rw [eW] at hlim
  have hv : Tendsto v atTop (𝓝 (QuantumZipper.zeroGFFTestCov (points J.window) f f)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds (hb.mono fun _ h => h.1)
      (hb.mono fun _ h => h.2)
  have hexp : Tendsto (fun n => Complex.exp (-(v n : ℂ) / 2)) atTop
      (𝓝 (Complex.exp (-(QuantumZipper.zeroGFFTestCov (points J.window) f f : ℂ) / 2))) := by
    have h := (Complex.continuous_ofReal.tendsto _).comp hv
    exact (Complex.continuous_exp.tendsto _).comp (h.neg.div_const 2)
  have hR : charInt p J f =
      Complex.exp (-(QuantumZipper.zeroGFFTestCov (points J.window) f f : ℂ) / 2) * cis (meanPair p J f) := by
    unfold charInt meanPair
    rw [show J.gaussian p = gffLaw J.window (J.physicalMean p) from rfl,
      IGBlueprint.Lib.N79_1Disc.integral_cis_gffLaw (hadm J hJ).1 (hadm J hJ).2, eW, mul_comm]
    rfl
  rw [hR]
  exact hexp.mul_const _

/-! ### The weak form -/

theorem weak (hadm : CutAdmissible p) (hmeas : CutMeasurable p) (hloc : CutLocal p)
    (hcm : CutMean p) (I : AnnularCut) (s : ℝ) (F : Fld I.window → AnnularCut)
    (hG : Grown p I s F) (f : Test (⊤ : Window)) (B : Set AnnularCut) (hB : MeasurableSet B) :
    ∫ h in {h | F h ∈ B ∧ tsupport (f : ℂ → ℝ) ⊆ points (F h).window},
        cis (h (asTest I.window f)) ∂I.gaussian p =
      ∫ h in {h | F h ∈ B ∧ tsupport (f : ℂ → ℝ) ⊆ points (F h).window},
        charInt p (F h) f ∂I.gaussian p := by
  classical
  obtain ⟨hmk, hsep, hs, hF, hgrow⟩ := hG
  have hG' : Grown p I s F := ⟨hmk, hsep, hs, hF, hgrow⟩
  set P := I.gaussian p with hPdef
  have hP : IsProbabilityMeasure P := cutLaw_of hadm I hmk
  have hdm := disc_markov hadm
  set φ := asTest I.window f with hφ
  set T := tsupport (f : ℂ → ℝ) with hTdef
  have hT : IsCompact T := f.hasCompactSupport.isCompact
  set G := {h : Fld I.window | F h ∈ B ∧ T ⊆ points (F h).window} with hGdef
  have hwin : ∀ C : Set ℂ, IsCompact C →
      NullMeasurableSet {J : AnnularCut | C ⊆ points J.window} (P.map F) := (hmeas I s F hG').1
  have hGm : NullMeasurableSet G P := (hF.nullMeasurable hB).inter (npre hF (hwin T hT))
  have hle : ∀ᵐ h ∂P, (F h).window ≤ I.window := hgrow.mono fun h hh => window_le hh
  have hmarked : ∀ᵐ h ∂P, (F h).marked := hgrow.mono fun h ⟨_, _, hc⟩ => hc.2.1
  set m : List Disc → Fld I.window → ℝ := fun l => P[fun h' => h' φ | outside I l] with hm
  set g : Fld I.window → ℂ := fun h => cis (h φ) with hg
  have hgm : Measurable g := measurable_cis_apply φ
  have hgi : Integrable g P :=
    Integrable.of_bound hgm.aestronglyMeasurable 1 (Eventually.of_forall fun h => by simp [hg, norm_cis'])
  set vr : List Disc → ℝ := fun l => if h : (block l : Set ℂ) ⊆ points I.window ∧ T ⊆ coreSet l then
    Classical.choose (hdm I hmk l h.1 f h.2) else 0 with hvr
  set D : List Disc → ℂ := fun l => Complex.exp (-(vr l : ℂ) / 2) with hD
  set q : ℕ → Fld I.window → ℂ := fun n h => cis (m (inside (F h) n) h) * D (inside (F h) n) with hq
  set Gn : ℕ → Set (Fld I.window) := fun n => G ∩ {h | T ⊆ coreSet (inside (F h) n)} with hGn
  have hstep : ∀ n, NullMeasurableSet (Gn n) P ∧ AEStronglyMeasurable (q n) (P.restrict (Gn n)) ∧
      (∀ᵐ h ∂P.restrict (Gn n), ‖q n h‖ ≤ 1) ∧ ∫ h in Gn n, g h ∂P = ∫ h in Gn n, q n h ∂P := by
    intro n
    set L := (List.range n).map dsc with hL
    set S : Finset (List Disc) := (L.sublists.toFinset).filter fun l => T ⊆ coreSet l with hS
    set A : List Disc → Set (Fld I.window) := fun l => G ∩ {h | inside (F h) n = l} with hA
    have hSl : ∀ l, NullMeasurableSet {J : AnnularCut | inside J n = l} (P.map F) := fun l =>
      nm_filter (fun d (J : AnnularCut) => Lib.N79_1Cross.disc d ⊆ points J.window)
        (fun d => hwin _ (by exact isCompact_closedBall _ _)) L l
    have hAm : ∀ l, NullMeasurableSet (A l) P := fun l => hGm.inter (npre hF (hSl l))
    have hcover : Gn n = ⋃ l ∈ S, A l := by
      ext h
      simp only [hGn, hA, mem_inter_iff, mem_setOf_eq, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨inside (F h) n, ?_, h1, rfl⟩
        rw [hS, Finset.mem_filter, List.mem_toFinset, List.mem_sublists]
        exact ⟨List.filter_sublist, h2⟩
      · rintro ⟨l, hl, h1, rfl⟩
        rw [hS, Finset.mem_filter] at hl
        exact ⟨h1, hl.2⟩
    have hdisj : (S : Set (List Disc)).Pairwise (Function.onFun (AEDisjoint P) A) := by
      intro l _ l' _ hne
      refine Disjoint.aedisjoint (Set.disjoint_left.2 fun h h1 h2 => hne ?_)
      exact h1.2.symm.trans h2.2
    have hl1 : ∀ l ∈ S, AEStronglyMeasurable (q n) (P.restrict (A l)) ∧
        (∀ᵐ h ∂P.restrict (A l), ‖q n h‖ ≤ 1) ∧ ∫ h in A l, g h ∂P = ∫ h in A l, q n h ∂P := by
      intro l hl
      have hTl : T ⊆ coreSet l := (Finset.mem_filter.1 hl).2
      by_cases hbl : (block l : Set ℂ) ⊆ points I.window
      · obtain ⟨S', hS', eS⟩ : ∃ S', MeasurableSet S' ∧ S' =ᵐ[P.map F] {J : AnnularCut | inside J n = l} :=
          ⟨toMeasurable (P.map F) _, measurableSet_toMeasurable _ _, (hSl l).toMeasurable_ae_eq⟩
        obtain ⟨W', hW', eW⟩ : ∃ W', MeasurableSet W' ∧ W' =ᵐ[P.map F] {J : AnnularCut | T ⊆ points J.window} :=
          ⟨toMeasurable (P.map F) _, measurableSet_toMeasurable _ _, (hwin T hT).toMeasurable_ae_eq⟩
        obtain ⟨E, hE, hEe⟩ := hloc I s F hG' (B ∩ W' ∩ S') ((hB.inter hW').inter hS') l hbl
        have hEA : E =ᵐ[P] A l := by
          have h1 := ae_of_ae_map hF eS.mem_iff
          have h2 := ae_of_ae_map hF eW.mem_iff
          refine eventuallyEq_set.2 ?_
          filter_upwards [hEe, h1, h2] with h hh h1 h2
          rw [hh, mem_inter_iff, mem_inter_iff, h1, h2]
          constructor
          · rintro ⟨⟨⟨hb, hw⟩, hi⟩, -⟩
            exact ⟨⟨hb, hw⟩, hi⟩
          · rintro ⟨⟨hb, hw⟩, hi⟩
            refine ⟨⟨⟨hb, hw⟩, hi⟩, ?_⟩
            have hi' : inside (F h) n = l := hi
            rw [← hi']
            exact block_inside _ _
        have hr : P.restrict (A l) = P.restrict E := (Measure.restrict_congr_set hEA).symm
        have hcm' := (Classical.choose_spec (hdm I hmk l hbl f hTl)).1
        have hvl : vr l = Classical.choose (hdm I hmk l hbl f hTl) := dif_pos ⟨hbl, hTl⟩
        set c : Fld I.window → ℂ := fun h => cis (m l h) * D l with hc
        have hqc : q n =ᵐ[P.restrict (A l)] c := by
          refine (ae_restrict_iff'₀ (hAm l)).2 (Eventually.of_forall fun h hh => ?_)
          have hi : inside (F h) n = l := hh.2
          simp only [hq, hc, hi]
        have hce : P[g | outside I l] =ᵐ[P] c := by
          have e : c = fun h => cis (m l h) *
              Complex.exp (-((Classical.choose (hdm I hmk l hbl f hTl) : ℝ) : ℂ) / 2) := by
            funext h
            simp only [hc, hD, hvl]
          rw [e]
          exact hcm'
        have hcsm : AEStronglyMeasurable c P :=
          ((stronglyMeasurable_condExp.mono (outside_le I l)).aestronglyMeasurable).congr hce
        have hb1 : ∀ᵐ h ∂P, ‖c h‖ ≤ 1 := by
          have h1 : ∀ᵐ h ∂P, ‖(P[g | outside I l]) h‖ ≤ (P[fun h => ‖g h‖ | outside I l]) h :=
            norm_condExp_le g
          have h2 : (fun h => ‖g h‖) = fun _ : Fld I.window => (1 : ℝ) :=
            funext fun h => norm_cis' _
          rw [h2, condExp_const (outside_le I l)] at h1
          filter_upwards [h1, hce] with h h1 h3
          rwa [← h3]
        refine ⟨(hcsm.restrict).congr hqc.symm, ?_, ?_⟩
        · filter_upwards [hqc, ae_restrict_of_ae hb1] with h h1 h2
          rwa [h1]
        · rw [integral_congr_ae hqc, hr,
            ← setIntegral_condExp (outside_le I l) hgi hE]
          exact integral_congr_ae (ae_restrict_of_ae hce)
      · have h0 : P (A l) = 0 := by
          refine measure_eq_zero_iff_ae_notMem.2 ?_
          filter_upwards [hle] with h hh hmem
          refine hbl (subset_trans ?_ hh)
          have hi : inside (F h) n = l := hmem.2
          rw [← hi]
          exact block_inside _ _
        have hr : P.restrict (A l) = 0 := Measure.restrict_eq_zero.2 h0
        rw [hr]
        exact ⟨aestronglyMeasurable_zero_measure _, by simp, by simp⟩
    have hsm : AEStronglyMeasurable (q n) (P.restrict (Gn n)) := by
      have e : Gn n = ⋃ l : S, A l.1 := by
        rw [hcover]
        ext h
        simp
      rw [e]
      exact aestronglyMeasurable_iUnion_iff.2 fun l => (hl1 l.1 l.2).1
    have hbd : ∀ᵐ h ∂P.restrict (Gn n), ‖q n h‖ ≤ 1 := by
      rw [hcover, ae_restrict_biUnion_finset_iff]
      exact fun l hl => (hl1 l hl).2.1
    have hGnm : NullMeasurableSet (Gn n) P := by
      rw [hcover]
      exact Finset.nullMeasurableSet_biUnion S fun l _ => hAm l
    have hsplit : ∀ k : Fld I.window → ℂ, IntegrableOn k (Gn n) P →
        ∫ h in Gn n, k h ∂P = ∑ l : S, ∫ h in A l.1, k h ∂P := by
      intro k hk
      have e : Gn n = ⋃ l : S, A l.1 := by
        rw [hcover]
        ext h
        simp
      rw [e] at hk ⊢
      rw [integral_iUnion_ae (fun l : S => hAm l.1)
        (fun a b hab => hdisj a.2 b.2 fun h => hab (Subtype.ext h)) hk, tsum_fintype]
    refine ⟨hGnm, hsm, hbd, ?_⟩
    rw [hsplit g hgi.integrableOn, hsplit (q n) (Integrable.of_bound hsm 1 hbd)]
    exact Finset.sum_congr rfl fun l _ => (hl1 l.1 l.2).2.2
  have hmem : ∀ h ∈ G, ∀ᶠ n in atTop, h ∈ Gn n := fun h hh =>
    (cover (F h) hT hh.2).mono fun n hn => ⟨hh, hn⟩
  have hnot : ∀ h ∉ G, ∀ n, h ∉ Gn n := fun h hh n hn => hh hn.1
  have lim1 : Tendsto (fun n => ∫ h, (Gn n).indicator g h ∂P) atTop (𝓝 (∫ h, G.indicator g h ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => hgm.aestronglyMeasurable.indicator₀ (hstep n).1) (integrable_const _)
      (fun n => Eventually.of_forall fun h => ?_) (Eventually.of_forall fun h => ?_)
    · exact le_trans (norm_indicator_le_norm_self _ _) (by simp [hg, norm_cis'])
    · by_cases hh : h ∈ G
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hmem h hh] with n hn
        rw [indicator_of_mem hn, indicator_of_mem hh]
      · simp only [indicator_of_notMem hh, fun n => indicator_of_notMem (hnot h hh n) g]
        exact tendsto_const_nhds
  have lim2 : Tendsto (fun n => ∫ h, (Gn n).indicator (q n) h ∂P) atTop
      (𝓝 (∫ h, G.indicator (fun h => charInt p (F h) f) h ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (aestronglyMeasurable_indicator_iff₀ (hstep n).1).2 (hstep n).2.1) (integrable_const _)
      (fun n => ?_) ?_
    · have := (ae_restrict_iff'₀ (hstep n).1).1 (hstep n).2.2.1
      filter_upwards [this] with h hh
      by_cases hmemn : h ∈ Gn n
      · rw [indicator_of_mem hmemn]
        exact hh hmemn
      · rw [indicator_of_notMem hmemn, norm_zero]
        exact zero_le_one
    · filter_upwards [hcm I s F hG' f, hmarked, hle] with h hmean hmk' hw
      by_cases hh : h ∈ G
      · have h1 : Tendsto (fun n => q n h) atTop (𝓝 (charInt p (F h) f)) := by
          have hvb : ∀ᶠ n in atTop,
              QuantumZipper.zeroGFFTestCov (points (win (block (inside (F h) n) : Set ℂ))) f f ≤ vr (inside (F h) n) ∧
              vr (inside (F h) n) ≤ QuantumZipper.zeroGFFTestCov (points (F h).window) f f := by
            refine (cover (F h) hT hh.2).mono fun n hn => ?_
            have hbl : (block (inside (F h) n) : Set ℂ) ⊆ points I.window := (block_inside _ _).trans hw
            have hvl : vr (inside (F h) n) = Classical.choose (hdm I hmk _ hbl f hn) := dif_pos ⟨hbl, hn⟩
            obtain ⟨-, hlo, hhi⟩ := Classical.choose_spec (hdm I hmk _ hbl f hn)
            rw [hvl]
            exact ⟨hlo (win (block (inside (F h) n) : Set ℂ)) (interior_subset.trans hbl) interior_subset
                (hn.trans (interior_maximal (core_sub_block _) (isOpen_biUnion fun _ _ => Metric.isOpen_ball))),
              hhi (F h).window (block_inside _ _) hw hh.2⟩
          have a := var_limit hadm (F h) hmk' f hh.2 (fun n => vr (inside (F h) n)) hvb
          have b : Tendsto (fun n => cis (m (inside (F h) n) h - meanPair p (F h) f)) atTop (𝓝 (cis 0)) := by
            have hc : Continuous cis := by
              unfold cis
              fun_prop
            refine (hc.tendsto 0).comp ?_
            have := (hmean hh.2).sub_const (meanPair p (F h) f)
            simpa only [sub_self, hm] using this
          have c := a.mul b
          have e0 : cis 0 = 1 := by simp [cis]
          rw [e0, mul_one] at c
          refine c.congr fun n => ?_
          have e : cis (meanPair p (F h) f) * cis (m (inside (F h) n) h - meanPair p (F h) f) =
              cis (m (inside (F h) n) h) := by
            unfold cis
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
          show D (inside (F h) n) * cis (meanPair p (F h) f) *
              cis (m (inside (F h) n) h - meanPair p (F h) f) = q n h
          rw [mul_assoc, e, mul_comm]
        rw [indicator_of_mem hh]
        refine h1.congr' ?_
        filter_upwards [hmem h hh] with n hn
        rw [indicator_of_mem hn]
      · simp only [indicator_of_notMem hh, fun n => indicator_of_notMem (hnot h hh n) (q n)]
        exact tendsto_const_nhds
  have heq : ∀ n, ∫ h, (Gn n).indicator g h ∂P = ∫ h, (Gn n).indicator (q n) h ∂P := fun n => by
    rw [integral_indicator₀ (hstep n).1, integral_indicator₀ (hstep n).1]
    exact (hstep n).2.2.2
  have := tendsto_nhds_unique (lim1.congr heq) lim2
  rwa [integral_indicator₀ hGm, integral_indicator₀ hGm] at this

/-! ### A countable determining family -/

def gen (j : Index) : Test (⊤ : Window) := TestFunction.ofSupportedIn (subset_univ _) (seq j.1 j.2)

def comb (c : Index →₀ ℚ) : Test (⊤ : Window) := ∑ j ∈ c.support, (c j : ℝ) • gen j

lemma comb_apply (c : Index →₀ ℚ) (z : ℂ) : comb c z = ∑ j ∈ c.support, (c j : ℝ) * gen j z := by
  unfold comb
  induction c.support using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl

lemma gen_zero (j : Index) {z : ℂ} (hz : z ∉ (block j.1 : Set ℂ)) : gen j z = 0 :=
  (seq j.1 j.2).zero_on_compl hz

lemma tsupport_gen (j : Index) : tsupport (gen j : ℂ → ℝ) ⊆ (block j.1 : Set ℂ) :=
  closure_minimal (fun z hz => by_contra fun h => hz (gen_zero j h)) (block j.1).isCompact.isClosed

lemma tsupport_comb {U : Window} (c : Index →₀ ℚ) (hc : ∀ j ∈ c.support, (block j.1 : Set ℂ) ⊆ U) :
    tsupport (comb c : ℂ → ℝ) ⊆ points U := by
  have hK : IsClosed (⋃ j ∈ c.support, (block j.1 : Set ℂ)) :=
    c.support.finite_toSet.isClosed_biUnion fun j _ => (block j.1).isCompact.isClosed
  refine subset_trans (closure_minimal (fun z hz => by_contra fun h => hz ?_) hK) (iUnion₂_subset hc)
  rw [comb_apply]
  exact Finset.sum_eq_zero fun j hj => by
    rw [gen_zero j fun hz' => h (mem_biUnion hj hz'), mul_zero]

lemma code_eq {U : Window} {j : Index} (hj : (block j.1 : Set ℂ) ⊆ U) (h : Fld U) :
    code U h j = h (asTest U (gen j)) := by
  have e : TestFunction.ofSupportedIn hj (seq j.1 j.2) = asTest U (gen j) := by
    refine DFunLike.coe_injective ?_
    rw [asTest_coe' (gen j) (subset_trans (tsupport_gen j) hj)]
    rfl
  simp only [code, dif_pos hj, e]

lemma pair_comb {U : Window} (c : Index →₀ ℚ) (hc : ∀ j ∈ c.support, (block j.1 : Set ℂ) ⊆ U) (h : Fld U) :
    h (asTest U (comb c)) = ∑ j ∈ c.support, (c j : ℝ) * code U h j := by
  have e : asTest U (comb c) = ∑ j ∈ c.support, (c j : ℝ) • asTest U (gen j) := by
    refine DFunLike.coe_injective (funext fun z => ?_)
    rw [asTest_coe' (comb c) (tsupport_comb c hc), comb_apply]
    have hs : ∀ t : Finset Index, t ⊆ c.support →
        (∑ j ∈ t, (c j : ℝ) • asTest U (gen j)) z = ∑ j ∈ t, (c j : ℝ) * gen j z := by
      intro t
      induction t using Finset.induction with
      | empty => intro _; simp
      | insert a t ha ih =>
          intro hsub
          have ha' := hsub (Finset.mem_insert_self a t)
          rw [Finset.sum_insert ha, Finset.sum_insert ha,
            ← ih (subset_trans (Finset.subset_insert a t) hsub)]
          have e1 : asTest U (gen a) z = gen a z :=
            congrFun (asTest_coe' (gen a) (subset_trans (tsupport_gen a) (hc a ha'))) z
          rw [← e1]
          rfl
    exact (hs c.support subset_rfl).symm
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_smul, code_eq (hc j hj), smul_eq_mul]

theorem law_ext (U : Window) (μ ν : Measure (Fld U)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (H : ∀ c : Index →₀ ℚ, (∀ j ∈ c.support, (block j.1 : Set ℂ) ⊆ U) →
      ∫ k, cis (k (asTest U (comb c))) ∂μ = ∫ k, cis (k (asTest U (comb c))) ∂ν) : μ = ν := by
  classical
  have key : μ.map (code U) = ν.map (code U) := by
    have hμ : IsProbabilityMeasure (μ.map (code U)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_code U).aemeasurable).2 inferInstance
    have hν : IsProbabilityMeasure (ν.map (code U)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_code U).aemeasurable).2 inferInstance
    have hfin : ∀ S : Finset Index, (μ.map (code U)).map S.restrict = (ν.map (code U)).map S.restrict := by
      intro S
      have hr : Measurable (S.restrict ∘ code U) := (Finset.measurable_restrict S).comp (measurable_code U)
      rw [Measure.map_map (Finset.measurable_restrict S) (measurable_code U),
        Measure.map_map (Finset.measurable_restrict S) (measurable_code U)]
      have h1 : IsProbabilityMeasure (μ.map (S.restrict ∘ code U)) :=
        (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
      have h2 : IsProbabilityMeasure (ν.map (S.restrict ∘ code U)) :=
        (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
      set E : (Measure (Fld U)) → (S → ℝ) → ℂ := fun κ t =>
        ∫ k, cis (∑ j : S, t j * code U k j.1) ∂κ with hE
      have hcont : ∀ (κ : Measure (Fld U)) [IsProbabilityMeasure κ], Continuous (E κ) := by
        intro κ _
        refine continuous_of_dominated (bound := fun _ => 1) (fun t => ?_)
          (fun t => Eventually.of_forall fun k => (norm_cis' _).le) (integrable_const _)
          (Eventually.of_forall fun k => ?_)
        · have hc : Continuous cis := by
            unfold cis
            fun_prop
          refine (hc.measurable.comp (Finset.measurable_sum _ fun j _ => ?_)).aestronglyMeasurable
          exact ((measurable_pi_apply j.1).comp (measurable_code U)).const_mul _
        · unfold cis
          fun_prop
      have hdense : DenseRange (fun (t : S → ℚ) (j : S) => (t j : ℝ)) :=
        DenseRange.piMap (f := fun (_ : S) (x : ℚ) => (x : ℝ)) fun _ => Rat.denseRange_cast
      have hEq : E μ = E ν := by
        refine hdense.equalizer (hcont μ) (hcont ν) (funext fun t => ?_)
        set c : Index →₀ ℚ := Finsupp.onFinset S
          (fun j => if hj : j ∈ S then (if (block j.1 : Set ℂ) ⊆ U then t ⟨j, hj⟩ else 0) else 0)
          (fun j hj => by_contra fun h => hj (dif_neg h)) with hc
        have hfit : ∀ j ∈ c.support, (block j.1 : Set ℂ) ⊆ U := by
          intro j hj
          by_contra h
          apply Finsupp.mem_support_iff.1 hj
          simp [hc, h]
        have hsum : ∀ k : Fld U, ∑ j : S, (t j : ℝ) * code U k j.1 = k (asTest U (comb c)) := by
          intro k
          rw [pair_comb c hfit]
          have hsub : c.support ⊆ S := Finsupp.support_onFinset_subset
          rw [Finset.sum_subset hsub (fun j _ hj => by
            rw [Finsupp.notMem_support_iff.1 hj]
            simp), ← Finset.sum_coe_sort S (fun j => (c j : ℝ) * code U k j)]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : (block j.1.1 : Set ℂ) ⊆ U
          · have : c j.1 = t j := by simp [hc, j.2, h]
            rw [this]
          · have : code U k j.1 = 0 := by simp [code, h]
            rw [this, mul_zero, mul_zero]
        simp only [Function.comp_apply, hE, hsum]
        exact H c hfit
      refine Measure.ext_of_charFunDual (funext fun L => ?_)
      have hL : ∀ x : S → ℝ, L x = ∑ j : S, L (Pi.single j 1) * x j := by
        intro x
        conv_lhs => rw [← Finset.univ_sum_single x]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : (Pi.single j (x j) : S → ℝ) = x j • Pi.single j 1 := by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [this, map_smul, smul_eq_mul, mul_comm]
      have hF : ∀ (κ : Measure (Fld U)), charFunDual (κ.map (S.restrict ∘ code U)) L =
          E κ (fun j => L (Pi.single j 1)) := by
        intro κ
        rw [charFunDual_apply, integral_map hr.aemeasurable]
        · refine integral_congr_ae (Eventually.of_forall fun k => ?_)
          simp only [cis, Function.comp_apply]
          rw [hL]
          rfl
        · exact Measurable.aestronglyMeasurable (by fun_prop)
      rw [hF, hF, hEq]
    have h1 : IsProjectiveLimit (μ.map (code U)) (fun S : Finset Index => (μ.map (code U)).map S.restrict) :=
      fun _ => rfl
    have h2 : IsProjectiveLimit (ν.map (code U)) (fun S : Finset Index => (μ.map (code U)).map S.restrict) :=
      fun S => (hfin S).symm
    exact h1.unique h2
  rw [← map_decode U μ, ← map_decode U ν, key]

lemma measurable_restrictField {U V : Window} (hVU : V ≤ U) :
    Measurable (restrictField V : Fld U → Fld V) := by
  refine (embedding_code V).measurable_comp_iff.1 (measurable_pi_iff.2 fun j => ?_)
  by_cases hj : (block j.1 : Set ℂ) ⊆ V
  · have e : (fun h : Fld U => code V (restrictField V h) j) = fun h => h (asTest U (gen j)) := by
      funext h
      rw [code_eq hj, IGBlueprint.Lib.N2_3R.restrictField_apply hVU]
      rw [asTest_coe' (gen j) (subset_trans (tsupport_gen j) hj)]
    exact e ▸ LQGMetric.measurable_distOn_apply _
  · have e : (fun h : Fld U => code V (restrictField V h) j) = fun _ => 0 := by
      funext h
      simp [code, hj]
    exact e ▸ measurable_const

/-! ### The root -/

theorem markov_of (hadm : CutAdmissible p) (hmeas : CutMeasurable p) (hloc : CutLocal p)
    (hcm : CutMean p) : IGBlueprint.QRoot.Markov p := by
  classical
  intro I hmk hsep s hs F hF hgrow
  have hG : Grown p I s F := ⟨hmk, hsep, hs, hF, hgrow⟩
  set P := I.gaussian p with hPdef
  have hP : IsProbabilityMeasure P := cutLaw_of hadm I hmk
  have hsb : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn I.window
  have hne : Nonempty (Fld I.window) := ⟨0⟩
  set K := condDistrib id F P with hK
  have hμF : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF).2 inferInstance
  have hpair : AEMeasurable (fun h => (F h, h)) P := hF.prodMk aemeasurable_id
  have hdis : (P.map F) ⊗ₘ K = P.map (fun h => (F h, h)) := compProd_map_condDistrib hF aemeasurable_id
  refine ⟨K, ⟨hF, aemeasurable_id, K.measurable.aemeasurable, Eventually.of_forall fun J => inferInstance,
    fun A B hA hB => ?_⟩, ?_⟩
  · have h1 := congrArg (fun κ : Measure (AnnularCut × Fld I.window) => κ (A ×ˢ B)) hdis
    simp only [Measure.compProd_apply_prod hA hB] at h1
    rw [Measure.map_apply_of_aemeasurable hpair (hA.prod hB),
      Measure.restrict_map_of_aemeasurable hF hA,
      lintegral_map' (K.measurable_coe hB).aemeasurable (hF.restrict.mono_measure (by exact le_rfl))] at h1
    exact h1.symm
  · have hmarkedJ : ∀ᵐ J ∂P.map F, J.marked :=
      IGBlueprint.Lib.N79_1Image.ae_map_of_standard hF (hgrow.mono fun h ⟨_, _, hc⟩ => hc.2.1)
    have hleJ : ∀ᵐ J ∂P.map F, J.window ≤ I.window :=
      IGBlueprint.Lib.N79_1Image.ae_map_of_standard hF (hgrow.mono fun h hh => window_le hh)
    have hchar : ∀ f : Test (⊤ : Window), ∀ᵐ J ∂P.map F, tsupport (f : ℂ → ℝ) ⊆ points J.window →
        ∫ k, cis (k (asTest I.window f)) ∂K J = charInt p J f := by
      intro f
      set W := {J : AnnularCut | tsupport (f : ℂ → ℝ) ⊆ points J.window} with hW
      have hWm : NullMeasurableSet W (P.map F) := (hmeas I s F hG).1 _ f.hasCompactSupport.isCompact
      obtain ⟨T, hT, eT⟩ : ∃ T, MeasurableSet T ∧ T =ᵐ[P.map F] W :=
        ⟨toMeasurable (P.map F) _, measurableSet_toMeasurable _ _, hWm.toMeasurable_ae_eq⟩
      set ν := (P.map F).restrict T with hν
      have hνW : ν = (P.map F).restrict W := Measure.restrict_congr_set eT
      set g : AnnularCut × Fld I.window → ℂ := fun z => cis (z.2 (asTest I.window f)) with hg
      have hgm : Measurable g := (measurable_cis_apply _).comp measurable_snd
      set u : AnnularCut → ℂ := fun J => ∫ k, cis (k (asTest I.window f)) ∂K J with hu
      set v : AnnularCut → ℂ := fun J => charInt p J f with hv
      have husm : StronglyMeasurable u :=
        (measurable_cis_apply (asTest I.window f)).stronglyMeasurable.integral_kernel (κ := K)
      have hui : Integrable u ν := by
        refine Integrable.of_bound husm.aestronglyMeasurable 1 (Eventually.of_forall fun J => ?_)
        refine le_trans (norm_integral_le_of_norm_le_const (C := 1)
          (Eventually.of_forall fun k => (norm_cis' _).le)) ?_
        simp
      have hvm : AEMeasurable v ν := by
        rw [hνW]
        exact (hmeas I s F hG).2 f
      have hvi : Integrable v ν := by
        refine Integrable.of_bound hvm.aestronglyMeasurable 1 ?_
        filter_upwards [ae_restrict_of_ae hmarkedJ] with J hJ
        have := cutLaw_of hadm J hJ
        refine le_trans (norm_integral_le_of_norm_le_const (C := 1)
          (Eventually.of_forall fun k => (norm_cis' _).le)) ?_
        simp
      have hae : u =ᵐ[ν] v := by
        refine Integrable.ae_eq_of_forall_setIntegral_eq u v hui hvi fun B hB _ => ?_
        have hBT : MeasurableSet (B ∩ T) := hB.inter hT
        have e1 : ν.restrict B = (P.map F).restrict (B ∩ T) := Measure.restrict_restrict hB
        have hsets : F ⁻¹' (B ∩ T) =ᵐ[P] {h | F h ∈ B ∧ tsupport (f : ℂ → ℝ) ⊆ points (F h).window} := by
          refine eventuallyEq_set.2 ?_
          filter_upwards [ae_of_ae_map hF eT.mem_iff] with h hh
          exact and_congr Iff.rfl hh
        have lhs : ∫ J in B ∩ T, u J ∂P.map F = ∫ h in F ⁻¹' (B ∩ T), cis (h (asTest I.window f)) ∂P := by
          have a : ∫ z in (B ∩ T) ×ˢ univ, g z ∂((P.map F) ⊗ₘ K) =
              ∫ J in B ∩ T, ∫ k in univ, g (J, k) ∂K J ∂P.map F := by
            refine Measure.setIntegral_compProd hBT MeasurableSet.univ ?_
            exact (Integrable.of_bound hgm.aestronglyMeasurable 1
              (Eventually.of_forall fun z => (norm_cis' _).le)).integrableOn
          simp only [Measure.restrict_univ] at a
          rw [hdis, setIntegral_map (hBT.prod MeasurableSet.univ) hgm.aestronglyMeasurable hpair] at a
          have e2 : (fun h => (F h, h)) ⁻¹' ((B ∩ T) ×ˢ univ) = F ⁻¹' (B ∩ T) := by
            ext h
            simp
          rw [e2] at a
          exact a.symm
        have rhs : ∫ J in B ∩ T, v J ∂P.map F = ∫ h in F ⁻¹' (B ∩ T), charInt p (F h) f ∂P := by
          have e3 : (P.map F).restrict (B ∩ T) = (P.restrict (F ⁻¹' (B ∩ T))).map F :=
            Measure.restrict_map_of_aemeasurable hF hBT
          have hvs : AEStronglyMeasurable v ((P.restrict (F ⁻¹' (B ∩ T))).map F) := by
            rw [← e3]
            exact hvm.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
          rw [e3, integral_map hF.restrict hvs]
        rw [e1, lhs, rhs, setIntegral_congr_set hsets, setIntegral_congr_set hsets]
        exact weak hadm hmeas hloc hcm I s F hG f B hB
      rw [hνW] at hae
      exact (ae_restrict_iff'₀ hWm).1 hae
    have hall : ∀ᵐ J ∂P.map F, ∀ c : Index →₀ ℚ, tsupport (comb c : ℂ → ℝ) ⊆ points J.window →
        ∫ k, cis (k (asTest I.window (comb c))) ∂K J = charInt p J (comb c) :=
      ae_all_iff.2 fun c => hchar (comb c)
    filter_upwards [hall, hmarkedJ, hleJ] with J hc hm hle
    have hres := measurable_restrictField (U := I.window) hle
    refine ⟨hres.aemeasurable, ?_⟩
    have h1 : IsProbabilityMeasure ((K J).map (restrictField J.window)) :=
      (Measure.isProbabilityMeasure_map_iff hres.aemeasurable).2 inferInstance
    have h2 : IsProbabilityMeasure (J.gaussian p) := cutLaw_of hadm J hm
    refine law_ext J.window _ _ fun c hfit => ?_
    have hsupp := tsupport_comb c hfit
    rw [integral_map hres.aemeasurable (measurable_cis_apply _).aestronglyMeasurable]
    refine Eq.trans ?_ (hc c hsupp)
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    show cis (restrictField J.window k (asTest J.window (comb c))) = cis (k (asTest I.window (comb c)))
    rw [IGBlueprint.Lib.N2_3R.restrictField_apply hle]
    rw [asTest_coe' (comb c) hsupp]

end IGBlueprint.QMarkov
