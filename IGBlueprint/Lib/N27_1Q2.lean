import IGBlueprint.Lib.N27_1Q2Iff
import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N43_1FinGr

/-!
# Node 27.1, piece Q2: a trial of one ray is null measurable

`trialB_meas`: the condition `TrialB` is jointly Borel. `trial_pair`: the trials of a pair of rays are null
measurable for every finite law which charges only pairs of fine rays with continuous coordinates.
`trial_null`: the statement for an ordinary family.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1Q2

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (StdAe Good)
open IGBlueprint.Lib.N27_1Fin (Nice Fam NM meas_lt meas_le meas_eqC exists_fam)
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR measurable_encR measurable_decR decR_encR)

/-! ### Joint measurability -/

section Meas

variable {Z : Type} [MeasurableSpace Z] {pa pb : Z → ℝ → ℂ} {s t : Z → ℝ}

theorem meas_eqR {f g : Z → ℝ} (hf : Measurable f) (hg : Measurable g) : Measurable fun x => f x = g x :=
  measurableSet_setOfPred.1 (measurableSet_eq_fun hf hg)

theorem isoB_meas (hp : ∀ f : Z → ℝ, Measurable f → Measurable fun z => pa z (f z)) {T : Z → ℝ}
    (hT : Measurable T) (hs : Measurable s) : Measurable fun z => IsoB (pa z) (T z) (s z) := by
  unfold IsoB
  refine Measurable.forall fun n => Measurable.exists fun m => Measurable.forall fun r => ?_
  exact (meas_lt measurable_const hT).imp ((meas_lt measurable_const (measurable_const.sub hs).norm).imp
    (meas_le measurable_const ((hp _ measurable_const).sub (hp _ hs)).norm))

theorem disjB_meas (hp : ∀ f : Z → ℝ, Measurable f → Measurable fun z => pa z (f z))
    (hp' : ∀ f : Z → ℝ, Measurable f → Measurable fun z => pb z (f z)) (q : ℝ) (ht : Measurable t) :
    Measurable fun z => DisjB (pa z) (pb z) q (t z) := by
  unfold DisjB
  refine Measurable.forall fun n => Measurable.exists fun m => Measurable.forall fun r => Measurable.forall fun r' => ?_
  exact (meas_lt (ht.sub_const _) measurable_const).imp ((meas_lt measurable_const (ht.sub_const _)).imp
    (measurable_const.imp (measurable_const.imp
      (meas_le measurable_const ((hp' _ measurable_const).sub (hp _ measurable_const)).norm))))

theorem pastB_meas (O : Set ℂ) (hp : ∀ f : Z → ℝ, Measurable f → Measurable fun z => pb z (f z))
    (ht : Measurable t) : Measurable fun z => PastB O (pb z) (t z) := by
  unfold PastB
  refine Measurable.exists fun m => Measurable.forall fun r => (meas_lt measurable_const ht).imp ?_
  exact measurableSet_setOfPred.1 (hp _ measurable_const (isClosed_core O m).measurableSet)

theorem halfArg_meas (e : Side) : Measurable (Flattening.halfArg e) := by
  cases e
  · exact (Complex.measurable_arg.comp continuous_star.measurable).neg
  · exact Complex.measurable_arg

theorem signB_meas (k : ℝ) (e : Side) (c₀ : ℝ) {Aa Ab : Z → ℝ × ℝ → ℝ} {y : Z → Par}
    (hp : ∀ f : Z → ℝ, Measurable f → Measurable fun z => pa z (f z))
    (hp' : ∀ f : Z → ℝ, Measurable f → Measurable fun z => pb z (f z))
    (hA : ∀ f : Z → ℝ × ℝ, Measurable f → Measurable fun z => Aa z (f z))
    (hA' : ∀ f : Z → ℝ × ℝ, Measurable f → Measurable fun z => Ab z (f z))
    (hs : Measurable s) (ht : Measurable t) (hy : Measurable y) :
    Measurable fun z => SignB k e c₀ (pa z) (pb z) (Aa z) (Ab z) (s z) (t z) (y z) := by
  have hF : ∀ g : Z → ℂ, Measurable g → Measurable fun z => (y z).1.1 (g z) := fun g hg =>
    meas_ev hy.fst.fst hg
  have hL : ∀ g g' : Z → ℂ, Measurable g → Measurable g' → Measurable fun z => lv (y z).2 (g z) (g' z) :=
    fun g g' hg hg' => meas_lv hy.snd hg hg'
  have hc : ∀ r : ℚ, Measurable fun _ : Z => (r : ℝ) := fun r => measurable_const
  have hh : ∀ r : ℚ, Measurable fun z => -e.sign * ((y z).1.1 (pb z r)).im := fun r =>
    (Complex.measurable_im.comp (hF _ (hp' _ (hc r)))).const_mul _
  unfold SignB StrB
  refine Measurable.and (Measurable.and (meas_eqC (hF _ (hp _ hs)) measurable_const) ?_)
    (Measurable.and (Measurable.and ?_ ?_) ?_)
  · refine Measurable.exists fun n => Measurable.and (Measurable.forall fun r => ?_)
      (Measurable.forall fun r => Measurable.forall fun r' => ?_)
    · exact (meas_lt (hs.sub_const _) (hc r)).imp ((meas_lt (hc r) (hs.add_const _)).imp
        (meas_eqR (Complex.measurable_im.comp (hF _ (hp _ (hc r)))) measurable_const))
    · exact (meas_lt (hs.sub_const _) (hc r)).imp (measurable_const.imp ((meas_lt (hc r') (hs.add_const _)).imp
        (meas_lt (Complex.measurable_re.comp (hF _ (hp _ (hc r))))
          (Complex.measurable_re.comp (hF _ (hp _ (hc r')))))))
  · refine Measurable.exists fun n => Measurable.forall fun r => ?_
    exact (meas_lt (ht.sub_const _) (hc r)).imp ((meas_lt (hc r) ht).imp (meas_le measurable_const (hh r)))
  · refine Measurable.forall fun n => Measurable.exists fun r => ?_
    exact (meas_lt (ht.sub_const _) (hc r)).and ((meas_lt (hc r) ht).and (meas_lt measurable_const (hh r)))
  · refine Measurable.exists fun m => Measurable.exists fun n => Measurable.and (Measurable.and ?_ ?_) measurable_const
    · refine Measurable.exists fun N => Measurable.forall fun r => ?_
      exact (meas_lt hs (hc r)).imp ((meas_lt (hc r) (hs.add_const _)).imp (meas_eqR
        ((hA _ (hs.prodMk (hc r))).add (hL _ _ (hp _ hs) (hp _ (hc r)))) measurable_const))
    · refine Measurable.exists fun N => Measurable.forall fun r => ?_
      exact (meas_lt (ht.sub_const _) (hc r)).imp ((meas_lt (hc r) ht).imp (meas_eqR
        (((hA' _ ((hc r).prodMk ht)).add (hL _ _ (hp' _ (hc r)) (hp' _ ht))).sub
          ((halfArg_meas e).comp (hF _ (hp' _ (hc r))).neg)) measurable_const))

end Meas

/-! ### Pairs of rays -/

/-- Rays with continuous coordinates, in pairs, have a standard model. -/
theorem stdAe_pair {Q : Measure (Ray × Ray)} (h : ∀ᵐ x ∂Q, (∀ n, x.1 n ∈ Good) ∧ ∀ n, x.2 n ∈ Good) : StdAe Q :=
  ⟨RayStd × RayStd, inferInstance, inferInstance, Prod.map encR encR, Prod.map decR decR,
    measurable_encR.prodMap measurable_encR, measurable_decR.prodMap measurable_decR,
    h.mono fun _ hx => Prod.ext (decR_encR hx.1) (decR_encR hx.2)⟩

/-- A fine ray is read by a Borel family. -/
theorem rd_of {U : Window} {z : ℂ} {k θ : ℝ} {L : Set (Ray × ℝ)} {p : Ray × ℝ → ℂ} {A : Ray × ℝ × ℝ → ℝ}
    (hF : Fam {γ | Nice (around U z) γ} (fun γ => Passage.ray U z γ k θ) L p A) {γ : Ray}
    (h : Nice (around U z) γ) :
    Rd (Passage.ray U z γ k θ) z {t | (γ, t) ∈ L} (fun t => p (γ, t)) fun y => A (γ, y) where
  path := h.fine.isPath
  low := fun t ht => N28_2Fin.low_alive ht
  bot := by
    have h1 : Tendsto (fun s => (γ 0).η s + z) atBot (𝓝 z) := by
      simpa using (h.fine.walks.geo 0).1.add_const z
    refine h1.congr' ?_
    filter_upwards [Iic_mem_atBot (Ray.endTime (around U z) γ 0)] with t ht
    have h2 : t ∈ N25_6Fin.Alive (around U z) γ := ⟨0, ht⟩
    exact ((h.fine.pos_eq h2).trans (by rw [(h.fine.walks.read ht).2])).symm
  start := fun t ht => h.fine.earlier_subset ht
  eL := hF.eL γ h
  ep := hF.ep γ h
  eA := hF.eA γ h

/-- **The trials of a pair of rays are null measurable.** -/
theorem trial_pair {Q : Measure (Ray × Ray)} [IsFiniteMeasure Q] {U : Window} {z z' : ℂ} (k θ : ℝ) (e : Side)
    (q : ℝ) {O : Set ℂ} (hO : IsOpen O)
    (hg : ∀ᵐ x ∂Q, (∀ n, x.1 n ∈ Good) ∧ ∀ n, x.2 n ∈ Good) :
    ∃ B : Set (Ray × Ray), NullMeasurableSet B Q ∧ ∀ x : Ray × Ray, Nice (around U z) x.1 → Nice (around U z') x.2 →
      ((Passage.ray U z x.1 k θ).trial (Passage.ray U z' x.2 k θ) k e q O ↔ x ∈ B) := by
  obtain ⟨L, p, A, hF⟩ := exists_fam U z k θ
  obtain ⟨L', p', A', hF'⟩ := exists_fam U z' k θ
  let c₀ : ℝ := (Passage.ray U z' (fun _ => default) k θ).offset - (Passage.ray U z (fun _ => default) k θ).offset
  let B : Set (Ray × Ray) := {x | ∃ y : (ℝ × ℝ) × Par, TrialB k e q O c₀ {t | (x.1, t) ∈ L} {t | (x.2, t) ∈ L'}
    (fun t => p (x.1, t)) (fun t => p' (x.2, t)) (fun y => A (x.1, y)) (fun y => A' (x.2, y)) y.1.1 y.1.2 y.2}
  refine ⟨B, ?_, fun x h h' => trial_iff (rd_of hF h) (rd_of hF' h') hO⟩
  refine NM.exB (stdAe_pair hg) ?_
  have hs : Measurable fun w : (Ray × Ray) × ((ℝ × ℝ) × Par) => w.2.1.1 := measurable_snd.fst.fst
  have ht : Measurable fun w : (Ray × Ray) × ((ℝ × ℝ) × Par) => w.2.1.2 := measurable_snd.fst.snd
  have hy : Measurable fun w : (Ray × Ray) × ((ℝ × ℝ) × Par) => w.2.2 := measurable_snd.snd
  have h1 : Measurable fun w : (Ray × Ray) × ((ℝ × ℝ) × Par) => w.1.1 := measurable_fst.fst
  have h2 : Measurable fun w : (Ray × Ray) × ((ℝ × ℝ) × Par) => w.1.2 := measurable_fst.snd
  have hp : ∀ f : (Ray × Ray) × ((ℝ × ℝ) × Par) → ℝ, Measurable f → Measurable fun w => p (w.1.1, f w) :=
    fun f hf => hF.mp.comp (h1.prodMk hf)
  have hp' : ∀ f : (Ray × Ray) × ((ℝ × ℝ) × Par) → ℝ, Measurable f → Measurable fun w => p' (w.1.2, f w) :=
    fun f hf => hF'.mp.comp (h2.prodMk hf)
  unfold TrialB
  refine Measurable.and (Measurable.and ?_ (Measurable.and ?_ (meas_lt hs measurable_const)))
    (Measurable.and (isoB_meas hp measurable_const hs) (Measurable.and (isoB_meas hp' ht ht)
      (Measurable.and (meas_eqC (hp _ hs) (hp' _ ht)) (Measurable.and (disjB_meas hp hp' q ht)
        (Measurable.and (pastB_meas O hp' ht) (Measurable.and ?_ (signB_meas k e c₀ hp hp'
          (fun f hf => hF.mA.comp (h1.prodMk hf)) (fun f hf => hF'.mA.comp (h2.prodMk hf)) hs ht hy)))))))
  · exact measurableSet_setOfPred.1 ((h1.prodMk measurable_const) hF.mL)
  · exact measurableSet_setOfPred.1 ((h2.prodMk ht) hF'.mL)
  · exact measurableSet_setOfPred.1 (hy isClosed_flat.measurableSet)

/-- **A trial of one ray of an ordinary family is null measurable.** -/
theorem trial_null {k : ℝ} {b : Background} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {z : ℕ → ℂ} {θ : ℝ}
    {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray} (hf : OrdinaryFamily b k P z (fun _ => θ) h γ) (e : Side) (j : ℕ) (hj : j ≠ 0)
    (q : ℝ) {O : Set ℂ} (hO : IsOpen O) :
    NullMeasurableSet {x | (Passage.ray b.U (z 0) (γ x 0) k θ).trial (Passage.ray b.U (z j) (γ x j) k θ) k e q O} P := by
  have _ := hj
  have := hf.2.2.1
  have hs := hf.2.2.2.2.1
  have hn : ∀ i, ∀ᵐ x ∂P, Nice (around b.U (z i)) (γ x i) := fun i => by
    filter_upwards [N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (N26_1Fin.flow_good k hf.1)
        (show (Seed.flow k 0 0).q < 4 from hf.1.2) hf.2.1 (hs i),
      N43_1Fin.ae_rg_one (N26_1Fin.flow_good k hf.1) hf.2.1 (hs i)] with x h1 h2
    exact ⟨h1, fun n => (h2.adm n).good⟩
  have hm : ∀ i, AEMeasurable (fun x => γ x i) P := fun i => (hs i).2.1
  let f : Ω → Ray × Ray := fun x => ((hm 0).mk _ x, (hm j).mk _ x)
  have hfm : Measurable f := (hm 0).measurable_mk.prodMk (hm j).measurable_mk
  have hfe : ∀ᵐ x ∂P, f x = (γ x 0, γ x j) := by
    filter_upwards [(hm 0).ae_eq_mk, (hm j).ae_eq_mk] with x h1 h2
    exact Prod.ext h1.symm h2.symm
  have hgs : MeasurableSet {γ : Ray | ∀ n, γ n ∈ Good} := by
    rw [show {γ : Ray | ∀ n, γ n ∈ Good} = ⋂ n, (fun γ : Ray => γ n) ⁻¹' Good by ext; simp]
    exact MeasurableSet.iInter fun n => (measurable_pi_apply n) N22_1Fin.measurableSet_good
  have hg : ∀ᵐ x ∂P.map f, (∀ n, x.1 n ∈ Good) ∧ ∀ n, x.2 n ∈ Good := by
    refine (ae_map_iff hfm.aemeasurable ((measurable_fst hgs).inter (measurable_snd hgs))).2 ?_
    filter_upwards [hn 0, hn j, hfe] with x h1 h2 h3
    rw [h3]; exact ⟨h1.good, h2.good⟩
  obtain ⟨B, hB, hBe⟩ := trial_pair (Q := P.map f) (U := b.U) (z := z 0) (z' := z j) k θ e q hO hg
  refine (hB.preimage ⟨hfm, Measure.AbsolutelyContinuous.rfl⟩).congr ?_
  filter_upwards [hn 0, hn j, hfe] with x h1 h2 h3
  have h4 := hBe (γ x 0, γ x j) h1 h2
  rw [← h3] at h4
  refine propext (Iff.trans h4.symm ?_)
  rw [h3]

end IGBlueprint.Lib.N27_1Q2
