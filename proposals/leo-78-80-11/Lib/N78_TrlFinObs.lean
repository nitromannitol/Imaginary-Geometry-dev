import IGBlueprint.Lib.N78_TrlFinBas

/-! Node 78.1. Taken over from `proposals/open-pieces/78.1/TrialProofs.lean.txt` of the other group, l. 3703 to 3805 and 4290 to 4735, with text and names unchanged,
over the common words `N78_1FinWrd`. The observation and
the conditions of `CutGood` are measurable. -/

section
/-! The first clause of `trial_measurable` of node 78.1 (`AEMeasurable (S.trial δ u D) S.μ`, with `J = P`) from seven named
parts. The other two clauses are not proved here.

The trial is `badTrial` where there is no success, and `goodTrial` at the first deep cut otherwise. The observation is a
measurable function of the paths and the two auxiliary curves (proved). The success set splits into the countably many
sets "the first deep cut has index k" (proved from the parts). What the parts must supply: the auxiliaries, the success
conditions of the cut, the selected cut and the selected crossing pair are measurable. The last two carry the real
content: they need that the cut and the crossing pair are unique (the objects are chosen by `Classical.epsilon`) and
depend measurably on the data. Nothing of the parts is proved here.

`W78b.E3Words` is the text of PiecesE3 7f04c8bb7167 (only the import line differs).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-! ### The parts -/

/-- `aux_kernel`: the conditional law of the two rays given the paths. -/
def KernelExists : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
  ∀ e : Exp, ∃ κ : Kernel DirectedPair (Ray × Ray), IsMarkovKernel κ ∧
    ∀ᵐ x ∂ P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)

/-- `base_measurable`. -/
def BaseMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)), Setting p P e κ →
  NullMeasurableSet {q : DirectedPair × (Ray × Ray) | Base e q.1 q.2} (P ⊗ₘ κ)

/-- The conditions of `DeepCut` other than the lower bound of the modulus. -/
def GoodAt (e : Exp) (δ : Decor) (u : ℝ) (k : ℕ) (q : DirectedPair × (Ray × Ray)) : Prop :=
  stubHull (orderedPrefix q.1.1 (u - (k : ℝ))) ⊆ (obs e δ q.1 q.2).region ∧
    CutGood (obs e δ q.1 q.2) q.1 (u - (k : ℝ))

/-- These conditions define a null-measurable set. -/
def CutGoodMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)), Setting p P e κ → ∀ δ : Decor, (∀ e, Measurable (δ e)) → ∀ u : ℝ,
    SingleTips P u → ∀ k : ℕ,
  NullMeasurableSet {q : DirectedPair × (Ray × Ray) | GoodAt e δ u k q} (P ⊗ₘ κ)

/-- The selected cut is measurable where the success conditions hold. -/
def CutMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)), Setting p P e κ → ∀ δ : Decor, (∀ e, Measurable (δ e)) → ∀ u : ℝ,
    SingleTips P u → ∀ k : ℕ,
  AEMeasurable (fun q : DirectedPair × (Ray × Ray) => cut (obs e δ q.1 q.2) q.1 (u - (k : ℝ)))
    ((P ⊗ₘ κ).restrict ({q | Base e q.1 q.2} ∩ {q | GoodAt e δ u k q}))

/-- The selected crossing pair of the selected cut is measurable there. -/
def CrossingMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)), Setting p P e κ → ∀ δ : Decor, (∀ e, Measurable (δ e)) → ∀ u : ℝ,
    SingleTips P u → ∀ k : ℕ,
  AEMeasurable (fun q : DirectedPair × (Ray × Ray) =>
      Classical.epsilon (crossProp (cut (obs e δ q.1 q.2) q.1 (u - (k : ℝ))) q.1))
    ((P ⊗ₘ κ).restrict ({q | Base e q.1 q.2} ∩ {q | GoodAt e δ u k q}))

/-- The auxiliary of the successful trial (rational segments from the seed, then the simple end of the ray) is measurable
on the success conditions. It is a countable choice from the paths and the auxiliary curve. -/
def AuxTrialMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)), Setting p P e κ → ∀ j : Bool,
  AEMeasurable (fun q : DirectedPair × (Ray × Ray) => auxTrial e q.1 q.2 j)
    ((P ⊗ₘ κ).restrict {q | Base e q.1 q.2})

/-! ### The observation -/

/-- The observation with the two auxiliaries as free curves. -/
def obsG (e : Exp) (δ : Decor) (x : DirectedPair) (c : Bool → Curve) : OuterObservation :=
  let m := (lineG x c false, lineG x c true)
  ⟨m, (δ e m).1, (δ e m).2.1, (δ e m).2.2, e.seed, fun j => (e.seed j, e.radius j)⟩

theorem obs_eq (e : Exp) (δ : Decor) (x : DirectedPair) (γ : Ray × Ray) :
    obs e δ x γ = obsG e δ x (aux e x γ) := rfl

theorem m_obs (e : Exp) (δ : Decor) (hδ : ∀ e, Measurable (δ e)) :
    Measurable fun w : Pairs => obsG e δ w.1 w.2 := by
  have hm : Measurable fun w : Pairs => (lineG w.1 w.2 false, lineG w.1 w.2 true) :=
    (m_line measurable_id false).prodMk (m_line measurable_id true)
  have hd := (hδ e).comp hm
  refine measurable_comap_iff.2 ?_
  exact hm.prodMk ((measurable_fst.comp hd).prodMk ((measurable_fst.comp (measurable_snd.comp hd)).prodMk
    ((measurable_snd.comp (measurable_snd.comp hd)).prodMk (measurable_const.prodMk measurable_const))))

theorem m_modulus : Measurable fun I : AnnularCut => I.modulus := by
  have h : Measurable fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force) :=
    comap_measurable _
  exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp h)))

theorem aem_trial {α : Type} [MeasurableSpace α] {m : Measure α} {o : α → OuterObservation} {I : α → AnnularCut}
    {a c f : α → DirectedPair} {F : α → PlaneField} {b : α → Bool} (ho : AEMeasurable o m) (hI : AEMeasurable I m)
    (ha : AEMeasurable a m) (hc : AEMeasurable c m) (hf : AEMeasurable f m) (hF : AEMeasurable F m)
    (hb : AEMeasurable b m) :
    AEMeasurable (fun x => (⟨o x, I x, a x, c x, f x, F x, b x⟩ : OuterTrial)) m := by
  refine ⟨fun x => ⟨ho.mk o x, hI.mk I x, ha.mk a x, hc.mk c x, hf.mk f x, hF.mk F x, hb.mk b x⟩,
    measurable_comap_iff.2 (ho.measurable_mk.prodMk (hI.measurable_mk.prodMk (ha.measurable_mk.prodMk
      (hc.measurable_mk.prodMk (hf.measurable_mk.prodMk (hF.measurable_mk.prodMk hb.measurable_mk)))))), ?_⟩
  filter_upwards [ho.ae_eq_mk, hI.ae_eq_mk, ha.ae_eq_mk, hc.ae_eq_mk, hf.ae_eq_mk, hF.ae_eq_mk, hb.ae_eq_mk]
    with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, h3, h4, h5, h6, h7]

end IGBlueprint.E3
end

section
/-! `CutGoodMeas` of the root of `trial_measurable`, from three named parts: the two auxiliaries are measurable
(`AuxMeas`), the capacity prefix and the single tip event are measurable (`PrefixMeas`), and the set on which a cut exists
is null measurable (`CutExistsMeas`). The other conditions of `CutGood` are proved here: membership in a connected
component of the complement of two traces is a Borel condition, because it is reached by a chain of basic open sets. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open IGBlueprint.Lib

namespace IGBlueprint.E3

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

local instance sphBorel_cut : BorelSpace Sph := ⟨rfl⟩

local instance sphPolish_cut : PolishSpace Sph := by
  infer_instance

/-! ### The parts -/

/-- The capacity prefix of the first path and the single tip event. -/
def PrefixMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ s : ℝ,
  AEMeasurable (fun x => orderedPrefix x.1 s) P ∧ NullMeasurableSet {x : DirectedPair | singleTip x.1 s} P

/-- The set on which some cut at the capacity `u - k` exists. -/
def CutExistsMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)), Setting p P e κ → ∀ δ : Decor, (∀ e, Measurable (δ e)) → ∀ u : ℝ,
    SingleTips P u → ∀ k : ℕ,
  NullMeasurableSet {q : DirectedPair × (Ray × Ray) | ∃ I, cutProp (obs e δ q.1 q.2) q.1 (u - (k : ℝ)) I} (P ⊗ₘ κ)

/-! ### A countable basis of preconnected open sets of the sphere -/

abbrev BI := (ℚ × ℚ × ℚ) ⊕ ℕ

def bset : BI → Set Sph
  | .inl i => pt '' Metric.ball ((i.1 : ℂ) + (i.2.1 : ℂ) * Complex.I) (i.2.2 : ℝ)
  | .inr n => (pt '' Metric.closedBall (0 : ℂ) ((n : ℝ) + 1))ᶜ

theorem isOpen_bset (i : BI) : IsOpen (bset i) := by
  cases i with
  | inl i => exact OnePoint.isOpenMap_coe _ Metric.isOpen_ball
  | inr n =>
    exact (OnePoint.isOpen_compl_image_coe).2 ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩

theorem ext_eq (n : ℕ) : (Metric.closedBall (0 : ℂ) ((n : ℝ) + 1))ᶜ =
    (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)) '' (Ioi ((n : ℝ) + 1) ×ˢ univ) := by
  ext z
  simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, mem_image, mem_prod, mem_Ioi, mem_univ,
    and_true]
  constructor
  · intro h
    exact ⟨(‖z‖, Complex.arg z), h, Complex.norm_mul_exp_arg_mul_I z⟩
  · rintro ⟨q, hq, rfl⟩
    have h0 : 0 < q.1 := lt_trans (by positivity) hq
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
    exact hq

theorem isPreconnected_bset (i : BI) : IsPreconnected (bset i) := by
  cases i with
  | inl i => exact (convex_ball _ _).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  | inr n =>
    set A : Set Sph := pt '' (Metric.closedBall (0 : ℂ) ((n : ℝ) + 1))ᶜ with hA
    have hpre : IsPreconnected A := by
      refine IsPreconnected.image ?_ _ OnePoint.continuous_coe.continuousOn
      rw [ext_eq n]
      refine (isPreconnected_Ioi.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
      fun_prop
    have hsub : A ⊆ bset (.inr n) := by
      rintro y ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
      exact hz (OnePoint.coe_injective h ▸ hw)
    refine hpre.subset_closure hsub ?_
    intro y hy
    induction y using OnePoint.rec with
    | infty =>
      refine mem_closure_of_tendsto (OnePoint.tendsto_coe_infty (X := ℂ)) ?_
      have : (Metric.closedBall (0 : ℂ) ((n : ℝ) + 1))ᶜ ∈ coclosedCompact ℂ :=
        Filter.hasBasis_coclosedCompact.mem_iff.2 ⟨_, ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩, Subset.rfl⟩
      filter_upwards [this] with z hz
      exact ⟨z, hz, rfl⟩
    | coe z =>
      refine subset_closure ⟨z, fun hz => hy ⟨z, hz, rfl⟩, rfl⟩

theorem exists_bset {U : Set Sph} (hU : IsOpen U) {z : Sph} (hz : z ∈ U) : ∃ i, z ∈ bset i ∧ bset i ⊆ U := by
  induction z using OnePoint.rec with
  | infty =>
    have h := ((OnePoint.isOpen_iff_of_mem hz).1 hU).2
    obtain ⟨R, hR⟩ := h.isBounded.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_ge R
    refine ⟨.inr n, fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw, fun y hy => ?_⟩
    induction y using OnePoint.rec with
    | infty => exact hz
    | coe w =>
      by_contra hw
      exact hy ⟨w, Metric.closedBall_subset_closedBall (by linarith) (hR hw), rfl⟩
  | coe z =>
    have hV : IsOpen ((fun w : ℂ => (w : Sph)) ⁻¹' U) := hU.preimage OnePoint.continuous_coe
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV z hz
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re - ε / 8 < z.re + ε / 8 by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im - ε / 8 < z.im + ε / 8 by linarith)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
    have hd : dist z ((a : ℂ) + (b : ℂ) * Complex.I) < ε / 4 := by
      rw [Complex.dist_eq]
      refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
      have h1 : |(z - ((a : ℂ) + (b : ℂ) * Complex.I)).re| < ε / 8 := by
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        exact abs_lt.2 ⟨by linarith, by linarith⟩
      have h2 : |(z - ((a : ℂ) + (b : ℂ) * Complex.I)).im| < ε / 8 := by
        simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add]
        exact abs_lt.2 ⟨by linarith, by linarith⟩
      linarith
    refine ⟨.inl (a, b, r), ⟨z, ?_, rfl⟩, ?_⟩
    · exact Metric.mem_ball.2 (lt_trans hd hr1)
    · rintro y ⟨w, hw, rfl⟩
      refine hb (Metric.mem_ball.2 ?_)
      have h1 := dist_triangle w ((a : ℂ) + (b : ℂ) * Complex.I) z
      have h3 := dist_comm ((a : ℂ) + (b : ℂ) * Complex.I) z
      have h2 : dist w ((a : ℂ) + (b : ℂ) * Complex.I) < r := Metric.mem_ball.1 hw
      linarith

/-! ### Chains of basic sets -/

def chainN (U : Set Sph) (x0 : Sph) : ℕ → BI → Prop
  | 0, i => x0 ∈ bset i ∧ bset i ⊆ U
  | n + 1, j => chainN U x0 n j ∨ ∃ i, chainN U x0 n i ∧ (bset i ∩ bset j).Nonempty ∧ bset j ⊆ U

def Reach (U : Set Sph) (x0 : Sph) (i : BI) : Prop := ∃ n, chainN U x0 n i

theorem chainN_sub (U : Set Sph) (x0 : Sph) : ∀ n i, chainN U x0 n i → bset i ⊆ connectedComponentIn U x0 := by
  intro n
  induction n with
  | zero => exact fun i h => (isPreconnected_bset i).subset_connectedComponentIn h.1 h.2
  | succ n ih =>
    rintro j (h | ⟨i, hi, ⟨y, hyi, hyj⟩, hj⟩)
    · exact ih j h
    · have hy := ih i hi hyi
      rw [connectedComponentIn_eq hy]
      exact (isPreconnected_bset j).subset_connectedComponentIn hyj hj

theorem comp_eq {U : Set Sph} (hU : IsOpen U) (x0 : Sph) :
    connectedComponentIn U x0 = ⋃ i, ⋃ _ : Reach U x0 i, bset i := by
  refine Subset.antisymm ?_ (iUnion₂_subset fun i h => ?_)
  swap
  · obtain ⟨n, hn⟩ := h
    exact chainN_sub U x0 n i hn
  by_cases hx : x0 ∈ U
  swap
  · rw [connectedComponentIn_eq_empty hx]
    exact empty_subset _
  set W : Set Sph := ⋃ i, ⋃ _ : Reach U x0 i, bset i with hW
  set W' : Set Sph := ⋃ i, ⋃ _ : (¬ Reach U x0 i ∧ bset i ⊆ U), bset i with hW'
  have hWo : IsOpen W := isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_bset i
  have hW'o : IsOpen W' := isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_bset i
  have hdisj : Disjoint W W' := by
    rw [Set.disjoint_left]
    intro y hy hy'
    obtain ⟨i, ⟨n, hn⟩, hyi⟩ := mem_iUnion₂.1 hy
    obtain ⟨j, ⟨hj, hjU⟩, hyj⟩ := mem_iUnion₂.1 hy'
    exact hj ⟨n + 1, Or.inr ⟨i, hn, ⟨y, hyi, hyj⟩, hjU⟩⟩
  have hcov : U ⊆ W ∪ W' := by
    intro y hy
    obtain ⟨i, hyi, hiU⟩ := exists_bset hU hy
    by_cases h : Reach U x0 i
    · exact Or.inl (mem_iUnion₂.2 ⟨i, h, hyi⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨i, ⟨h, hiU⟩, hyi⟩)
  have hxW : x0 ∈ W := by
    obtain ⟨i, hxi, hiU⟩ := exists_bset hU hx
    exact mem_iUnion₂.2 ⟨i, ⟨0, hxi, hiU⟩, hxi⟩
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hWo hW'o hdisj
    ((connectedComponentIn_subset U x0).trans hcov) ⟨x0, mem_connectedComponentIn hx, hxW⟩

/-! ### The component of the complement of two curves -/

def off (a b : Curve) : Set Sph := (a.trace ∪ b.trace)ᶜ

theorem isCompact_trace (a : Curve) : IsCompact a.trace :=
  isCompact_Icc.image (N17_2Window.continuous_run a)

theorem isOpen_off (a b : Curve) : IsOpen (off a b) :=
  ((isCompact_trace a).union (isCompact_trace b)).isClosed.isOpen_compl

theorem avoid_iff (a : Curve) (i : BI) :
    Disjoint a.trace (bset i) ↔ ∀ q : ℚ, (q : ℝ) ∈ unitInterval → a.run q ∉ bset i := by
  constructor
  · intro h q hq hm
    exact Set.disjoint_left.1 h ⟨q, hq, rfl⟩ hm
  · intro h
    rw [Set.disjoint_left]
    rintro y ⟨t, ht, rfl⟩ hy
    have hd : t ∈ closure (Ioo (0:ℝ) 1 ∩ range (fun q : ℚ => (q : ℝ))) := by
      have h1 := (Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter (isOpen_Ioo (a := (0:ℝ)) (b := 1))
      have h2 := closure_minimal h1 isClosed_closure
      rw [closure_Ioo (zero_ne_one)] at h2
      exact h2 ht
    obtain ⟨s, hs, hs1, q, rfl⟩ := mem_closure_iff.1 hd _ ((isOpen_bset i).preimage (N17_2Window.continuous_run a)) hy
    exact h q ⟨hs1.1.le, hs1.2.le⟩ hs

theorem sub_off_iff (a b : Curve) (i : BI) :
    bset i ⊆ off a b ↔ Disjoint a.trace (bset i) ∧ Disjoint b.trace (bset i) := by
  rw [off, subset_compl_iff_disjoint_left, disjoint_union_left]

theorem meas_avoid {α : Type} [MeasurableSpace α] {a : α → Curve} (ha : Measurable a) (i : BI) :
    MeasurableSet {c : α | Disjoint (a c).trace (bset i)} := by
  have e : {c : α | Disjoint (a c).trace (bset i)} =
      ⋂ q : ℚ, {c | (q : ℝ) ∈ unitInterval → (a c).run q ∉ bset i} := by
    ext c
    rw [mem_iInter]
    exact avoid_iff (a c) i
  rw [e]
  refine MeasurableSet.iInter fun q => ?_
  by_cases hq : (q : ℝ) ∈ unitInterval
  · have : {c : α | (q : ℝ) ∈ unitInterval → (a c).run q ∉ bset i} = ((fun c => (a c).run q) ⁻¹' bset i)ᶜ := by
      ext c
      simp [hq]
    rw [this]
    exact ((meas_run.comp (ha.prodMk measurable_const)) (isOpen_bset i).measurableSet).compl
  · have : {c : α | (q : ℝ) ∈ unitInterval → (a c).run q ∉ bset i} = univ := by
      ext c
      simp [hq]
    rw [this]
    exact MeasurableSet.univ

theorem meas_chain {α : Type} [MeasurableSpace α] {a b : α → Curve} (ha : Measurable a) (hb : Measurable b)
    (x0 : Sph) : ∀ n i, MeasurableSet {c : α | chainN (off (a c) (b c)) x0 n i} := by
  have hsub : ∀ i, MeasurableSet {c : α | bset i ⊆ off (a c) (b c)} := fun i => by
    have : {c : α | bset i ⊆ off (a c) (b c)} =
        {c | Disjoint (a c).trace (bset i)} ∩ {c | Disjoint (b c).trace (bset i)} := by
      ext c
      exact sub_off_iff _ _ _
    rw [this]
    exact (meas_avoid ha i).inter (meas_avoid hb i)
  intro n
  induction n with
  | zero => exact fun i => (MeasurableSet.const (x0 ∈ bset i)).inter (hsub i)
  | succ n ih =>
    intro j
    have : {c : α | chainN (off (a c) (b c)) x0 (n + 1) j} = {c | chainN (off (a c) (b c)) x0 n j} ∪
        ⋃ i, ({c | chainN (off (a c) (b c)) x0 n i} ∩ ({_c : α | (bset i ∩ bset j).Nonempty} ∩
          {c | bset j ⊆ off (a c) (b c)})) := by
      ext c
      simp only [mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      rfl
    rw [this]
    exact (ih j).union (MeasurableSet.iUnion fun i => (ih i).inter ((MeasurableSet.const _).inter (hsub j)))

theorem meas_reach {α : Type} [MeasurableSpace α] {a b : α → Curve} (ha : Measurable a) (hb : Measurable b)
    (x0 : Sph) (i : BI) : MeasurableSet {c : α | Reach (off (a c) (b c)) x0 i} := by
  have : {c : α | Reach (off (a c) (b c)) x0 i} = ⋃ n, {c | chainN (off (a c) (b c)) x0 n i} := by
    ext c
    rw [mem_iUnion]
    rfl
  rw [this]
  exact MeasurableSet.iUnion fun n => meas_chain ha hb x0 n i

theorem meas_memComp {α : Type} [MeasurableSpace α] {a b : α → Curve} (ha : Measurable a) (hb : Measurable b)
    (x0 : Sph) : MeasurableSet {q : α × Sph | q.2 ∈ connectedComponentIn (off (a q.1) (b q.1)) x0} := by
  have : {q : α × Sph | q.2 ∈ connectedComponentIn (off (a q.1) (b q.1)) x0} =
      ⋃ i, ({q : α × Sph | Reach (off (a q.1) (b q.1)) x0 i} ∩ {q | q.2 ∈ bset i}) := by
    ext q
    rw [mem_ofPred_eq, comp_eq (isOpen_off _ _) x0]
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
  rw [this]
  exact MeasurableSet.iUnion fun i => (measurable_fst (meas_reach ha hb x0 i)).inter
    (measurable_snd (isOpen_bset i).measurableSet)

theorem meas_memFront {α : Type} [MeasurableSpace α] {a b : α → Curve} (ha : Measurable a) (hb : Measurable b)
    (x0 : Sph) : MeasurableSet {q : α × Sph | q.2 ∈ frontier (connectedComponentIn (off (a q.1) (b q.1)) x0)} := by
  have hcl : MeasurableSet {q : α × Sph | q.2 ∈ closure (connectedComponentIn (off (a q.1) (b q.1)) x0)} := by
    have : {q : α × Sph | q.2 ∈ closure (connectedComponentIn (off (a q.1) (b q.1)) x0)} =
        ⋂ i, ({q : α × Sph | q.2 ∈ bset i}ᶜ ∪
          ⋃ j, ({q : α × Sph | Reach (off (a q.1) (b q.1)) x0 j} ∩ {_q | (bset i ∩ bset j).Nonempty})) := by
      ext q
      simp only [mem_iInter, mem_union, mem_compl_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      rw [comp_eq (isOpen_off _ _) x0]
      constructor
      · intro h i
        by_cases hi : q.2 ∈ bset i
        · obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 h _ (isOpen_bset i) hi
          obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy'
          exact Or.inr ⟨j, hj, y, hy, hyj⟩
        · exact Or.inl hi
      · intro h
        refine mem_closure_iff.2 fun V hV hqV => ?_
        obtain ⟨i, hi, hiV⟩ := exists_bset hV hqV
        obtain h | ⟨j, hj, y, hy, hyj⟩ := h i
        · exact absurd hi h
        · exact ⟨y, hiV hy, mem_iUnion₂.2 ⟨j, hj, hyj⟩⟩
    rw [this]
    refine MeasurableSet.iInter fun i => (measurable_snd (isOpen_bset i).measurableSet).compl.union ?_
    exact MeasurableSet.iUnion fun j => (measurable_fst (meas_reach ha hb x0 j)).inter (MeasurableSet.const _)
  have : {q : α × Sph | q.2 ∈ frontier (connectedComponentIn (off (a q.1) (b q.1)) x0)} =
      {q | q.2 ∈ closure (connectedComponentIn (off (a q.1) (b q.1)) x0)} \
        {q | q.2 ∈ connectedComponentIn (off (a q.1) (b q.1)) x0} := by
    ext q
    have ho : IsOpen (connectedComponentIn (off (a q.1) (b q.1)) x0) := by
      rw [comp_eq (isOpen_off _ _) x0]
      exact isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_bset i
    simp only [mem_ofPred_eq, mem_diff, ho.frontier_eq]
  rw [this]
  exact hcl.diff (meas_memComp ha hb x0)

/-! ### The conditions of `CutGood` which do not ask for a cut -/

/-- Prefix, first path, second path, first line, second line. -/
abbrev Five := Curve × Curve × Curve × Curve × Curve

def regionF (c : Five) : Set Sph := connectedComponentIn (off c.2.2.2.1 c.2.2.2.2) (pt 0)

def Side (c : Five) : Prop :=
  stubHull c.1 ⊆ regionF c ∧ c.1.finish ∉ c.2.2.1.trace ∧
    c.2.1.run (c.2.1.firstTime (frontier (regionF c))) ∈ c.2.2.2.1.trace ∧
    c.2.1.run (c.2.1.firstTime (frontier (regionF c))) ≠ pole

theorem um_hull : UM {c : Five | stubHull c.1 ⊆ regionF c} := by
  have h : UM {c : Five | ¬∃ z : Sph, z ∉ connectedComponentIn (off c.1 c.1) pole ∧ z ∉ regionF c} := by
    refine um_nex ?_
    exact (meas_memComp (α := Five) measurable_fst measurable_fst pole).compl.inter
      (meas_memComp (α := Five) measurable_snd.snd.snd.fst measurable_snd.snd.snd.snd (pt 0)).compl
  have e : {c : Five | stubHull c.1 ⊆ regionF c} =
      {c : Five | ¬∃ z : Sph, z ∉ connectedComponentIn (off c.1 c.1) pole ∧ z ∉ regionF c} := by
    ext c
    have h1 : off c.1 c.1 = c.1.traceᶜ := by rw [off, union_self]
    simp only [mem_ofPred_eq, stubHull, h1, not_exists, not_and, not_not]
    exact Iff.rfl
  rw [e]
  exact h

theorem meas_memTrace {α : Type} [MeasurableSpace α] [StandardBorelSpace α] {a : α → Curve} (ha : Measurable a)
    {y : α → Sph} (hy : Measurable y) : UM {c : α | y c ∈ (a c).trace} := by
  have h : UM {c : α | ∃ t : ℝ, t ∈ unitInterval ∧ (a c).run t = y c} := by
    refine um_ex ?_
    exact (measurable_snd (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      (measurableSet_eq_fun (meas_run.comp ((ha.comp measurable_fst).prodMk measurable_snd))
        (hy.comp measurable_fst))
  exact h

theorem aem_firstTime (ν : Measure Five) [IsFiniteMeasure ν] :
    AEMeasurable (fun c : Five => c.2.1.firstTime (frontier (regionF c))) ν := by
  have h : ∀ r : ℝ, NullMeasurableSet {c : Five | c.2.1.firstTime (frontier (regionF c)) < r} ν := by
    intro r
    have hb : ∀ c : Five, BddBelow (insert (1:ℝ) {t ∈ unitInterval | c.2.1.run t ∈ frontier (regionF c)}) := fun c =>
      ⟨0, by
        rintro t (rfl | ⟨ht, -⟩)
        exacts [zero_le_one, ht.1]⟩
    have e : {c : Five | c.2.1.firstTime (frontier (regionF c)) < r} = {_c : Five | (1:ℝ) < r} ∪
        {c | ∃ t : ℝ, t < r ∧ t ∈ unitInterval ∧ c.2.1.run t ∈ frontier (regionF c)} := by
      ext c
      change sInf (insert (1:ℝ) {t ∈ unitInterval | c.2.1.run t ∈ frontier (regionF c)}) < r ↔ _
      rw [csInf_lt_iff (hb c) ⟨1, mem_insert _ _⟩]
      constructor
      · rintro ⟨t, rfl | ⟨ht, hm⟩, htr⟩
        exacts [Or.inl htr, Or.inr ⟨t, htr, ht, hm⟩]
      · rintro (h1 | ⟨t, htr, ht, hm⟩)
        exacts [⟨1, mem_insert _ _, h1⟩, ⟨t, mem_insert_of_mem _ ⟨ht, hm⟩, htr⟩]
    rw [e]
    refine (MeasurableSet.const _).nullMeasurableSet.union (um_ex ?_ ν)
    have hf := meas_memFront (α := Five) measurable_snd.snd.snd.fst measurable_snd.snd.snd.snd (pt 0)
    have hm : Measurable fun q : Five × ℝ => (q.1, q.1.2.1.run q.2) :=
      measurable_fst.prodMk (meas_run.comp (measurable_fst.snd.fst.prodMk measurable_snd))
    exact (measurable_snd measurableSet_Iio).inter
      ((measurable_snd (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter (hm hf))
  refine NullMeasurable.aemeasurable ?_
  have h' : Measurable (fun c : NullMeasurableSpace Five ν => c.2.1.firstTime (frontier (regionF c))) :=
    measurable_of_Iio h
  exact h'
theorem um_side : UM {c : Five | Side c} := by
  intro ν _
  have h1 := um_hull ν
  have h2 : NullMeasurableSet {c : Five | c.1.finish ∈ c.2.2.1.trace} ν :=
    meas_memTrace (α := Five) measurable_snd.snd.fst (meas_run.comp (measurable_fst.prodMk measurable_const)) ν
  have ht := aem_firstTime ν
  set τ := ht.mk _ with hτ
  have hy : Measurable fun c : Five => c.2.1.run (τ c) :=
    meas_run.comp (measurable_snd.fst.prodMk ht.measurable_mk)
  have h3 : NullMeasurableSet {c : Five | c.2.1.run (τ c) ∈ c.2.2.2.1.trace} ν :=
    meas_memTrace (α := Five) measurable_snd.snd.snd.fst hy ν
  have h4 : NullMeasurableSet {c : Five | c.2.1.run (τ c) ≠ pole} ν :=
    (hy (measurableSet_singleton pole)).compl.nullMeasurableSet
  refine (h1.inter (h2.compl.inter (h3.inter h4))).congr ?_
  filter_upwards [ht.ae_eq_mk] with c hc
  apply propext
  show (stubHull c.1 ⊆ regionF c ∧ c.1.finish ∉ c.2.2.1.trace ∧ c.2.1.run (τ c) ∈ c.2.2.2.1.trace ∧
    c.2.1.run (τ c) ≠ pole) ↔ Side c
  rw [show τ c = c.2.1.firstTime (frontier (regionF c)) from hc.symm]
  exact Iff.rfl

/-! ### The root -/

theorem cutGoodMeas_of (hA : AuxMeas) (hP : PrefixMeas) (hE : CutExistsMeas) : CutGoodMeas := by
  intro p P e κ s δ hδ u hu k
  have : IsProbabilityMeasure P := s.resampling.1
  have := s.markov
  set ν := P ⊗ₘ κ with hν
  set t := u - (k : ℝ) with ht
  have hfst : Measure.QuasiMeasurePreserving (Prod.fst : DirectedPair × (Ray × Ray) → DirectedPair) ν P := by
    refine ⟨measurable_fst, ?_⟩
    rw [show ν.map Prod.fst = P from Measure.fst_compProd P κ]
  obtain ⟨hpre, htip⟩ := hP p P s.good s.resampling t
  have h1 : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => orderedPrefix q.1.1 t) ν :=
    hpre.comp_quasiMeasurePreserving hfst
  have haux : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => aux e q.1 q.2) ν :=
    aemeasurable_pi_iff.2 fun j => hA p P e κ s j
  have hc : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => ((q.1, aux e q.1 q.2) : Pairs)) ν :=
    measurable_fst.aemeasurable.prodMk haux
  have hl : ∀ j, AEMeasurable (fun q : DirectedPair × (Ray × Ray) => lineG q.1 (aux e q.1 q.2) j) ν := by
    intro j
    have h := (m_line measurable_id j).comp_aemeasurable hc
    exact h
  have hF : AEMeasurable (fun q : DirectedPair × (Ray × Ray) =>
      ((orderedPrefix q.1.1 t, q.1.1, q.1.2, lineG q.1 (aux e q.1 q.2) false, lineG q.1 (aux e q.1 q.2) true) : Five))
      ν :=
    h1.prodMk (measurable_fst.fst.aemeasurable.prodMk (measurable_fst.snd.aemeasurable.prodMk
      ((hl false).prodMk (hl true))))
  set F : DirectedPair × (Ray × Ray) → Five := fun q =>
    (orderedPrefix q.1.1 t, q.1.1, q.1.2, lineG q.1 (aux e q.1 q.2) false, lineG q.1 (aux e q.1 q.2) true) with hFd
  set G := hF.mk F with hG
  have hGm : Measurable G := hF.measurable_mk
  have hside : NullMeasurableSet (G ⁻¹' {c : Five | Side c}) ν :=
    (um_side (ν.map G)).preimage ⟨hGm, Measure.AbsolutelyContinuous.rfl⟩
  have hside' : NullMeasurableSet {q | Side (F q)} ν := by
    refine hside.congr ?_
    filter_upwards [hF.ae_eq_mk] with q hq
    show (G q ∈ {c : Five | Side c}) = (F q ∈ {c : Five | Side c})
    rw [show F q = G q from hq]
  have htip' := htip.preimage hfst
  refine (hside'.inter (htip'.inter (hE p P e κ s δ hδ u hu k))).congr (Eventually.of_forall fun q => ?_)
  apply propext
  show (Side (F q) ∧ singleTip q.1.1 t ∧ ∃ I, cutProp (obs e δ q.1 q.2) q.1 t I) ↔ GoodAt e δ u k q
  unfold GoodAt CutGood Side
  simp only [hFd]
  rw [← ht]
  constructor
  · rintro ⟨⟨a, b, c, d⟩, h, hI⟩
    exact ⟨a, h, b, hI, c, d⟩
  · rintro ⟨a, h, b, hI, c, d⟩
    exact ⟨⟨a, b, c, d⟩, h, hI⟩


end IGBlueprint.E3
end
