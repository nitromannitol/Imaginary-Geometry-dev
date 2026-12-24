import IGBlueprint.Lib.N11_4Rdm2Msr

/-! # Node 11.4, the middle of a walk: a path drawn in stages

`Rule X`: how a path is drawn stage by stage in an environment `x : X`: it begins with `ini x`; while the state `(x, m)` is in `Lv`, a stroke `σ`
is drawn and the path becomes `nx ((x, m), σ)`. `run A n` is the law of the path after `n` strokes with the law `A (x, m)` of a stroke.
`glue`: if every stroke has the density `exp γ` to a reference stroke which sees `ρ x` only, then the path has the density `exp Γ` to the
reference path, with `Γ` the sum over the strokes, read back from the path (`prv`, `cnt`); and the good paths are an analytic set. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdm
open IGBlueprint IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2

/-! ### Two facts -/

theorem ana_or {X : Type} [MeasurableSpace X] {S T : Set X} (hS : Ana S) (hT : MeasurableSet T) : Ana (S ∪ T) := by
  obtain ⟨Y, i, j, M, hM, rfl⟩ := hS
  by_cases hY : Nonempty Y
  · refine ⟨Y, i, j, M ∪ Prod.fst ⁻¹' T, hM.union (measurable_fst hT), ?_⟩
    ext x
    constructor
    · rintro (⟨y, h⟩ | h)
      exacts [⟨y, Or.inl h⟩, ⟨hY.some, Or.inr h⟩]
    · rintro ⟨y, h | h⟩
      exacts [Or.inl ⟨y, h⟩, Or.inr h]
  · have : {x | ∃ y, (x, y) ∈ M} = ∅ := eq_empty_iff_forall_notMem.2 fun x ⟨y, _⟩ => hY ⟨y⟩
    rw [this, empty_union]
    exact hT.ana

/-- An analytic condition which holds almost surely for almost every condition holds almost surely for the mixture. -/
theorem ae_bind_ana {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X} {K : X → Measure Y}
    (hK : Measurable K) {ν : Measure Y} [IsFiniteMeasure ν] (hν : ∀ B, MeasurableSet B → ν B = ∫⁻ x, K x B ∂μ) {S : Set Y} (hS : Ana S)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂K x, y ∈ S) : ∀ᵐ y ∂ν, y ∈ S := by
  obtain ⟨T, hTS, mT, hT⟩ := (ana_null hS ν).exists_measurable_subset_ae_eq
  have h0 : ν (S \ T) = 0 := (ae_le_set.1 hT.symm.le)
  set N := toMeasurable ν (S \ T) with hN
  have mN : MeasurableSet N := measurableSet_toMeasurable _ _
  have N0 : ν N = 0 := by rw [hN, measure_toMeasurable, h0]
  have mk : ∀ {B : Set Y}, MeasurableSet B → Measurable fun x => K x B := fun hB => (Measure.measurable_coe hB).comp hK
  have h1 : ∀ᵐ x ∂μ, K x N = 0 := by
    rw [hν _ mN, lintegral_eq_zero_iff (mk mN)] at N0
    exact N0
  have h2 : ν Tᶜ = 0 := by
    rw [hν _ mT.compl, lintegral_eq_zero_iff (mk mT.compl)]
    filter_upwards [h, h1] with x h3 h4
    refine measure_mono_null (t := Sᶜ ∪ N) (fun y hy => ?_) (measure_union_null h3 h4)
    by_cases hs : y ∈ S
    · exact Or.inr (subset_toMeasurable _ _ ⟨hs, hy⟩)
    · exact Or.inl hs
  exact measure_mono_null (compl_subset_compl.2 hTS) h2

/-! ### The path in stages -/

/-- How a path is drawn in stages. -/
structure Rule (X : Type) [MeasurableSpace X] where
  ini : X → Curve
  Lv : Set (X × Curve)
  nx : (X × Curve) × Curve → Curve
  mini : Measurable ini
  mLv : MeasurableSet Lv
  mnx : Measurable nx

namespace Rule

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- The rule in an environment `y` which sees `ρ y`. -/
def pull (r : Rule X) (ρ : Y → X) (hρ : Measurable ρ) : Rule Y where
  ini := r.ini ∘ ρ
  Lv := {z | (ρ z.1, z.2) ∈ r.Lv}
  nx := fun z => r.nx ((ρ z.1.1, z.1.2), z.2)
  mini := r.mini.comp hρ
  mLv := ((hρ.comp measurable_fst).prodMk measurable_snd) r.mLv
  mnx := r.mnx.comp ((((hρ.comp measurable_fst).prodMk measurable_snd).comp measurable_fst).prodMk measurable_snd)

variable (r : Rule X) (A : Kernel (X × Curve) Curve)

/-- One stroke, and the path after it. -/
def step : Kernel (X × Curve) Curve :=
  ((Kernel.id ×ₖ A).restrict (measurable_fst r.mLv : MeasurableSet (Prod.fst ⁻¹' r.Lv))).map r.nx

/-- The path after `n` strokes. -/
def run : ℕ → Kernel X Curve
  | 0 => Kernel.deterministic r.ini r.mini
  | n + 1 => (r.step A) ∘ₖ (Kernel.id ×ₖ run n)

instance [IsFiniteKernel A] : IsFiniteKernel (r.step A) := by unfold step; infer_instance

instance runFin [IsFiniteKernel A] (n : ℕ) : IsFiniteKernel (r.run A n) := by
  induction n with
  | zero => unfold run; infer_instance
  | succ n ih => unfold run; infer_instance

theorem sumFin [IsFiniteKernel A] (S : Finset ℕ) : IsFiniteKernel (∑ n ∈ S, r.run A n) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; infer_instance
  | insert n S hn ih => rw [Finset.sum_insert hn]; infer_instance

variable [IsFiniteKernel A]

theorem step_live {z : X × Curve} (hz : z ∈ r.Lv) : r.step A z = (A z).map fun σ => r.nx (z, σ) := by
  ext B hB
  have m1 : Measurable fun σ => r.nx (z, σ) := r.mnx.comp measurable_prodMk_left
  unfold step
  rw [Kernel.map_apply' _ r.mnx _ hB, Kernel.restrict_apply' _ _ _ (r.mnx hB), Kernel.id_prod_apply' _ _ ((r.mnx hB).inter (measurable_fst r.mLv)),
    Measure.map_apply m1 hB]
  congr 1
  ext σ
  simp [hz]

theorem step_dead {z : X × Curve} (hz : z ∉ r.Lv) : r.step A z = 0 := by
  ext B hB
  unfold step
  rw [Kernel.map_apply' _ r.mnx _ hB, Kernel.restrict_apply' _ _ _ (r.mnx hB), Kernel.id_prod_apply' _ _ ((r.mnx hB).inter (measurable_fst r.mLv))]
  have : Prod.mk z ⁻¹' (r.nx ⁻¹' B ∩ Prod.fst ⁻¹' r.Lv) = ∅ := by
    ext σ; simp [hz]
  rw [this]; simp

theorem run_succ (n : ℕ) (x : X) {f : Curve → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ m, f m ∂r.run A (n + 1) x = ∫⁻ m, ∫⁻ m', f m' ∂r.step A (x, m) ∂r.run A n x := by
  show ∫⁻ m, f m ∂((r.step A) ∘ₖ (Kernel.id ×ₖ r.run A n)) x = _
  rw [Kernel.lintegral_comp _ _ _ hf, Kernel.lintegral_id_prod]
  exact hf.lintegral_kernel

theorem run_succ_set (n : ℕ) (x : X) {B : Set Curve} (hB : MeasurableSet B) : r.run A (n + 1) x B = ∫⁻ m, r.step A (x, m) B ∂r.run A n x := by
  have := r.run_succ A n x (measurable_one.indicator hB)
  simpa [lintegral_indicator_one hB] using this

/-- The path after at most `N` strokes, where it passes the test `F`. -/
def tot (N : ℕ) {F : Set (X × Curve)} (hF : MeasurableSet F) : Kernel X Curve :=
  ((Kernel.id ×ₖ ∑ n ∈ Finset.range (N + 1), r.run A n).restrict hF).map Prod.snd

instance (N : ℕ) {F : Set (X × Curve)} (hF : MeasurableSet F) : IsFiniteKernel (r.tot A N hF) := by
  have : IsFiniteKernel (∑ n ∈ Finset.range (N + 1), r.run A n) := r.sumFin A _
  unfold tot; infer_instance

theorem tot_apply (N : ℕ) {F : Set (X × Curve)} (hF : MeasurableSet F) (x : X) :
    r.tot A N hF x = (∑ n ∈ Finset.range (N + 1), r.run A n x).restrict {m | (x, m) ∈ F} := by
  have : IsFiniteKernel (∑ n ∈ Finset.range (N + 1), r.run A n) := r.sumFin A _
  ext B hB
  unfold tot
  rw [Kernel.map_apply' _ measurable_snd _ hB, Kernel.restrict_apply' _ _ _ (measurable_snd hB),
    Kernel.id_prod_apply' _ _ ((measurable_snd hB).inter hF), Measure.restrict_apply hB]
  have e : (∑ n ∈ Finset.range (N + 1), r.run A n) x = ∑ n ∈ Finset.range (N + 1), r.run A n x := by
    rw [FunLike.coe_sum, Finset.sum_apply]
  rw [e]
  rfl

end Rule

/-! ### The gluing -/

/-- The data which read the strokes back from the path. -/
structure Back {X : Type} [MeasurableSpace X] (r : Rule X) where
  prv : X × Curve → Curve × Curve
  cnt : X × Curve → ℕ
  mprv : Measurable prv
  mcnt : Measurable cnt
  zero : ∀ x, cnt (x, r.ini x) = 0

section glue
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (r : Rule X) (b : Back r) (ρ : Y → X)
  (γ : (Y × Curve) × Curve → ℝ) (V : Set (Y × Curve)) (Gs : Set ((Y × Curve) × Curve))

/-- The state before the last stroke, with that stroke. -/
def lst (z : Y × Curve) : (Y × Curve) × Curve := ((z.1, (b.prv (ρ z.1, z.2)).1), (b.prv (ρ z.1, z.2)).2)

/-- The sum of `γ` over the strokes of a path with `n` strokes. -/
def Sig : ℕ → Y × Curve → ℝ
  | 0, _ => 0
  | n + 1, z => Sig n (lst r b ρ z).1 + γ (lst r b ρ z)

/-- The good paths with `n` strokes. -/
def Gd : ℕ → Set (Y × Curve)
  | 0 => {z | z.2 = r.ini (ρ z.1)}
  | n + 1 => {z | (lst r b ρ z).1 ∈ Gd n ∧ (ρ z.1, (lst r b ρ z).1.2) ∈ r.Lv ∧ (lst r b ρ z).1 ∈ V ∧ lst r b ρ z ∈ Gs ∧
      r.nx ((ρ z.1, (lst r b ρ z).1.2), (lst r b ρ z).2) = z.2 ∧ b.cnt (ρ z.1, z.2) = b.cnt (ρ z.1, (lst r b ρ z).1.2) + 1}

/-- The good strokes can be read back from the path. -/
def Reads : Prop := ∀ y m σ, ((y, m), σ) ∈ Gs → (y, m) ∈ V → (ρ y, m) ∈ r.Lv →
  b.prv (ρ y, r.nx ((ρ y, m), σ)) = (m, σ) ∧ b.cnt (ρ y, r.nx ((ρ y, m), σ)) = b.cnt (ρ y, m) + 1

variable {r b ρ γ V Gs}

omit [MeasurableSpace Y] in
theorem Gd.cnt {n : ℕ} : ∀ {z : Y × Curve}, z ∈ Gd r b ρ V Gs n → b.cnt (ρ z.1, z.2) = n := by
  induction n with
  | zero => intro z h; rw [show z.2 = r.ini (ρ z.1) from h]; exact b.zero _
  | succ n ih => intro z h; rw [h.2.2.2.2.2]; exact congrArg (· + 1) (ih h.1)

section meas
variable (hρ : Measurable ρ)
include hρ

theorem meas_lst : Measurable (lst r b ρ) := by
  have h : Measurable fun z : Y × Curve => b.prv (ρ z.1, z.2) := b.mprv.comp ((hρ.comp measurable_fst).prodMk measurable_snd)
  exact (measurable_fst.prodMk h.fst).prodMk h.snd

theorem meas_Sig (hγ : Measurable γ) : ∀ n, Measurable (Sig r b ρ γ n)
  | 0 => measurable_const
  | n + 1 => ((meas_Sig hγ n).comp (meas_lst hρ).fst).add (hγ.comp (meas_lst hρ))

theorem ana_Gd (hV : Ana V) (hG : Ana Gs) : ∀ n, Ana (Gd r b ρ V Gs n)
  | 0 => (measurableSet_eq_fun measurable_snd (r.mini.comp (hρ.comp measurable_fst))).ana
  | n + 1 => by
      have ml := meas_lst (r := r) (b := b) hρ
      have m1 : Measurable fun z : Y × Curve => (ρ z.1, (lst r b ρ z).1.2) := (hρ.comp measurable_fst).prodMk ml.fst.snd
      have m2 : Measurable fun z : Y × Curve => (ρ z.1, z.2) := (hρ.comp measurable_fst).prodMk measurable_snd
      exact ((ana_Gd hV hG n).preimage ml.fst).inter ((r.mLv.preimage m1).ana.inter ((hV.preimage ml.fst).inter ((hG.preimage ml).inter
        ((measurableSet_eq_fun (r.mnx.comp (m1.prodMk ml.snd)) measurable_snd).ana.inter
          (measurableSet_eq_fun (b.mcnt.comp m2) ((b.mcnt.comp m1).add_const 1)).ana))))

end meas

variable (hρ : Measurable ρ) {A : Kernel (Y × Curve) Curve} [IsFiniteKernel A] {R : Kernel (X × Curve) Curve} [IsFiniteKernel R]

/-- **The path after `n` strokes.** -/
theorem run_eq (hγ : Measurable γ) (hV : Ana V) (hG : Ana Gs) (hr : Reads r b ρ V Gs)
    (hA : ∀ z ∈ V, A z = weight (R (ρ z.1, z.2)) fun σ => Real.exp (γ (z, σ)))
    (hf : ∀ z ∈ V, ∀ᵐ σ ∂(R (ρ z.1, z.2)), (z, σ) ∈ Gs) {y : Y}
    (hy : ∀ n, ∀ᵐ m ∂(r.pull ρ hρ).run A n y, (ρ y, m) ∈ r.Lv → (y, m) ∈ V) : ∀ n,
      (r.pull ρ hρ).run A n y = weight (r.run R n (ρ y)) (fun m => Real.exp (Sig r b ρ γ n (y, m))) ∧
      ∀ᵐ m ∂r.run R n (ρ y), (y, m) ∈ Gd r b ρ V Gs n := by
  have mw : ∀ {f : Curve → ℝ}, Measurable f → Measurable fun m => ENNReal.ofReal (Real.exp (f m)) := fun h =>
    (Real.measurable_exp.comp h).ennreal_ofReal
  have mS : ∀ n, Measurable fun m => Sig r b ρ γ n (y, m) := fun n => (meas_Sig hρ hγ n).comp measurable_prodMk_left
  intro n
  induction n with
  | zero =>
    have e1 : (r.pull ρ hρ).run A 0 y = Measure.dirac (r.ini (ρ y)) := Kernel.deterministic_apply _ _
    have e2 : r.run R 0 (ρ y) = Measure.dirac (r.ini (ρ y)) := Kernel.deterministic_apply _ _
    rw [e1, e2]
    refine ⟨?_, ?_⟩
    · unfold weight
      show _ = (Measure.dirac _).withDensity fun _ => ENNReal.ofReal (Real.exp 0)
      rw [Real.exp_zero, ENNReal.ofReal_one]
      exact withDensity_one.symm
    · have : MeasurableSet {m : Curve | m = r.ini (ρ y)} := measurableSet_eq_fun measurable_id measurable_const
      exact (ae_dirac_iff this).2 rfl
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih
    -- the live paths of the reference are in `V`
    have live : ∀ᵐ m ∂r.run R n (ρ y), (ρ y, m) ∈ r.Lv → (y, m) ∈ V := by
      have h := hy n
      rw [i1] at h
      exact (ae_withDensity_iff (mw (mS n))).1 h |>.mono fun m hm => hm (by simpa using Real.exp_pos _)
    have mnx : ∀ m, Measurable fun σ => r.nx ((ρ y, m), σ) := fun m => r.mnx.comp measurable_prodMk_left
    -- one stroke
    have one : ∀ᵐ m ∂r.run R n (ρ y), ∀ᵐ m' ∂r.step R (ρ y, m), (y, m') ∈ Gd r b ρ V Gs (n + 1) ∧ lst r b ρ (y, m') = ((y, m), (b.prv (ρ y, m')).2) := by
      filter_upwards [live, i2] with m h1 h2
      by_cases hl : (ρ y, m) ∈ r.Lv
      · rw [r.step_live R hl]
        have aS : Ana {m' | (y, m') ∈ Gd r b ρ V Gs (n + 1) ∧ lst r b ρ (y, m') = ((y, m), (b.prv (ρ y, m')).2)} := by
          refine ((ana_Gd hρ hV hG (n + 1)).preimage (measurable_prodMk_left (x := y))).inter (MeasurableSet.ana ?_)
          have e : {m' : Curve | lst r b ρ (y, m') = ((y, m), (b.prv (ρ y, m')).2)} = {m' | (b.prv (ρ y, m')).1 = m} := by
            ext m'; simp [lst]
          change MeasurableSet {m' : Curve | lst r b ρ (y, m') = ((y, m), (b.prv (ρ y, m')).2)}
          rw [e]
          exact measurableSet_eq_fun (b.mprv.comp measurable_prodMk_left).fst measurable_const
        refine ae_map_ana (mnx m) aS ?_
        filter_upwards [hf _ (h1 hl)] with σ hσ
        obtain ⟨p1, p2⟩ := hr y m σ hσ (h1 hl) hl
        have e : lst r b ρ (y, r.nx ((ρ y, m), σ)) = ((y, m), σ) := by unfold lst; rw [p1]
        refine ⟨?_, ?_⟩
        · show (lst r b ρ (y, _)).1 ∈ _ ∧ (ρ y, (lst r b ρ (y, _)).1.2) ∈ _ ∧ _
          rw [e]
          exact ⟨h2, hl, h1 hl, hσ, rfl, p2⟩
        · rw [e, p1]
      · rw [r.step_dead R hl]
        exact ae_zero.symm ▸ Filter.eventually_bot
    refine ⟨?_, ?_⟩
    · ext B hB
      rw [(r.pull ρ hρ).run_succ_set A n y hB, i1]
      unfold weight
      have mA : Measurable fun m => (r.pull ρ hρ).step A (y, m) B := ((r.pull ρ hρ).step A).measurable_coe hB |>.comp measurable_prodMk_left
      rw [lintegral_withDensity_eq_lintegral_mul _ (mw (mS n)) mA, withDensity_apply _ hB, ← lintegral_indicator hB,
        r.run_succ R n (ρ y) ((mw (mS (n + 1))).indicator hB)]
      refine lintegral_congr_ae ?_
      filter_upwards [live, one] with m h1 h3
      show ENNReal.ofReal (Real.exp (Sig r b ρ γ n (y, m))) * (r.pull ρ hρ).step A (y, m) B = _
      by_cases hl : (ρ y, m) ∈ r.Lv
      · have hl' : (y, m) ∈ (r.pull ρ hρ).Lv := hl
        have mg : Measurable fun σ => γ ((y, m), σ) := hγ.comp measurable_prodMk_left
        rw [(r.pull ρ hρ).step_live A hl', hA _ (h1 hl)]
        change _ * (Measure.map (fun σ => r.nx ((ρ y, m), σ)) (weight (R (ρ y, m)) fun σ => Real.exp (γ ((y, m), σ)))) B = _
        rw [Measure.map_apply (mnx m) hB]
        have h4 : ∀ᵐ σ ∂(R (ρ y, m)), B.indicator (fun m' => ENNReal.ofReal (Real.exp (Sig r b ρ γ (n + 1) (y, m')))) (r.nx ((ρ y, m), σ)) =
            ENNReal.ofReal (Real.exp (Sig r b ρ γ n (y, m))) *
              ((fun σ => r.nx ((ρ y, m), σ)) ⁻¹' B).indicator (fun σ => ENNReal.ofReal (Real.exp (γ ((y, m), σ)))) σ := by
          filter_upwards [hf _ (h1 hl)] with σ hσ
          obtain ⟨p1, -⟩ := hr y m σ hσ (h1 hl) hl
          have e : lst r b ρ (y, r.nx ((ρ y, m), σ)) = ((y, m), σ) := by unfold lst; rw [p1]
          by_cases hB' : r.nx ((ρ y, m), σ) ∈ B
          · rw [indicator_of_mem hB', indicator_of_mem (show σ ∈ (fun σ => r.nx ((ρ y, m), σ)) ⁻¹' B from hB')]
            show ENNReal.ofReal (Real.exp (Sig r b ρ γ n (lst r b ρ (y, _)).1 + γ (lst r b ρ (y, _)))) = _
            rw [e, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
          · rw [indicator_of_notMem hB', indicator_of_notMem (show σ ∉ (fun σ => r.nx ((ρ y, m), σ)) ⁻¹' B from hB'), mul_zero]
        rw [r.step_live R hl, lintegral_map ((mw (mS (n + 1))).indicator hB) (mnx m), lintegral_congr_ae h4,
          lintegral_const_mul _ ((mw mg).indicator (mnx m hB)), lintegral_indicator (mnx m hB)]
        unfold weight
        rw [withDensity_apply _ (mnx m hB)]
      · have hl' : (y, m) ∉ (r.pull ρ hρ).Lv := hl
        rw [(r.pull ρ hρ).step_dead A hl', r.step_dead R hl]
        simp
    · refine ae_bind_ana (μ := r.run R n (ρ y)) (K := fun m => r.step R (ρ y, m)) ((r.step R).measurable.comp measurable_prodMk_left)
        (fun B hB => r.run_succ_set R n (ρ y) hB) ((ana_Gd hρ hV hG (n + 1)).preimage (measurable_prodMk_left (x := y))) ?_
      exact one.mono fun m hm => hm.mono fun m' h => h.1

/-- The sum over the strokes of a path. -/
def Gam (r : Rule X) (b : Back r) (ρ : Y → X) (γ : (Y × Curve) × Curve → ℝ) (z : Y × Curve) : ℝ := Sig r b ρ γ (b.cnt (ρ z.1, z.2)) z

/-- The good paths. -/
def Good (r : Rule X) (b : Back r) (ρ : Y → X) (V : Set (Y × Curve)) (Gs : Set ((Y × Curve) × Curve)) (N : ℕ) (F : Set (X × Curve)) :
    Set (Y × Curve) := {z | (b.cnt (ρ z.1, z.2) ≤ N ∧ (ρ z.1, z.2) ∈ F) ∧ ∀ n, b.cnt (ρ z.1, z.2) = n → z ∈ Gd r b ρ V Gs n}

include hρ in
theorem meas_Gam (hγ : Measurable γ) : Measurable (Gam r b ρ γ) := by
  have m2 : Measurable fun z : Y × Curve => b.cnt (ρ z.1, z.2) := b.mcnt.comp ((hρ.comp measurable_fst).prodMk measurable_snd)
  have h : Measurable fun q : ℕ × (Y × Curve) => Sig r b ρ γ q.1 q.2 := measurable_from_prod_countable_right fun n => meas_Sig hρ hγ n
  exact h.comp (m2.prodMk measurable_id)

include hρ in
theorem ana_Good (hV : Ana V) (hG : Ana Gs) (N : ℕ) {F : Set (X × Curve)} (hF : MeasurableSet F) : Ana (Good r b ρ V Gs N F) := by
  have m1 : Measurable fun z : Y × Curve => (ρ z.1, z.2) := (hρ.comp measurable_fst).prodMk measurable_snd
  have m2 := b.mcnt.comp m1
  have h : Ana (⋂ n, {z : Y × Curve | b.cnt (ρ z.1, z.2) = n → z ∈ Gd r b ρ V Gs n}) := Ana.iInter fun n => by
    have := ana_or (ana_Gd (r := r) (b := b) hρ hV hG n) ((measurableSet_eq_fun m2 measurable_const).compl : MeasurableSet {z | (b.cnt ∘ fun z : Y × Curve => (ρ z.1, z.2)) z = n}ᶜ)
    refine (congrArg Ana (Set.ext fun z => ?_)).mp this
    show _ ∨ ¬ (b.cnt (ρ z.1, z.2) = n) ↔ (b.cnt (ρ z.1, z.2) = n → _)
    tauto
  have h' : Ana {z : Y × Curve | b.cnt (ρ z.1, z.2) ≤ N ∧ (ρ z.1, z.2) ∈ F} :=
    ((measurableSet_le m2 measurable_const).inter (m1 hF)).ana
  refine (congrArg Ana (Set.ext fun z => ?_)).mp (h'.inter h)
  simp [Good]

/-- **The gluing over the stages.** -/
theorem glue (hγ : Measurable γ) (hV : Ana V) (hG : Ana Gs) (hr : Reads r b ρ V Gs)
    (hA : ∀ z ∈ V, A z = weight (R (ρ z.1, z.2)) fun σ => Real.exp (γ (z, σ)))
    (hf : ∀ z ∈ V, ∀ᵐ σ ∂(R (ρ z.1, z.2)), (z, σ) ∈ Gs) (N : ℕ) {F : Set (X × Curve)} (hF : MeasurableSet F)
    (hF' : MeasurableSet {z : Y × Curve | (ρ z.1, z.2) ∈ F}) {y : Y}
    (hy : ∀ n, ∀ᵐ m ∂(r.pull ρ hρ).run A n y, (ρ y, m) ∈ r.Lv → (y, m) ∈ V) :
    (r.pull ρ hρ).tot A N hF' y = weight (r.tot R N hF (ρ y)) (fun m => Real.exp (Gam r b ρ γ (y, m))) ∧
      ∀ᵐ m ∂r.tot R N hF (ρ y), (y, m) ∈ Good r b ρ V Gs N F := by
  have H := run_eq (r := r) (b := b) hρ hγ hV hG hr hA hf hy
  have mT : MeasurableSet {m | (ρ y, m) ∈ F} := measurable_prodMk_left hF
  have e : ∀ S : Finset ℕ, (∑ n ∈ S, (r.pull ρ hρ).run A n y) =
      (∑ n ∈ S, r.run R n (ρ y)).withDensity fun m => ENNReal.ofReal (Real.exp (Gam r b ρ γ (y, m))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert n S hn ih =>
      rw [Finset.sum_insert hn, Finset.sum_insert hn, withDensity_add_measure, ih, (H n).1]
      congr 1
      refine withDensity_congr_ae ((H n).2.mono fun m hm => ?_)
      show _ = ENNReal.ofReal (Real.exp (Sig r b ρ γ (b.cnt (ρ y, m)) (y, m)))
      rw [Gd.cnt hm]
  have g : ∀ S : Finset ℕ, (∀ n ∈ S, n ≤ N) → ∀ᵐ m ∂∑ n ∈ S, r.run R n (ρ y), b.cnt (ρ y, m) ≤ N ∧ (y, m) ∈ Gd r b ρ V Gs (b.cnt (ρ y, m)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert n S hn ih =>
      intro hS
      rw [Finset.sum_insert hn, ae_add_measure_iff]
      refine ⟨(H n).2.mono fun m hm => ?_, ih fun k hk => hS k (Finset.mem_insert_of_mem hk)⟩
      have := Gd.cnt hm
      dsimp only at this
      rw [this]
      exact ⟨hS n (Finset.mem_insert_self _ _), hm⟩
  rw [(r.pull ρ hρ).tot_apply A N hF' y, r.tot_apply R N hF (ρ y)]
  refine ⟨?_, ?_⟩
  · rw [e]
    exact restrict_withDensity mT _
  · filter_upwards [ae_restrict_of_ae (g _ fun n hn => Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)), ae_restrict_mem mT] with m h1 h2
    exact ⟨⟨h1.1, h2⟩, fun n hn => by rw [← hn]; exact h1.2⟩

end glue

end IGBlueprint.Lib.N11_4Sdm
