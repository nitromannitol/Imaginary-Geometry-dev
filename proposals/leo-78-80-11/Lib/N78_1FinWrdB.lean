import IGBlueprint.Lib.N78_1FinWrd

/-! The words of node 78.1, second part: `GoodOn`, `Held`, `DominationC`, `MovingLaw`, the true marks `Datum.trueDec`, `TrueData`, with the small lemmas on
measurability which the other group proves there. From `open-pieces/78.1/MovingLaw.lean` (commit 3a76cb62), text and names unchanged, without the open
statements. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)

/-- The field `good` of `Observed`. -/
def GoodOn (δ : Decor) : Prop :=
  ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e),
    ∀ᵐ ω ∂ S.μ, Base e (S.X ω) (S.Γ ω) → DecorGood p e δ (S.X ω) (S.Γ ω)

/-- The observed datum: observation, cut data and the held path. -/
abbrev Held := OuterObservation × AnnularCut × Curve

/-- The same before the observation is separated: cut data, held path, held crossing. -/
abbrev Seen := AnnularCut × Curve × Curve

def heldOf (s : Bool) (x : OuterTrial) : Held := (x.observation, x.data, if s then x.full.2 else x.full.1)

def heldDomain (z : Held) : Set ℂ := pt ⁻¹' (z.2.1.region \ z.2.2.trace)

def HeldGood (z : Held) (m : ℂ → ℝ) (κ : Measure PlaneField) : Prop :=
  z.1 = z.2.1.outer ∧ z.2.1.marked ∧ Harmonic (heldDomain z) m ∧
    z.2.1.takesRight p {w | z.2.1.logPoint w ∈ z.2.1.region \ z.2.2.trace}
      (fun w => m (value (z.2.1.logPoint w)) - AnnularCut.γ p * (z.2.1.diskLift w).im -
        chi p.q * z.2.1.diskTurn w) ∧
    ∀ φ : PlaneTest, ∫ h, cis (h φ) ∂κ = charGaussian (regular ⊤ m φ) (greenCov (heldDomain z) φ φ)

/-- `Domination` with the coupling clause. -/
def DominationC (u : ℝ) : Prop :=
  ∃ δ : Decor, (∀ e, Measurable (δ e)) ∧ Measurable δ.field ∧ GoodOn p P δ ∧
    ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ) (s : Bool),
      AEMeasurable (S.trial δ u D) S.μ →
      FlowClause p (onSuccess (S.R δ u D)) s ∧
      ∃ (ν : Measure Held) (m : Held → ℂ → ℝ) (N : Kernel Held PlaneField),
        IsFiniteMeasure ν ∧ IsMarkovKernel N ∧ Measurable (fun z => regular ⊤ (m z)) ∧
        (∀ᵐ z ∂ν, HeldGood p z (m z) (N z)) ∧
        (onSuccess (S.R δ u D)).map (fun x => (heldOf s x, x.field)) ≤ ν ⊗ₘ N

/-! ### The two pieces -/

/-- The pair with the held path at `j` and the moving path at `!j`. -/
def pairAt (j : Bool) (A B : Curve) : DirectedPair := if j then (B, A) else (A, B)

/-- Cut data, held path in full and held crossing of a trial. -/
def seenOf (j : Bool) (x : OuterTrial) : Seen := (x.data, pr x.full j, pr x.crossing j)

/-- The trial with another field. -/
def withField (h : PlaneField) (x : OuterTrial) : OuterTrial :=
  ⟨x.observation, x.data, x.auxiliary, x.crossing, x.full, h, x.test⟩

/-- The success part of the trial law `R` with `j` held: the held side has a finite law `ρ`, the moving crossing is drawn by
`κ`, which depends on the cut data and the held crossing only (lem:singlestub), and the tests are imposed. Where success has
positive probability, `κ` is the chamber by chamber flow line law. -/
def MovingLaw (R : Measure OuterTrial) (j : Bool) (ρ : Measure Seen)
    (κ : AnnularCut × Curve → Measure Curve) : Prop :=
  IsFiniteMeasure ρ ∧ (∀ w, IsProbabilityMeasure (κ w)) ∧
  AEMeasurable (fun w : AnnularCut × Curve => (κ w).restrict (Tests w.1 w.2 (!j)))
    (ρ.map fun z => (z.1, z.2.2)) ∧
  (∀ (A : Set Seen) (B : Set Curve), MeasurableSet A → MeasurableSet B →
    R {x | (seenOf j x ∈ A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} =
      ∫⁻ z in A, κ (z.1, z.2.2) (B ∩ Tests z.1 z.2.2 (!j)) ∂ρ) ∧
  ∀ᵐ w ∂ρ.map (fun z => (z.1, z.2.2)), 0 < κ w (Tests w.1 w.2 (!j)) → FlowPart w.1 p w.2 (!j) (κ w)

/-! ### Measurability -/

lemma measurable_trial_coords : Measurable fun T : OuterTrial =>
    (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test) := comap_measurable _

lemma measurable_trial_data : Measurable fun T : OuterTrial => T.data := measurable_trial_coords.snd.fst

lemma measurable_trial_crossing : Measurable fun T : OuterTrial => T.crossing :=
  measurable_trial_coords.snd.snd.snd.fst

lemma measurable_trial_full : Measurable fun T : OuterTrial => T.full := measurable_trial_coords.snd.snd.snd.snd.fst

lemma measurable_trial_field : Measurable fun T : OuterTrial => T.field :=
  measurable_trial_coords.snd.snd.snd.snd.snd.fst

lemma measurableSet_trial_test : MeasurableSet {x : OuterTrial | x.test = true} :=
  measurable_trial_coords.snd.snd.snd.snd.snd.snd (measurableSet_singleton true)

lemma measurable_pr (j : Bool) : Measurable fun x : DirectedPair => pr x j := by
  cases j
  · exact measurable_fst
  · exact measurable_snd

lemma measurable_heldOf (s : Bool) : Measurable (heldOf s) := by
  have h : Measurable fun T : OuterTrial => (T.observation, T.data, pr T.full s) :=
    measurable_trial_coords.fst.prodMk (measurable_trial_data.prodMk ((measurable_pr s).comp measurable_trial_full))
  exact h

lemma measurable_seenOf (j : Bool) : Measurable (seenOf j) :=
  measurable_trial_data.prodMk (((measurable_pr j).comp measurable_trial_full).prodMk
    ((measurable_pr j).comp measurable_trial_crossing))

lemma measurable_pairAt (j : Bool) : Measurable fun w : Curve × Curve => pairAt j w.1 w.2 := by
  cases j
  · exact measurable_id
  · exact measurable_swap

lemma pairAt_pr (j : Bool) (c : DirectedPair) : pairAt j (pr c j) (pr c (!j)) = c := by
  cases j <;> rfl

lemma measurable_outer : Measurable fun I : AnnularCut => I.outer := by
  have h : Measurable fun I : AnnularCut => (I.outer,I.stub,I.time,I.modulus,I.driver,I.force) := comap_measurable _
  exact h.fst

lemma measurable_withField {α : Type} [MeasurableSpace α] {f : α → PlaneField} {g : α → OuterTrial}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => withField (f a) (g a) := by
  have h := measurable_trial_coords.comp hg
  refine measurable_comap_iff.2 ?_
  exact h.fst.prodMk (h.snd.fst.prodMk (h.snd.snd.fst.prodMk (h.snd.snd.snd.fst.prodMk
    (h.snd.snd.snd.snd.fst.prodMk (hf.prodMk h.snd.snd.snd.snd.snd.snd)))))

/-! ### The clause from the moving law -/

/-- The clause only sees the success part. -/
lemma flowClause_of_restrict {p : PairParameters} {Q Q' : Measure OuterTrial} {j : Bool}
    (h : Q.restrict {x | x.test = true} = Q'.restrict {x | x.test = true}) (hQ : FlowClause p Q j) :
    FlowClause p Q' j := by
  obtain ⟨ρ, κ, hκ, hae, heq, hfl⟩ := hQ
  refine ⟨ρ, κ, hκ, hae, fun A B hA hB => ?_, hfl⟩
  rw [← heq A B hA hB]
  have key : ∀ R : Measure OuterTrial,
      R {x | ((x.data, pr x.crossing j) ∈ A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} =
        R.restrict {x | x.test = true} {x | (x.data, pr x.crossing j) ∈ A ∧ pr x.crossing (!j) ∈ B} :=
    fun R => (Measure.restrict_apply' measurableSet_trial_test).symm
  rw [key, key, h]

lemma flowClause_of_movingLaw {p : PairParameters} {R : Measure OuterTrial} {j : Bool} {ρ : Measure Seen}
    {κ : AnnularCut × Curve → Measure Curve} (h : MovingLaw p R j ρ κ) : FlowClause p (onSuccess R) j := by
  obtain ⟨-, hκ, hae, heq, hfl⟩ := h
  have hf : Measurable fun z : Seen => (z.1, z.2.2) := measurable_fst.prodMk measurable_snd.snd
  refine ⟨ρ.map (fun z => (z.1, z.2.2)), κ, hκ, hae, fun A B hA hB => ?_, hfl⟩
  have h1 : onSuccess R {x | ((x.data, pr x.crossing j) ∈ A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} =
      R {x | (seenOf j x ∈ (fun z : Seen => (z.1, z.2.2)) ⁻¹' A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} := by
    unfold onSuccess
    rw [Measure.restrict_apply' measurableSet_trial_test]
    congr 1
    ext x
    simp [seenOf, and_assoc]
  have h2 : AEMeasurable (fun w : AnnularCut × Curve => κ w (B ∩ Tests w.1 w.2 (!j)))
      (ρ.map fun z => (z.1, z.2.2)) := by
    refine ((Measure.measurable_coe hB).comp_aemeasurable hae).congr (Eventually.of_forall fun w => ?_)
    simp [Measure.restrict_apply hB]
  rw [h1, heq _ _ (hf hA) hB, Measure.restrict_map hf hA, lintegral_map' (h2.mono_measure ?_) hf.aemeasurable]
  rw [← Measure.restrict_map hf hA]
  exact Measure.restrict_le_self

namespace Datum

/-- The two lines with no marks. `region` and `diskChart` read `paths` only. -/
def bare (e : Exp) (m : Curve × Curve) : OuterObservation :=
  ⟨m, fun _ => (0, 0), [], fun _ => 0, e.seed, fun j => (e.seed j, e.radius j)⟩

def lineOf (m : Curve × Curve) (j : Bool) : Curve := if j then m.2 else m.1

/-- The boundary point of the region at disk angle `y`. -/
def edge (e : Exp) (m : Curve × Curve) (y : ℝ) : Sph := (bare e m).diskChart (pt (cis y))

/-- Near `x` the boundary of the region runs along line `j` forward in time. -/
def RunsUp (e : Exp) (m : Curve × Curve) (j : Bool) (x : ℝ) : Prop :=
  ∃ ε > 0, ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ioo (x - ε) (x + ε)) ∧
    ∀ y ∈ Ioo (x - ε) (x + ε), τ y ∈ Ico (0 : ℝ) 1 ∧ (lineOf m j).run (τ y) = edge e m y

/-- Near `x` the boundary of the region runs along line `j` backward in time. -/
def RunsDown (e : Exp) (m : Curve × Curve) (j : Bool) (x : ℝ) : Prop :=
  ∃ ε > 0, ∃ τ : ℝ → ℝ, StrictAntiOn τ (Ioo (x - ε) (x + ε)) ∧
    ∀ y ∈ Ioo (x - ε) (x + ε), τ y ∈ Ico (0 : ℝ) 1 ∧ (lineOf m j).run (τ y) = edge e m y

/-- All disk angles (all turns) at which the receiver of `j` is seen from the side of the arriving path. -/
def receiverSet (e : Exp) (m : Curve × Curve) (j : Bool) : Set ℝ :=
  {x | edge e m x ∈ (lineOf m j).run '' e.arc j ∧
    (if e.side false then RunsDown e m j x else RunsUp e m j x)}

def midTime (e : Exp) (j : Bool) : ℝ := (((e.2.2.2.2 j).1 : ℝ) + ((e.2.2.2.2 j).2 : ℝ)) / 2

/-- The angle in one turn at which the middle of the receiver arc is seen. -/
def midAngle (e : Exp) (m : Curve × Curve) (j : Bool) : ℝ :=
  Classical.epsilon fun x => x ∈ Ico (0 : ℝ) fullTurn ∧ x ∈ receiverSet e m j ∧
    (lineOf m j).run (midTime e j) = edge e m x

/-- The interval of `receiverSet` which holds `midAngle`. -/
def receiverEnds (e : Exp) (m : Curve × Curve) (j : Bool) : ℝ × ℝ :=
  (sInf {y | y ≤ midAngle e m j ∧ Icc y (midAngle e m j) ⊆ receiverSet e m j},
    sSup {y | midAngle e m j ≤ y ∧ Icc (midAngle e m j) y ⊆ receiverSet e m j})

def offsets (e : Exp) (m : Curve × Curve) (j : Bool) : ℤ :=
  if j then ⌊(midAngle e m false - midAngle e m true) / fullTurn⌋ + 1 else 0

/-- Where `G` is taken: the closed left half plane off the preimages of the pole. -/
def logDom (e : Exp) (m : Curve × Curve) : Set ℂ :=
  {ζ | ζ.re ≤ 0 ∧ (bare e m).diskChart (pt (Complex.exp ζ)) ≠ pole}

def IsLogChart (e : Exp) (m : Curve × Curve) (G : ℂ → ℂ) : Prop :=
  ContinuousOn G (logDom e m) ∧
    (∀ ζ ∈ logDom e m, Complex.exp (G ζ) = value ((bare e m).diskChart (pt (Complex.exp ζ)))) ∧
    Tendsto (fun ζ => G ζ - ζ) (comap Complex.re atBot ⊓ 𝓟 (logDom e m))
      (𝓝 ((Real.log (deriv (localCoord (bare e m).diskChart) 0).re : ℝ) : ℂ))

def logChart (e : Exp) (m : Curve × Curve) : ℂ → ℂ := Classical.epsilon (IsLogChart e m)

/-- `log` of the boundary point at disk angle `y`, continuous along the circle; one turn of `y` adds `2πi`. -/
def edgeLog (e : Exp) (m : Curve × Curve) (y : ℝ) : ℂ := logChart e m ((y : ℂ) * Complex.I)

def IsLineLift (e : Exp) (m : Curve × Curve) (j : Bool) (Λ : ℝ → ℂ) : Prop :=
  ContinuousOn Λ (Ico (0 : ℝ) 1) ∧ (∀ t ∈ Ico (0 : ℝ) 1, Complex.exp (Λ t) = value ((lineOf m j).run t)) ∧
    Λ (midTime e j) = edgeLog e m (midAngle e m j + fullTurn * (offsets e m j : ℝ))

def lineLift (e : Exp) (m : Curve × Curve) (j : Bool) : ℝ → ℂ := Classical.epsilon (IsLineLift e m j)

/-- The left side of a line that goes up. -/
def leftValue (p : PairParameters) : ℝ := π * chi p.q / 2 - lam p.q

/-- The right side of a line that goes down. -/
def rightValue (p : PairParameters) : ℝ := lam p.q - 3 * π * chi p.q / 2

def colour (p : PairParameters) (j : Bool) : ℝ := if j then p.d else 0

/-- Near `x` the datum is `v`. -/
def HeightAt (p : PairParameters) (e : Exp) (m : Curve × Curve) (x v : ℝ) : Prop :=
  ∃ j : Bool, ∃ k : ℤ, ∃ ε > 0, ∃ τ : ℝ → ℝ,
    (∀ y ∈ Ioo (x - ε) (x + ε), τ y ∈ Ico (0 : ℝ) 1 ∧
      edgeLog e m y = lineLift e m j (τ y) + (k : ℂ) * (fullTurn : ℂ) * Complex.I) ∧
    (StrictMonoOn τ (Ioo (x - ε) (x + ε)) ∧ v = leftValue p - colour p j - (k : ℝ) * p.r ∨
      StrictAntiOn τ (Ioo (x - ε) (x + ε)) ∧ v = rightValue p - colour p j - (k : ℝ) * p.r)

/-- The datum just above `x` (the step function is continuous from the right). -/
def heightFrom (p : PairParameters) (e : Exp) (m : Curve × Curve) (x : ℝ) : ℝ :=
  Classical.epsilon fun v => ∃ ε > 0, ∀ y ∈ Ioo x (x + ε), HeightAt p e m y v

def breaks (p : PairParameters) (e : Exp) (m : Curve × Curve) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) fullTurn | ¬ ∃ ε > 0, ∀ y ∈ Ioo (x - ε) (x + ε), heightFrom p e m y = heightFrom p e m x}

/-- The first value at 0, then the differences at the breaks in order. `[]` if there are infinitely many breaks. -/
def jumps (p : PairParameters) (e : Exp) (m : Curve × Curve) : Marks :=
  if h : (breaks p e m).Finite then
    let l := h.toFinset.sort (· ≤ ·)
    (0, heightFrom p e m 0) ::
      List.zipWith (fun a b => (b, heightFrom p e m b - heightFrom p e m a)) (0 :: l) l
  else []

/-- The marks of the two lines. -/
def trueDec (p : PairParameters) (e : Exp) (m : Curve × Curve) : Dec :=
  (receiverEnds e m, jumps p e m, offsets e m)

end Datum

/-- The chart of the observation is the chart of the two lines. -/
theorem diskChart_obs (e : Exp) (δ : Decor) (x : DirectedPair) (γ : Ray × Ray) :
    (obs e δ x γ).diskChart = (Datum.bare e (line e x γ false, line e x γ true)).diskChart := rfl

/-- On `Base`, a.e., `δ` is the marks of the two observed lines. -/
def TrueData (δ : Decor) : Prop :=
  ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e),
    ∀ᵐ ω ∂ S.μ, Base e (S.X ω) (S.Γ ω) →
      δ e (line e (S.X ω) (S.Γ ω) false, line e (S.X ω) (S.Γ ω) true) =
        Datum.trueDec p e (line e (S.X ω) (S.Γ ω) false, line e (S.X ω) (S.Γ ω) true)

lemma withField_trialMap (e : Exp) (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray) (v v' : ℝ) :
    withField 0 (trialMap e δ u D x γ v) = withField 0 (trialMap e δ u D x γ v') := by
  unfold trialMap
  split_ifs <;> rfl

end IGBlueprint.E3
