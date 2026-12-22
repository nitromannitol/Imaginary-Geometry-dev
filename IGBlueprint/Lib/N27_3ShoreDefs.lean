import IGBlueprint.Lib.N27_3BoundsDefs
import IGBlueprint.Lib.N62_4StageGraph
import IGBlueprint.Lib.N62_4RestartRead
import IGBlueprint.Lib.N27_4RationalCorridors
import IGBlueprint.Lib.N4_6Receiving
import IGBlueprint.S04Local

/-! Data of the shore records of node 27.3: the stopped record of the receiver at
a fixed capacity time, the active word it carries, and the forward chart at the
image of the incoming start. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_3
open InteractingSLE LocalExt

/-- The receiver word of a gate. -/
abbrev recWord (k : ℝ) (g : GatePair) : Word := g.steps.word k g.x g.α

/-- The field of the gate, read from a start with a tilt. -/
def startField (k x θ : ℝ) (h : HField) : HField :=
  pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h

/-- The receiver stage, read from the field. -/
def recStage (k : ℝ) (g : GatePair) (h : HField) : Stage :=
  N62_4.uniformStageGraph ((k, recWord k g), startField k g.x g.α h)

/-- The record at one capacity: stopped driving history and survival. -/
abbrev ShoreKey (k : ℝ) (g : GatePair) : Type :=
  DrivingHist (recWord k g).left.length (recWord k g).right.length × Bool

def shoreKey (k : ℝ) (g : GatePair) (a : Stage) (q : ℝ≥0) : ShoreKey k g :=
  (((q : WithTop ℝ≥0), fun r =>
    (StageLaw.reg a.W (min (r : ℝ≥0) q),
      fun i => StageLaw.reg (a.V .left i) (min (r : ℝ≥0) q),
      fun j => StageLaw.reg (a.V .right j) (min (r : ℝ≥0) q))),
    decide ((q : ℝ≥0∞) < a.life))

instance (k : ℝ) (g : GatePair) : StandardBorelSpace (ShoreKey k g) := by
  letI : StandardBorelSpace (WithTop ℝ≥0) := inferInstanceAs (StandardBorelSpace ℝ≥0∞)
  dsimp [ShoreKey, DrivingHist]
  infer_instance

/-- The record inside the bank code of a shore. -/
def keyEnc (k : ℝ) (g : GatePair) : ShoreKey k g → BankCode :=
  fun K _ => (exists_measurableEmbedding_real (ShoreKey k g)).choose K

theorem measurableEmbedding_keyEnc (k : ℝ) (g : GatePair) :
    MeasurableEmbedding (keyEnc k g) := by
  have h1 := (exists_measurableEmbedding_real (ShoreKey k g)).choose_spec
  have h2 : MeasurableEmbedding (fun (x : ℝ) (_ : ℕ) => x) := by
    refine ⟨fun x y h => congrFun h 0, measurable_pi_iff.2 fun _ => measurable_id, ?_⟩
    intro s hs
    have he : (fun (x : ℝ) (_ : ℕ) => x) '' s =
        (fun f : ℕ → ℝ => f 0) ⁻¹' s ∩ ⋂ n : ℕ, {f : ℕ → ℝ | f n = f 0} := by
      ext f
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx, mem_iInter.2 fun _ => rfl⟩
      · rintro ⟨h0, hn⟩
        exact ⟨f 0, h0, funext fun n => (mem_iInter.1 hn n).symm⟩
    rw [he]
    exact ((measurable_pi_apply 0) hs).inter (MeasurableSet.iInter fun n =>
      measurableSet_eq_fun (measurable_pi_apply n) (measurable_pi_apply 0))
  exact h2.comp h1

instance (k : ℝ) (g : GatePair) : Nonempty (ShoreKey k g) :=
  ⟨((0, fun _ => (0, fun _ => 0, fun _ => 0)), false)⟩

def keyDec (k : ℝ) (g : GatePair) : BankCode → ShoreKey k g :=
  Function.extend (keyEnc k g) id (fun _ => Classical.arbitrary _)

theorem keyDec_keyEnc (k : ℝ) (g : GatePair) (K : ShoreKey k g) :
    keyDec k g (keyEnc k g K) = K :=
  (measurableEmbedding_keyEnc k g).injective.extend_apply _ _ K

theorem measurable_keyDec (k : ℝ) (g : GatePair) : Measurable (keyDec k g) :=
  (measurableEmbedding_keyEnc k g).measurable_extend measurable_id measurable_const

/-- The bank code of the receiver at one capacity. -/
def shoreR (k : ℝ) (g : GatePair) (q : ℝ≥0) (h : HField) : BankCode :=
  keyEnc k g (shoreKey k g (recStage k g h) q)

variable {k : ℝ} {g : GatePair}

def keyTime (K : ShoreKey k g) : ℝ≥0 := histTime K.1

/-- The recorded driver and force values at the recorded time. -/
def keyVals (K : ShoreKey k g) :
    ℝ × (Fin (recWord k g).left.length → ℝ) × (Fin (recWord k g).right.length → ℝ) :=
  K.1.2 (⌈keyTime K⌉₊ : ℚ≥0)

/-- The active word of the record. -/
def keyWord (K : ShoreKey k g) : Word :=
  ⟨List.ofFn fun i => ((keyVals K).2.1 i - (keyVals K).1, (recWord k g).ρL i),
   List.ofFn fun j => ((keyVals K).2.2 j - (keyVals K).1, (recWord k g).ρR j)⟩

/-- The image of the incoming start: the recorded force at that position. -/
def keyShift (K : ShoreKey k g) : ℝ :=
  if h : ∃ j, (recWord k g).xR j = g.y - g.x then (keyVals K).2.2 h.choose - (keyVals K).1
  else if h : ∃ i, (recWord k g).xL i = g.y - g.x then (keyVals K).2.1 h.choose - (keyVals K).1
  else 0

/-- The tilt of the incoming line against the receiver. -/
def tilt (k : ℝ) (g : GatePair) : ℝ := (g.β - g.α) * chi k

/-- The active field of the record. -/
def keyAct (K : ShoreKey k g) (h : HField) : HField :=
  restartField k (startField k g.x g.α h, K.1)

/-- The active field seen from the incoming start in the forward chart. -/
def chartField (K : ShoreKey k g) (h : HField) : HField :=
  pullAdd hWin (fun z => z + (keyShift K : ℂ)) (fun _ => tilt k g) (keyAct K h)

/-- The recorded driver on real times. -/
def keyDrv (K : ShoreKey k g) : ℝ → ℝ := fun s => histDrv K.1 s.toNNReal

/-- The forward chart at the image of the incoming start. -/
def keyF (K : ShoreKey k g) (z : ℂ) : ℂ :=
  QuantumZipper.fwdMap (keyDrv K) (keyTime K) (z - (g.x : ℂ)) - (keyShift K : ℂ)

/-- The boundary data of the incoming line in the forward chart. -/
def chartSteps (K : ShoreKey k g) : Steps :=
  ⟨fun u => (keyWord K).heights k u + tilt k g,
    insert 0 (((keyWord K).left.map Prod.fst ++ (keyWord K).right.map Prod.fst).toFinset)⟩

/-- The word of the incoming line, started at its image. -/
def chartWord (K : ShoreKey k g) : Word := (chartSteps K).word k (keyShift K) 0

/-- The chart of the incoming line in its own coordinate, up to the boundary. -/
def chartExt (K : ShoreKey k g) : ℂ → ℂ :=
  extendFrom QuantumZipper.H (fun z => keyF K (z + (g.y : ℂ)))

/-- The incoming line as a launch: the forward chart, with its argument. -/
def chartLaunch (K : ShoreKey k g) : Launch :=
  ⟨chartWord K, fun p => pt (chartExt K (value p)),
    fun z => (QuantumZipper.logDerivFwd (keyDrv K) (keyTime K) (z + ((g.y - g.x : ℝ) : ℂ))).im⟩

/-- The segment of a curve in a nest of the identity chart. -/
def idSeg (N : Nest) (c : Curve) : Curve := (N4_6.idLaunch Word.bare).segment N c

/-- One measurable graph on each valid nest for all identity charts matching
the bare word. -/
def refG (k : ℝ) (N : Nest) : Fld N.middle.inside → Curve :=
  if h : 0 < k ∧ N.valid then
    (N4_6Receiving.reference_graph h.1 (IGBlueprint.n4_1 k h.1).1 h.2
      (N4_6.idLaunch_valid h.2 N4_6.ready_bare) (N4_6.idLaunch_matches N k Word.bare)).choose
  else fun _ => Curve.ofFun fun _ => pt 0

/-- The bank observation of a shore. -/
def shoreJ (k : ℝ) (g : GatePair) (W : Window) (p : BankCode × HField) : Fld W :=
  restrictField W (chartField (keyDec k g p.1) p.2)

/-! Names shared by the pieces of `shoreList`. -/

/-- Survival of the receiver stage beyond the capacity. -/
def Alive (k : ℝ) (g : GatePair) (q : ℝ≥0) (h : HField) : Prop :=
  (q : ℝ≥0∞) < (recStage k g h).life

/-- The curve of the incoming line in the chart. -/
def chartCurve (k : ℝ) (g : GatePair) (K : ShoreKey k g) (h : HField) : Curve :=
  graphPath k (chartWord K) (chartField K h)

/-- A nest on which the chart word looks like the bare word and the chart map
has boundary limits on the closed outer cap. -/
def ChartNest (k : ℝ) (g : GatePair) (K : ShoreKey k g) (M : Nest) : Prop :=
  (chartLaunch K).valid M ∧
    (N4_6.idLaunch Word.bare).matchesOn M k (chartLaunch K) ∧
    ∀ z ∈ closure (onSphere M.outer.inside), value z ∈ QuantumZipper.Hbar ∧
      Tendsto (fun w => pt (keyF K (w + (g.y : ℂ)))) (𝓝[IGBlueprint.H] (value z))
        (𝓝 ((chartLaunch K).embed z))

def PlainNest (k : ℝ) (w : Word) (N : Nest) : Prop :=
  (N4_6.idLaunch w).valid N ∧ (N4_6.idLaunch Word.bare).matchesOn N k (N4_6.idLaunch w)

/-- The word of the incoming line in the original field. -/
abbrev incWord (k : ℝ) (g : GatePair) : Word := g.steps.word k g.y g.β

/-- The incoming line in its own coordinate. -/
def incCurve (k : ℝ) (g : GatePair) (h : HField) : Curve :=
  graphPath k (incWord k g) (startField k g.y g.β h)

/-- The chart inverts the stage maps on the middle cap. -/
def Inverts (k : ℝ) (g : GatePair) (a : Stage) (K : ShoreKey k g) (M : Nest) : Prop :=
  ∀ z ∈ points M.middle.inside,
    a.unzip (keyTime K) (chartExt K z + (keyShift K : ℂ)) = z + ((g.y - g.x : ℝ) : ℂ)

end IGBlueprint.Lib.N27_3
