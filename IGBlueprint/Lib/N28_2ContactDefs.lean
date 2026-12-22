import IGBlueprint.S28ReturnsData
import IGBlueprint.S28Loops
import IGBlueprint.S27ArrivalData
import IGBlueprint.Lib.N28_2Defs
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N27_3Defs
import IGBlueprint.Lib.N27_3_Continuation
import IGBlueprint.Lib.N27_5CaptureDefs
import IGBlueprint.Lib.N28_2BridgeDefs
import IGBlueprint.Lib.N28_2RideClosed
import IGBlueprint.Lib.N28_2RideStep
import IGBlueprint.Lib.N28_2GridCode
import IGBlueprint.Lib.N28_2SheetEq
import IGBlueprint.Lib.N28_2StrandFresh
import IGBlueprint.Lib.N28_2FreshDense
import IGBlueprint.Lib.N28_2PlaneReg
import IGBlueprint.Lib.N28_2FreshSeen
import IGBlueprint.Lib.N28_2AcrossRide
import IGBlueprint.Lib.N28_2RowsTypical
import IGBlueprint.Lib.N28_2RowsFollow
import IGBlueprint.Lib.N28_2Complete
import IGBlueprint.Lib.N28_2ChooseFrame
import IGBlueprint.Lib.N27_3_Confined
import IGBlueprint.Lib.N27_1Final
import IGBlueprint.CommonGate
import IGBlueprint.Lib.N27_4_Actual
import IGBlueprint.Lib.N34_4TestDefs
import IGBlueprint.Lib.N26_2E
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N14_1Pair
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N27_1_FromFrame
import IGBlueprint.Lib.N27_3IndexedJoint

/-! Node 28.2, `contact_step`: the data of one contact, the helper packet at its base, and the
slot of the helper read in the plane with the same policy. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2
open IGBlueprint.Lib.N34_4
open IGBlueprint.Lib.N27_5 (Lab Draw diskLaw0)

def planeSlot28 (D : Policy44) (O : Window) (X : PlaneRay) (e : Side)
    (A B : Passage) (a u d b t w s S r : ℝ) (R : RecordCap) : Prop :=
  R.old ∈ Ico u d ∧ R.incoming ∈ Icc t s ∧ R.finish < S ∧
  R.covers A B w s ∧
  (∀ᶠ z in 𝓝[<] R.incoming, B.pos z ∉ A.pos '' Icc a d) ∧
  R.chart.r = 2 ∧ R.chart.withLift R.arg ∧
  (∃ x y, R.chart.realizes e A B R.old R.incoming x y ∧
    ∀ᶠ z in 𝓝[<] R.incoming, B.arg z R.incoming - R.chart.turn (y z) 0 = e.select 0 π) ∧
  (∀ z ∈ Ico R.incoming R.finish, B.pos z ∈ R.chart.f '' (closure H ∩ Metric.ball 0 1)) ∧
  B.pos R.finish ∈ R.chart.f '' (closure H ∩ circle) ∧
  ∃ (P : Set ℂ) (n : ℕ) (f : ℂ → ℂ),
    let K := (A.pos '' Icc a d ∪ B.pos '' Icc b R.incoming) ∩ P
    Box44 P ∧ P ⊆ points O ∩ Metric.ball (A.pos w) r ∧
    ContinuousOn f (closure (halfDisk 4)) ∧ InjOn f (closure (halfDisk 4)) ∧
    DifferentiableOn ℂ f (halfDisk 4) ∧ MapsTo f (closure (halfDisk 4)) (interior P) ∧
    MapsTo (pt ∘ f) (halfDisk 4) (X.domain R.incoming) ∧
    EqOn f R.chart.f (closure (halfDisk 2)) ∧
    f '' (Complex.ofReal '' (e.opp.ray ∩ Icc (-4) 4)) ⊆ A.pos '' Ioc R.old d ∧
    f '' (Complex.ofReal '' (e.ray ∩ Icc (-4) 4)) ⊆ B.pos '' Ico b R.incoming ∧
    EqOn f (D n K (B.pos R.incoming)) (halfDisk 4)

/-! ## The two slots, split into geometry and the one clause with the policy -/

/-- The obstacle of `slot44`: the two helper prefixes in the box `M`, read by `C.map`. -/
def obst44 (C : GateChart) (a b : Passage) (u : ℝ) (R : RecordCap) (M : Set ℂ) : Set ℂ :=
  C.map '' (M ∩ (a.pos '' Icc 0 u ∪ b.pos '' Icc 0 R.incoming))

/-- All clauses of `slot44` except the one with the policy. -/
def capData (C : GateChart) (e : Side) (a b : Passage) (s t u v r : ℝ) (R : RecordCap)
    (M P : Set ℂ) (f : ℂ → ℂ) : Prop :=
  (R.valid e a b ∧ R.covers a b s t ∧ R.finish < v ∧
    ∀ᶠ x in 𝓝[<] R.incoming, b.pos x ∉ a.pos '' Icc 0 u) ∧
  Box44 M ∧ M ⊆ points C.cap ∧ M ⊆ Metric.ball (a.pos s) r ∧
  Box44 P ∧ P ⊆ C.map '' interior M ∧
  MapsTo (C.map ∘ f) (closure (halfDisk 4)) (interior P) ∧
  EqOn f R.chart.f (closure (halfDisk 2)) ∧
  ContinuousOn f (closure (halfDisk 4)) ∧ InjOn f (closure (halfDisk 4)) ∧
  DifferentiableOn ℂ f (halfDisk 4) ∧ MapsTo f (closure (halfDisk 4)) (interior M) ∧
  f '' (Complex.ofReal '' (e.opp.ray ∩ Icc (-4) 4)) ⊆ a.pos '' Ioc R.old u ∧
  f '' (Complex.ofReal '' (e.ray ∩ Icc (-4) 4)) ⊆ b.pos '' Ico 0 R.incoming ∧
  Disjoint (f '' halfDisk 4) (a.pos '' Icc 0 u ∪ b.pos '' Icc 0 R.incoming)

theorem slot44_iff {D : Policy44} {C : GateChart} {e : Side} {a b : Passage}
    {s t u v r : ℝ} {R : RecordCap} :
    slot44 D C e a b s t u v r R ↔ ∃ (M P : Set ℂ) (i : ℕ) (f : ℂ → ℂ),
      capData C e a b s t u v r R M P f ∧
      EqOn (C.map ∘ f) (D i (obst44 C a b u R M ∩ P) (C.map (b.pos R.incoming))) (halfDisk 4) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, M, P, i, f, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13,
      c14, c15⟩
    exact ⟨M, P, i, f, ⟨⟨h1, h2, h3, h4⟩, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13,
      c14⟩, c15⟩
  · rintro ⟨M, P, i, f, ⟨⟨h1, h2, h3, h4⟩, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13,
      c14⟩, c15⟩
    exact ⟨h1, h2, h3, h4, M, P, i, f, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13,
      c14, c15⟩

theorem capData.mono {C : GateChart} {e : Side} {a b : Passage} {s t u v r r' : ℝ}
    {R : RecordCap} {M P : Set ℂ} {f : ℂ → ℂ} (h : capData C e a b s t u v r R M P f)
    (hr : r ≤ r') : capData C e a b s t u v r' R M P f := by
  obtain ⟨h0, c1, c2, c3, c4⟩ := h
  exact ⟨h0, c1, c2, c3.trans (Metric.ball_subset_ball hr), c4⟩

theorem slot44_mono {D : Policy44} {C : GateChart} {e : Side} {a b : Passage}
    {s t u v r r' : ℝ} {R : RecordCap} (h : slot44 D C e a b s t u v r R) (hr : r ≤ r') :
    slot44 D C e a b s t u v r' R := by
  obtain ⟨M, P, i, f, h1, h2⟩ := slot44_iff.1 h
  exact slot44_iff.2 ⟨M, P, i, f, h1.mono hr, h2⟩

/-- All clauses of `planeSlot28` except the one with the policy. -/
def planeData (O : Window) (X : PlaneRay) (e : Side) (A B : Passage)
    (a u d b t w s S r : ℝ) (R : RecordCap) (P : Set ℂ) (f : ℂ → ℂ) : Prop :=
  (R.old ∈ Ico u d ∧ R.incoming ∈ Icc t s ∧ R.finish < S ∧ R.covers A B w s ∧
    (∀ᶠ z in 𝓝[<] R.incoming, B.pos z ∉ A.pos '' Icc a d) ∧
    R.chart.r = 2 ∧ R.chart.withLift R.arg ∧
    (∃ x y, R.chart.realizes e A B R.old R.incoming x y ∧
      ∀ᶠ z in 𝓝[<] R.incoming, B.arg z R.incoming - R.chart.turn (y z) 0 = e.select 0 π) ∧
    (∀ z ∈ Ico R.incoming R.finish, B.pos z ∈ R.chart.f '' (closure H ∩ Metric.ball 0 1)) ∧
    B.pos R.finish ∈ R.chart.f '' (closure H ∩ circle)) ∧
  Box44 P ∧ P ⊆ points O ∩ Metric.ball (A.pos w) r ∧
  ContinuousOn f (closure (halfDisk 4)) ∧ InjOn f (closure (halfDisk 4)) ∧
  DifferentiableOn ℂ f (halfDisk 4) ∧ MapsTo f (closure (halfDisk 4)) (interior P) ∧
  MapsTo (pt ∘ f) (halfDisk 4) (X.domain R.incoming) ∧
  EqOn f R.chart.f (closure (halfDisk 2)) ∧
  f '' (Complex.ofReal '' (e.opp.ray ∩ Icc (-4) 4)) ⊆ A.pos '' Ioc R.old d ∧
  f '' (Complex.ofReal '' (e.ray ∩ Icc (-4) 4)) ⊆ B.pos '' Ico b R.incoming

theorem planeSlot28_iff {D : Policy44} {O : Window} {X : PlaneRay} {e : Side} {A B : Passage}
    {a u d b t w s S r : ℝ} {R : RecordCap} :
    planeSlot28 D O X e A B a u d b t w s S r R ↔ ∃ (P : Set ℂ) (n : ℕ) (f : ℂ → ℂ),
      planeData O X e A B a u d b t w s S r R P f ∧
      EqOn f (D n ((A.pos '' Icc a d ∪ B.pos '' Icc b R.incoming) ∩ P) (B.pos R.incoming))
        (halfDisk 4) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, P, n, f, c1, c2, c3, c4, c5, c6, c7, c8, c9,
      c10, c11⟩
    exact ⟨P, n, f, ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, c1, c2, c3, c4, c5, c6, c7, c8, c9,
      c10⟩, c11⟩
  · rintro ⟨P, n, f, ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, c1, c2, c3, c4, c5, c6, c7, c8,
      c9, c10⟩, c11⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, P, n, f, c1, c2, c3, c4, c5, c6, c7, c8, c9,
      c10, c11⟩

/-! ## The data of one contact and of the helper packet at its base -/

/-- The hypotheses of `F.Contact` at one contact `s`, with its old time `w`. -/
structure ContactData (F : Frame) (p : Seed) (x : PlanePair p) (y : Draw) (t : ℝ) where
  i : ℤ
  (c u d S a b s w : ℝ)
  (f₀ f₁ : ℝ → ℝ)
  (i₀ i₁ : Lab)
  aligned : (x.1.addIndex i).aligned p x.2.rep
  before : Before x.1 c u t
  rule : x.1.intervalRule t
  hud : u < d
  hdt : d < t
  htS : t < S
  inj : InjOn x.1.η (Icc t S)
  returns : ∀ v ∈ Ioc t S, x.1.η v ∈ x.1.η '' Icc u t → x.1.η v ∈ x.1.η '' Ioo u d
  h₀ : i₀.1 = 0
  h₁ : i₁.1 = 1
  ha : a ∈ Ioo c u
  hb : b ∈ Ioo d t
  hs : s ∈ Ico t S
  inO : MapsTo x.1.η (Icc a d ∪ Icc b S) (points F.O)
  mark₀ : ∀ v ∈ Icc a d, F.l.marked ⊤ (x.1.addIndex i).sequence v (F.m 0)
  mark₁ : ∀ v ∈ Icc b S, F.l.marked ⊤ (x.1.addIndex i).sequence v (F.m 1)
  ride₀ : Rides (strand p x i (F.m 0)) (F.ray p y i₀) p.q a d f₀
  ride₁ : Rides (strand p x i (F.m 1)) (F.ray p y i₁) p.q b s f₁
  far₀ : Disjoint ((F.ray p y i₀).earlier (f₀ a)) (x.1.η '' Icc b S)
  far₁ : Disjoint ((F.ray p y i₁).earlier (f₁ b)) (x.1.η '' Icc a d)
  far : Disjoint ((F.ray p y i₀).earlier (f₀ a)) ((F.ray p y i₁).earlier (f₁ b))
  hw : (s = t ∧ w = u) ∨ (t < s ∧ w ∈ Ioo u d ∧
    (strand p x i (F.m 0)).pos w = (strand p x i (F.m 1)).pos s)

namespace ContactData

variable {F : Frame} {p : Seed} {x : PlanePair p} {y : Draw} {t : ℝ}

abbrev A (K : ContactData F p x y t) : Passage := strand p x K.i (F.m 0)
abbrev B (K : ContactData F p x y t) : Passage := strand p x K.i (F.m 1)
abbrev b₀ (K : ContactData F p x y t) : Passage := F.ray p y K.i₀
abbrev b₁ (K : ContactData F p x y t) : Passage := F.ray p y K.i₁

theorem w_mem (K : ContactData F p x y t) : K.w ∈ Ico K.u K.d := by
  rcases K.hw with ⟨-, h⟩ | ⟨-, h, -⟩
  · rw [h]; exact ⟨le_rfl, K.hud⟩
  · exact ⟨h.1.le, h.2⟩

theorem w_mem' (K : ContactData F p x y t) : K.w ∈ Icc K.a K.d :=
  ⟨K.ha.2.le.trans K.w_mem.1, K.w_mem.2.le⟩

theorem u_mem' (K : ContactData F p x y t) : K.u ∈ Icc K.a K.d := ⟨K.ha.2.le, K.hud.le⟩

theorem s_mem' (K : ContactData F p x y t) : K.s ∈ Icc K.b K.s :=
  ⟨K.hb.2.le.trans K.hs.1, le_rfl⟩

theorem t_mem' (K : ContactData F p x y t) : t ∈ Icc K.b K.s := ⟨K.hb.2.le, K.hs.1⟩

theorem meet (hx : PlaneReg p x) (K : ContactData F p x y t) : K.A.pos K.w = K.B.pos K.s := by
  rcases K.hw with ⟨h1, h2⟩ | ⟨-, -, h⟩
  · rw [(hx.strand K.i (F.m 0)).2.1, (hx.strand K.i (F.m 1)).2.1, h1, h2]
    exact K.before.2.1.2.1
  · exact h

theorem f₀_le (K : ContactData F p x y t) : K.f₀ K.u ≤ K.f₀ K.w :=
  K.ride₀.2.2.1.monotoneOn K.u_mem' K.w_mem' K.w_mem.1

theorem f₁_le (K : ContactData F p x y t) : K.f₁ t ≤ K.f₁ K.s :=
  K.ride₁.2.2.1.monotoneOn K.t_mem' K.s_mem' K.hs.1

end ContactData

/-- The boundary packet of 27.3 for the two helpers, taken at the base of the loop and
followed past the contact in question. -/
structure HelperPacket {F : Frame} {p : Seed} {x : PlanePair p} {y : Draw} {t : ℝ}
    (K : ContactData F p x y t) (f : Fld F.V) where
  V : Window
  g : GatePair
  H' : HField
  C : GateChart
  e : Side
  (φ ψ : ℝ → ℝ)
  (l r m n T : ℝ)
  hV : V ≤ F.V
  valid : g.valid p.q
  good : C.good V
  field : coordField C.cap C.map C.arg (chi p.q) (restrictField V f) = restrictField C.cap H'
  hl : l < K.f₀ K.u
  hT : K.f₀ K.u < T
  hTr : T < r
  hw : K.f₀ K.w < r
  hm : m < K.f₁ t
  hn : K.f₁ K.s < n
  fol₀ : N27_3.Follows C p.q K.b₀ (g.first p.q H') l r φ
  fol₁ : N27_3.Follows C p.q K.b₁ (g.second p.q H') m n ψ
  ori : N27_3.Oriented p.q g H' e (φ T) (φ (K.f₀ K.u)) (ψ (K.f₁ t))

namespace HelperPacket

variable {F : Frame} {p : Seed} {x : PlanePair p} {y : Draw} {t : ℝ}
  {K : ContactData F p x y t} {f : Fld F.V}

abbrev a (P : HelperPacket K f) : Passage := P.g.first p.q P.H'
abbrev b (P : HelperPacket K f) : Passage := P.g.second p.q P.H'
/-- The two helper times of the contact. -/
abbrev s (P : HelperPacket K f) : ℝ := P.φ (K.f₀ K.w)
abbrev t' (P : HelperPacket K f) : ℝ := P.ψ (K.f₁ K.s)

theorem mem₀ (P : HelperPacket K f) : K.f₀ K.w ∈ Ioo P.l P.r :=
  ⟨P.hl.trans_le K.f₀_le, P.hw⟩

theorem mem₁ (P : HelperPacket K f) : K.f₁ K.s ∈ Ioo P.m P.n :=
  ⟨P.hm.trans_le K.f₁_le, P.hn⟩

end HelperPacket

/-- The record `R'` on the true strand is the push forward of the helper record `R`. No
policy occurs here. -/
def Pushed {F : Frame} {p : Seed} {x : PlanePair p} {y : Draw} {t : ℝ}
    {K : ContactData F p x y t} {f : Fld F.V} (P : HelperPacket K f) (u r : ℝ)
    (R : RecordCap) (M Q : Set ℂ) (q : ℂ → ℂ) (R' : RecordCap) (κ : ℝ) : Prop :=
  planeData F.O x.1 P.e K.A K.B K.a K.u K.d K.b t K.w K.s K.S r R' Q (P.C.map ∘ q) ∧
  obst44 P.C P.a P.b u R M ∩ Q =
    (K.A.pos '' Icc K.a K.d ∪ K.B.pos '' Icc K.b R'.incoming) ∩ Q ∧
  P.C.map (P.b.pos R.incoming) = K.B.pos R'.incoming ∧
  EqOn R'.chart.f (P.C.map ∘ R.chart.f) (closure (halfDisk 2)) ∧
  EqOn R'.arg (fun z => R.arg z + P.C.arg (R.chart.f z) + κ) (halfDisk 2) ∧
  K.B.offset + chi p.q * κ = P.b.offset

/-- **One policy.** Whatever `D` is, a helper record which reads `D` in the coordinates of
`C.map` pushes forward to a record on the true strand which reads the same `D`. -/
theorem slot_push {F : Frame} {p : Seed} {x : PlanePair p} {y : Draw} {t : ℝ}
    {K : ContactData F p x y t} {f : Fld F.V} {P : HelperPacket K f} {u r : ℝ}
    {R : RecordCap} {M Q : Set ℂ} {q : ℂ → ℂ} {R' : RecordCap} {κ : ℝ}
    (h : Pushed P u r R M Q q R' κ) (D : Policy44) {n : ℕ}
    (hD : EqOn (P.C.map ∘ q) (D n (obst44 P.C P.a P.b u R M ∩ Q)
      (P.C.map (P.b.pos R.incoming))) (halfDisk 4)) :
    planeSlot28 D F.O x.1 P.e K.A K.B K.a K.u K.d K.b t K.w K.s K.S r R' := by
  obtain ⟨h1, h2, h3, -⟩ := h
  rw [h2, h3] at hD
  exact planeSlot28_iff.2 ⟨Q, n, _, h1, hD⟩

/-- The passage read in the chart of a record. -/
def capRead (R : RecordCap) (b : Passage) : Passage :=
  { b with pos := fun x => R.chart.inv (b.pos x) }

end IGBlueprint.Lib.N28_2
