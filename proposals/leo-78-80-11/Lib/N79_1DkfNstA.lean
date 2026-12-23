import IGBlueprint.S79GaussianData
import IGBlueprint.Lib.N79_1Nest
import IGBlueprint.Lib.N79_1Angle
import IGBlueprint.Lib.N79_1RayMember
import IGBlueprint.Lib.GaLines79

/-! Taken over from the other group: `tasks/79.1/QLinesRoot.lean`, branch `team/s4`, commit 1416ab96, text and names unchanged (lines 863 to 1155). -/

set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section Nc_NestRoot
open MeasureTheory Set Filter Topology IGBlueprint.Lib.N79_1Nest
open scoped Real

namespace IGBlueprint
namespace AnnularCut

/-- Index of a reference line: a small disc ray, or a line from the left edge. -/
abbrev RefIx := (ℂ × ℂ × ℚ × ℚ × ℚ) ⊕ (ℚ × ℚ × ℝ)

def startHeight (I : AnnularCut) (s : Bool) : ℝ := if s then I.force else I.driver

def refLine (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) : RefIx → Curve
  | .inl (c,z,δ,η,ε) => I.localRay p s (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) z h
  | .inr (c,ε,y) => I.edgeLine p s c ε y h

/-- The indices which `follows` can use. -/
def refOk (p : PairParameters) (I : AnnularCut) (s : Bool) : RefIx → Prop
  | .inl (c,z,δ,η,ε) => ratPoint c ∧ ratPoint z ∧ δ < η ∧ η < ε ∧ 2*(ε : ℝ) < π ∧
      z ∈ points (win (Metric.ball c δ)) ∧ onSphere (win (Metric.ball c ε)) ⊆ I.strip
  | .inr (c,ε,y) => 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧ (y = I.startHeight s ∨ ∃ x : ℚ, y = x) ∧
      ((I.edgeSteps p c ε).word p.q (-y) (pathAngle p s)).ready

structure NestInput (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) : Prop where
  /-- I1 -/
  simple : ∀ i, I.refOk p s (.inr i) → (I.refLine p h s (.inr i)).Simple
  /-- I2: simple pieces of two disc rays do not branch. -/
  rays : ∀ i j, I.refOk p s (.inl i) → I.refOk p s (.inl j) → ∀ u v u' v' : ℝ,
    0 ≤ u → u ≤ v → v ≤ 1 → 0 ≤ u' → u' ≤ v' → v' ≤ 1 →
    ((I.refLine p h s (.inl i)).part u v).Simple → ((I.refLine p h s (.inl j)).part u' v').Simple →
    NoBranch ((I.refLine p h s (.inl i)).part u v) ((I.refLine p h s (.inl j)).part u' v')
  /-- I3: two left edge lines do not branch -/
  edges : ∀ i j, I.refOk p s (.inr i) → I.refOk p s (.inr j) →
    NoBranch (I.refLine p h s (.inr i)) (I.refLine p h s (.inr j))
  /-- I4: the edge lines from the start of the path start there and begin together -/
  start : ∀ c ε c' ε' : ℚ, I.refOk p s (.inr (c,ε,I.startHeight s)) → I.refOk p s (.inr (c',ε',I.startHeight s)) →
    (I.edgeLine p s c ε (I.startHeight s) h).run 0 = I.start s ∧
      ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
        (I.edgeLine p s c ε (I.startHeight s) h).run '' Icc 0 u =
          (I.edgeLine p s c' ε' (I.startHeight s) h).run '' Icc 0 v

/-- A line which starts at the start, stays in the strip and the left edge before time one, and follows the field. -/
structure Follower (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (A : Curve) : Prop where
  simple : A.Simple
  start : A.run 0 = I.start s
  inside : ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.strip ∨ A.run t ∈ I.base
  follows : I.follows p h s A

theorem start_base (I : AnnularCut) (s : Bool) : I.start s ∈ I.base :=
  ⟨(I.startHeight s : ℂ)*Complex.I, by simp, rfl⟩

theorem strip_base_false (I : AnnularCut) {x : Sph} (h : x ∈ I.strip) (h' : x ∈ I.base) : False := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨w, hw, e⟩ := h'
  have : w = z := OnePoint.coe_injective e
  subst this
  exact hz.1.ne' hw

variable {p : PairParameters} {I : AnnularCut} {h : Fld I.window} {s : Bool} {A B : Curve}

/-- The first piece of a follower is a piece of an edge line from the start. -/
theorem Follower.first (hA : I.Follower p h s A) :
    ∃ (c ε : ℚ) (b : ℝ), b ∈ Ioc (0 : ℝ) 1 ∧ I.refOk p s (.inr (c,ε,I.startHeight s)) ∧
      (A.part 0 b).subarc (I.edgeLine p s c ε (I.startHeight s) h) := by
  have h0 : A.run 0 ∈ I.base := hA.start ▸ I.start_base s
  obtain ⟨c, ε, y, a, b, hε, h2, hy, hcase, hr, hb, hb1, hsub⟩ := hA.follows.2 0 ⟨le_rfl, one_pos⟩ h0
  rcases hcase with ⟨_, ha, hys⟩ | ⟨ha, hat, _⟩
  · subst ha hys
    exact ⟨c, ε, b, ⟨hb, hb1.le⟩, ⟨hε, h2, hy, Or.inl rfl, hr⟩, hsub⟩
  · exact absurd (ha.trans hat) (lt_irrefl _)

/-- A piece of a reference line with its ends, usable at `x`: a part of a disc ray for a point of the strip,
a whole edge line for a point of the left edge. -/
def pieceOk (p : PairParameters) (I : AnnularCut) (s : Bool) (x : Sph) (i : RefIx × ℝ × ℝ) : Prop :=
  I.refOk p s i.1 ∧ 0 ≤ i.2.1 ∧ i.2.1 ≤ i.2.2 ∧ i.2.2 ≤ 1 ∧
    (x ∈ I.strip ∧ i.1.isLeft ∨ x ∈ I.base ∧ i.1.isRight ∧ i.2.1 = 0 ∧ i.2.2 = 1)

/-- Every time in `(0,1)` lies in a piece which is usable at the point. -/
theorem Follower.pieces (hI : I.NestInput p h s) (hA : I.Follower p h s A) :
    ∀ t ∈ Ioo (0 : ℝ) 1, ∃ (i : RefIx × ℝ × ℝ) (a b : ℝ), 0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧
      I.pieceOk p s (A.run t) i ∧ ((I.refLine p h s i.1).part i.2.1 i.2.2).Simple ∧
      (A.part a b).subarc ((I.refLine p h s i.1).part i.2.1 i.2.2) := by
  intro t ht
  rcases hA.inside t ⟨ht.1.le, ht.2⟩ with hs | hb
  · obtain ⟨c, z, δ, η, ε, a, b, hc, hz, h1, h2, h3, hzV, hU, ha, hat, htb, hb1, hsub⟩ :=
      hA.follows.1 t ht hs
    have ok : I.refOk p s (.inl (c,z,δ,η,ε)) := ⟨hc, hz, h1, h2, h3, hzV, hU⟩
    obtain ⟨u, hu, v, hv, he⟩ := hsub
    have hsim : (A.part a b).Simple := IGBlueprint.Lib.N4_5B.simple_part hA.simple ha.le (hat.trans htb) hb1.le
    refine ⟨(.inl (c,z,δ,η,ε), u, v), a, b, ha.le, hat, htb, hb1.le,
      ⟨ok, hu.1, hv.1, hv.2, Or.inl ⟨hs, rfl⟩⟩, ?_, ?_⟩
    · change ((I.refLine p h s (.inl (c,z,δ,η,ε))).part u v).Simple
      rw [show (I.refLine p h s (.inl (c,z,δ,η,ε))).part u v = A.part a b from he]; exact hsim
    · change (A.part a b).subarc ((I.refLine p h s (.inl (c,z,δ,η,ε))).part u v)
      rw [show (I.refLine p h s (.inl (c,z,δ,η,ε))).part u v = A.part a b from he]
      exact ⟨0, unitInterval.zero_mem, 1, ⟨zero_le_one, le_rfl⟩, part_one _⟩
  · obtain ⟨c, ε, y, a, b, hε, h2, hy, hcase, hr, htb, hb1, hsub⟩ := hA.follows.2 t ⟨ht.1.le, ht.2⟩ hb
    rcases hcase with ⟨h0, _, _⟩ | ⟨ha, hat, hx⟩
    · exact absurd h0 ht.1.ne'
    have ok : I.refOk p s (.inr (c,ε,y)) := ⟨hε, h2, hy, Or.inr hx, hr⟩
    refine ⟨(.inr (c,ε,y), 0, 1), a, b, ha.le, hat, htb, hb1.le,
      ⟨ok, le_rfl, zero_le_one, le_rfl, Or.inr ⟨hb, rfl, rfl, rfl⟩⟩, ?_, ?_⟩
    · rw [part_one]; exact hI.simple _ ok
    · rw [part_one]; exact hsub

theorem Follower.nested (hI : I.NestInput p h s) (hA : I.Follower p h s A) (hB : I.Follower p h s B) :
    A.Prefix B ∨ B.Prefix A := by
  have h0 : A.run 0 = B.run 0 := hA.start.trans hB.start.symm
  obtain ⟨c, ε, a, ha, ok, hpA⟩ := hA.first
  obtain ⟨c', ε', b, hb, ok', hpB⟩ := hB.first
  have h1 := hI.start c ε c' ε' ok ok'
  have h2 := hI.start c' ε' c ε ok' ok
  refine nested_of_pieces (fun i : RefIx × ℝ × ℝ => (I.refLine p h s i.1).part i.2.1 i.2.2)
    (I.pieceOk p s) hA.simple hB.simple h0 ?_ (hA.pieces hI) (hB.pieces hI) ?_
  · exact beg_of_pieces hA.simple hB.simple (hI.simple _ ok) (hI.simple _ ok') ha hb hpA hpB
      (h1.1.trans hA.start.symm) (h2.1.trans hB.start.symm) h0 h1.2
  · rintro x ⟨i | i, u, v⟩ ⟨j | j, u', v'⟩ ⟨hi, hu, huv, hv, hxi⟩ ⟨hj, hu', huv', hv', hxj⟩ hSi hSj
    · exact hI.rays i j hi hj u v u' v' hu huv hv hu' huv' hv' hSi hSj
    · rcases hxi with ⟨hxi, _⟩ | ⟨_, h, _⟩
      · rcases hxj with ⟨_, h⟩ | ⟨hxj, _⟩
        · simp at h
        · exact (I.strip_base_false hxi hxj).elim
      · simp at h
    · rcases hxj with ⟨hxj, _⟩ | ⟨_, h, _⟩
      · rcases hxi with ⟨_, h⟩ | ⟨hxi, _⟩
        · simp at h
        · exact (I.strip_base_false hxj hxi).elim
      · simp at h
    · rcases hxi with ⟨_, h⟩ | ⟨_, _, rfl, rfl⟩
      · simp at h
      rcases hxj with ⟨_, h⟩ | ⟨_, _, rfl, rfl⟩
      · simp at h
      simp only [part_one]
      exact hI.edges i j hi hj

theorem follower_of_lineBefore (hA : I.lineBefore p h s A) : I.Follower p h s A :=
  ⟨hA.1, hA.2.1, fun _ ht => hA.2.2.2.1 (mem_image_of_mem _ ⟨ht.1, ht.2.le⟩), hA.2.2.2.2⟩

theorem follower_of_graphAt (hA : I.graphAt p h s A) : I.Follower p h s A := by
  obtain ⟨h1, h2, _, h4, h5, h6⟩ := hA
  refine ⟨h1, h2, fun t ht => ?_, h6⟩
  rcases h5 (mem_image_of_mem A.run ⟨ht.1, ht.2.le⟩) with h7 | h7
  · exact h7
  · have : A.firstTime I.oneEdge ≤ t := by
      refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨⟨ht.1, ht.2.le⟩, h7⟩)
      rintro x (rfl | hx)
      exacts [zero_le_one, hx.1.1]
    exact absurd (h4 ▸ this) (not_le.2 ht.2)

theorem lineBefore_nested (hI : I.NestInput p h s) (hA : I.lineBefore p h s A) (hB : I.lineBefore p h s B) :
    A.Prefix B ∨ B.Prefix A :=
  (follower_of_lineBefore hA).nested hI (follower_of_lineBefore hB)

theorem graphAt_unique (hI : I.NestInput p h s) (hA : I.graphAt p h s A) (hB : I.graphAt p h s B) : A = B := by
  rcases (follower_of_graphAt hA).nested hI (follower_of_graphAt hB) with h1 | h1
  · exact eq_of_prefix_of_firstTime hA.2.2.1 hB.2.2.2.1 h1
  · exact (eq_of_prefix_of_firstTime hB.2.2.1 hA.2.2.2.1 h1).symm

end AnnularCut
end IGBlueprint
end Nc_NestRoot
end

section
set_option autoImplicit false
noncomputable section Nc_RaysRoot
open MeasureTheory Set Filter Topology Metric IGBlueprint.Lib.N79_1Nest IGBlueprint.Lib.N79_1Angle
open scoped Real

namespace IGBlueprint
namespace AnnularCut

/-- The facts on a cut used for the disc rays: the window is admissible, and on the open strip the conformal map
`logPoint` is holomorphic, takes values in the window, is injective on heights less than one turn, and the mean and
the correction of the angle are harmonic. -/
structure RayFacts (p : PairParameters) (I : AnnularCut) : Prop where
  admissible : LQGMetric.ZBAdmissible I.window
  mean : Harmonic (points I.window) (I.physicalMean p)
  diff : DifferentiableOn ℂ (localCoord (I.logPoint ∘ value)) I.openStrip
  inj : ∀ x ∈ I.openStrip, ∀ y ∈ I.openStrip, localCoord (I.logPoint ∘ value) x = localCoord (I.logPoint ∘ value) y →
    |x.im - y.im| < fullTurn → x = y
  maps : MapsTo (localCoord (I.logPoint ∘ value)) I.openStrip (points I.window)
  angle : Harmonic I.openStrip fun w => -γ p*(I.diskLift w).im - chi p.q*I.diskTurn w

/-- **I2.** For almost every field, simple pieces of two disc rays do not branch. -/
theorem rays_ae (p : PairParameters) (I : AnnularCut) (s : Bool) (hp : p.good) (hI : I.RayFacts p) :
    ∀ᵐ h ∂I.gaussian p, ∀ i j, I.refOk p s (.inl i) → I.refOk p s (.inl j) → ∀ u v u' v' : ℝ,
      0 ≤ u → u ≤ v → v ≤ 1 → 0 ≤ u' → u' ≤ v' → v' ≤ 1 →
      ((I.refLine p h s (.inl i)).part u v).Simple → ((I.refLine p h s (.inl j)).part u' v').Simple →
      NoBranch ((I.refLine p h s (.inl i)).part u v) ((I.refLine p h s (.inl j)).part u' v') := by
  set R : Set ℂ := range (fun x : ℚ × ℚ => (x.1 : ℂ) + (x.2 : ℂ)*Complex.I) with hR
  have hRc : R.Countable := countable_range _
  set T : Set (ℂ × ℂ × ℚ × ℚ × ℚ) := R ×ˢ (R ×ˢ univ) with hT
  have hTc : T.Countable := hRc.prod (hRc.prod countable_univ)
  have hmem : ∀ i, I.refOk p s (.inl i) → i ∈ T := by
    rintro ⟨c,z,δ,η,ε⟩ h
    obtain ⟨⟨a, b, hc⟩, ⟨a', b', hz⟩, -⟩ := h
    exact ⟨⟨(a, b), hc.symm⟩, ⟨(a', b'), hz.symm⟩, mem_univ _⟩
  have hG : PlaneGraph (.flow p.q 0 0) := (IGBlueprint.n28_3 p.q 0 0 hp.1 (Lib.N79_1.flow_zero hp.1)).2.2.1
  suffices H : ∀ᵐ h ∂I.gaussian p, ∀ i ∈ T, ∀ j ∈ T, I.refOk p s (.inl i) → I.refOk p s (.inl j) →
      ∀ u v u' v' : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 ≤ u' → u' < v' → v' ≤ 1 →
      ((I.refLine p h s (.inl i)).part u v).Simple → ((I.refLine p h s (.inl j)).part u' v').Simple →
      NoBranch ((I.refLine p h s (.inl i)).part u v) ((I.refLine p h s (.inl j)).part u' v') by
    filter_upwards [H] with h hh i j hi hj u v u' v' hu huv hv hu' huv' hv' hS hS'
    have hlt : ∀ (c : Curve) (a b : ℝ), a ≤ b → (c.part a b).Simple → a < b := by
      intro c a b hab hs
      refine hab.lt_of_ne fun he => ?_
      subst he
      rw [Lib.N7_4.part_self_eq_const] at hs
      have hk : ∀ t ∈ Icc (0 : ℝ) 1, (Curve.const (c.run a)).run t = c.run a :=
        fun t ht => Lib.N5_2Fin.run_const (F := fun _ => c.run a) (fun _ => rfl) t ht
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
      have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
      exact zero_ne_one (hs h0 h1 ((hk 0 h0).trans (hk 1 h1).symm))
    exact hh i (hmem i hi) j (hmem j hj) hi hj u v u' v' hu (hlt _ _ _ huv hS) hv hu' (hlt _ _ _ huv' hS') hv' hS hS'
  refine (ae_ball_iff hTc).2 fun i _ => (ae_ball_iff hTc).2 fun j _ => ?_
  by_cases hok : I.refOk p s (.inl i) ∧ I.refOk p s (.inl j)
  swap
  · exact Eventually.of_forall fun h hi hj => absurd ⟨hi, hj⟩ hok
  obtain ⟨c,z,δ,η,ε⟩ := i
  obtain ⟨c',z',δ',η',ε'⟩ := j
  obtain ⟨⟨-, -, h1, h2, h3, hzV, hU⟩, ⟨-, -, h1', h2', h3', hzV', hU'⟩⟩ := hok
  have hstrip : ∀ (c : ℂ) (r : ℝ), onSphere (win (Metric.ball c r)) ⊆ I.strip → ball c r ⊆ I.openStrip := by
    intro c r h x hx
    obtain ⟨y, hy, e⟩ := h ⟨x, by rwa [Lib.N79_1.points_disc], rfl⟩
    have : y = x := OnePoint.coe_injective e
    exact this ▸ hy
  have hs := hstrip _ _ hU
  have hs' := hstrip _ _ hU'
  rw [Lib.N79_1.points_disc] at hzV hzV'
  have r1 : (δ : ℝ) < η := by exact_mod_cast h1
  have r2 : (η : ℝ) < ε := by exact_mod_cast h2
  have r1' : (δ' : ℝ) < η' := by exact_mod_cast h1'
  have r2' : (η' : ℝ) < ε' := by exact_mod_cast h2'
  have hspec : ∀ (c z : ℂ) (d e ε : ℝ), z ∈ ball c d → d < e → e < ε →
      Reads p.q (win (ball c d)) (win (ball c e)) (win (ball c ε)) z
        (Classical.epsilon (RayVersion p (win (ball c d)) (win (ball c e)) (win (ball c ε)) z)) := by
    intro c z d e ε hz h1 h2
    obtain ⟨F, hFm, -, hFa⟩ := Lib.N79_1.ray_member_of_planeGraph p.q hp.1 hG c z hz h1 h2
    exact Classical.epsilon_spec (p := RayVersion p (win (ball c d)) (win (ball c e)) (win (ball c ε)) z) ⟨F, hFm, hFa⟩
  have hii : ∀ (c : ℂ) (r : ℝ), ball c r ⊆ I.openStrip → 2*r < π → InjOn (localCoord (I.logPoint ∘ value)) (ball c r) := by
    intro c r hsub hr x hx y hy he
    refine hI.inj x (hsub hx) y (hsub hy) he ?_
    have h4 := (Complex.abs_im_le_norm (x - y)).trans_lt
      (show ‖x - y‖ < 2*r by
        rw [← dist_eq_norm, two_mul]
        exact (dist_triangle_right x y c).trans_lt (add_lt_add (mem_ball.1 hx) (mem_ball.1 hy)))
    rw [Complex.sub_im] at h4
    unfold fullTurn
    linarith [Real.pi_pos]
  have hunion : (closedBall c (δ : ℝ) ∩ closedBall c' (δ' : ℝ)).Nonempty →
      InjOn (localCoord (I.logPoint ∘ value)) (ball c (ε : ℝ) ∪ ball c' (ε' : ℝ)) := by
    rintro ⟨w, hw, hw'⟩ x hx y hy he
    have hsub : ball c (ε : ℝ) ∪ ball c' (ε' : ℝ) ⊆ I.openStrip := union_subset hs hs'
    refine hI.inj x (hsub hx) y (hsub hy) he ?_
    have hcc : dist c c' ≤ δ + δ' := (dist_triangle_left c c' w).trans (add_le_add hw hw')
    have key : ∀ v ∈ ball c (ε : ℝ) ∪ ball c' (ε' : ℝ), ∀ v' ∈ ball c (ε : ℝ) ∪ ball c' (ε' : ℝ),
        dist v v' < fullTurn := by
      intro v hv v' hv'
      have e0 : (0 : ℝ) < ε := dist_nonneg.trans_lt ((mem_ball.1 hzV).trans (r1.trans r2))
      have e0' : (0 : ℝ) < ε' := dist_nonneg.trans_lt ((mem_ball.1 hzV').trans (r1'.trans r2'))
      unfold fullTurn
      have hcross : ∀ a ∈ ball c (ε : ℝ), ∀ b ∈ ball c' (ε' : ℝ), dist a b < 2*π := by
        intro a ha b hb
        have := dist_triangle4 a c c' b
        rw [dist_comm c' b] at this
        linarith [mem_ball.1 ha, mem_ball.1 hb, Real.pi_pos]
      rcases hv with hv | hv <;> rcases hv' with hv' | hv'
      · linarith [dist_triangle_right v v' c, mem_ball.1 hv, mem_ball.1 hv', Real.pi_pos]
      · exact hcross _ hv _ hv'
      · rw [dist_comm]; exact hcross _ hv' _ hv
      · linarith [dist_triangle_right v v' c', mem_ball.1 hv, mem_ball.1 hv', Real.pi_pos]
    have h4 := (Complex.abs_im_le_norm (x - y)).trans_lt (show ‖x - y‖ < fullTurn by
      rw [← dist_eq_norm]; exact key x hx y hy)
    rwa [Complex.sub_im] at h4
  have main := ae_noBranch_annulus (q := p.q) (a := c) (z := z) (d := δ) (e := η) (ε := ε) (a' := c') (z' := z')
    (d' := δ') (e' := η') (ε' := ε') hp.1 (pathAngle p s*chi p.q) (N := I.window) (m := I.physicalMean p)
    (φ := localCoord (I.logPoint ∘ value)) (β := fun w => -γ p*(I.diskLift w).im - chi p.q*I.diskTurn w)
    hI.admissible hI.mean hzV r1 r2 hzV' r1' r2' (hI.diff.mono hs) (hI.diff.mono hs')
    (hii _ _ hs h3) (hii _ _ hs' h3') hunion (hI.maps.mono_left hs) (hI.maps.mono_left hs')
    (fun x hx => hI.angle x (hs hx)) (fun x hx => hI.angle x (hs' hx))
    (hspec c z δ η ε hzV r1 r2) (hspec c' z' δ' η' ε' hzV' r1' r2')
  filter_upwards [main] with h hh _ _ u v u' v' hu huv hv hu' huv' hv' hS hS'
  exact hh u v u' v' hu huv hv hu' huv' hv' hS hS'


end AnnularCut
end IGBlueprint
end Nc_RaysRoot
end
