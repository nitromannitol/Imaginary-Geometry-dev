import IGBlueprint.Lib.N14_1FinTrcBweDefs
import IGBlueprint.Lib.N14_1FinTrcFwdAsm
import IGBlueprint.Lib.N14_1FinTrcRedCBase

/-!
# Node 11.4 for models without returns: the assembly of the backward comparison

`bwd_of_ends_parts`: the step `Bwd k w` from the parts of `N14_1FinTrcBweDefs.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-! ### Tests -/

/-- A test with a valid box and open regions. -/
structure Tst.ok (T : Tst) : Prop where
  box : T.E.valid
  opU : IsOpen T.U
  opR : IsOpen T.R

theorem Tst.ok.meas {T : Tst} (h : T.ok) : MeasurableSet {X : Curve | T.good X} :=
  (measurableSet_pass h.box h.opU).inter (((N11_3Fin.meas_fromW h.box).comp (measurable_fromV h.box)) (measurableSet_in h.opR))

theorem lftT_ok {a θ σ : ℝ} {Γ : Curve} {G : EndBox} (h : Fits a θ G Γ) : (lftT a σ Γ G).ok :=
  ⟨h.valid, isOpen_lextS σ a Γ G, isOpen_lrec σ a Γ G⟩

theorem rayT_ok (a : ℝ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 8) : (rayT a θ).ok :=
  ⟨rayBox_valid h0 h1, isOpen_rext a θ, isOpen_rrec a θ⟩

/-- The law of the cut on the test at one end, read in the picture. -/
theorem law_cutT {μ : Measure Curve} {T : Tst} (hT : T.ok) (n : ℕ) (e : End) {A : Set Curve} (hA : MeasurableSet A) :
    (μ.restrict {x | T.good (cen n e x)}).map (cut n T.E e) A =
      μ.map (cen n e) {c | T.good c ∧ T.E.fromV c ∈ unc n e ⁻¹' A} := by
  have m1 : MeasurableSet {c : Curve | T.good c ∧ T.E.fromV c ∈ unc n e ⁻¹' A} :=
    hT.meas.inter (measurable_fromV hT.box (measurable_unc n e hA))
  rw [Measure.map_apply (measurable_cut n hT.box e) hA, Measure.restrict_apply (measurable_cut n hT.box e hA),
    Measure.map_apply (measurable_cen n e) m1]
  congr 1
  ext y
  exact and_comm

/-- Reversal of an event of the test. -/
theorem law_revT {μ : Measure Curve} {T : Tst} (hT : T.ok) {A : Set Curve} (hA : MeasurableSet A) :
    μ.map Curve.rev {c | T.good c.rev ∧ T.E.fromV c.rev ∈ A} = μ {c | T.good c ∧ T.E.fromV c ∈ A} := by
  have mr : Measurable (Curve.rev) := N12_1Fin.measurable_rev
  have m1 : MeasurableSet {c : Curve | T.good c.rev ∧ T.E.fromV c.rev ∈ A} :=
    mr (hT.meas.inter (measurable_fromV hT.box hA))
  rw [Measure.map_apply mr m1]
  congr 1
  ext c; simp only [mem_ofPred_eq, mem_preimage, N6_5Fin.rev_rev]

/-! ### One end at a time -/

/-- **The backward comparison at one end.** The two right curves differ only in the exterior part at the end `e`. -/
def BwdE (e : End) (k : ℝ) (w : Word) : Prop := Uni fun a θ γ G σ M n =>
  ∀ y ∈ RightT a θ n, ∀ y' ∈ RightT a θ n, Rgt y → Rgt y' → cut n (rayBox θ) e y = cut n (rayBox θ) e y' →
    ((lawL k w y).restrict (LeftE a σ γ G n e)).map (cut n (G e) e) ≤
      M • ((lawL k w y').restrict (LeftE a σ γ G n e)).map (cut n (G e) e)

theorem bwd_of_ends {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.legal) (h1 : SurgL) (h2 : GlueR) (h3 : ∀ e, BwdE e k w) :
    Bwd k w := by
  show Uni _
  have h := ((h3 .bottom).and (h3 .top)
    (fun _ _ _ _ _ _ _ _ hM h y hy z hz a b c => smul_up hM (h y hy z hz a b c))
    (fun _ _ _ _ _ _ _ _ hM h y hy z hz a b c => smul_up hM (h y hy z hz a b c))).and h1
    (fun _ _ _ _ _ _ _ _ hM h => ⟨fun y hy z hz a b c => smul_up hM (h.1 y hy z hz a b c),
      fun y hy z hz a b c => smul_up hM (h.2 y hy z hz a b c)⟩) (fun _ _ _ _ _ _ _ _ _ h => h)
  refine Uni.imp h fun a θ ha hθ hθ' γ hγ G hG σ M hσ hM => ?_
  obtain ⟨N, h2⟩ := h2 a θ ha hθ hθ'
  refine ⟨M * M, N, ENNReal.mul_ne_top hM hM, fun n hn h y hy y' hy' ly ly' e => ?_⟩
  obtain ⟨⟨hB, hT⟩, hs⟩ := h
  obtain ⟨u, hu, lu, e1, e2⟩ := h2 n hn y hy y' hy' ly ly' e
  have hv : ∀ e, (G e).valid := fun e => (hG e).valid
  have key : ∀ e, ∀ u v, Rgt u → Rgt v → ((lawL k w u).restrict (LeftE a σ γ G n e)).map (cut n (G e) e) ≤
      M • ((lawL k w v).restrict (LeftE a σ γ G n e)).map (cut n (G e) e) →
      ((lawL k w u).restrict (Short a σ γ G n)).map (reading n G) ≤
        M • ((lawL k w v).restrict (Short a σ γ G n)).map (reading n G) := by
    intro e u v lu lv h
    refine law_two_le (T' := LeftE a σ γ G n (oth e)) (c' := cut n (G (oth e)) (oth e)) (measurable_reading n hv)
      (measurable_cut n (hv e) e) (measurable_cut n (hv (oth e)) (oth e))
      (measurable_cen n (oth e) (lftT_ok (hG (oth e))).meas) ?_ ?_ h
    · filter_upwards [lawL_chord hk hw lu] with x hx using hs x hx.1.1 hx.1.2.1 e
    · filter_upwards [lawL_chord hk hw lv] with x hx using hs x hx.1.1 hx.1.2.1 e
  refine (key .bottom y u ly lu (hB y hy u hu ly lu e1.symm)).trans ?_
  have h2 := key .top u y' lu ly' (hT u hu y' hy' lu ly' e2)
  rw [← smul_smul]
  exact Measure.le_iff'.2 fun s => by
    rw [Measure.smul_apply, Measure.smul_apply]; exact mul_le_mul_right (Measure.le_iff'.1 h2 s) _

theorem CmpIn.mono {s : Side} {k : ℝ} {L : ℕ} {B r a : ℝ} {P Q : Tst} {V : Curve → Prop} {M M' : ℝ≥0∞} (hM : M ≤ M')
    (h : CmpIn s k L B r a P Q V M) : CmpIn s k L B r a P Q V M' := fun X Z d d' t h1 h2 hv A mA =>
  (h X Z d d' t h1 h2 hv A mA).trans (mul_le_mul_left hM _)

/-- **The upper end.** -/
theorem bwdE_top {k : ℝ} {w : Word} (h1 : EndB k) (h2 : PicR) (h3 : TurnTopS .left k w) : BwdE .top k w := by
  obtain ⟨L, B, r, hB, hr, h3⟩ := h3
  refine Uni.imp ((h1 L B r hB hr).uni .top) fun a θ ha hθ hθ' γ hγ G hG σ M hσ hM => ?_
  obtain ⟨N₁, h3⟩ := h3 a ha
  obtain ⟨N₂, h2⟩ := h2 a θ ha hθ hθ'
  refine ⟨M, N₁ + N₂, hM, fun n hn hE y hy z hz ly lz e => ?_⟩
  obtain ⟨d, d', c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := h3 n (by omega) y z ly lz
  have hT : (lftT a σ (turn .top (γ .top)) (G .top)).ok := lftT_ok (hG .top)
  have py := h2 n (by omega) y hy ly .top
  have pz := h2 n (by omega) z hz lz .top
  refine Measure.le_iff.2 fun A hA => ?_
  have hA' : MeasurableSet (unc n .top ⁻¹' A) := measurable_unc n .top hA
  have h := hE _ _ d d' ⟨py.1, pz.1, py.2, pz.2, fromV_of_cut e, c1, c2, c3, c4, c5, c6, c7⟩ c8 c9 trivial _ hA'
  have key : ∀ (v : Curve) (f : ChordData), (lawL k w v).map (fun y => (cen n .top y).rev) = f.law k →
      ((lawL k w v).restrict (LeftE a σ γ G n .top)).map (cut n (G .top) .top) A =
        f.law k {c | (lftT a σ (turn .top (γ .top)) (G .top)).good c.rev ∧ (G .top).fromV c.rev ∈ unc n .top ⁻¹' A} := by
    intro v f hf
    have e1 : (lawL k w v).map (fun y => (cen n .top y).rev) = ((lawL k w v).map (cen n .top)).map Curve.rev :=
      (Measure.map_map N12_1Fin.measurable_rev (measurable_cen n .top)).symm
    rw [← hf, e1]
    exact (law_cutT hT n .top hA).trans (law_revT hT hA').symm
  rw [Measure.smul_apply, smul_eq_mul, key y d c10, key z d' c11]
  exact h

/-- The statements of `EndB` and `TrfB` together. -/
def BotS (s : Side) (k : ℝ) (L : ℕ) (B r a : ℝ) (P Q : Tst) (V : Curve → Prop) (M : ℝ≥0∞) : Prop := ∀ X Z d d' b b' i i',
  TwoS (OutS s) s P a L B X Z d d' → TwoS (OutS s) s P a L B X Z b b' → TwoS (InS s) s P a L B X Z i i' →
  d.f = b.f → d'.f = b'.f → d.w.cum s 0 = b.w.cum s 0 → (∀ m ∈ b.w.atSide s, m.1 = 0) → (∀ m ∈ b'.w.atSide s, m.1 = 0) →
  i.w.total s.opp = r → i'.w.total s.opp = r → (b.law k).map Curve.rev = i.law k → (b'.law k).map Curve.rev = i'.law k →
  V Z → ∀ A, MeasurableSet A → d.law k {c | Q.good c ∧ Q.E.fromV c ∈ A} ≤ M * d'.law k {c | Q.good c ∧ Q.E.fromV c ∈ A}

theorem botS_of {s : Side} {k : ℝ} {L : ℕ} {B r a : ℝ} {P Q : Tst} (hQ : Q.ok) {V : Curve → Prop} {M₀ M : ℝ≥0∞}
    (h1 : CmpIn s k L B r a P Q V M₀) (h2 : CmpTrf s k L B a P Q V M₀ M) : BotS s k L B r a P Q V M := by
  intro X Z d d' b b' i i' t1 t2 t3 c1 c2 c3 c4 c5 c6 c7 c8 c9 hv
  refine h2 X Z d d' b b' t1 t2 c1 c2 c3 c4 c5 hv fun A hA => ?_
  have h := h1 X Z i i' t3 c6 c7 hv A hA
  rw [← c8, ← c9] at h
  exact (law_revT hQ hA).symm.le.trans (h.trans_eq (congrArg _ (law_revT hQ hA)))

theorem botB {k : ℝ} {L : ℕ} {B r : ℝ} (hB : 0 < B) (hr : -2 < r) (h1 : EndB k) (h4 : TrfB k) :
    UniP fun a θ Γ G σ M => BotS .left k L B r a (rayT a θ) (lftT a σ Γ G) (fun _ => True) M := by
  obtain ⟨a₁, b1, h1⟩ := h1 L B r hB hr
  obtain ⟨a₂, -, h4⟩ := h4 L B hB
  refine ⟨max a₁ a₂, b1.trans (le_max_left _ _), fun a ha θ hθ hθ' e γ hγ G hG => ?_⟩
  obtain ⟨s₁, hs1, h1⟩ := h1 a ((le_max_left _ _).trans ha) θ hθ hθ' e γ hγ G hG
  obtain ⟨s₂, hs2, h4⟩ := h4 a ((le_max_right _ _).trans ha) θ hθ hθ' e γ hγ G hG
  refine ⟨min s₁ s₂, lt_min hs1 hs2, fun σ hσ hσ' => ?_⟩
  obtain ⟨M₀, hM0, h1⟩ := h1 σ hσ (hσ'.trans (min_le_left _ _))
  obtain ⟨M, hM, h4⟩ := h4 σ hσ (hσ'.trans (min_le_right _ _)) M₀ hM0
  exact ⟨M, hM, botS_of (lftT_ok hG) h1 h4⟩

/-- **The lower end.** -/
theorem bwdE_bottom {k : ℝ} {w : Word} (h1 : EndB k) (h2 : PicR) (h3 : TurnBotS .left k w) (h4 : TrfB k) : BwdE .bottom k w := by
  obtain ⟨L, B, r, hB, hr, h3⟩ := h3
  refine Uni.imp ((botB (L := L) hB hr h1 h4).uni .bottom) fun a θ ha hθ hθ' γ hγ G hG σ M hσ hM => ?_
  obtain ⟨N₁, h3⟩ := h3 a ha
  obtain ⟨N₂, h2⟩ := h2 a θ ha hθ hθ'
  refine ⟨M, N₁ + N₂, hM, fun n hn hE y hy z hz ly lz e => ?_⟩
  obtain ⟨d, d', b, b', i, i', o1, o2, o3, o4, o5, o6, q, s1, s2, s3, f1, f2, u1, u2, u3, v1, v2, l1, l2, l3, l4⟩ :=
    h3 n (by omega) y z ly lz
  have e' := fromV_of_cut e
  have hT : (lftT a σ (turn .bottom (γ .bottom)) (G .bottom)).ok := lftT_ok (hG .bottom)
  have py := h2 n (by omega) y hy ly .bottom
  have pz := h2 n (by omega) z hz lz .bottom
  refine Measure.le_iff.2 fun A hA => ?_
  have hA' : MeasurableSet (unc n .bottom ⁻¹' A) := measurable_unc n .bottom hA
  have key : ∀ (v : Curve) (f : ChordData), (lawL k w v).map (cen n .bottom) = f.law k →
      ((lawL k w v).restrict (LeftE a σ γ G n .bottom)).map (cut n (G .bottom) .bottom) A =
        f.law k {c | (lftT a σ (turn .bottom (γ .bottom)) (G .bottom)).good c ∧ (G .bottom).fromV c ∈ unc n .bottom ⁻¹' A} := by
    intro v f hf
    rw [← hf]
    exact law_cutT hT n .bottom hA
  rw [Measure.smul_apply, smul_eq_mul, key y d l1, key z d' l2]
  exact hE _ _ d d' b b' i i'
    ⟨py.1, pz.1, py.2, pz.2, e', o1, o2, (q d (by simp)).1, (q d' (by simp)).1, (q d (by simp)).2, (q d' (by simp)).2, s1⟩
    ⟨py.1, pz.1, py.2, pz.2, e', o3, o4, (q b (by simp)).1, (q b' (by simp)).1, (q b (by simp)).2, (q b' (by simp)).2, s2⟩
    ⟨py.1, pz.1, py.2, pz.2, e', o5, o6, (q i (by simp)).1, (q i' (by simp)).1, (q i (by simp)).2, (q i' (by simp)).2, s3⟩
    f1 f2 u1 u2 u3 v1 v2 l3 l4 trivial _ hA'

/-- **The backward comparison from its parts.** -/
theorem bwd_of_ends_parts {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.legal) (h1 : SurgL) (h2 : GlueR) (h3 : PicR)
    (h4 : TurnTopS .left k w) (h5 : TurnBotS .left k w) (h6 : EndB k) (h7 : TrfB k) : Bwd k w :=
  bwd_of_ends hk hw h1 h2 fun e => match e with
    | .bottom => bwdE_bottom h6 h3 h5 h7
    | .top => bwdE_top h6 h3 h4

end IGBlueprint.Lib.N14_1FinTrc
