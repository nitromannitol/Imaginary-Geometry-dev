import IGBlueprint.Lib.N80_5FinApfDet
import IGBlueprint.Lib.N80_5FinGltBnk
import IGBlueprint.Lib.N80_5FinClk
import IGBlueprint.Lib.N80_5FinJnDrf2
import IGBlueprint.Lib.N80_5FinGan
import IGBlueprint.Lib.N22_1FinCode

/-!
# Node 80.5: `LevelApproachF`

`Fib.grown`: almost surely every level cut is grown in one step from each listed cut with a larger index.
`liftRead`: on a fibre, the ray with the right lift is known, up to a level, from the level cut.
`levelApproachF`: the piece `LevelApproachF` for a tail coupled entrance law (`levelApproachF_of`: from `BankTurn`; the bank lemma is proved in `N80_5FinBnk`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N80_5FinApf

open IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5 IGBlueprint.Lib.N80_5FinFix IGBlueprint.Lib.N80_5FinGlt
open IGBlueprint.Lib.N80_5FinApp (RayAt rayAt_cont LiftRead Clock approach_fibre level_pos)
open IGBlueprint.Lib.N80_5FinStb (Fib Cut ae_mix lift grows79 meas_cut)
open IGBlueprint.Lib.N20_0 (planeCont planeContinuous measurable_planeContinuous planeContinuous_cont)
open IGBlueprint.Lib.N22_1Fin (RayPath rayCode rayDecode measurable_rayCode measurable_rayDecode rayDecode_rayCode)

variable {p : PairParameters} {M : OuterObservation} {s : ℕ → ℝ} {P : Measure (markedHistory M)}

theorem growthAnalytic : Piece.GrowthAnalytic := QMeas.growthAnalytic

theorem null_joint (Q : Measure (AnnularCut × AnnularCut)) (hQ : IsFiniteMeasure Q) (M : OuterObservation)
    (h : ∀ᵐ z ∂Q, z.1.marked ∧ z.1.outer = M) : NullMeasurableSet {z : AnnularCut × AnnularCut | Piece.Grown z.1 z.2} Q :=
  Piece.growthRelNull_of growthAnalytic Q hQ M h

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem null_pull {f : Ω → AnnularCut × AnnularCut} (hm : Measurable f) {R : AnnularCut → AnnularCut → Prop}
    (h2 : NullMeasurableSet {z : AnnularCut × AnnularCut | R z.1 z.2} (P.map f)) : NullMeasurableSet {x | R (f x).1 (f x).2} P :=
  h2.preimage (hm.quasiMeasurePreserving P)

theorem ae_pair {I K : Ω → AnnularCut} (hI : Measurable I) (hK : Measurable K) {R : AnnularCut → Prop} (hg : ∀ᵐ J ∂P.map I, R J) :
    ∀ᵐ z ∂P.map (fun x => (I x, K x)), R z.1 := by
  have h1 : ∀ᵐ I ∂(P.map fun x => (I x, K x)).map Prod.fst, R I := by
    rw [Measure.map_map measurable_fst (hI.prodMk hK)]
    exact hg
  exact ae_of_ae_map measurable_fst.aemeasurable h1

/-- Whether one random cut is grown from another is measurable, up to null sets. -/
theorem grown_null [IsFiniteMeasure P] {I K : Ω → AnnularCut} (hI : Measurable I) (hK : Measurable K)
    (hg : ∀ᵐ J ∂P.map I, J.marked ∧ J.outer = M) : NullMeasurableSet {x | Piece.Grown (I x) (K x)} P :=
  null_pull (f := fun x => (I x, K x)) (hI.prodMk hK) (R := Piece.Grown)
    (null_joint _ inferInstance M (ae_pair hI hK (R := fun J => J.marked ∧ J.outer = M) hg))

end

/-- **A level cut is grown from its listed cut.** -/
theorem grown_one (F : Fib p M s P) (hp : p.good) (h79 : N79_1) {n : ℕ} {r : ℝ} (hr : r ∈ Ioo 0 (s n)) {K : markedHistory M → AnnularCut}
    (hK : Cut p M P n r K) : ∀ᵐ x ∂P, Piece.Grown (x.1 n) (K x) := by
  have := F.prob
  have := F.nonempty
  obtain ⟨κ, hκ, hl⟩ := F.field n
  have hnull := grown_null (meas_cut n) hK.meas ((F.law n).mono fun J hJ => ⟨hJ.1.1, hJ.2.1⟩)
  refine ae_mix hκ hnull ?_
  have hin : ∀ᵐ J ∂P.map (fun x => x.1 n), ∀ᵐ h ∂J.gaussian p, J.grownIn p h r (J.unselectedGrowth p r h) :=
    (F.law n).mono fun J hJ => (grows79 hp h79 hJ.1 r (hJ.2.2.1 ▸ hr)).2.1
  filter_upwards [hK.eq κ hκ hl, Root79Transport.fiber_given hκ,
    lift (R := fun J h => J.grownIn p h r (J.unselectedGrowth p r h)) hl hin] with J h2 h3 h4
  filter_upwards [h2, h3, h4] with x h2 h3 ⟨A, hA, hc⟩
  rw [h2, h3]
  refine ⟨A, ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩, ?_⟩
  rw [hc.2.2.1]; exact hc

/-- **A level cut is grown from each listed cut with a larger index.** -/
theorem grown_all (F : Fib p M s P) (hp : p.good) (h79 : N79_1) (hV : GrowthVersion p) {K : LevelIndex s → markedHistory M → AnnularCut}
    (hK : ∀ i, IsLevelCut p s P i (K i)) : ∀ᵐ x ∂P, ∀ (i : LevelIndex s) (m : ℕ), i.1.1 ≤ m → Piece.Grown (x.1 m) (K i x) := by
  have := F.prob
  have hs : ∀ n, 0 < s n := by
    obtain ⟨x, hx⟩ := F.good.exists
    exact fun n => (hx n).2.2.1 ▸ (hx n).1.1.2.2.2.1
  have hc : ∀ i, Cut p M P i.1.1 (i.1.2 : ℝ) (K i) := fun i => ⟨(hK i).1, (hK i).2.2⟩
  have a2 : ∀ᵐ x ∂P, ∀ i, Piece.Grown (x.1 i.1.1) (K i x) := ae_all_iff.2 fun i => grown_one F hp h79 i.2 (hc i)
  have a4 : ∀ᵐ x ∂P, ∀ i j : LevelIndex s, j.1.1 = i.1.1 + 1 → j.1.2 = i.1.2 → K j x = K i x :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => eventually_imp_distrib_left.2 fun h => eventually_imp_distrib_left.2 fun h' => by
      have h1 := hc j
      rw [h, h'] at h1
      exact F.next_eq hp h79 hV hs i.2 (hc i) h1
  filter_upwards [a2, a4] with x h2 h4 i m him
  have up : ∀ (k : ℕ) (h : (i.1.2 : ℝ) < s (i.1.1 + k)), K ⟨(i.1.1 + k, i.1.2), i.2.1, h⟩ x = K i x := by
    intro k
    induction k with
    | zero => exact fun h => rfl
    | succ k ih =>
      intro h
      have h' : (i.1.2 : ℝ) < s (i.1.1 + k) := i.2.2.trans_le (F.mono.monotone (Nat.le_add_right _ _))
      exact (h4 ⟨(i.1.1 + k, i.1.2), i.2.1, h'⟩ ⟨(i.1.1 + (k + 1), i.1.2), i.2.1, h⟩ rfl rfl).trans (ih h')
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le him
  have h : (i.1.2 : ℝ) < s (i.1.1 + k) := i.2.2.trans_le (F.mono.monotone (Nat.le_add_right _ _))
  rw [← up k h]
  exact h2 ⟨(i.1.1 + k, i.1.2), i.2.1, h⟩

/-- **The ray up to a level is known from the level cut**, for the right lift. -/
theorem liftRead (F : Fib p M s P) (hU : ∀ᵐ x ∂P, (⋃ n, (x.1 n).region) = M.region \ {pt 0}) (hp : p.good) (h79 : N79_1)
    (hN : QMeas.Nested p) (hD : QMeas.DrivenLines p) (hG : GrowthVersion p) (hB : BankTurn p) {V : Window} (hV : (0 : ℂ) ∈ points V)
    {a : markedHistory M → PlaneRay} (ha : AEMeasurable a P) (hax : ∀ᵐ x ∂P, RayAt V (x.1 0).time ((x.1 0).geometricRay) (a x)) {c : ℝ}
    (hR : RightLift p P c a) : LiftRead p s P a := by
  intro K hK i
  have := F.prob
  have hH : ∀ᵐ x ∂P, Hist p M s K V c (a x) x := by
    filter_upwards [F.stubs hp h79 hN hD hG hK, hax, F.good, grown_all F hp h79 hG hK, (N80_5FinClk.clock F hU hp h79 hN hD hG K hK).2, hR]
      with x h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, fun n => ⟨(h3 n).1.1, (h3 n).1.2.1⟩, h4, h5.2.2.1, h6⟩
  let ψ : AnnularCut → RayPath := fun J =>
    if hJ : ∃ y, Hist p M s K V c (a y) y ∧ K i y = J then rayCode ((a hJ.choose).absolute J.time) else default
  let φ : markedHistory M → RayPath := fun x => rayCode ((planeContinuous (ha.mk a x)).absolute (K i x).time)
  have hφ : Measurable φ := measurable_rayCode.comp (N22_1.measurable_absolute_cont (measurable_planeContinuous.comp ha.measurable_mk)
    (fun x => planeContinuous_cont _) (N80_5FinClk.measurable_time.comp (hK i).1))
  have hφa : ∀ᵐ x ∂P, φ x = rayCode ((a x).absolute (K i x).time) := by
    filter_upwards [ha.ae_eq_mk, hax] with x h1 h2
    show rayCode ((planeContinuous (ha.mk a x)).absolute _) = _
    rw [← h1, show planeContinuous (a x) = a x from ite_eq_left (rayAt_cont (p.seed c) h2)]
  have h1 : ∀ᵐ x ∂P, φ x = ψ (K i x) := by
    filter_upwards [hφa, hH] with x hx hx'
    have hJ : ∃ y, Hist p M s K V c (a y) y ∧ K i y = K i x := ⟨x, hx', rfl⟩
    rw [hx]
    show _ = dite _ _ _
    rw [dite_eq_left hJ, det hp hB hV hx' hJ.choose_spec.1 hJ.choose_spec.2.symm]
  obtain ⟨g, hg, -, h2⟩ := AeFactor.ae_factor (P := P) (hK i).1 (φ := φ) (ψ := ψ) hφ h1
  refine ⟨fun J => rayDecode (g J), measurable_rayDecode.comp hg, ?_⟩
  filter_upwards [h2, hφa, hax] with x h2 h3 h4
  have h5 := rayAt_cont (p.seed c) h4
  have h6 : (a x).absolute (K i x).time ∈ N22_1Fin.Good := N22_1Fin.good_absolute ⟨h5.1.1, h5.1.2, h5.2⟩ _
  rw [← h2, h3, rayDecode_rayCode h6]

/-- **`LevelApproachF`** for a tail coupled entrance law, from the bank lemma with its integer. -/
theorem levelApproachF_of (p : PairParameters) (hp : p.good) (h79 : N79_1) (hN : QMeas.Nested p) (hD : QMeas.DrivenLines p)
    (hG : GrowthVersion p) (hB : BankTurn p) : LevelApproachF p (TailCoupled p) := by
  intro M _ hMm s μ hsel R hR ζ _ L _ hRL hfib hT
  filter_upwards [N80_5FinClk.fibres hMm hsel hR L hRL hfib hT] with c hc
  intro _ V a hV ha hax hlift m H _ hH _ _ τ hτ
  exact approach_fibre p (level_pos hsel) hsel.2.1 hV.1 ha hax hH hτ (N80_5FinClk.clock hc.1 hc.2 hp h79 hN hD hG)
    (liftRead hc.1 hc.2 hp h79 hN hD hG hB hV.1 ha hax hlift)

/-- **The piece `LevelApproachF`** for a tail coupled entrance law. -/
theorem levelApproachF (p : PairParameters) (hp : p.good) (h79 : N79_1) (hN : QMeas.Nested p) (hD : QMeas.DrivenLines p)
    (hG : GrowthVersion p) : LevelApproachF p (TailCoupled p) :=
  levelApproachF_of p hp h79 hN hD hG (bankTurn hp)

end IGBlueprint.Lib.N80_5FinApf
