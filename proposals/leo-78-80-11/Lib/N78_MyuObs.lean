import IGBlueprint.Lib.N78_MyuMea
import IGBlueprint.Lib.N78_Mxy
import IGBlueprint.Lib.N78_MufFib
import IGBlueprint.Lib.N77_5Tips

/-!
# Node 78.1, `cx_mass`: `ObsStepJ`

On a witness whose seed line goes along the boundary line from its first point on it, the observation is a Borel function of the three lines. `ae_held`: for almost every pair the held path has
all its lenses and the moving path crosses them. `obs_eq`: the observation of a witness is `movF`, `helF` of the three lines with the decoration. **`obsStepJ : ObsStepJ`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N78_Myu
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy
open IGBlueprint.Lib.N78_Muf (Whole Moves)

attribute [-instance] IGBlueprint.curveTopology

/-- The order of the lifts gives all conditions on the moving path. (`N78_Mxh.moves_of`.) -/
theorem moves_of {A B : Curve} (h : orderedLifts (heldLift A) (relativeLift (heldLift A) B) (A, B)) : Moves A B := by
  obtain ⟨-, -, hp⟩ := N77_5Second.triple_of h
  exact ⟨h, fun l hl => hp.2.2.2.2.2.1 l hl.1, fun l i hl hi e => (hp.2.2.2.2.2.2 l i hl.1 hi.1 e).2⟩

theorem ae_held {p : PairParameters} {P : Measure DirectedPair} (hP : OrderedResampling p P) (j : Bool) :
    ∀ᵐ x ∂P, Whole (pr x j) ∧ Moves (pr x j) (pr x (!j)) := by
  have hw : ∀ {q : PairParameters} {F G : DirectedPair → Curve}, Measurable F → Conditional P F G (pairComponents q) → ∀ᵐ x ∂P, Whole (F x) := by
    intro q F G hF h
    obtain ⟨K, -, h⟩ := h
    exact (ae_of_ae_map hF.aemeasurable h).mono fun x hx => N78_Muf.whole_of hx
  have h1 : ∀ᵐ x ∂P, Whole (pr x j) := by
    cases j
    exacts [hw measurable_fst hP.2.2.1, hw measurable_snd hP.2.2.2]
  filter_upwards [h1, N77_1Fin.lifts_ordered p P hP] with x a1 a2
  refine ⟨a1, ?_⟩
  cases j
  · exact moves_of a2
  · exact moves_of (N77_5FinFst.ord_lifts (X := x.1) (Y := x.2) ((N77_1Fin.ordered_iff _).2 ⟨_, _, a2⟩))

/-- The observation with the lines `m`. -/
def withLines (e : Exp) (δ : Decor) (m : DirectedPair) : OuterObservation :=
  ⟨m, (δ e m).1, (δ e m).2.1, (δ e m).2.2, e.seed, fun j => (e.seed j, e.radius j)⟩

theorem withLines_meas (e : Exp) {δ : Decor} (hδ : ∀ e, Measurable (δ e)) : Measurable (withLines e δ) := by
  have hd := hδ e
  exact measurable_comap_iff.2 (measurable_id.prodMk (hd.fst.prodMk (hd.snd.fst.prodMk (hd.snd.snd.prodMk (measurable_const.prodMk measurable_const)))))

theorem obs_lines (e : Exp) (δ : Decor) (x : DirectedPair) (γ : Ray × Ray) (j : Bool) :
    obs e δ x γ = withLines e δ (N78_Mof.mk j (line e x γ j, line e x γ (!j))) := by
  cases j <;> rfl

theorem gap_of {q : Curve} {z : ℂ} (h : Holds q z) : gapLensProp (heldLift q) (liftSeed (heldLift q) z) (lensAtSeed q z) :=
  Classical.epsilon_spec (Classical.epsilon_spec h).2

variable {p : PairParameters} {u D : ℝ} {δ : Decor} {e : Exp} {j : Bool} {G : Set (DirectedPair × (Ray × Ray))} {x : DirectedPair} {Cn : HField → Curve}

/-- The set of the pairs which are ordered from the held path. -/
def Ord (j : Bool) : Set (DirectedPair × (Ray × Ray)) := {y | Moves (pr y.1 j) (pr y.1 (!j))}

/-- **The two observed lines of a witness.** -/
theorem lines_eq (hW : Whole (pr x j)) (hM : Moves (pr x j) (pr x (!j))) (hs : SameLens e j (pr x j)) :
    ∃ T : Curve, ∀ h x' γ, Witness p e δ u D j (Ord j) x h x' γ → Ln (zM e j x) (seedCurve p.q (movingWord p j) (zM e j x) 0 h) →
      Ln (zH e j x) (seedCurve p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h) →
      (lineAt p j h).Simple → (lineAt p j h).run 1 = pole → (lineAt p j h).trace ⊆ closure half → JoinedAt p e j x h →
      AgreeToBank (afterEnd (lineAt p j h) (seedCurve p.q (movingWord p j) (zM e j x) 0 h)) (Cn h) (seedCurve p.q (movingWord p j) (zM e j x) 0 h) →
      line e x' γ (!j) = movF (zM e j x) (lensM e j x) T (threeAt p e j x Cn h) ∧
        line e x' γ j = helF (zH e j x) (lensAtSeed (pr x j) (e.seed j)) (pr x j) (threeAt p e j x Cn h) := by
  have gm := gap_of hs.1
  have gh := gap_of hs.2.1
  have hlk : ContinuousOn (look (lensM e j x)) (closure half) := look_cont hM.lifts.1.1 gm.1
  obtain ⟨T, hT⟩ := path_out hW hM gm.1 gm.2.1
  refine ⟨T, fun h x' γ ⟨w1, w2, w3, w4, w5, w6, w7⟩ hLm hLh hX hX1 hXs hJ hC => ?_⟩
  have hB : Base e x' γ := w2.1
  have hM' : Moves (pr x j) (pr x' (!j)) := w3 ▸ (show Moves (pr x' j) (pr x' (!j)) from w1)
  obtain ⟨r, s, hr, hrs, hs1, hchord, htail⟩ := hT _ hM' w4
  rw [w5] at hchord
  constructor
  · have h1 := moving_line hB (!j) gm.1.1 hlk hLm hX hX1 hXs hJ hC w6 hr hrs hs1 hchord htail
    have h2 : ((seedCurve p.q (movingWord p j) (zM e j x) 0 h).join (Cn h)).trace ⊆ closure half := by
      obtain ⟨t, t', a0, a1, a2, a3⟩ := hJ
      have h3 : Cn h = (lineAt p j h).part t' 1 := joined_rest hX hX1 a0 a1 a2 a3 hC
      have h4 : (seedCurve p.q (movingWord p j) (zM e j x) 0 h).finish = (Cn h).start := by
        refine (ends_joined a3).2.trans ?_
        rw [h3]
        exact (N47_3Fin.run_part_zero _ _ _).symm
      refine (N7_4.trace_join_subset h4).trans ?_
      rw [h3]
      exact union_subset hLm.shut (part_sub hXs (a0.trans a1).le a2 le_rfl)
    rw [h1]
    unfold movF
    rw [show (Ray.limitPath hWin (zM e j x) (threeAt p e j x Cn h).1).join (threeAt p e j x Cn h).2.1 =
      (seedCurve p.q (movingWord p j) (zM e j x) 0 h).join (Cn h) from rfl, clip_eq h2]
  · have h1 : aux e x' γ j = (seedCurve p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h).map (atInfinity (lensAtSeed (pr x j) (e.seed j)).project) :=
      held_line hB j (a := heldLift (pr x j)) (b := relativeLift (heldLift (pr x j)) (pr x' (!j))) (by rw [w3]; exact hM'.lifts) gh.1 hLh w7
    unfold line arrive helF
    rw [show Ray.limitPath hWin (zH e j x) (threeAt p e j x Cn h).2.2 = seedCurve p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h from rfl,
      clip_eq hLh.shut, h1, w3]

/-- **The observation at one pair.** -/
theorem obs_pair (hp : p.good) (hδ : ∀ e, Measurable (δ e)) (hW : Whole (pr x j)) (hM : Moves (pr x j) (pr x (!j))) (hs : SameLens e j (pr x j)) :
    ObsClaimJ p u δ e D j (Ord j) x := by
  intro Cn hCn
  have := N7_1F.isProb_word p.q (movingWord p j)
  have zm : zM e j x ∈ H := point_mem hs.1
  have zh : zH e j x ∈ H := point_mem hs.2.1
  have gm := gap_of hs.1
  have gh := gap_of hs.2.1
  have hlk : ContinuousOn (look (lensM e j x)) (closure half) := look_cont hM.lifts.1.1 gm.1
  obtain ⟨-, hag, g, ⟨-, L', hL', he, -⟩, -⟩ := hCn
  have hK : AEMeasurable (three p j (e.side j) (zM e j x) (zH e j x) Cn) ((movingWord p j).field p.q) := ⟨L', hL', he.symm⟩
  obtain ⟨T, hT⟩ := lines_eq (p := p) (u := u) (D := D) (δ := δ) (Cn := Cn) hW hM hs
  obtain ⟨m1, m2⟩ := three_aem hp j (e.side j) zm zh hK
  have k1 := movF_aem hlk (T := T) m1
  have k2 := helF_aem (l := lensAtSeed (pr x j) (e.seed j)) gh.1.1.2.2.1 (F := pr x j) m2
  refine ⟨fun k => withLines e δ (N78_Mof.mk j (k2.mk _ k, k1.mk _ k)),
    (withLines_meas e hδ).comp ((N78_Mof.measurable_mk j).comp (k2.measurable_mk.prodMk k1.measurable_mk)), ?_⟩
  filter_upwards [hag, ae_ln (θ := 0) hp.1 zm, ae_ln (θ := turn p j (e.side j)) hp.1 zh, N78_Mom.ae_chordX hp.1 (N78_Mpk.moving_legal hp j),
    ae_of_ae_map hK k1.ae_eq_mk, ae_of_ae_map hK k2.ae_eq_mk] with h a1 a2 a3 a4 a5 a6 hJ x' γ hwit
  obtain ⟨b1, b2⟩ := hT h x' γ hwit a2 a3 a4.1 a4.2.1 a4.2.2 hJ (a1 (Joined.merged a4.1 hJ))
  rw [obs_lines e δ x' γ j, b1, b2]
  exact congrArg (withLines e δ) (congrArg (N78_Mof.mk j) (Prod.ext a6 a5))

/-- **`ObsStepJ`.** -/
theorem obsStepJ : ObsStepJ := by
  intro p P hp hP u hu δ hm hf ht e D j
  have h := ae_held hP j
  refine ⟨Ord j, fun S => ?_, h.mono fun x hx hs => obs_pair hp hm hx.1 hx.2 hs⟩
  rw [← S.law] at h
  exact (ae_of_ae_map S.hX h).mono fun ω a => a.2

end IGBlueprint.Lib.N78_Myu
