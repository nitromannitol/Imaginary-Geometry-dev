import IGBlueprint.Lib.N78_MufWrd
import DL78.PiecesChambers
import DL78.E4Good2
import IGBlueprint.Lib.N78_MpqTop
import IGBlueprint.Lib.N78_EdgeAngle

/- `cx_held`, proved by c1 (`team/c1` `cec080325`, `proposals/c1-cx/P148_cxHeld.lean`). The text is c1's; the one change, by w1,
is the first import: `DL78.CxWords` is replaced by `N78_MufWrd`, which declares the same words. -/

/-! # Node 78.1, `cross_exists`, one statement: `IGBlueprint.E3.cx_held`
Your statement, `cx_held`: for `ρs`-a.e. `w` the cut and the held crossing satisfy `CutHeld`, and the set `cxLands j w`
is Borel. It is about the data of a success only. Useful: `trial_test`, `cross_of_test` (gives `data.marked` and
`crossProp data full crossing`, hence `data.crossing crossing`), `held_facts` (how `separated` was obtained on success),
`chamber_geometry` (`#check`: chambers of a crossing on a marked separated cut; a terminal one among them),
`OuterObservation.matched` from `TrueData` and `Base`. Transfer: `ρs` is the image of `σ`, itself the image of `S.μ`
restricted to success. For the Borel set: `receive` is the part of the far edge where `edgeAngle (im) - turns` lies in an
open interval (`#print IGBlueprint.AnnularCut.edgeAngle`). -/

/-! ## The words (you cannot read the farm sources; `#print` and `#check` work on every name here)

Setting. `P` is a law of pairs of curves (`DirectedPair`) which has the resampling property `OrderedResampling p P`
(`P` is a probability, both curves are proper, and each curve given the other is the component law `pairComponents`,
whose crossing kernel is `AnnularCut.crossingKernel`, main, `S78AnnulusData.lean`).
An experiment `S : Source p J e` is a finite standard Borel measure space with a pair `S.X` of law `J = P`, two auxiliary
rays `S.Γ` and an independent uniform variable `S.U`. `S.trial δ u D ω : OuterTrial` is
`trialMap e δ u D (S.X ω) (S.Γ ω) (S.U ω)`, and `S.R δ u D := S.μ.map (S.trial δ u D)`. A trial has `test = true` exactly
when `Succeeds e δ u D x γ`, i.e. `Base e x γ` and `DeepCut u D (obs e δ x γ) x (cutLevel u D (obs e δ x γ))`
(theorem `trial_test`). On success the trial is `goodTrial`: `data` is the cut `cut (obs e δ x γ) x (u - level)` and
`crossing` is `Classical.epsilon (crossProp data x)` (theorems `PiecesChambers`: `cross_of_test`, `held_facts`).
`onSuccess R := R.restrict {x | x.test = true}`.
`δ : Decor` is the decoration of the outer datum; `TrueData p P δ` says that on `Base`, a.s., `δ.dec e` of the two lines
is `Datum.trueDec p e` of them.

For a colour `j` (`!j` is the other one; `pr x j` is the curve of colour `j` in a pair):
  `w = cxW j x = (x.data, pr x.crossing j)`   the cut and the HELD crossing;
  `cxC j x = pr x.crossing (!j)`              the MOVING crossing;
  `σ = onSuccess (S.R δ u D)`, `ρs = σ.map (cxW j)`;
  `cxLands j w = {B | B.finish ∈ w.1.receive (!j)}`   the moving curve ends on its receiver.
`w.1.disks w.2 (!j)` are the chambers between the held crossing and its turned copy (main). The TERMINAL chamber is the
one whose closure meets the far edge `w.1.oneEdge` (one set and one entry; `D.leave` is not determined).
  `TermDraw p j w (z, F)`: there are a terminal chamber `D` with `z = D.enter` and a word `v` with
      `w.1.terminalWord p (!j) w.2 D v`, and `F = (inChart D.chart (chordal p.q v)).map (fun B => B.through w.1.oneEdge)`,
      the flow line of that word in the chart of `D`, stopped at the far edge;
  `cxTerm p j w = Classical.epsilon (TermDraw p j w)`;
  `cxPref p j x = (cxC j x).through {(cxTerm p j (cxW j x)).1}`   the moving curve up to the entry of the terminal chamber;
  `cxRest p j x = (cxC j x).after (cxPref p j x)`;
  `cxPre p j σ = condDistrib (cxPref p j) (cxW j) σ`             the conditional law of the prefix given `w`;
  `cxDraw p j σ w = ((cxPre p j σ w).prod (cxTerm p j w).2).map (fun z => z.1.join z.2)`.
`CxHeldOK`, `CxTermOK`, `CxSplitOK` are the conclusions of `cx_held`, `cx_term`, `cx_split` (`#print` them).
`CutHeld p j w` = `w.1.marked ∧ w.1.separated ∧ w.1.outer.matched p ∧ (∃ B, w.1.crossing B ∧ pr B j = w.2) ∧
    ∃ D ∈ w.1.disks w.2 !j, (closure D.U ∩ w.1.oneEdge).Nonempty`.
`FlowPart I p A s ν` (`#print IGBlueprint.E3.FlowPart`) says of a law `ν` of the moving curve, `L = I.disks A s`,
`S = {D ∈ L | Disjoint (closure D.U) I.oneEdge}`: (1) there are fields `G D B` with the laws of the words `I.word p s A D`,
whose graph paths are the pieces `D.piece B`, independent over `D ∈ S`; (2) there are a terminal `D ∈ L` and a word `w`
with `I.terminalWord p s A D w` such that, with `F` as in `TermDraw`,
`Given ν (fun B => B.through {D.enter}) (fun B => B.after (B.through {D.enter})) (fun _ => F)` (main, `Laws.lean`: given
the part up to `D.enter`, the rest has law `F`); (3) a.s. the chambers of `S` are ordered by `prior`; (4) a.s.
`I.ordered` holds for the pair made of `A` and `B`.

`cross_exists` is assembled (file `DL78/CxRoot.lean`, compiled) from `cx_term`, `cx_split`, `cx_held`, `cx_flow`, `cx_rest`.
You prove ONE of them; do not prove the others, you may NOT use them unless your file states them.
If your statement is false as posed, stop and say why, with a counterexample or the missing premise. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

variable (p : PairParameters) (P : Measure DirectedPair)

/-- Two lifts of one point of the far edge do not lie in the two different receivers. -/
theorem cx_receive_deck (I : AnnularCut) (hI : I.marked) (j : Bool) (a : ℂ) (i : ℤ)
    (ha : pt a ∈ I.receive j) (hb : pt (IGBlueprint.deck i a) ∈ I.receive (!j)) : False := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hfits := hI.2.2.2.2.2.2.2.2
  have hζ : ∀ w ∈ I.openStrip, Complex.exp (I.diskLift w) = I.diskLog w :=
    (Classical.epsilon_spec (exists_strip_log I hm (diskLog_facts I hI).1
      (fun w hw => ((diskLog_facts I hI).2.1 w hw).2) hfits.1)).2.1
  obtain ⟨L, hL⟩ := exists_edge_limit I hI a.im
  obtain ⟨L', hL'⟩ := exists_edge_limit I hI (IGBlueprint.deck i a).im
  have n1 := edge_neBot I hm a.im
  have n2 := edge_neBot I hm (IGBlueprint.deck i a).im
  have e1 : I.edgeAngle a.im = L.im := by
    show (limUnder _ I.diskLift).im = _
    rw [hL.limUnder_eq]
  have e2 : I.edgeAngle (IGBlueprint.deck i a).im = L'.im := by
    show (limUnder _ I.diskLift).im = _
    rw [hL'.limUnder_eq]
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (fullTurn : ℂ) * (i : ℂ) * Complex.I := ⟨_, rfl⟩
  have cre : c.re = 0 := by simp [hc]
  have cim : c.im = fullTurn * i := by simp [hc]
  have dim : (IGBlueprint.deck i a).im = a.im + fullTurn * i := by simp [IGBlueprint.deck]
  have smem : ∀ v ∈ I.openStrip, v + c ∈ I.openStrip := by
    intro v hv
    show (v + c).re ∈ Set.Ioo 0 I.modulus
    rw [Complex.add_re, cre, add_zero]
    exact hv
  have shift : Tendsto (fun v => v + c) (𝓝[I.openStrip] ((I.modulus : ℂ) + a.im * Complex.I))
      (𝓝[I.openStrip] ((I.modulus : ℂ) + (IGBlueprint.deck i a).im * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun v hv => smem v hv⟩
    have e : (I.modulus : ℂ) + (IGBlueprint.deck i a).im * Complex.I =
        (I.modulus : ℂ) + a.im * Complex.I + c := by
      rw [dim, hc]; push_cast; ring
    rw [e]
    exact ((continuous_id.add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
  have hper : ∀ v, I.diskLog (v + c) = I.diskLog v := by
    intro v
    have e : Complex.exp (v + c - (I.modulus : ℂ)) = Complex.exp (v - (I.modulus : ℂ)) := by
      rw [show v + c - (I.modulus : ℂ) = (v - (I.modulus : ℂ)) + (i : ℂ) * (2 * Real.pi * Complex.I) by
        rw [hc]; unfold fullTurn; push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have e' : I.logPoint (v + c) = I.logPoint v := by
      unfold AnnularCut.logPoint
      rw [e]
    unfold AnnularCut.diskLog
    rw [e']
  have E : Complex.exp L' = Complex.exp L := by
    have t1 := (Complex.continuous_exp.tendsto L').comp (hL'.comp shift)
    have t2 := (Complex.continuous_exp.tendsto L).comp hL
    refine tendsto_nhds_unique (t1.congr' ?_) t2
    filter_upwards [self_mem_nhdsWithin] with v hv
    show Complex.exp (I.diskLift (v + c)) = Complex.exp (I.diskLift v)
    rw [hζ _ (smem v hv), hζ v hv, hper]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 E
  have turn : I.edgeAngle (IGBlueprint.deck i a).im = I.edgeAngle a.im + fullTurn * n := by
    rw [e1, e2, hn]
    simp [fullTurn]
    ring
  have h1 := ha.2
  have h2 := hb.2
  change I.edgeAngle a.im - fullTurn * ↑(I.outer.offsets j) ∈ I.outer.receivers j at h1
  change I.edgeAngle (IGBlueprint.deck i a).im - fullTurn * ↑(I.outer.offsets (!j))
    ∈ I.outer.receivers (!j) at h2
  have ce : cis (I.edgeAngle (IGBlueprint.deck i a).im - fullTurn * ↑(I.outer.offsets (!j)))
      = cis (I.edgeAngle a.im - fullTurn * ↑(I.outer.offsets j)) := by
    rw [turn]
    unfold cis
    rw [show (((I.edgeAngle a.im + fullTurn * n - fullTurn * ↑(I.outer.offsets (!j)) : ℝ)) : ℂ) * Complex.I
        = ((I.edgeAngle a.im - fullTurn * ↑(I.outer.offsets j) : ℝ) : ℂ) * Complex.I
          + ((n + I.outer.offsets j - I.outer.offsets (!j) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      unfold fullTurn; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have d : Disjoint (cis '' I.outer.receivers false) (cis '' I.outer.receivers true) :=
    hI.1.2.2.2.2.2.2.2.2.1
  cases j
  · exact Set.disjoint_left.1 d ⟨_, h1, rfl⟩ ⟨_, h2, ce⟩
  · exact Set.disjoint_left.1 d ⟨_, h2, ce⟩ ⟨_, h1, rfl⟩

/-- The end of the moving line of a crossing lies on the closure of a chamber of the held line. -/
theorem cx_terminal (I : AnnularCut) (hI : I.marked) (hsep : I.separated) (c : DirectedPair)
    (hc : I.crossing c) (h1 : pole ∉ c.1.trace) (h2 : pole ∉ c.2.trace) (j : Bool) :
    ∃ D ∈ I.disks (pr c j) (!j), (closure D.U ∩ I.oneEdge).Nonempty := by
  obtain ⟨A, hA⟩ : ∃ A, A = pr c j := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = pr c (!j) := ⟨_, rfl⟩
  rw [← hA]
  have hpair : (if (!j) = true then (A, B) else (B, A)) = c := by rw [hA, hB]; cases j <;> rfl
  have ho : I.ordered c := hc.1
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hAp : pole ∉ A.trace := by rw [hA]; cases j <;> assumption
  have hBp : pole ∉ B.trace := by rw [hB]; cases j <;> assumption
  have prop : ∀ k : Bool, (pr c k).start = I.start k ∧ (pr c k).finish ∈ I.oneEdge ∧
      (pr c k).trace ⊆ closure I.strip ∧ (pr c k).firstTime I.oneEdge = 1 := by
    intro k
    have := ho.1 k
    exact ⟨this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1⟩
  have recv : ∀ k, (pr c k).finish ∈ I.receive k := by
    intro k; cases k
    exacts [hc.2.1, hc.2.2]
  have rA : A.finish ∈ I.receive j := hA ▸ recv j
  have rB : B.finish ∈ I.receive (!j) := hB ▸ recv (!j)
  obtain ⟨a1, ha1, ea⟩ := rA.1
  obtain ⟨b1, hb1, eb⟩ := rB.1
  change a1.re = I.modulus at ha1
  change b1.re = I.modulus at hb1
  have val : ∀ X : Curve, pole ∉ X.trace → ∀ t ∈ unitInterval, pt (value (X.run t)) = X.run t := by
    intro X hX t ht
    have ne : X.run t ≠ pole := fun h => hX ⟨t, ht, h⟩
    generalize X.run t = z at ne ⊢
    induction z using OnePoint.rec with
    | infty => exact absurd rfl ne
    | coe w => rfl
  have runc : ∀ X : Curve, Continuous X.run := fun X => IGBlueprint.Lib.N78_1.continuous_run X
  -- A closed set which holds the extended held line.
  obtain ⟨K, hKdef⟩ : ∃ K : Set ℂ, K = {z | z.im = (value A.start).im ∧ z.re ≤ 0} ∪ pt ⁻¹' A.trace ∪
      {z | z.im = a1.im ∧ I.modulus ≤ z.re} := ⟨_, rfl⟩
  have hKc : IsClosed K := by
    rw [hKdef]
    refine (IsClosed.union ?_ ?_).union ?_
    · exact (isClosed_eq Complex.continuous_im continuous_const).inter
        (isClosed_le Complex.continuous_re continuous_const)
    · exact ((isCompact_Icc.image (runc A)).isClosed).preimage OnePoint.continuous_coe
    · exact (isClosed_eq Complex.continuous_im continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_re)
  have sre : (value A.start).re = 0 := by
    have e : A.start = I.start j := hA ▸ (prop j).1
    rw [e]
    show ((((if j = true then I.force else I.driver : ℝ)) : ℂ) * Complex.I).re = 0
    simp
  have vfin : value A.finish = a1 := by rw [← ea]; rfl
  have hrange : Set.range (extendedLine A I).pos ⊆ K := by
    rintro _ ⟨t, rfl⟩
    rw [hKdef]
    show (if t < 0 then value A.start + ↑t else if t ≤ 1 then value (A.run t)
      else value A.finish + ↑(t - 1)) ∈ _
    split_ifs with t0 t1
    · refine Or.inl (Or.inl ⟨by simp, ?_⟩)
      rw [Complex.add_re, sre, Complex.ofReal_re]
      linarith
    · refine Or.inl (Or.inr ?_)
      show pt (value (A.run t)) ∈ A.trace
      rw [val A hAp t ⟨not_lt.1 t0, t1⟩]
      exact ⟨t, ⟨not_lt.1 t0, t1⟩, rfl⟩
    · rw [vfin]
      refine Or.inr ⟨by simp, ?_⟩
      rw [Complex.add_re, Complex.ofReal_re, ha1]
      linarith [not_le.1 t1]
  -- The end of the moving line is off every lift of the held line.
  have far : ∀ i : ℤ, IGBlueprint.deck (-i) b1 ∉ K := by
    intro i hk
    have dre : (IGBlueprint.deck (-i) b1).re = I.modulus := by simp [IGBlueprint.deck, hb1]
    have same : IGBlueprint.deck (-i) b1 = a1 := by
      rw [hKdef] at hk
      rcases hk with (⟨-, h⟩ | h) | ⟨h, -⟩
      · exfalso
        linarith
      · obtain ⟨t, ht, e⟩ := h
        have mem : A.run t ∈ I.oneEdge := ⟨_, dre, e.symm⟩
        have le : A.firstTime I.oneEdge ≤ t := by
          refine csInf_le ⟨0, ?_⟩ (Set.mem_insert_of_mem _ ⟨ht, mem⟩)
          rintro x (rfl | ⟨hx, -⟩)
          exacts [zero_le_one, hx.1]
        have f1 : A.firstTime I.oneEdge = 1 := hA ▸ (prop j).2.2.2
        have t1 : t = 1 := le_antisymm ht.2 (f1 ▸ le)
        rw [t1] at e
        change A.finish = _ at e
        rw [← ea] at e
        exact (OnePoint.coe_injective e).symm
      · exact Complex.ext (by rw [dre, ha1]) h
    have back : IGBlueprint.deck i a1 = b1 := by
      rw [← same]
      unfold IGBlueprint.deck
      push_cast
      ring
    refine cx_receive_deck I hI j a1 i ?_ ?_
    · rw [show pt a1 = A.finish from ea]
      exact rA
    · rw [back, show pt b1 = B.finish from eb]
      exact rB
  have side : ∀ (d : Passage) (K' : Set ℂ), IsClosed K' → Set.range d.pos ⊆ K' → ∀ w ∉ K',
      (w ∈ closure d.above → w ∈ d.above) ∧ (w ∈ closure d.below → w ∈ d.below) := by
    intro d K' hK' hr w hw
    obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.1 hK'.isOpen_compl w hw
    have sub : Metric.ball w r ⊆ (Set.range d.pos)ᶜ := fun z hz h => hball hz (hr h)
    have key : ∀ y ∈ Metric.ball w r, ∀ q, y ∈ connectedComponentIn (Set.range d.pos)ᶜ q →
        w ∈ connectedComponentIn (Set.range d.pos)ᶜ q := by
      intro y hy q h
      rw [connectedComponentIn_eq h]
      exact (convex_ball w r).isPreconnected.subset_connectedComponentIn hy sub
        (Metric.mem_ball_self hr0)
    constructor <;> intro h <;> obtain ⟨y, hy, hyw⟩ := Metric.mem_closure_iff.1 h r hr0 <;>
      exact hy.mono fun q hq => key y (Metric.mem_ball'.2 hyw) _ hq
  have tr0 : ∀ d : Passage, d.translate 0 = d := by
    intro d
    obtain ⟨dI, dp, da, dof⟩ := d
    have e : IGBlueprint.deck 0 ∘ dp = dp := by
      funext t
      simp [IGBlueprint.deck]
    simp only [Passage.translate, e]
  have htr : ∀ i : ℤ, Set.range ((extendedLine A I).translate i).pos ⊆ IGBlueprint.deck (-i) ⁻¹' K := by
    rintro i _ ⟨t, rfl⟩
    have e : IGBlueprint.deck (-i) (((extendedLine A I).translate i).pos t) = (extendedLine A I).pos t := by
      show IGBlueprint.deck (-i) (IGBlueprint.deck i ((extendedLine A I).pos t)) = _
      unfold IGBlueprint.deck
      push_cast
      ring
    show IGBlueprint.deck (-i) _ ∈ K
    rw [e]
    exact hrange ⟨t, rfl⟩
  have hdc : ∀ i : ℤ, IsClosed (IGBlueprint.deck (-i) ⁻¹' K) := fun i =>
    hKc.preimage (by unfold IGBlueprint.deck; fun_prop)
  have d0 : ∀ z : ℂ, IGBlueprint.deck (-0) z = z := fun z => by simp [IGBlueprint.deck]
  -- The moving line in the plane.
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℂ, w = fun t => value (B.run t) := ⟨_, rfl⟩
  have hwt : ∀ t, w t = value (B.run t) := fun t => by rw [hw]
  have hwpt : ∀ t ∈ unitInterval, pt (w t) = B.run t := fun t ht => by rw [hwt]; exact val B hBp t ht
  have wc : ContinuousOn w unitInterval := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 ?_
    exact (runc B).continuousOn.congr fun t ht => hwpt t ht
  have w1 : w 1 = b1 := by
    rw [hwt]
    change value B.finish = b1
    rw [← eb]
    rfl
  have wlim : Tendsto w (𝓝[<] 1) (𝓝 b1) := by
    have h := (wc 1 unitInterval.one_mem).tendsto
    rw [w1] at h
    exact h.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))
  -- The moving line lies between the two lines which bound the gap.
  have hbetween : ∀ t ∈ unitInterval,
      (!j) = true ∧ w t ∈ closure (extendedLine A I).above ∧
        w t ∈ closure ((extendedLine A I).translate 1).below ∨
      (!j) = false ∧ w t ∈ closure ((extendedLine A I).translate (-1)).above ∧
        w t ∈ closure (extendedLine A I).below := by
    intro t ht
    have hr : w t ∈ Set.range (extendedLine B I).pos := by
      refine ⟨t, ?_⟩
      show (if t < 0 then value B.start + ↑t else if t ≤ 1 then value (B.run t)
        else value B.finish + ↑(t - 1)) = _
      rw [ite_eq_right (not_lt.2 ht.1), ite_eq_left ht.2, hwt]
    cases j
    · have eA : A = c.1 := hA
      have eB : B = c.2 := hB
      have p0 := (ho.2.2 0).1
      have q0 := (ho.2.2 0).2.1
      rw [← eA, ← eB] at p0 q0
      change Passage.lower ((extendedLine A I).translate 0) ((extendedLine B I).translate 0) at p0
      change Passage.lower ((extendedLine B I).translate 0) ((extendedLine A I).translate (0 + 1)) at q0
      rw [tr0, tr0] at p0
      rw [tr0, zero_add] at q0
      exact Or.inl ⟨rfl, p0.2.2.2 hr, q0.2.2.1 hr⟩
    · have eA : A = c.2 := hA
      have eB : B = c.1 := hB
      have p0 := (ho.2.2 (-1)).2.1
      have q0 := (ho.2.2 0).1
      rw [← eA, ← eB] at p0 q0
      change Passage.lower ((extendedLine A I).translate (-1))
        ((extendedLine B I).translate (-1 + 1)) at p0
      change Passage.lower ((extendedLine B I).translate 0) ((extendedLine A I).translate 0) at q0
      rw [neg_add_cancel, tr0] at p0
      rw [tr0, tr0] at q0
      exact Or.inr ⟨rfl, p0.2.2.2 hr, q0.2.2.1 hr⟩
  -- Near its end the moving line runs through chambers.
  have ev : ∀ᶠ t in 𝓝[<] (1 : ℝ), ∃ D ∈ I.disks A (!j), B.run t ∈ D.U := by
    have off : ∀ i : ℤ, ∀ᶠ t in 𝓝[<] (1 : ℝ), w t ∉ IGBlueprint.deck (-i) ⁻¹' K := fun i =>
      wlim.eventually ((hdc i).isOpen_compl.mem_nhds (far i))
    have pos : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < (w t).re :=
      wlim.eventually ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (0 : ℝ) < b1.re by rw [hb1]; exact hm))
    have inI : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
    filter_upwards [off (-1), off 0, off 1, pos, inI] with t om o0 op tp ti
    have ti' : t ∈ unitInterval := ⟨ti.1.le, ti.2.le⟩
    have le : (w t).re ≤ I.modulus := by
      have h : B.run t ∈ closure I.strip := by
        have s : (pr c (!j)).trace ⊆ closure I.strip := (prop (!j)).2.2.1
        rw [← hB] at s
        exact s ⟨t, ti', rfl⟩
      rw [← hwpt t ti'] at h
      have h' : w t ∈ closure {z : ℂ | z.re ∈ Set.Ioo 0 I.modulus} := by
        rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
        exact h
      have incl : {z : ℂ | z.re ∈ Set.Ioo 0 I.modulus} ⊆ {z : ℂ | z.re ≤ I.modulus} := fun z hz =>
        (Set.mem_Ioo.1 hz).2.le
      exact closure_minimal incl (isClosed_le Complex.continuous_re continuous_const) h'
    have lt : (w t).re < I.modulus := by
      refine lt_of_le_of_ne le fun he => ?_
      have mem : B.run t ∈ I.oneEdge := ⟨w t, he, hwpt t ti'⟩
      have f1 : B.firstTime I.oneEdge = 1 := hB ▸ (prop (!j)).2.2.2
      have h : B.firstTime I.oneEdge ≤ t := by
        refine csInf_le ⟨0, ?_⟩ (Set.mem_insert_of_mem _ ⟨ti', mem⟩)
        rintro x (rfl | ⟨hx, -⟩)
        exacts [zero_le_one, hx.1]
      linarith [ti.2]
    have hgap : w t ∈ I.gap A (!j) := by
      have o0' : w t ∉ K := by
        rw [Set.mem_preimage, d0] at o0
        exact o0
      rcases hbetween t ti' with ⟨hs, u, v⟩ | ⟨hs, u, v⟩
      · rw [hs]
        show w t ∈ (extendedLine A I).above ∩ ((extendedLine A I).translate 1).below
        exact ⟨(side _ K hKc hrange _ o0').1 u, (side _ _ (hdc 1) (htr 1) _ op).2 v⟩
      · rw [hs]
        show w t ∈ ((extendedLine A I).translate (-1)).above ∩ (extendedLine A I).below
        exact ⟨(side _ _ (hdc (-1)) (htr (-1)) _ om).1 u, (side _ K hKc hrange _ o0').2 v⟩
    obtain ⟨D, hD, hmem⟩ := pocket_reach I hI hsep A (!j) ⟨B, by rw [hpair]; exact hc⟩ B
      (by rw [hpair]; exact ho) (w t) hgap ⟨tp, lt⟩ ⟨B.run t, ⟨t, ti', rfl⟩, 0, by
        rw [hwt]; simp⟩
    exact ⟨D, hD, hwpt t ti' ▸ hmem⟩
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 ev
  change l < 1 at hl
  obtain ⟨t1, hlt1, ht11⟩ := exists_between hl
  obtain ⟨D, hD, hD1⟩ := hsub ⟨hlt1, ht11⟩
  obtain ⟨X, hX⟩ : ∃ X : Set Sph, X = I.strip \ ((I.pieces A (!j)).1.trace ∪ (I.pieces A (!j)).2.trace) :=
    ⟨_, rfl⟩
  have comp : ∀ E ∈ I.disks A (!j), IsComp X E.U := fun E hE => hX ▸ hE.1
  have TX : B.run '' Set.Ioo l 1 ⊆ X := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨E, hE, hmem⟩ := hsub ht
    obtain ⟨z, -, e⟩ := comp E hE
    rw [e] at hmem
    exact connectedComponentIn_subset _ _ hmem
  have TD : B.run '' Set.Ioo l 1 ⊆ D.U := by
    obtain ⟨z, -, e⟩ := comp D hD
    have h := hD1
    rw [e] at h
    rw [e, connectedComponentIn_eq h]
    exact (isPreconnected_Ioo.image _ (runc B).continuousOn).subset_connectedComponentIn
      ⟨t1, ⟨hlt1, ht11⟩, rfl⟩ TX
  refine ⟨D, hD, B.finish, closure_mono TD ?_, rB.1⟩
  change B.run 1 ∈ _
  refine (runc B).continuousWithinAt.mem_closure_image ?_
  rw [closure_Ioo hl.ne]
  exact Set.right_mem_Icc.2 hl.le

theorem cx_held (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) :
    CxHeldOK p j (onSuccess (S.R δ u D)) := by
  -- A value with no witness of `Classical.epsilon` is the chosen element of the type.
  have hnolim : ∀ (F : Filter ℂ) (f : ℂ → ℂ), (¬ ∃ c, map f F ≤ 𝓝 c) →
      limUnder F f = Classical.choice (inferInstance : Nonempty ℂ) := by
    intro F f hF
    rw [limUnder, lim, Classical.epsilon, Classical.strongIndefiniteDescription, dif_neg hF]
  -- A limit at a point from within a set, as a function of the point, is Borel: it is continuous
  -- where the limit exists in the closure, constant off the closure and constant where it fails.
  have hlim : ∀ (S : Set ℂ) (f : ℂ → ℂ), Measurable fun x : ℂ => limUnder (𝓝[S] x) f := by
    intro S f
    obtain ⟨L, hL⟩ : ∃ L : ℂ → ℂ, L = fun x => limUnder (𝓝[S] x) f := ⟨_, rfl⟩
    rw [← hL]
    have hLx : ∀ x, L x = limUnder (𝓝[S] x) f := fun x => by rw [hL]
    obtain ⟨E, hE⟩ : ∃ E : ℕ → Set ℂ, ∀ n x, x ∈ E n ↔ ∃ r > 0, ∀ a ∈ S, ∀ b ∈ S,
        dist a x < r → dist b x < r → dist (f a) (f b) < 1 / ((n : ℝ) + 1) :=
      ⟨fun n => {x | ∃ r > 0, ∀ a ∈ S, ∀ b ∈ S,
        dist a x < r → dist b x < r → dist (f a) (f b) < 1 / ((n : ℝ) + 1)}, fun _ _ => Iff.rfl⟩
    have hEo : ∀ n, IsOpen (E n) := by
      intro n
      rw [Metric.isOpen_iff]
      intro x hx
      obtain ⟨r, hr, hx⟩ := (hE n x).1 hx
      refine ⟨r / 2, half_pos hr, fun y hy => (hE n y).2 ⟨r / 2, half_pos hr,
        fun a ha b hb hay hby => hx a ha b hb ?_ ?_⟩⟩
      · have h1 := dist_triangle a y x
        have h2 : dist y x < r / 2 := hy
        linarith
      · have h1 := dist_triangle b y x
        have h2 : dist y x < r / 2 := hy
        linarith
    obtain ⟨M, hM⟩ : ∃ M : Set ℂ, M = closure S ∩ ⋂ n, E n := ⟨_, rfl⟩
    have hMm : MeasurableSet M := by
      rw [hM]
      exact isClosed_closure.measurableSet.inter (MeasurableSet.iInter fun n => (hEo n).measurableSet)
    have hconv : ∀ x ∈ M, Tendsto f (𝓝[S] x) (𝓝 (L x)) := by
      intro x hx
      rw [hM] at hx
      haveI : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx.1
      rw [hLx]
      apply tendsto_nhds_limUnder
      have hc : Cauchy (map f (𝓝[S] x)) := by
        rw [Metric.cauchy_iff]
        refine ⟨inferInstance, fun ε hε => ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        obtain ⟨r, hr, hxr⟩ := (hE n x).1 (mem_iInter.1 hx.2 n)
        refine ⟨f '' (S ∩ Metric.ball x r),
          image_mem_map (inter_mem_nhdsWithin S (Metric.ball_mem_nhds x hr)), ?_⟩
        rintro _ ⟨a, ⟨ha, hax⟩, rfl⟩ _ ⟨b, ⟨hb, hbx⟩, rfl⟩
        exact (hxr a ha b hb hax hbx).trans hn
      obtain ⟨c, hc⟩ := CompleteSpace.complete hc
      exact ⟨c, hc⟩
    have hcont : ContinuousOn L M := by
      rw [Metric.continuousOn_iff]
      intro b hb ε hε
      obtain ⟨δ, hδ, hδb⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hconv b hb) (ε / 2) (half_pos hε)
      refine ⟨δ, hδ, fun a ha hab => ?_⟩
      have haK : a ∈ closure S := by rw [hM] at ha; exact ha.1
      haveI : (𝓝[S] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1 haK
      have hmem : L a ∈ Metric.closedBall (L b) (ε / 2) := by
        apply Metric.isClosed_closedBall.mem_of_tendsto (hconv a ha)
        have hball : Metric.ball a (δ - dist a b) ∈ 𝓝 a := Metric.ball_mem_nhds a (by linarith)
        filter_upwards [inter_mem_nhdsWithin S hball] with y hy
        rw [Metric.mem_closedBall]
        have h1 := dist_triangle y a b
        have h2 : dist y a < δ - dist a b := hy.2
        exact (hδb hy.1 (by linarith)).le
      rw [Metric.mem_closedBall] at hmem
      linarith
    have hout : ∀ x, x ∉ closure S → L x = limUnder ⊥ f := by
      intro x hx
      rw [hLx, notMem_closure_iff_nhdsWithin_eq_bot.1 hx]
    have hfail : ∀ x, x ∈ closure S → x ∉ M → L x = Classical.choice (inferInstance : Nonempty ℂ) := by
      intro x hxK hxM
      rw [hLx]
      apply hnolim
      rintro ⟨c, hc⟩
      apply hxM
      rw [hM]
      refine ⟨hxK, mem_iInter.2 fun n => (hE n x).2 ?_⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) / 2 := by positivity
      obtain ⟨δ, hδ, hδc⟩ := Metric.tendsto_nhdsWithin_nhds.1 hc _ hpos
      refine ⟨δ, hδ, fun a ha b hb hax hbx => ?_⟩
      have h1 := hδc ha hax
      have h2 := hδc hb hbx
      have h3 := dist_triangle_right (f a) (f b) c
      linarith
    refine measurable_of_isOpen fun t ht => ?_
    have hsplit : L ⁻¹' t = (L ⁻¹' t ∩ M) ∪ ((closure S)ᶜ ∩ {_x | limUnder ⊥ f ∈ t}) ∪
        ((closure S \ M) ∩ {_x | Classical.choice (inferInstance : Nonempty ℂ) ∈ t}) := by
      ext x
      constructor
      · intro hx
        by_cases hxM : x ∈ M
        · exact Or.inl (Or.inl ⟨hx, hxM⟩)
        by_cases hxK : x ∈ closure S
        · refine Or.inr ⟨⟨hxK, hxM⟩, ?_⟩
          show _ ∈ t
          rw [← hfail x hxK hxM]
          exact hx
        · refine Or.inl (Or.inr ⟨hxK, ?_⟩)
          show _ ∈ t
          rw [← hout x hxK]
          exact hx
      · rintro ((⟨hx, _⟩ | ⟨hxK, hx⟩) | ⟨⟨hxK, hxM⟩, hx⟩)
        · exact hx
        · show L x ∈ t
          rw [hout x hxK]
          exact hx
        · show L x ∈ t
          rw [hfail x hxK hxM]
          exact hx
    rw [hsplit]
    obtain ⟨u', hu', hue⟩ := (continuousOn_iff'.1 hcont) t ht
    refine (MeasurableSet.union ?_ ?_).union ?_
    · rw [hue]
      exact hu'.measurableSet.inter hMm
    · exact isClosed_closure.measurableSet.compl.inter (MeasurableSet.const _)
    · exact (isClosed_closure.measurableSet.diff hMm).inter (MeasurableSet.const _)
  -- The edge angle of a cut is a Borel function of the height.
  have hEA : ∀ I : AnnularCut, Measurable I.edgeAngle := by
    intro I
    have e : I.edgeAngle = fun y : ℝ =>
        (limUnder (𝓝[I.openStrip] ((I.modulus : ℂ) + (y : ℂ) * Complex.I)) I.diskLift).im := by
      funext y
      rfl
    rw [e]
    exact Complex.continuous_im.measurable.comp ((hlim _ _).comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).measurable)
  -- On a cut of nonzero modulus the receiving part of the far edge is Borel.
  have hrec : ∀ (I : AnnularCut) (s : Bool), I.modulus ≠ 0 → MeasurableSet (I.receive s) := by
    intro I s hI
    have e : I.receive s = {z | (value z).re = I.modulus ∧
        I.edgeAngle (value z).im - fullTurn * ↑(I.outer.offsets s) ∈
          Ioo (I.outer.receiverEnds s).1 (I.outer.receiverEnds s).2} := by
      ext z
      simp only [AnnularCut.receive, OuterObservation.receivers, AnnularCut.oneEdge, mem_setOf_eq,
        mem_image]
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, h⟩
        exact ⟨hw, h⟩
      · rintro ⟨hre, h⟩
        refine ⟨⟨value z, hre, ?_⟩, h⟩
        induction z using OnePoint.rec with
        | infty => exact absurd (show (0 : ℝ) = I.modulus from hre) (Ne.symm hI)
        | coe w => rfl
    rw [e]
    have hv := Lib.N1_1.measurable_value
    exact (measurableSet_eq_fun (Complex.continuous_re.measurable.comp hv) measurable_const).inter
      (measurableSet_Ioo.preimage
        (((hEA I).comp (Complex.continuous_im.measurable.comp hv)).sub_const _))
  -- The cut and the held crossing of a success have the held properties.
  have hmain : ∀ (x : DirectedPair) (γ : Ray × Ray) (v : ℝ),
      (trialMap e δ u D x γ v).test = true →
      (Base e x γ → δ.dec e (line e x γ false, line e x γ true) =
        Datum.trueDec p e (line e x γ false, line e x γ true)) →
      (Base e x γ → DecorGood p e δ x γ) →
      ((trialMap e δ u D x γ v).data.marked ∧ (trialMap e δ u D x γ v).data.separated ∧
        OuterObservation.matched p (trialMap e δ u D x γ v).data.outer ∧
        (∃ B, (trialMap e δ u D x γ v).data.crossing B ∧
          pr B j = pr (trialMap e δ u D x γ v).crossing j) ∧
        ∃ D' ∈ (trialMap e δ u D x γ v).data.disks (pr (trialMap e δ u D x γ v).crossing j) !j,
          (closure D'.U ∩ (trialMap e δ u D x γ v).data.oneEdge).Nonempty) ∧
      MeasurableSet {B : Curve | B.finish ∈ (trialMap e δ u D x γ v).data.receive !j} := by
    intro x γ v htest hTD hG
    have hsucc := (trial_test δ u D x γ v).1 htest
    obtain ⟨-, hcp⟩ := cross_of_test δ u D x γ v htest
    have hI : (trialMap e δ u D x γ v).data =
        cut (obs e δ x γ) x (u - ↑(cutLevel u D (obs e δ x γ))) := by
      simp only [trialMap, dif_pos hsucc]
      rfl
    have hsucc' := hsucc
    unfold Succeeds DeepCut CutGood at hsucc'
    obtain ⟨hBase, -, ⟨-, -, hex, -, -⟩, -⟩ := hsucc'
    have hcutP : cutProp (obs e δ x γ) x (u - ↑(cutLevel u D (obs e δ x γ)))
        (trialMap e δ u D x γ v).data := by
      rw [hI]
      unfold cut
      exact Classical.epsilon_spec hex
    unfold cutProp at hcutP
    obtain ⟨hout, -, -, hmk, hsep, -, -⟩ := hcutP
    unfold crossProp at hcp
    have hmk' := hmk
    unfold AnnularCut.marked at hmk'
    obtain ⟨-, -, -, hmod, -⟩ := hmk'
    refine ⟨⟨hmk, hsep, ?_, ⟨_, hcp.1, rfl⟩, ?_⟩,
      Lib.N1_1.measurable_finish (hrec _ _ hmod.ne')⟩
    · rw [hout]
      exact (hG hBase).2.1
    · exact cx_terminal _ hmk hsep _ hcp.1 hcp.2.1 hcp.2.2.1 j
  -- A trial carries the σ-algebra generated by its fields, so each field is measurable.
  have hF : Measurable (fun T : OuterTrial =>
      (T.observation, T.data, T.auxiliary, T.crossing, T.full, T.field, T.test)) :=
    fun s hs => ⟨s, hs, rfl⟩
  have hcx : Measurable (fun x : OuterTrial => (x.data, pr x.crossing j)) := by
    refine hF.snd.fst.prodMk ?_
    cases j
    · exact hF.snd.snd.snd.fst.fst
    · exact hF.snd.snd.snd.fst.snd
  have hT : MeasurableSet {x : OuterTrial | x.test = true} :=
    hF.snd.snd.snd.snd.snd.snd (measurableSet_singleton true)
  haveI := S.sb
  haveI := S.fin
  unfold CxHeldOK CutHeld cxLands cxW onSuccess
  have hR : S.R δ u D = S.μ.map (htr.mk _) := by
    unfold Source.R
    exact Measure.map_congr htr.ae_eq_mk
  rw [hR, Measure.restrict_map htr.measurable_mk hT, Measure.map_map hcx htr.measurable_mk]
  apply Lib.AeFactor.ae_map_of_ae (hcx.comp htr.measurable_mk)
  rw [ae_restrict_iff' (htr.measurable_mk hT)]
  filter_upwards [htr.ae_eq_mk, ht J hJ e S, goodOn_of_pieces p P hp hP δ ht J hJ e S] with ω hω hTD hG hgT
  rw [mem_preimage, mem_setOf_eq, ← hω] at hgT
  rw [Function.comp_apply, ← hω]
  exact hmain (S.X ω) (S.Γ ω) (S.U ω) hgT hTD hG

end IGBlueprint.E3

#print axioms IGBlueprint.E3.cx_held
