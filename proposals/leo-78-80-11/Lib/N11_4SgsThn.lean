import IGBlueprint.Lib.N11_4SgsOrd
import IGBlueprint.Lib.N11_4SdjWal
import IGBlueprint.Lib.N11_4SdpSet
import IGBlueprint.Lib.S2_N11_4WalkRoot

/-!
# Node 11.4, `GoodStepW`: almost every walk is well placed

`thinStep`: near an end with positive value the first walk contains no interval of the wall, near an end with negative value the second one, for
every height beyond the jumps (`WallStep` without its hypothesis on the first walk). `ae_seen`: the same for the walk of a strand, with its place
beside the middle.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N11_4Sgs

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (Shield shield_of)
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sdj IGBlueprint.Lib.N11_4

/-! ### Thinness -/

/-- **No interval of the wall near an end where the walk is drawn.** -/
theorem thinStep {k : ℝ} (hk : ordinary k) {P : Profile} (hp : P.valid) (h1 : P.one = none) (s : Side) {x : Curve} (hx : Middle x) {d : ℝ}
    (hd : P.clearEnds d) : ∀ᵐ y ∂P.sideKernel k s x, ∀ e : End,
      (0 < e.wallValue (P.wall s) → ThinAt e d y.1) ∧ (e.wallValue (P.wall s) < 0 → ThinAt e d y.2) := by
  have cE := N11_4.countable_end
  have e1 : P.sideKernel k s x = bufferedWalks k s (P.wall s) x := ite_eq_left (Or.inl h1)
  set D := (incident x s.sign).chart with hD
  set u := (P.wall s).inSide (incident x s.sign) with hu
  have huv : u.valid := N9_4Fin.inSide_valid hx (hp.1 s)
  have hB : N8_1Fin.Base k s u := N8_1Fin.base_of (fun k s u hk hu => N7_3.n7_3_strict k s u hk hu) hk huv
  have hDc : ContinuousOn D (closure half) := (N10_7Fin.exists_disk hx s).elim fun T h => h.1.cht.cont
  have h73 := (N7_3.n7_3_strict k s u hk huv).2.2.1
  set S : Set WalkPair := ⋂ e : End, ({y | 0 < e.wallValue (P.wall s) → ThinAt e d y.1} ∩ {y | e.wallValue (P.wall s) < 0 → ThinAt e d y.2}) with hS
  have mS : MeasurableSet S := MeasurableSet.iInter fun e =>
    (N11_4.measurableSet_imp _ (measurable_fst (meas_thin e d))).inter (N11_4.measurableSet_imp _ (measurable_snd (meas_thin e d)))
  have mw := meas_wmap hDc
  have key : ∀ᵐ y ∂P.sideKernel k s x, y ∈ S := by
    rw [e1, N9_4Fin.buf_eq hB]
    refine (ae_map_iff (p := (· ∈ S)) mw.aemeasurable mS).2 ((ae_map_iff (p := fun ab => N9_4Fin.wmap D ab ∈ S)
      (N8_1Fin.dbl_of hB).meas (mw mS)).2 ?_)
    filter_upwards [h73] with h hh
    have g1 : (upPass k s u h).good := hh.1
    have g2 : (upPass k s u h).down.good := hh.2.1
    have c1 : (upPass k s u h).arc.trace ⊆ closure half := (side1_of g1).walk.sub
    have c2 : (upPass k s u h).downArc.trace ⊆ closure half := by
      rw [down_trace g1 g2]
      exact image_subset_iff.2 fun q hq => (dch_cht g1).maps ((side1_of g2).walk.sub hq)
    have e2 : N9_4Fin.wmap D (bothPasses k s u h) = ((upPass k s u h).arc.map D, (upPass k s u h).downArc.map D) :=
      Prod.ext (N9_4Fin.map_fold c1) (N9_4Fin.map_fold c2)
    rw [e2]
    exact mem_iInter.2 fun e => thin_pair (p := upPass k s u h) hp hd hx rfl rfl g1 g2 e
  filter_upwards [key] with y hy e
  exact mem_iInter.1 hy e

/-- A point near an end is still near it at a greater rational height. -/
theorem near_rat {e : End} {d : ℝ} {q : Sph} (h : q ∈ e.near d) : ∃ r : ℚ, d < r ∧ q ∈ e.near r := by
  rcases h with h | ⟨h1, h2⟩
  · obtain ⟨r, hr⟩ := exists_rat_gt d
    exact ⟨r, hr, Or.inl h⟩
  · obtain ⟨r, h3, h4⟩ := exists_rat_btwn (lt_neg_of_lt_neg h2)
    exact ⟨r, h3, Or.inr ⟨h1, lt_neg_of_lt_neg h4⟩⟩

/-- Rational heights suffice. -/
theorem thin_rat {p : Profile} {e : End} {c : Curve} (h : ∀ r : ℚ, p.clearEnds r → ThinAt e r c) {d : ℝ} (hd : p.clearEnds d) : ThinAt e d c := by
  intro x y hxy hn
  have hm : (x + y) / 2 ∈ Icc x y := ⟨by linarith, by linarith⟩
  obtain ⟨r, h1, h2⟩ := near_rat (hn ⟨_, hm, rfl⟩)
  have ho : IsOpen {v : ℝ | realPt v ∈ e.near r} := (N12_2Fin.near_open e r).preimage N6_6.isEmbedding_realPt.continuous
  obtain ⟨ε, hε, h3⟩ := Metric.isOpen_iff.1 ho _ h2
  set δ := min (ε / 2) ((y - x) / 2) with hδ
  have δ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have δ1 : δ ≤ ε / 2 := min_le_left _ _
  have δ2 : δ ≤ (y - x) / 2 := min_le_right _ _
  obtain ⟨z, hz, h4⟩ := h r (clear_mono hd h1.le) ((x + y) / 2) ((x + y) / 2 + δ) (by linarith) (by
    rintro _ ⟨v, hv, rfl⟩
    exact h3 (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1, hv.2]))
  exact ⟨z, ⟨by linarith [hz.1], by linarith [hz.2]⟩, h4⟩

theorem thin_mono {e : End} {d : ℝ} {c o : Curve} (h : ThinAt e d c) (ho : o.trace ⊆ c.trace) : ThinAt e d o := fun x y hxy hn => by
  obtain ⟨z, hz, hz'⟩ := h x y hxy hn
  exact ⟨z, hz, fun h' => hz' (ho h')⟩

/-! ### The walk of a strand -/

variable {A : Scheme} {Φ : Strand A}

/-- The walk from `0`. -/
def fwd (i : Bool) (c : Curve) : Curve := if i then c else c.rev

theorem fwd_trace (i : Bool) (c : Curve) : (fwd i c).trace = c.trace := by
  cases i
  · exact N14_1.trace_rev_eq c
  · rfl

theorem meas_fwd (i : Bool) : Measurable (fwd i) := by
  cases i
  · exact N11_3Fin.meas_rev
  · exact measurable_id

/-- **Almost every walk lies in the pocket beside the middle and has no interval of the wall near the boxed end.** -/
theorem ae_seen (hk : ordinary Φ.k) (hp : Φ.p.valid) (hw : Φ.p.one = none) (hb : N11_4Sde.Boxed Φ.i Φ.b Φ.u) {x : Curve} (hx : Middle x) :
    ∀ᵐ y ∂Φ.pre x, (Φ.i = false → Shield Φ.s x y) ∧ ∀ᵐ c ∂Φ.run x y, Shield Φ.s x (fwd Φ.i c) ∧
      ∀ r : ℚ, Φ.p.clearEnds r → ThinAt Φ.b r c := by
  have : IsProbabilityMeasure (Φ.p.sideKernel Φ.k Φ.s x) := N7_4Fin.sidek_prob x
  have safe := safe_side hk hp hw hx Φ.s
  have thin : ∀ᵐ y ∂Φ.p.sideKernel Φ.k Φ.s x, ∀ r : ℚ, Φ.p.clearEnds r → ∀ e : End,
      (0 < e.wallValue (Φ.p.wall Φ.s) → ThinAt e r y.1) ∧ (e.wallValue (Φ.p.wall Φ.s) < 0 → ThinAt e r y.2) :=
    ae_all_iff.2 fun r => by
      by_cases h : Φ.p.clearEnds r
      · exact (thinStep hk hp hw Φ.s hx h).mono fun y hy _ => hy
      · exact Eventually.of_forall fun y hy => absurd hy h
  have s1 : ∀ {W : WalkPair}, SafeWalks Φ.s x W → Shield Φ.s x W.1 := fun h =>
    ⟨h.1, h.2.2.1, h.2.2.2.2.1.mono_left subset_union_left, h.2.2.2.2.2.1⟩
  cases hi : Φ.i
  · have hrun : ∀ y, Φ.run x y = (Φ.p.sideKernel Φ.k Φ.s x).condKernel y := fun y => by unfold Strand.run; rw [hi]; rfl
    have hpre : Φ.pre x = ((Φ.p.sideKernel Φ.k Φ.s x).map Prod.fst).restrict (FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s) := by
      unfold Strand.pre; rw [hi]; rfl
    have dis : (Φ.p.sideKernel Φ.k Φ.s x).map Prod.fst ⊗ₘ (Φ.p.sideKernel Φ.k Φ.s x).condKernel = Φ.p.sideKernel Φ.k Φ.s x :=
      Measure.disintegrate _ _
    have hv : Φ.b.wallValue (Φ.p.wall Φ.s) < 0 := by unfold N11_4Sde.Boxed at hb; rw [hi] at hb; exact hb
    have first : ∀ᵐ y ∂(Φ.p.sideKernel Φ.k Φ.s x).map Prod.fst, Shield Φ.s x y := by
      have m : MeasurableSet {y : Curve | Shield Φ.s x y} := (congrArg MeasurableSet (Set.ext fun y => shield_iff hx)).mpr
        ((measurable_const.prodMk measurable_id : Measurable fun y : Curve => (x, y)) (meas_pair Φ.s))
      exact (ae_map_iff (p := fun y => y ∈ {y : Curve | Shield Φ.s x y}) measurable_fst.aemeasurable m).2 (safe.mono fun W h => s1 h)
    have two := safe.and thin
    rw [← dis] at two
    rw [hpre]
    filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_compProd two), ae_restrict_of_ae first] with y h1 h2
    refine ⟨fun _ => h2, ?_⟩
    rw [hrun]
    filter_upwards [h1] with c h3
    exact ⟨shield_of h3.1, fun r hr => (h3.2 r hr Φ.b).2 hv⟩
  · have hrun : ∀ y, Φ.run x y = (Φ.p.sideKernel Φ.k Φ.s x).map Prod.fst := fun y => by unfold Strand.run; rw [hi]; rfl
    have hv : 0 < Φ.b.wallValue (Φ.p.wall Φ.s) := by unfold N11_4Sde.Boxed at hb; rw [hi] at hb; exact hb
    refine Eventually.of_forall fun y => ⟨fun h => absurd h (by decide), ?_⟩
    rw [hrun]
    have m : MeasurableSet ({c : Curve | Shield Φ.s x c} ∩ ⋂ r : ℚ, {c | Φ.p.clearEnds r → ThinAt Φ.b r c}) :=
      ((congrArg MeasurableSet (Set.ext fun y => shield_iff hx)).mpr
        ((measurable_const.prodMk measurable_id : Measurable fun y : Curve => (x, y)) (meas_pair Φ.s))).inter
        (MeasurableSet.iInter fun r => measurableSet_imp _ (meas_thin _ _))
    have h1 : ∀ᵐ c ∂(Φ.p.sideKernel Φ.k Φ.s x).map Prod.fst,
        c ∈ {c : Curve | Shield Φ.s x c} ∩ ⋂ r : ℚ, {c | Φ.p.clearEnds r → ThinAt Φ.b r c} := by
      refine (ae_map_iff (p := fun c => c ∈ {c : Curve | Shield Φ.s x c} ∩ ⋂ r : ℚ, {c | Φ.p.clearEnds r → ThinAt Φ.b r c})
        measurable_fst.aemeasurable m).2 ?_
      filter_upwards [safe, thin] with W h2 h3
      exact ⟨s1 h2, mem_iInter.2 fun r hr => (h3 r hr Φ.b).1 hv⟩
    filter_upwards [h1] with c h2
    exact ⟨h2.1, fun r hr => mem_iInter.1 h2.2 r hr⟩

end IGBlueprint.Lib.N11_4Sgs

end
