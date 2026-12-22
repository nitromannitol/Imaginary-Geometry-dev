import IGBlueprint.Lib.N7_3FinArcW

/-!
# Node 7.3: the last piece, read from the state and the stage

`psi`: the chart `ψ` with `F ∘ ψ = R`, a Borel function of the charts `(F, R)`. `Rch`: the retained
chart. `nse`: the noise. `tail_end`: the wall and the noise after a last piece in any state.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open N17_2Chart (aff)
open IGBlueprint.Lib.N3_2 (BankMap BankDomain fillChart fill_at fill_cont wallChart measurable_wallChart)
open IGBlueprint.Lib.N8_1Fin (bk st Reg reg_facts fill_bk bk_fill bk_congr arcOf arcOf_st along_sub imgB)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

local instance : Nonempty BankDomain := ⟨⟨pole, N17_2Chart.pole_mem⟩⟩

/-! ### The chart of a factor -/

def psiG : Set ((BankMap × BankMap) × BankMap) := {q | Function.Injective q.1.1 ∧
  (∀ z, q.2 z ∈ closure half) ∧ ∀ z, fillChart q.1.1 (q.2 z) = q.1.2 z}

theorem psiG_iff (q : (BankMap × BankMap) × BankMap) (h : ∀ z, q.2 z ∈ closure half) :
    (∀ z, fillChart q.1.1 (q.2 z) = q.1.2 z) ↔
      ∀ n, fillChart q.1.1 (q.2 (TopologicalSpace.denseSeq BankDomain n)) =
        q.1.2 (TopologicalSpace.denseSeq BankDomain n) := by
  refine ⟨fun h1 n => h1 _, fun h1 => ?_⟩
  have h2 : Continuous fun z => fillChart q.1.1 (q.2 z) :=
    (fill_cont q.1.1).comp_continuous q.2.continuous h
  refine congrFun (Continuous.ext_on (TopologicalSpace.denseRange_denseSeq _) h2 q.1.2.continuous ?_)
  rintro _ ⟨n, rfl⟩
  exact h1 n

theorem measurableSet_psiG : MeasurableSet psiG := by
  have hA : MeasurableSet {q : (BankMap × BankMap) × BankMap | Function.Injective q.1.1} :=
    (measurable_fst.comp measurable_fst) N3_2.bankMap_injective
  have hev : ∀ z : BankDomain, Measurable fun F : BankMap => F z := fun z =>
    (continuous_eval_const z).measurable
  have hB : MeasurableSet {q : (BankMap × BankMap) × BankMap | ∀ z, q.2 z ∈ closure half} :=
    measurable_snd (N3_2.all_closed (p := fun (F : BankMap) z => F z ∈ closure half) fun z =>
      isClosed_closure.preimage (continuous_eval_const z))
  have hC : MeasurableSet {q : (BankMap × BankMap) × BankMap |
      ∀ n, fillChart q.1.1 (q.2 (TopologicalSpace.denseSeq BankDomain n)) =
        q.1.2 (TopologicalSpace.denseSeq BankDomain n)} := by
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun n => measurableSet_eq_fun ?_ ?_
    · exact measurable_fillChart.comp ((measurable_fst.comp measurable_fst).prodMk
        ((hev _).comp measurable_snd))
    · exact (hev _).comp (measurable_snd.comp measurable_fst)
  convert hA.inter (hB.inter hC) using 1
  ext q
  exact and_congr_right fun _ => and_congr_right fun h => psiG_iff q h

theorem exists_psi : ∃ g : BankMap × BankMap → BankMap, Measurable g ∧ ∀ x y, (x, y) ∈ psiG → y = g x := by
  have : Nonempty BankMap := ⟨bk id⟩
  refine exists_of_graph measurableSet_psiG fun x y y' h h' => ContinuousMap.ext fun z => ?_
  have h1 := (h.2.2 z).trans (h'.2.2 z).symm
  rw [fill_at x.1 (h.2.1 z), fill_at x.1 (h'.2.1 z)] at h1
  exact congrArg Subtype.val (h.1 h1)

def psi : BankMap × BankMap → BankMap := exists_psi.choose

theorem measurable_psi : Measurable psi := exists_psi.choose_spec.1

theorem psi_eq {f g r : SphereMap} (hf : Emb f) (hg : Emb g) (hr : EqOn r (f ∘ g) (closure half)) :
    psi (bk f, bk r) = bk g := by
  have hbk : ∀ {e : SphereMap}, Emb e → ∀ z : BankDomain, bk e z = e z := fun he z => by
    rw [← fill_at _ z.2]
    exact fill_bk he.cont z.2
  have hrE : ∀ z : BankDomain, bk r z = r z := fun z => by
    rw [bk_congr hr, hbk (hf.comp hg), hr z.2]
  refine (exists_psi.choose_spec.2 _ _ ⟨?_, fun z => ?_, fun z => ?_⟩).symm
  · intro x y e
    change bk f x = bk f y at e
    rw [hbk hf, hbk hf] at e
    exact Subtype.ext (hf.inj x.2 y.2 e)
  · show bk g z ∈ closure half
    rw [hbk hg]
    exact hg.maps z.2
  · show fillChart (bk f) (bk g z) = bk r z
    rw [hbk hg, hrE, hr z.2]
    exact fill_bk hf.cont (hg.maps z.2)

/-! ### The last piece -/

/-- The retained chart after a last piece. -/
def Rch (s : Side) (q : Cst × Stage) : BankMap := wallChart s.opp (narc s q)

theorem measurable_Rch (s : Side) : Measurable (Rch s) := (measurable_wallChart _).comp (measurable_narc s)

/-- The noise after a last piece. -/
def nse (k : ℝ) (s : Side) (q : (Cst × Stage) × HField) : HField :=
  fld k s (psi (q.1.1.2.2, Rch s q.1), q.2)

theorem measurable_nse (k : ℝ) (s : Side) : Measurable (nse k s) :=
  (measurable_fld k s).comp ((measurable_psi.comp ((measurable_ch.comp measurable_fst).prodMk
    ((measurable_Rch s).comp measurable_fst))).prodMk measurable_snd)

/-- The last chart, for a stage. -/
def tch (s : Side) (w : Word) (a : Stage) : SphereMap :=
  if w.ready then (incident a.path s.opp.sign).chart else id

/-- The last field, for a stage. -/
def tfd (k : ℝ) (s : Side) (w : Word) (a : Stage) (g : HField) : HField :=
  if w.ready then (incident a.path s.opp.sign).inPocket k g else g

/-- The last heights, for a stage. -/
def tht (k : ℝ) (s : Side) (w : Word) (a : Stage) : ℝ → ℝ :=
  if w.ready then (incident a.path s.opp.sign).pocketHeights w k else w.heights k

variable {k : ℝ} {s : Side} {u : Wall} {h : HField} {c : Cursor} {a : Stage}

theorem tail_piece (hk : ordinary k) (hS : St k s u h c) (hfit : c.w.ready → a ∈ Reg ∧ Fit s c.w a)
    (hl : (st c, a) ∈ lst s) :
    Last s (tch s c.w a) (pce s (st c, a)) ∧
    (∃ J : Finset ℝ, ∀ y ∉ J, ∀ᶠ z in 𝓝 y, tht k s c.w a z = tht k s c.w a y) ∧
    Hgt k s u (c.chart ∘ tch s c.w a) (tht k s c.w a) ∧
    (∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S,
      (c.chart ∘ tch s c.w a) (realPt y) ∉ s.opp.physicalRay →
        seen s u (c.chart ∘ tch s c.w a) y ≤ 0) ∧
    (∀ g, FRel k s (tch s c.w a) g (tfd k s c.w a g)) ∧
    (∀ y : ℝ, tch s c.w a (realPt y) ∈ s.opp.physicalRay ↔ y ∈ s.opp.ray) := by
  have hwd : (st c).2.1 = c.w := rfl
  unfold tch tht tfd pce
  by_cases hr : c.w.ready
  · simp only [hwd, hr, ite_true]
    obtain ⟨hR, hF⟩ := hfit hr
    have hl' : a.life = ⊤ := by
      rcases hl with h1 | h1
      · exact h1.2
      · exact absurd hr h1.1
    have hfin : a.path.finish = pole := StrongMarkov.path_finish' hF.gen hl'
    obtain ⟨-, h1⟩ := side1_incident hF.walk hF.simple hfin
    rw [pth_eq hR]
    exact ⟨h1.last, ⟨_, N4_5PointMean.piecewiseConstant_heights h1.chord k c.w⟩,
      hgt_pocket hS.trav hS.hgt h1 hF.thin, low_pocket hS.trav hS.hgt h1 hF.thin, fun g => h1.frel g,
      fun y => ⟨h1.of_opp, h1.to_opp⟩⟩
  · have hE : c.w.sites s ∩ s.ray = ∅ := by
      rcases hl with h1 | h1
      · exact absurd h1.1 hr
      · exact h1.2
    simp only [hwd, hr, ite_false, hE, ite_true]
    exact ⟨last_alongRay s, ⟨c.w.breaks, fun y hy => breaks_valid c.w k y hy⟩, hS.hgt,
      low_ray hk hS.ord hS.hgt hr hE, fun g => FRel.refl g,
      fun y => ⟨fun ⟨x, hx, e⟩ => realPt_inj e ▸ hx, fun hy => ⟨y, hy, rfl⟩⟩⟩

theorem narc_eq (hc : ContinuousOn c.chart (closure half))
    (hd : (pce s (st c, a)).trace ⊆ closure half) :
    narc s (st c, a) = c.past.join ((pce s (st c, a)).map c.chart) := by
  unfold narc
  rw [imgB_eq hd]
  exact arcOf_st hc hd

/-- The noise, read from the affine map between the charts. -/
theorem nse_eq (hk : ordinary k) (hS : St k s u h c) (hfit : c.w.ready → a ∈ Reg ∧ Fit s c.w a)
    (hl : (st c, a) ∈ lst s) {R : SphereMap} (hR : bk R = Rch s (st c, a)) {α β : ℝ} (hα : 0 < α)
    (g4 : EqOn R (c.chart ∘ tch s c.w a ∘ aff α β) (closure half)) (g : HField) :
    nse k s ((st c, a), g) = affPull α β (tfd k s c.w a g) := by
  obtain ⟨h1, -, -, -, h4, h5⟩ := tail_piece hk hS hfit hl
  have hE : Emb (tch s c.w a ∘ aff α β) := h1.emb.comp (Emb.aff hα β)
  have hp : psi (bk c.chart, Rch s (st c, a)) = bk (tch s c.w a ∘ aff α β) := by
    rw [← hR]
    exact psi_eq hS.trav.emb hE g4
  unfold nse
  rw [show ((st c, a), g).1.1.2.2 = bk c.chart from rfl, hp]
  have hsees : Sees s (tch s c.w a ∘ aff α β) := by
    obtain ⟨q, hq1⟩ : ∃ q : ℚ, 0 < s.opp.sign * (α * q + β) := by
      cases s
      · obtain ⟨q, hq⟩ := exists_rat_gt (-β / α)
        refine ⟨q, ?_⟩
        rw [div_lt_iff₀ hα] at hq
        simp only [Side.opp, Side.sign]
        linarith
      · obtain ⟨q, hq⟩ := exists_rat_lt (-β / α)
        refine ⟨q, ?_⟩
        rw [lt_div_iff₀ hα] at hq
        simp only [Side.opp, Side.sign]
        linarith
    refine ⟨q, ?_⟩
    rw [Function.comp_apply, aff_realPt]
    exact (h5 _).2 hq1
  refine (FRel.fld (FRel.comp h1.emb (Emb.aff hα β) (h4 g) (FRel.scale hα β _) fun y hy => ?_) hE hsees).symm
  rw [aff_realPt] at hy ⊢
  exact ⟨_, (h5 _).1 hy, rfl⟩

/-- **The wall and the noise after a last piece.** -/
theorem tail_end (hk : ordinary k) (hS : St k s u h c) (hfit : c.w.ready → a ∈ Reg ∧ Fit s c.w a)
    (hl : (st c, a) ∈ lst s) :
    (rem s (u, Rch s (st c, a))).valid ∧ ∃ α β : ℝ, 0 < α ∧
      (∀ g, nse k s ((st c, a), g) = affPull α β (tfd k s c.w a g)) ∧
      ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S,
        (passWord k s (rem s (u, Rch s (st c, a)))).heights k y = tht k s c.w a (α * y + β) := by
  obtain ⟨h1, ⟨J, hJ⟩, h2, h3, h4, h5⟩ := tail_piece hk hS hfit hl
  obtain ⟨g1, g2, g3, α, β, hα, g4, g5⟩ := arc_end hk.1 hS.trav h1 hJ h2 h3
    (narc_eq hS.trav.emb.cont h1.walk.sub) rfl
  have hR : bk (incident (narc s (st c, a)) s.opp.sign).chart = Rch s (st c, a) := by
    unfold Rch
    rw [← bk_congr (N3_2.wallChart_spec g1), bk_fill]
  rw [hR] at g3 g5
  exact ⟨g3, α, β, hα, nse_eq hk hS hfit hl hR hα g4, g5⟩

end IGBlueprint.Lib.N7_3Fin
