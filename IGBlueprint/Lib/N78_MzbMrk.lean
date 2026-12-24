import IGBlueprint.Lib.N78_MynRed
import IGBlueprint.Lib.N78_MynArc
import IGBlueprint.Lib.N78_MynZip
import IGBlueprint.Lib.N78_MywLns
import IGBlueprint.Lib.N78_MxhHed
import IGBlueprint.Lib.N78_MyzEnt

/-!
# Node 78.1, `HeadWordStep`: no common arcs in the lens of the seeds

`Two x l X`: in the chart of the lens `l` the real line lies on lines of the held path `x.2`, the chord `X` lies on a line of the moving path `x.1`, and neither path has a piece
on the other one. So a chart `F` maps no real interval to points of the wall which are read on `x.1` (`no_wall`), and none to points of `X` which are read on `x.2` (`no_head`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mzb
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mxh (Gd)
open IGBlueprint.Lib.N78_Muf
open IGBlueprint.Lib.N78_Mxy (look)
open IGBlueprint.Lib.N29_5Fin (lineArc)
open IGBlueprint.Lib.N78_Myn (Free free_run no_common)
open IGBlueprint.Lib.N77_5FinFst.Len (ex exists_clk ChT)

attribute [-instance] IGBlueprint.curveTopology

local notation "J" => unitInterval

structure Two (x : DirectedPair) (l : Lens) (X : Curve) : Prop where
  cont : ContinuousOn l.chart (closure half)
  inj : InjOn l.chart (closure half)
  wall : ∀ σ : Side, ∃ c : Passage, c.lifts x.2 ∧ ∀ y ∈ σ.ray, ∃ u ∈ J, l.chart (realPt y) = pt (lineArc c.pos u)
  head : ∃ c : Passage, c.lifts x.1 ∧ ∀ q ∈ X.trace, ∃ u ∈ J, l.chart q = pt (lineArc c.pos u)
  sub : X.trace ⊆ closure half
  free₁ : Free x.2 x.1
  free₂ : Free x.1 x.2

/-- **The lens of a seed in a good pair.** -/
theorem two_of {p : PairParameters} {s : ℝ} {x : DirectedPair} (hg : Gd p s true x) {z : ℂ} (hz : N78_Mxf.Holds x.2 z) {X : Curve}
    (hX : (N78_Mxf.lensAtSeed x.2 z).traversal (relativeLift (heldLift x.2) x.1).packedLine = X) (hXs : X.trace ⊆ closure half) :
    Two x (N78_Mxf.lensAtSeed x.2 z) X := by
  have ho : N78_Mxt.Ov x.2 x.1 := hg.moves.lifts
  have hF : N78_Mxt.Full x.2 := hg.whole
  obtain ⟨hl, hs, i, -, htr, hd, -⟩ := N78_Myw.seed_lens ho hF hz
  have hE : EqOn (N78_Mxf.lensAtSeed x.2 z).chart (N78_Mxt.Lf x.2 i).chart (closure half) :=
    N78_Mlp.chart_same ho hl (N78_Mxt.Lf_inc i).1 hs (N78_Mxt.Lf_inc i).2 hd
  have hv := hl.1
  have hX' : lensPart x.2 (lensAt x.2 i) x.1 = X := (htr _).symm.trans hX
  refine ⟨hv.2.2.1, hv.2.2.2.1.injOn, fun σ => ?_, ?_, hXs, free_run hg.lifts, free_run hg.moves.lifts⟩
  · obtain ⟨c, h1, h2⟩ := N78_Myn.wall_arc hg i.2 σ
    exact ⟨c, h1, fun y hy => by rw [hE (N9_8.realPt_mem_closure_half y)]; exact h2 y hy⟩
  · obtain ⟨s', t', S⟩ := N78_Mxt.span ho i
    obtain ⟨χ, hχ⟩ := N77_5FinFst.Len.exists_cht (N78_Mxt.fam ho hF) (N78_Mxt.lift ho) S
    have hχ : ChT (lensPart x.2 (lensAt x.2 i) x.1) (lensAt x.2 i) (N78_Mxt.lf x.2 x.1) s' t' χ := hχ
    refine ⟨_, ho.2.1, fun q hq => ?_⟩
    rw [hE (hXs hq)]
    refine N78_Myn.head_arc hg i.2 S hχ (v := 1) ⟨zero_le_one, le_rfl⟩ ?_
    rw [N15_1.trace_part _ le_rfl zero_le_one le_rfl, hX']
    exact hq

namespace Two
variable {x : DirectedPair} {l : Lens} {X : Curve} {F : SphereMap}

/-- The points of the chord are read on the moving path. -/
theorem head_read (T : Two x l X) {q : Sph} (hq : q ∈ X.trace) : look l q ∈ x.1.trace := by
  obtain ⟨c, hc, h⟩ := T.head
  obtain ⟨u, hu, e⟩ := h q hq
  obtain ⟨φ, ψ, C⟩ := exists_clk hc
  rw [N78_Myw.look_of (T.sub hq), e]
  show ex c u ∈ _
  rw [← C.run u hu]
  exact ⟨_, C.mφ hu, rfl⟩

section Real
variable (hFc : ContinuousOn F (closure half)) (hFm : MapsTo F (closure half) (closure half))
  (hFn : ∀ a b : ℝ, a < b → ∀ q, ¬ ∀ t ∈ Ioo a b, F (realPt t) = q)
include hFc hFm hFn

omit hFn in
theorem real_cont (T : Two x l X) : Continuous fun t : ℝ => l.chart (F (realPt t)) := by
  have h1 : Continuous fun t : ℝ => F (realPt t) :=
    hFc.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) fun x => N9_8.realPt_mem_closure_half x
  exact T.cont.comp_continuous h1 fun t => hFm (N9_8.realPt_mem_closure_half t)

omit hFc in
theorem real_two (T : Two x l X) {α β : ℝ} (h : α < β) (c : Sph) : ¬ ∀ t ∈ Ioo α β, l.chart (F (realPt t)) = c := fun h1 => by
  have hm : (α + β) / 2 ∈ Ioo α β := ⟨by linarith, by linarith⟩
  exact hFn α β h (F (realPt ((α + β) / 2))) fun t ht =>
    T.inj (hFm (N9_8.realPt_mem_closure_half t)) (hFm (N9_8.realPt_mem_closure_half _)) ((h1 t ht).trans (h1 _ hm).symm)

/-- **No interval goes to the wall and is read on the moving path.** -/
theorem no_wall (T : Two x l X) {α β : ℝ} (hαβ : α < β) {σ : Side} (h : ∀ t ∈ Ioo α β, ∃ y ∈ σ.ray, F (realPt t) = realPt y)
    (h' : ∀ t ∈ Ioo α β, look l (F (realPt t)) ∈ x.1.trace) : False := by
  obtain ⟨c, hc, hw⟩ := T.wall σ
  refine no_common hc T.free₁ hαβ (T.real_cont hFc hFm).continuousOn (fun t ht => ?_) (T.real_two hFm hFn hαβ) fun t ht => ?_
  · obtain ⟨y, hy, e⟩ := h t ht
    simp only [e]; exact hw y hy
  · have := h' t ht
    rwa [N78_Myw.look_of (hFm (N9_8.realPt_mem_closure_half t))] at this

/-- **No interval goes to the chord and is read on the held path.** -/
theorem no_head (T : Two x l X) {α β : ℝ} (hαβ : α < β) (h : ∀ t ∈ Ioo α β, F (realPt t) ∈ X.trace)
    (h' : ∀ t ∈ Ioo α β, look l (F (realPt t)) ∈ x.2.trace) : False := by
  obtain ⟨c, hc, hw⟩ := T.head
  refine no_common hc T.free₂ hαβ (T.real_cont hFc hFm).continuousOn (fun t ht => hw _ (h t ht)) (T.real_two hFm hFn hαβ) fun t ht => ?_
  have := h' t ht
  rwa [N78_Myw.look_of (hFm (N9_8.realPt_mem_closure_half t))] at this

/-- **No interval of the chord lies on the real line.** -/
theorem no_real (T : Two x l X) {α β : ℝ} (hαβ : α < β) (h : ∀ t ∈ Ioo α β, F (realPt t) ∈ X.trace)
    (h' : ∀ t ∈ Ioo α β, ∃ y : ℝ, F (realPt t) = realPt y) : False := by
  choose! v hv using h'
  have vc : ContinuousOn v (Ioo α β) := by
    have h1 : Continuous fun t : ℝ => F (realPt t) :=
      hFc.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) fun x => N9_8.realPt_mem_closure_half x
    have h2 : ContinuousOn (fun t => ((v t : ℝ) : ℂ)) (Ioo α β) :=
      OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 (h1.continuousOn.congr fun t ht => (hv t ht).symm)
    exact (Complex.continuous_re.comp_continuousOn h2).congr fun t _ => (Complex.ofReal_re _).symm
  obtain ⟨t₀, ht₀, h0⟩ : ∃ t ∈ Ioo α β, v t ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hFn α β hαβ (realPt 0) fun t ht => by rw [hv t ht, hn t ht]
  obtain ⟨σ, hσ⟩ : ∃ σ : Side, v t₀ ∈ σ.ray := by
    rcases lt_or_gt_of_ne h0 with h | h
    · exact ⟨.left, by show 0 < Side.left.sign * v t₀; simp only [Side.sign]; linarith⟩
    · exact ⟨.right, by show 0 < Side.right.sign * v t₀; simp only [Side.sign]; linarith⟩
  have h3 : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo α β ∧ v t ∈ σ.ray := by
    have hop : IsOpen σ.ray := isOpen_lt continuous_const (by fun_prop)
    exact Filter.Eventually.and (isOpen_Ioo.mem_nhds ht₀) ((vc.continuousAt (isOpen_Ioo.mem_nhds ht₀)).eventually_mem (hop.mem_nhds hσ))
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 h3
  exact T.no_wall hFc hFm hFn (hab.1.trans hab.2) (fun t ht => ⟨_, (hsub ht).2, hv t (hsub ht).1⟩) fun t ht => T.head_read (h t (hsub ht).1)

/-- **The marks correspond.** On the side `σ` the chart `F` is read on the moving path up to `r` and on the held path beyond `r`; in the parameter `b` it goes along the chord up
to `m` and along the wall beyond `m`. Then `t` is beyond `r` exactly if `b t` is beyond `m`. If `F` is real around `t`, both hold. -/
theorem mark_side (T : Two x l X) {σ : Side} {r m : ℝ} {Z : Set ℝ} (hZ : IsOpen Z) {b : ℝ → ℝ} (hbc : ContinuousOn b Z)
    (h1 : ∀ t ∈ Z, t ∈ σ.ray → σ.sign * t < σ.sign * r → look l (F (realPt t)) ∈ x.1.trace)
    (h2 : ∀ t ∈ Z, t ∈ σ.ray → σ.sign * r < σ.sign * t → look l (F (realPt t)) ∈ x.2.trace)
    (h3 : ∀ t ∈ Z, t ∈ σ.ray → σ.sign * b t < σ.sign * m → F (realPt t) ∈ X.trace)
    (h4 : ∀ t ∈ Z, t ∈ σ.ray → σ.sign * m < σ.sign * b t → ∃ y ∈ σ.ray, F (realPt t) = realPt y)
    {t : ℝ} (ht : t ∈ Z) (hs : t ∈ σ.ray) (hr : t ≠ r) (hm : b t ≠ m) :
    (σ.sign * r < σ.sign * t ↔ σ.sign * m < σ.sign * b t) ∧ ((∀ᶠ s in 𝓝 t, ∃ y : ℝ, F (realPt s) = realPt y) → σ.sign * m < σ.sign * b t) := by
  have inj : ∀ {u v : ℝ}, u ≠ v → ¬ σ.sign * u < σ.sign * v → σ.sign * v < σ.sign * u := fun {u v} h h' =>
    lt_of_le_of_ne (not_lt.1 h') fun e => h (by cases σ <;> simp only [Side.sign] at e <;> linarith)
  have hop : IsOpen σ.ray := isOpen_lt continuous_const (by fun_prop)
  have hb := hbc.continuousAt (hZ.mem_nhds ht)
  have n0 : ∀ᶠ s in 𝓝 t, s ∈ Z ∧ s ∈ σ.ray := Filter.Eventually.and (hZ.mem_nhds ht) (hop.mem_nhds hs)
  have cs : Continuous fun s : ℝ => σ.sign * s := by fun_prop
  have cb : ContinuousAt (fun s : ℝ => σ.sign * b s) t := cs.continuousAt.comp hb
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · by_contra hn
    have h' := inj (Ne.symm hm) hn
    obtain ⟨α, β, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
      (n0.and ((cs.continuousAt.eventually_const_lt h).and (cb.eventually_lt_const h')))
    exact T.no_head hFc hFm hFn (hab.1.trans hab.2) (fun s hs => h3 s (hsub hs).1.1 (hsub hs).1.2 (hsub hs).2.2)
      fun s hs => h2 s (hsub hs).1.1 (hsub hs).1.2 (hsub hs).2.1
  · by_contra hn
    have h' := inj (Ne.symm hr) hn
    obtain ⟨α, β, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
      (n0.and ((cs.continuousAt.eventually_lt_const h').and (cb.eventually_const_lt h)))
    exact T.no_wall hFc hFm hFn (hab.1.trans hab.2) (fun s hs => h4 s (hsub hs).1.1 (hsub hs).1.2 (hsub hs).2.2)
      fun s hs => h1 s (hsub hs).1.1 (hsub hs).1.2 (hsub hs).2.1
  · by_contra hn
    have h' := inj (Ne.symm hm) hn
    obtain ⟨α, β, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (n0.and (h.and (cb.eventually_lt_const h')))
    exact T.no_real hFc hFm hFn (hab.1.trans hab.2) (fun s hs => h3 s (hsub hs).1.1 (hsub hs).1.2 (hsub hs).2.2) fun s hs => (hsub hs).2.1

end Real
end Two

/-! ### The readings of the cut -/

/-- The inner edge is read on the first path. -/
theorem inner_read {s : ℝ} {x : DirectedPair} {I : AnnularCut} (hl : orderedLifts (liftA x) (liftB x) x) (hst : I.stub = orderedPrefix x.1 s)
    (hm : I.stubMark) (y : ℝ) : I.logPoint ((y : ℂ) * Complex.I) ∈ x.1.trace := by
  have h2π : 0 < fullTurn := by unfold fullTurn; positivity
  have hst : I.stub.trace ⊆ x.1.trace := by
    obtain ⟨hgm, -⟩ := N78_OlfFin.clock_of (N77_2Fin.cuts_of_ordered hl).1 hl.1
    obtain ⟨u, hu, e⟩ := N77_5RayMeas.prefix_nonempty hgm s
    rw [hst, show orderedPrefix x.1 s = (coordinateRay x.1).prefixTo s from rfl, ← e, N15_1.trace_part _ le_rfl hu.1 hu.2]
    exact image_mono (Icc_subset_Icc_right hu.2)
  obtain ⟨m₁, m₂, ⟨-, -, -, h1⟩, ⟨-, -, -, h2⟩, -⟩ := hm
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico h2π y I.driver
  have hk : y - k • fullTurn ∈ Ico I.driver (I.driver + fullTurn) := hk
  have e : I.logPoint ((y : ℂ) * Complex.I) = I.logPoint (((y - k • fullTurn : ℝ) : ℂ) * Complex.I) := by
    rw [← I.logPoint_deck k (((y - k • fullTurn : ℝ) : ℂ) * Complex.I)]
    congr 1
    unfold deck; push_cast [zsmul_eq_mul]; ring
  rw [e]
  apply hst
  rcases le_total (y - k • fullTurn) I.force with h | h
  · obtain ⟨a1, a2⟩ := h1 _ ⟨hk.1, h⟩
    rw [a2]; exact ⟨_, a1, rfl⟩
  · obtain ⟨a1, a2⟩ := h2 _ ⟨h, hk.2.le⟩
    rw [a2]; exact ⟨_, a1, rfl⟩

/-- The held crossing and its copies are read on the held path. -/
theorem copy_read {I : AnnularCut} {A B M : Curve} (hI : I.marked) (o : I.ordered (B, A)) (hl : logCrossing I true M A) {k : ℤ} {z : ℂ}
    (h : pt (deck k z) ∈ A.trace) : I.logPoint z ∈ M.trace := by
  have h1 := N78_Myz.cross_read (s := true) (A := B) hI o hl h
  rw [← I.logPoint_deck k z]
  exact h1

end IGBlueprint.Lib.N78_Mzb
