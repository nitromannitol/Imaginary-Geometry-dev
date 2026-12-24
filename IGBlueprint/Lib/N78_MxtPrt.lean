import IGBlueprint.Lib.N78_MxtFix
import IGBlueprint.Lib.N78_MxtInd
import IGBlueprint.Lib.N78_MxtLaw
import IGBlueprint.Lib.N53_2FinExp
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N5_3RecordRead

/-!
# Node 78.1, `TipStep`: the law of the chords and the geometry in the form of `rest_law`

The chords in the lenses of `F` are independent (`split_law`), the stub and the chords fix each other (`stub_of_chords`, `chords_of_stub`), so `rest_law` applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_Mxt

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Muf

/-! ### The word -/

theorem lam_pos' {q : ℝ} (hq : 0 < q) : 0 < lam q := by
  unfold lam InteractingSLE.sleLambda; positivity

theorem swap_weights {p : PairParameters} (hp : p.good) : -2 < p.swap.left ∧ -2 < p.swap.right := by
  have hl := lam_pos' hp.1.1
  have h1 := hp.2.1
  have h2 := hp.2.2
  constructor
  · have : 0 < (p.r - (p.r - p.d)) / lam p.q := div_pos (by linarith) hl
    show -2 < (p.r - (p.r - p.d)) / lam p.q - 2
    linarith
  · have : 0 < (p.r - p.d) / lam p.q := div_pos (by linarith) hl
    show -2 < (p.r - p.d) / lam p.q - 2
    linarith

theorem adj_sumL {l r : ℝ} (h : -2 < l) : -2 < ∑ i, min ((Word.adjacent l r).ρL i) 0 := by
  have e : ∑ i, min ((Word.adjacent l r).ρL i) 0 = min l 0 := Fin.sum_univ_one (fun i : Fin 1 => min ((Word.adjacent l r).ρL i) 0)
  rw [e]; exact lt_min h (by norm_num)

theorem adj_sumR {l r : ℝ} (h : -2 < r) : -2 < ∑ i, min ((Word.adjacent l r).ρR i) 0 := by
  have e : ∑ i, min ((Word.adjacent l r).ρR i) 0 = min r 0 := Fin.sum_univ_one (fun i : Fin 1 => min ((Word.adjacent l r).ρR i) 0)
  rw [e]; exact lt_min h (by norm_num)

/-! ### Independence of all chords -/

theorem all_indep {F : Curve} {M : Measure Curve} [IsProbabilityMeasure M]
    (h : AcrossLenses M (fun l => l ∈ {l : Lens | l.incident (heldLift F) ((heldLift F).translate 1) ∧ l.scaled}) (lensPart F)) :
    iIndepFun (fun (i : lensIdx F) B => lensPart F (lensAt F i) B) M := by
  rw [iIndepFun_iff_finset]
  intro s
  have h1 := h s.card (fun k => lensAt F (s.equivFin.symm k).1) (fun k => (lensAt_spec (s.equivFin.symm k).1.2).1) fun a b e =>
    s.equivFin.symm.injective (Subtype.ext (Subtype.ext (lensAt_injOn F (s.equivFin.symm a).1.2 (s.equivFin.symm b).1.2 e)))
  have h2 := h1.precomp (g := s.equivFin) s.equivFin.injective
  have e : (fun k : s => lensPart F (lensAt F (s.equivFin.symm (s.equivFin k)).1)) = s.restrict fun (i : lensIdx F) B => lensPart F (lensAt F i) B := by
    funext k; rw [Equiv.symm_apply_apply]; rfl
  exact e ▸ h2

/-! ### The reading of the tip -/

section Tip
attribute [-instance] IGBlueprint.curveTopology

theorem proj_facts {F B : Curve} (ho : Ov F B) (i : lensIdx F) :
    InjOn (atInfinity (Lf F i).project) half ∧ ContinuousOn (atInfinity (Lf F i).project) half := by
  have hv := (Lf_inc i).1.1
  have key : ∀ x ∈ half, ∃ u ∈ points (Lf F i).dom, (Lf F i).chart x = packed u ∧ atInfinity (Lf F i).project x = pt (Complex.exp u) := by
    intro x hx
    obtain ⟨u, hu, e⟩ := hv.2.1 hx
    refine ⟨u, hu, e.symm, ?_⟩
    obtain ⟨x, -, rfl⟩ := hx
    show pt (Complex.exp (unpack ((Lf F i).chart (pt x)))) = _
    rw [← e, N29_5.unpack_packed]
  obtain ⟨z0, -, ed⟩ := (Lf_inc i).1.2.1
  have hsub : points (Lf F i).dom ⊆ N77_5Second.gap (heldLift F) ((heldLift F).translate 1) := by rw [ed]; exact connectedComponentIn_subset _ _
  constructor
  · intro x hx y hy e
    obtain ⟨u, hu, e1, e2⟩ := key x hx
    obtain ⟨v, hv', e3, e4⟩ := key y hy
    rw [e2, e4] at e
    have := (gapInj ho).injOn (hsub hu) (hsub hv') (OnePoint.coe_injective e)
    exact hv.2.2.2.1.injOn (subset_closure hx) (subset_closure hy) (by rw [e1, e3, this])
  · have hc : ContinuousOn (fun q => expPacked ((Lf F i).chart q)) half := by
      refine N53_2Fin.exp_cont.comp (hv.2.2.1.mono subset_closure) fun q hq => ?_
      obtain ⟨u, -, e, -⟩ := key q hq
      rw [e]; exact Or.inr (Or.inr ⟨u, rfl⟩)
    refine hc.congr fun q hq => ?_
    obtain ⟨u, -, e, e2⟩ := key q hq
    show _ = expPacked ((Lf F i).chart q)
    rw [e2, e, N34_3.expPacked_packed_gap]

end Tip

/-- A Borel reading of the tip. -/
theorem exists_read {g : Sph → Sph} (hi : InjOn g half) (hc : ContinuousOn g half) : ∃ j : Sph → Sph, Measurable j ∧ ∀ x ∈ half, j (g x) = x := by
  have hm : MeasurableSet half := N1_1.isOpen_half.measurableSet
  have : PolishSpace Sph := CurveBorel.vec_isClosedEmbedding.polishSpace
  have he := hc.measurableEmbedding hm hi
  obtain ⟨j, hj, e⟩ := he.exists_measurable_extend (g := ((↑) : half → Sph)) measurable_subtype_coe fun _ => ⟨pole⟩
  exact ⟨j, hj, fun x hx => congrFun e ⟨x, hx⟩⟩

theorem through_meas : Measurable fun x : Curve × Sph => x.1.through {x.2} := by
  have h : Measurable fun x : Curve × Sph => (x.1, (0 : ℝ), x.1.firstTime {x.2}) :=
    measurable_fst.prodMk (measurable_const.prodMk N5_3.measurable_firstTime_point)
  exact CurveMeas.measurable_part.comp h

/-! ### The parts -/

/-- The lenses before the lens `m₀`. -/
def Erl (F : Curve) (m₀ : ℕ) : Set ℕ := {n | n ∈ lensIdx F ∧ n ≠ m₀ ∧ ¬ Later F m₀ n}

def Lat (F : Curve) (m₀ : ℕ) : Set ℕ := {n | Later F m₀ n}

def chd (F : Curve) (n : ℕ) (B : Curve) : Curve := lensPart F (lensAt F n) B

def Xf (F : Curve) (m₀ : ℕ) : Curve → ℕ → Curve := fill1 (chd F) default (Erl F m₀)

def Yf (F : Curve) (m₀ : ℕ) (s : ℝ) (j : Sph → Sph) (B : Curve) : Curve := (chd F m₀ B).through {j (orderedPrefix B s).finish}

/-- The law of the later chords. -/
def laterLaw (p : PairParameters) (F : Curve) (m₀ : ℕ) : Measure (ℕ → Curve) :=
  Measure.infinitePi fun n : ℕ => if Later F m₀ n then chordal p.q p.swap.word else Measure.dirac default

theorem fill_later (F : Curve) (m₀ : ℕ) : fill1 (chd F) default (Lat F m₀) = laterT F m₀ := funext fun B => funext fun n => by
  by_cases hn : Later F m₀ n
  · exact (ite_eq_left (show n ∈ Lat F m₀ from hn)).trans (ite_eq_left hn).symm
  · exact (ite_eq_right (show n ∉ Lat F m₀ from hn)).trans (ite_eq_right hn).symm

theorem Xf_iff {F : Curve} {m₀ : ℕ} {B B' : Curve} : Xf F m₀ B = Xf F m₀ B' ↔ ∀ n ∈ Erl F m₀, chd F n B = chd F n B' := by
  constructor
  · intro h n hn
    have := congrFun h n
    simpa only [Xf, fill1, hn, ite_true] using this
  · intro h
    funext n
    by_cases hn : n ∈ Erl F m₀
    · simp only [Xf, fill1, hn, ite_true]; exact h n hn
    · simp only [Xf, fill1, hn, ite_false]

theorem irr {F B : Curve} (G : Good F B) {m₀ : ℕ} (hm : m₀ ∈ lensIdx F) : ¬ Later F m₀ m₀ := by
  intro h
  obtain ⟨a, c, S⟩ := span G.ov ⟨m₀, hm⟩
  exact absurd (later_le G.ov (i := ⟨m₀, hm⟩) (j := ⟨m₀, hm⟩) h S S) (not_le.2 S.lt)

theorem law_parts {p : PairParameters} {F : Curve} {M : Measure Curve} [IsProbabilityMeasure M] (hpc : pairComponents p.swap F M) {m₀ : ℕ}
    (hm : m₀ ∈ lensIdx F) (hirr : ¬ Later F m₀ m₀) :
    AEMeasurable (Xf F m₀) M ∧ AEMeasurable (chd F m₀) M ∧ AEMeasurable (laterT F m₀) M ∧ IsProbabilityMeasure (laterLaw p F m₀) ∧
      M.map (fun B => (Xf F m₀ B, chd F m₀ B, laterT F m₀ B)) = (M.map (Xf F m₀)).prod ((chordal p.q p.swap.word).prod (laterLaw p F m₀)) := by
  obtain ⟨-, hlaw, hacr, -⟩ := hpc
  have hl : ∀ n ∈ lensIdx F, HasLawOn M (chd F n) (chordal p.q p.swap.word) := fun n hn => hlaw _ (lensAt_spec hn).1
  obtain ⟨mX, mV, law⟩ := split_law (M := M) (Z := chd F) (S := lensIdx F) (μ := chordal p.q p.swap.word)
    (fun n hn => (hl n hn).1) (fun n hn => (hl n hn).2) (all_indep hacr) default (E := Erl F m₀) (L := Lat F m₀) (fun n h => h.1) (fun n h => h.1)
    (m := m₀) hm (fun h => h.2.1 rfl) hirr (disjoint_left.2 fun n h h' => h.2.2 h')
  rw [fill_later] at mV law
  have hprob : IsProbabilityMeasure (chordal p.q p.swap.word) := by
    rw [← (hl m₀ hm).2]; exact (Measure.isProbabilityMeasure_map_iff (hl m₀ hm).1).2 inferInstance
  have hpr : ∀ n, IsProbabilityMeasure (if Later F m₀ n then chordal p.q p.swap.word else Measure.dirac (default : Curve)) := fun n => by
    split_ifs <;> infer_instance
  exact ⟨mX, (hl m₀ hm).1, mV, by unfold laterLaw; infer_instance, law⟩

/-! ### The geometry in the form of `rest_law` -/

section Geo

variable {F : Curve} {m₀ : ℕ} {s : ℝ} {j : Sph → Sph} (hF : Full F) (hm : m₀ ∈ lensIdx F)
  (hj : ∀ x ∈ half, j (atInfinity (lensAt F m₀).project x) = x)
include hF hm hj

theorem Yf_eq {B : Curve} (G : Good F B) (hT : TipIn F m₀ (orderedPrefix B s)) : Yf F m₀ s j B = headT F m₀ (orderedPrefix B s) B := by
  obtain ⟨τ, φ, ψ, P⟩ := exists_tp G s
  obtain ⟨a, c, χ, H⟩ := exists_hd G hF P (i := ⟨m₀, hm⟩) hT
  obtain ⟨-, h1, h2⟩ := tip_eq G.ov P.mem H.dom P.fin
  have e : j (orderedPrefix B s).finish = tipAt F m₀ (orderedPrefix B s) := by rw [← h2]; exact hj _ h1
  unfold Yf
  rw [e]; rfl

theorem geo_head {B : Curve} (G : Good F B) (hT : TipIn F m₀ (orderedPrefix B s)) :
    (Yf F m₀ s j B).Prefix (chd F m₀ B) ∧ Yf F m₀ s j B ≠ chd F m₀ B ∧ 0 < N1_1.Lc (Yf F m₀ s j B) := by
  rw [Yf_eq hF hm hj G hT]
  obtain ⟨τ, φ, ψ, P⟩ := exists_tp G s
  obtain ⟨a, c, χ, H⟩ := exists_hd G hF P (i := ⟨m₀, hm⟩) hT
  exact H.facts G hF

theorem geo_one {B B' : Curve} (G : Good F B) (G' : Good F B') (hT : TipIn F m₀ (orderedPrefix B s)) (hX : Xf F m₀ B = Xf F m₀ B')
    (hP : (Yf F m₀ s j B).Prefix (chd F m₀ B')) : orderedPrefix B s = orderedPrefix B' s := by
  rw [Yf_eq hF hm hj G hT] at hP
  exact stub_of_chords hF G G' s (i := ⟨m₀, hm⟩) hT (fun n h1 h2 => Xf_iff.1 hX n ⟨n.2, fun h => h1 (Subtype.ext h), h2⟩) hP

theorem geo_two {B B' : Curve} (G : Good F B) (G' : Good F B') (hT : TipIn F m₀ (orderedPrefix B s)) (e : orderedPrefix B s = orderedPrefix B' s) :
    Xf F m₀ B = Xf F m₀ B' ∧ Yf F m₀ s j B = Yf F m₀ s j B' := by
  obtain ⟨g1, g2⟩ := chords_of_stub hF G G' s (i := ⟨m₀, hm⟩) hT e
  refine ⟨Xf_iff.2 fun n hn => g1 ⟨n, hn.1⟩ (fun h => hn.2.1 (congrArg Subtype.val h)) hn.2.2, ?_⟩
  rw [Yf_eq hF hm hj G hT, Yf_eq hF hm hj G' (e ▸ hT)]
  exact g2

end Geo

theorem fin_meas {M : Measure Curve} {s : ℝ} (mS : AEMeasurable (fun B => orderedPrefix B s) M) : AEMeasurable (fun B => (orderedPrefix B s).finish) M :=
  N1_1.measurable_finish.comp_aemeasurable mS

theorem tip_meas {M : Measure Curve} {s : ℝ} (mS : AEMeasurable (fun B => orderedPrefix B s) M) (F : Curve) (m₀ : ℕ) :
    NullMeasurableSet {B | TipIn F m₀ (orderedPrefix B s)} M := by
  have h : MeasurableSet (pt '' (lensAt F m₀).physical) := by
    have : IsOpen (lensAt F m₀).physical := Complex.isOpenMap_exp _ (lensAt F m₀).dom.isOpen
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ this).measurableSet
  exact (fin_meas mS).nullMeasurable h

end IGBlueprint.Lib.N78_Mxt
