import IGBlueprint.Lib.N2_3Obs
import IGBlueprint.Lib.N2_3Restrict
import LQGMetric.Field.StandardBorelDistOn

/-!
# A standard Borel code for patches

A patch `⟨V, h⟩` is coded by its window (`wcode`) and by the restrictions of `h` to the finite
unions of rational disks whose closures lie in `V`. These open sets form, for each `V`, an
increasing chain `sn V n` exhausting `V`, and a family that is consistent along the chain glues to
a distribution on `V` (`glue`), with no partition of unity: on a test supported in the `n`-th set
of the chain the glued value is the `n`-th restriction. The decoding is measurable
(`measurable_pdec`), and `pdec (pcode P) = P` for every patch.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N2_3

open IGBlueprint IGBlueprint.Lib.N2_3R

/-! ### The chains of rational disks -/

/-- The rational disks, enumerated. -/
def eD (k : ℕ) : DiskIdx := Denumerable.ofNat DiskIdx k

def oSet (s : Finset ℕ) : Set ℂ := ⋃ k ∈ s, dBall (eD k)

def kSet (s : Finset ℕ) : Set ℂ := ⋃ k ∈ s, dCBall (eD k)

theorem isOpen_oSet (s : Finset ℕ) : IsOpen (oSet s) :=
  isOpen_biUnion fun _ _ => isOpen_ball

theorem isCompact_kSet (s : Finset ℕ) : IsCompact (kSet s) :=
  s.isCompact_biUnion fun _ _ => isCompact_closedBall _ _

theorem oSet_subset_kSet (s : Finset ℕ) : oSet s ⊆ kSet s :=
  biUnion_mono subset_rfl fun _ _ => ball_subset_closedBall

theorem oSet_mono {s t : Finset ℕ} (h : s ⊆ t) : oSet s ⊆ oSet t :=
  biUnion_subset_biUnion_left fun _ hk => h hk

def oWin (s : Finset ℕ) : Window := ⟨oSet s, isOpen_oSet s⟩

/-- The `n`-th set of the chain of `V`: the first `n` rational disks with closure in `V`. -/
def sn (V : Window) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun k => dCBall (eD k) ⊆ points V

theorem kSet_sn_subset (V : Window) (n : ℕ) : kSet (sn V n) ⊆ points V :=
  iUnion₂_subset fun _ hk => (Finset.mem_filter.1 hk).2

theorem oWin_sn_le (V : Window) (n : ℕ) : oWin (sn V n) ≤ V := fun _ hz =>
  kSet_sn_subset V n (oSet_subset_kSet _ hz)

theorem sn_mono (V : Window) {m n : ℕ} (h : m ≤ n) : sn V m ⊆ sn V n :=
  Finset.filter_subset_filter _ (Finset.range_mono h)

theorem exists_sn {V : Window} {C : Set ℂ} (hC : IsCompact C) (hCV : C ⊆ points V) :
    ∃ n, C ⊆ oSet (sn V n) := by
  refine hC.elim_directed_cover (fun n => oSet (sn V n)) (fun n => isOpen_oSet _) ?_ ?_
  · intro z hz
    obtain ⟨ε, hε, hzε⟩ := Metric.isOpen_iff.1 V.isOpen z (hCV hz)
    obtain ⟨i, hzi, hi⟩ := exists_dBall hε
    have he : eD (@Encodable.encode _ Denumerable.toEncodable i) = i := Denumerable.ofNat_encode i
    refine mem_iUnion.2 ⟨@Encodable.encode _ Denumerable.toEncodable i + 1, ?_⟩
    refine mem_iUnion₂.2 ⟨@Encodable.encode _ Denumerable.toEncodable i, ?_, by rw [he]; exact hzi⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_self _), ?_⟩
    rw [he]
    exact hi.trans hzε
  · intro m n
    exact ⟨max m n, oSet_mono (sn_mono V (le_max_left _ _)),
      oSet_mono (sn_mono V (le_max_right _ _))⟩

/-! ### Test functions moved between windows -/

theorem asTest_val {W U : Window} (φ : Test W) (h : tsupport φ ⊆ points U) (z : ℂ) :
    asTest U φ z = φ z := by
  have hex : ∃ ψ : Test U, ∀ z, ψ z = φ z :=
    ⟨⟨φ, φ.contDiff, φ.hasCompactSupport, h⟩, fun _ => rfl⟩
  exact Classical.epsilon_spec hex z

theorem coe_asTest {W U : Window} (φ : Test W) (h : tsupport φ ⊆ points U) :
    ⇑(asTest U φ) = ⇑φ :=
  funext (asTest_val φ h)

theorem asTest_self {U : Window} (φ : Test U) : asTest U φ = φ := by
  ext z
  exact asTest_val φ φ.tsupport_subset z

/-! ### Gluing along the chain -/

abbrev Pieces : Type := (s : Finset ℕ) → Fld (oWin s)

/-- The family is consistent along the chain of `V`. -/
def Cons (V : Window) (r : Pieces) : Prop :=
  ∀ n, restrictField (oWin (sn V n)) (r (sn V (n + 1))) = r (sn V n)

theorem cons_stable {V : Window} {r : Pieces} (hc : Cons V r) {W : Window} (φ : Test W)
    {n : ℕ} (hn : tsupport φ ⊆ oSet (sn V n)) {m : ℕ} (hm : n ≤ m) :
    r (sn V m) (asTest _ φ) = r (sn V n) (asTest _ φ) := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hle : oWin (sn V m) ≤ oWin (sn V (m + 1)) := oSet_mono (sn_mono V (Nat.le_succ m))
    have hs : tsupport φ ⊆ oSet (sn V m) := hn.trans (oSet_mono (sn_mono V hm))
    rw [← ih, ← hc m, restrictField_apply hle, coe_asTest (U := oWin (sn V m)) φ hs]

/-- The index of the first set of the chain containing the support. -/
def nIdx (V : Window) (φ : ℂ → ℝ) : ℕ :=
  if h : ∃ n, tsupport φ ⊆ oSet (sn V n) then Nat.find h else 0

theorem nIdx_spec {V : Window} (φ : Test V) : tsupport φ ⊆ oSet (sn V (nIdx V φ)) := by
  have h : ∃ n, tsupport φ ⊆ oSet (sn V n) :=
    exists_sn φ.hasCompactSupport.isCompact φ.tsupport_subset
  rw [nIdx, dif_pos h]
  exact Nat.find_spec h

def gval (V : Window) (r : Pieces) (φ : Test V) : ℝ :=
  r (sn V (nIdx V φ)) (asTest _ φ)

theorem gval_eq {V : Window} {r : Pieces} (hc : Cons V r) (φ : Test V) {n : ℕ}
    (hn : tsupport φ ⊆ oSet (sn V n)) : gval V r φ = r (sn V n) (asTest _ φ) := by
  rw [gval, ← cons_stable hc φ (nIdx_spec φ) (le_max_left _ n),
    ← cons_stable hc φ hn (le_max_right (nIdx V φ) n)]

theorem exists_sn_two {V : Window} (φ ψ : Test V) :
    ∃ n, tsupport φ ⊆ oSet (sn V n) ∧ tsupport ψ ⊆ oSet (sn V n) :=
  ⟨max (nIdx V φ) (nIdx V ψ), (nIdx_spec φ).trans (oSet_mono (sn_mono V (le_max_left _ _))),
    (nIdx_spec ψ).trans (oSet_mono (sn_mono V (le_max_right _ _)))⟩

/-- The glued distribution of a consistent family. -/
def glueCLM {V : Window} {r : Pieces} (hc : Cons V r) : Test V →L[ℝ] ℝ :=
  TestFunction.mkCLM ℝ (gval V r)
    (fun φ ψ => by
      obtain ⟨n, hφ, hψ⟩ := exists_sn_two φ ψ
      have hs : tsupport ⇑(φ + ψ) ⊆ oSet (sn V n) :=
        (tsupport_add (f := ⇑φ) (g := ⇑ψ)).trans (union_subset hφ hψ)
      rw [gval_eq hc _ hs, gval_eq hc _ hφ, gval_eq hc _ hψ, ← map_add]
      congr 1
      ext z
      show asTest (oWin (sn V n)) ⇑(φ + ψ) z =
        asTest (oWin (sn V n)) ⇑φ z + asTest (oWin (sn V n)) ⇑ψ z
      rw [asTest_val (U := oWin (sn V n)) (φ + ψ) hs, asTest_val (U := oWin (sn V n)) φ hφ,
        asTest_val (U := oWin (sn V n)) ψ hψ]
      rfl)
    (fun c φ => by
      have hφ := nIdx_spec φ
      have hs : tsupport ⇑(c • φ) ⊆ oSet (sn V (nIdx V φ)) :=
        (tsupport_smul_subset_right (fun _ => c) ⇑φ).trans hφ
      rw [gval_eq hc _ hs, gval, ← map_smul]
      congr 1
      ext z
      show asTest (oWin (sn V (nIdx V φ))) ⇑(c • φ) z = c • asTest (oWin (sn V (nIdx V φ))) ⇑φ z
      rw [asTest_val (U := oWin (sn V (nIdx V φ))) (c • φ) hs,
        asTest_val (U := oWin (sn V (nIdx V φ))) φ hφ]
      rfl)
    (fun K hK => by
      obtain ⟨n, hn⟩ := exists_sn K.isCompact hK
      have he : gval V r ∘ TestFunction.ofSupportedIn hK =
          r (sn V n) ∘ TestFunction.ofSupportedIn (Ω := oWin (sn V n)) hn := by
        funext f
        have hs : tsupport ⇑(TestFunction.ofSupportedIn hK f) ⊆ oSet (sn V n) :=
          f.tsupport_subset.trans hn
        rw [Function.comp_apply, gval_eq hc _ hs]
        congr 1
        ext z
        rw [asTest_val (U := oWin (sn V n)) _ hs]
        rfl
      rw [he]
      exact (map_continuous (r (sn V n))).comp (TestFunction.continuous_ofSupportedIn hn))

def glue (V : Window) (r : Pieces) : Fld V :=
  if hc : Cons V r then glueCLM hc else 0

theorem glue_apply {V : Window} {r : Pieces} (hc : Cons V r) (φ : Test V) {n : ℕ}
    (hn : tsupport φ ⊆ oSet (sn V n)) : glue V r φ = r (sn V n) (asTest _ φ) := by
  have e : glue V r = (glueCLM hc : Fld V) := by unfold glue; exact dif_pos hc
  rw [e]
  exact gval_eq hc φ hn

/-! ### Code and decoding -/

/-- The restrictions of a field to the sets `oSet s` with `kSet s ⊆ V`. -/
def pr (V : Window) (h : Fld V) : Pieces := fun s =>
  if kSet s ⊆ points V then restrictField (oWin s) h else 0

theorem cons_pr (V : Window) (h : Fld V) : Cons V (pr V h) := by
  intro n
  simp only [pr, if_pos (kSet_sn_subset V _)]
  ext φ
  rw [restrictField_apply (oSet_mono (sn_mono V (Nat.le_succ n))),
    restrictField_apply (oWin_sn_le V (n + 1)), restrictField_apply (oWin_sn_le V n)]
  congr 1
  exact congrArg (asTest V) (coe_asTest φ ((φ.tsupport_subset).trans
    (oSet_mono (sn_mono V (Nat.le_succ n)))))

theorem glue_pr (V : Window) (h : Fld V) : glue V (pr V h) = h := by
  ext φ
  rw [glue_apply (cons_pr V h) φ (nIdx_spec φ), pr, if_pos (kSet_sn_subset V _),
    restrictField_apply (oWin_sn_le V _),
    show asTest V (asTest (oWin (sn V (nIdx V φ))) φ) = asTest V φ from
      congrArg (asTest V) (coe_asTest φ (nIdx_spec φ)), asTest_self]

abbrev PCode : Type := (DiskIdx → Bool) × Pieces

def pcode (P : Patch) : PCode := (wcode P.dom, pr P.dom P.h)

def pdec (c : PCode) : Patch := ⟨wdec c.1, glue (wdec c.1) c.2⟩

theorem pdec_pcode (P : Patch) : pdec (pcode P) = P := by
  obtain ⟨V, h⟩ := P
  simp only [pdec, pcode]
  rw [wdec_wcode V, glue_pr]

/-! ### Measurability -/

theorem measurable_patch_dom : Measurable fun P : Patch => P.dom :=
  measurable_fst.comp (comap_measurable fun P : Patch => (P.dom, P.read))

theorem measurable_patch_read (φ : PlaneTest) : Measurable fun P : Patch => P.read φ :=
  (measurable_pi_apply φ).comp (measurable_snd.comp (comap_measurable fun P : Patch => (P.dom, P.read)))

theorem measurable_patch_iff {α : Type} [MeasurableSpace α] {f : α → Patch} :
    Measurable f ↔ Measurable (fun a => (f a).dom) ∧ ∀ φ : PlaneTest, Measurable fun a => (f a).read φ := by
  refine ⟨fun hf => ⟨measurable_patch_dom.comp hf, fun φ => (measurable_patch_read φ).comp hf⟩,
    fun ⟨hd, hr⟩ => ?_⟩
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap f (MeasurableSpace.comap (fun P : Patch => (P.dom, P.read)) _) ≤ _
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  exact hd.prodMk (measurable_pi_iff.2 hr)

theorem standardBorelSpace_pcode : StandardBorelSpace PCode := inferInstance

theorem pr_apply (V : Window) (h : Fld V) (s : Finset ℕ) (ψ : Test (oWin s)) :
    pr V h s ψ = if kSet s ⊆ points V then (⟨V, h⟩ : Patch).read (asTest ⊤ ψ) else 0 := by
  by_cases hs : kSet s ⊆ points V
  · have hψ : tsupport ψ ⊆ points V := ψ.tsupport_subset.trans ((oSet_subset_kSet s).trans hs)
    have hψ' : tsupport ⇑(asTest ⊤ ψ) ⊆ points V := by
      rw [coe_asTest ψ (subset_univ _)]; exact hψ
    rw [pr, if_pos hs, if_pos hs, restrictField_apply ((oSet_subset_kSet s).trans hs),
      Patch.read, if_pos hψ']
    exact congrArg h (congrArg (asTest V) (coe_asTest ψ (subset_univ _)).symm)
  · rw [pr, if_neg hs, if_neg hs]
    rfl

theorem measurable_pcode : Measurable pcode := by
  refine (measurable_wcode.comp measurable_patch_dom).prodMk (measurable_pi_iff.2 fun s => ?_)
  refine measurable_fld_iff.2 fun ψ => ?_
  have e : (fun P : Patch => pr P.dom P.h s ψ) =
      fun P => if kSet s ⊆ points P.dom then P.read (asTest ⊤ ψ) else 0 := by
    funext P
    exact pr_apply P.dom P.h s ψ
  rw [e]
  exact Measurable.ite ((measurableSet_subset_window (isCompact_kSet s)).preimage
    measurable_patch_dom) (measurable_patch_read _) measurable_const

theorem measurableSet_sn_eq (n : ℕ) (s : Finset ℕ) : MeasurableSet {V : Window | sn V n = s} := by
  have e : {V : Window | sn V n = s} = (if s ⊆ Finset.range n then
      ⋂ k ∈ Finset.range n, {V : Window | (dCBall (eD k) ⊆ points V ↔ k ∈ s)} else ∅) := by
    ext V
    by_cases hs : s ⊆ Finset.range n
    · simp only [if_pos hs, mem_setOf_eq, mem_iInter]
      constructor
      · rintro rfl k hk
        simp [sn, hk]
      · intro h
        ext k
        by_cases hk : k ∈ Finset.range n
        · simp only [sn, Finset.mem_filter, hk, true_and]
          exact h k hk
        · simp only [sn, Finset.mem_filter, hk, false_and, false_iff]
          exact fun hks => hk (hs hks)
    · simp only [if_neg hs, mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro rfl
      exact hs (Finset.filter_subset _ _)
  rw [e]
  split_ifs
  · refine MeasurableSet.biInter (to_countable _) fun k _ => ?_
    by_cases hk : k ∈ s
    · simp only [hk, iff_true]
      exact measurableSet_subset_window (isCompact_closedBall _ _)
    · simp only [hk, iff_false]
      exact (measurableSet_subset_window (isCompact_closedBall _ _)).compl
  · exact MeasurableSet.empty

theorem measurableSet_cons : MeasurableSet {c : PCode | Cons (wdec c.1) c.2} := by
  simp only [Cons, setOf_forall]
  -- `Finset ℕ` carries its discrete σ-algebra
  refine MeasurableSet.iInter fun n => ?_
  have e : {c : PCode | restrictField (oWin (sn (wdec c.1) n)) (c.2 (sn (wdec c.1) (n + 1))) =
      c.2 (sn (wdec c.1) n)} = ⋃ st : Finset ℕ × Finset ℕ,
        ({c : PCode | sn (wdec c.1) n = st.1 ∧ sn (wdec c.1) (n + 1) = st.2} ∩
          {c : PCode | restrictField (oWin st.1) (c.2 st.2) = c.2 st.1}) := by
    ext c
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro h
      exact ⟨(_, _), ⟨rfl, rfl⟩, h⟩
    · rintro ⟨st, ⟨h1, h2⟩, h⟩
      rw [h1, h2]
      exact h
  rw [e]
  refine MeasurableSet.iUnion fun st => ?_
  have hA : MeasurableSet {c : PCode | sn (wdec c.1) n = st.1 ∧ sn (wdec c.1) (n + 1) = st.2} :=
    ((measurableSet_sn_eq n st.1).preimage (measurable_wdec.comp measurable_fst)).inter
      ((measurableSet_sn_eq (n + 1) st.2).preimage (measurable_wdec.comp measurable_fst))
  by_cases hst : st.1 ⊆ st.2
  · refine hA.inter ?_
    have h1 : Measurable fun c : PCode => restrictField (oWin st.1) (c.2 st.2) :=
      (measurable_restrictField (oSet_mono hst)).comp ((measurable_pi_apply st.2).comp measurable_snd)
    have h2 : Measurable fun c : PCode => c.2 st.1 := (measurable_pi_apply st.1).comp measurable_snd
    exact (h1.prodMk h2) measurableSet_diagonal
  · convert MeasurableSet.empty
    ext c
    simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨h1, h2⟩ -
    exact hst (h1 ▸ h2 ▸ sn_mono _ (Nat.le_succ n))

theorem measurable_piece (φ : PlaneTest) (s : Finset ℕ) :
    Measurable fun r : Pieces => r s (asTest (oWin s) φ) := by
  have h : Measurable fun r : Pieces => r s := measurable_pi_apply s
  exact (LQGMetric.measurable_distOn_apply (asTest (oWin s) φ)).comp h

theorem measurable_piece_uncurry (φ : PlaneTest) :
    Measurable fun q : Pieces × Finset ℕ => q.1 q.2 (asTest (oWin q.2) φ) :=
  measurable_from_prod_countable_left
    (f := fun q : Pieces × Finset ℕ => q.1 q.2 (asTest (oWin q.2) φ)) (fun s => measurable_piece φ s)

theorem measurable_sn (n : ℕ) : Measurable fun c : PCode => sn (wdec c.1) n :=
  measurable_to_countable' fun s => (measurableSet_sn_eq n s).preimage
    (measurable_wdec.comp measurable_fst)

/-- The pieces at the `n`-th set of the chain, applied to a fixed plane test. -/
theorem measurable_piece_sn (n : ℕ) (φ : PlaneTest) :
    Measurable fun c : PCode => c.2 (sn (wdec c.1) n) (asTest (oWin (sn (wdec c.1) n)) φ) :=
  (measurable_piece_uncurry φ).comp (f := fun c : PCode => (c.2, sn (wdec c.1) n))
    (measurable_snd.prodMk (measurable_sn n))

theorem measurableSet_sub_sn (n : ℕ) {K : Set ℂ} :
    MeasurableSet {c : PCode | K ⊆ oSet (sn (wdec c.1) n)} :=
  measurable_sn n (MeasurableSet.of_discrete (s := {s : Finset ℕ | K ⊆ oSet s}))
theorem pdec_read (c : PCode) (φ : PlaneTest) : (pdec c).read φ =
    if tsupport φ ⊆ points (wdec c.1) ∧ Cons (wdec c.1) c.2 then
      glue (wdec c.1) c.2 (asTest (wdec c.1) φ) else 0 := by
  have e : (pdec c).read φ = if tsupport φ ⊆ points (wdec c.1) then
      glue (wdec c.1) c.2 (asTest (wdec c.1) φ) else 0 := rfl
  rw [e]
  by_cases h1 : tsupport φ ⊆ points (wdec c.1)
  · by_cases h2 : Cons (wdec c.1) c.2
    · rw [if_pos h1, if_pos (And.intro h1 h2)]
    · have e2 : glue (wdec c.1) c.2 = 0 := by unfold glue; exact dif_neg h2
      rw [if_pos h1, if_neg (fun h => h2 h.2), e2]
      rfl
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]

theorem measurable_pdec : Measurable pdec := by
  refine measurable_patch_iff.2 ⟨measurable_wdec.comp measurable_fst, fun φ => ?_⟩
  have hA : MeasurableSet {c : PCode | tsupport φ ⊆ points (wdec c.1) ∧ Cons (wdec c.1) c.2} :=
    ((measurableSet_subset_window φ.hasCompactSupport.isCompact).preimage
      (measurable_wdec.comp measurable_fst)).inter measurableSet_cons
  simp_rw [pdec_read]
  have hf : ∀ n, Measurable fun c : PCode =>
      if (tsupport φ ⊆ points (wdec c.1) ∧ Cons (wdec c.1) c.2) ∧
        tsupport φ ⊆ oSet (sn (wdec c.1) n) then
      c.2 (sn (wdec c.1) n) (asTest (oWin (sn (wdec c.1) n)) φ) else 0 := fun n =>
    Measurable.ite (p := fun c : PCode => (tsupport φ ⊆ points (wdec c.1) ∧ Cons (wdec c.1) c.2) ∧
        tsupport φ ⊆ oSet (sn (wdec c.1) n))
      (hA.inter (measurableSet_sub_sn n (K := tsupport φ))) (measurable_piece_sn n φ)
      measurable_const
  refine measurable_of_tendsto_metrizable hf ?_
  rw [tendsto_pi_nhds]
  intro c
  by_cases hc : tsupport φ ⊆ points (wdec c.1) ∧ Cons (wdec c.1) c.2
  · obtain ⟨N, hN⟩ := exists_sn φ.hasCompactSupport.isCompact hc.1
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    have hn' : tsupport φ ⊆ oSet (sn (wdec c.1) n) := hN.trans (oSet_mono (sn_mono _ hn))
    have hs : tsupport ⇑(asTest (wdec c.1) φ) ⊆ oSet (sn (wdec c.1) n) := by
      rw [coe_asTest φ hc.1]; exact hn'
    simp only [if_pos hc, if_pos (And.intro hc hn')]
    rw [glue_apply hc.2 _ hs]
    exact congrArg _ (congrArg _ (coe_asTest φ hc.1)).symm
  · refine tendsto_const_nhds.congr fun n => ?_
    rw [if_neg hc, if_neg (fun h => hc h.1)]

end IGBlueprint.Lib.N2_3
