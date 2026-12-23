import IGBlueprint.Lib.N79_1CloMov
import IGBlueprint.Lib.N79_1GwgCrv

/-!
# Node 79.1, `CutLocal`: the deterministic part

`leaves_base`: a line which continues the ray of the stub is on the inner edge during no interval.
`cut_same`: two good fields which agree off the compact set `K` have the same grown cut, if the cut of one of them leaves `K` in its window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Clo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.QGrow (Driven LineData stubAfter joined_moves strip_facts growth_det)

variable {p : PairParameters} {I : AnnularCut} {K : Set ℂ}

theorem read_contOn (hI : I.marked) {A : Curve} (htr : A.trace ⊆ I.strip ∪ I.base) :
    ContinuousOn (fun t => I.logPoint (value (A.run t))) (Icc 0 1) :=
  (strip_facts I hI).cont.comp (N79_1Gwg.run_contOn hI.2.2.2.1 htr) fun t ht =>
    Ico_subset_Icc_self (N79_1Gwg.run_left hI.2.2.2.1 htr ht).1

theorem leaves_base (hI : I.marked) {A : Curve} (hA : LineData I A) (hD : Driven I A) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ c ∈ Ioc a b, A.run c ∈ I.strip := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hS, h0, -, htr⟩ := hA
  obtain ⟨e, hg, hst, t, -, hj⟩ := hD
  have hM := hI.2.2.2.1
  set m := (a + b) / 2 with hm
  have ham : a < m := by rw [hm]; linarith
  have hmb : m < b := by rw [hm]; linarith
  have hsub : ∀ u ∈ Icc m b, u ∈ Icc (0:ℝ) 1 := fun u hu => ⟨ha.trans (ham.le.trans hu.1), hu.2.trans hb⟩
  have hbase : ∀ u ∈ Icc m b, I.logPoint (value (A.run u)) ∈ I.stub.trace := fun u hu => by
    refine (strip_facts I hI).edge _ ?_
    rcases htr ⟨u, hsub u hu, rfl⟩ with h | ⟨w, hw, h⟩
    · exact absurd h (hcon u ⟨ham.trans_le hu.1, hu.2⟩)
    · rw [← h]; exact hw
  have hfc := N80_3Fin.Grw.cont_read hI htr
  have hjoin := N79_1Gwg.stub_meet hI htr h0
  obtain ⟨j, hj1, hmove⟩ := joined_moves I A hfc hjoin
  have hjr : Curve.ofRaw j = e.prefixTo t := hj1.trans hj
  have hmm : m ∈ Icc m b := ⟨le_rfl, hmb.le⟩
  obtain ⟨σ, v, i⟩ := hmove ⟨m, hsub m hmm⟩
  obtain ⟨c, hc, hne⟩ := N79_1Gwg.no_rest hI hg hst hS htr (ha.trans ham.le) hmb hb
  obtain ⟨σ', v', i'⟩ := hmove ⟨c, hsub c hc⟩
  have hset : j '' Iic σ' = j '' Iic σ := by
    rw [i, i']
    refine Subset.antisymm (union_subset subset_union_left ?_) (union_subset_union subset_rfl (image_mono (Icc_subset_Icc le_rfl hc.1)))
    rintro _ ⟨u, hu, rfl⟩
    rcases le_total u m with h | h
    · exact Or.inr ⟨u, ⟨hu.1, h⟩, rfl⟩
    · exact Or.inl (hbase u ⟨h, hu.2.trans hc.2⟩)
  have := (IGBlueprint.Lib.N79_1RingEdge.same_hull hg hjr (s1 := σ') (s2 := σ) (by rw [hset])).2
  rw [v, v'] at this
  exact hne this

theorem cut_same (hI : I.marked) (hsep : I.separated) (hK : IsCompact K) {x y : Fld I.window}
    (e : restrictField (off I K) x = restrictField (off I K) y) {s : ℝ} {J J' : AnnularCut} (hJ : I.grownIn p x s J)
    (hJ' : I.grownIn p y s J') (hKJ : K ⊆ points J.window)
    (hx : ∀ A, I.lineBefore p x false A → Driven I A ∧ FollowsNear p I x false A)
    (hy : ∀ A, I.lineBefore p y false A → Driven I A)
    (hn : ∀ A A', I.lineBefore p y false A → I.lineBefore p y false A' → A.Prefix A' ∨ A'.Prefix A) : J' = J := by
  obtain ⟨A, hA, ho, hm, hmod, ht, hpre, T, hT, hstub, hgr⟩ := hJ
  obtain ⟨A', hA', hc'⟩ := hJ'
  obtain ⟨hD, hF⟩ := hx A hA
  have hL : LineData I A := ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩
  have htr := hA.2.2.2.1
  -- up to the time of the cut nothing of `K` is met
  have hoff : ∀ t ∈ Icc (0:ℝ) T, I.logPoint (value (A.run t)) ∉ pt '' K := by
    obtain ⟨-, -, -, -, -, -, -, h8, -, -⟩ := IGBlueprint.QGrow.line_facts I J A T hI hL hT hstub
    rintro t ht ⟨z, hz, hz'⟩
    have h1 : pt z ∈ J.region := interior_subset (s := pt ⁻¹' J.region) (hKJ hz)
    refine h1.2 fun h2 => connectedComponentIn_subset _ _ h2 ?_
    rw [h8, hz']
    refine Or.inr ⟨t / T, ⟨div_nonneg ht.1 hT.1.le, (div_le_one hT.1).2 ht.2⟩, ?_⟩
    show I.logPoint (value ((A.part 0 T).run (t / T))) = _
    rw [N48_3Fin.part_run A ⟨hT.1.le, hT.2.le⟩ ⟨div_nonneg ht.1 hT.1.le, (div_le_one hT.1).2 ht.2⟩, mul_div_cancel₀ _ hT.1.ne']
  -- nor for a short time after it
  have hcl : IsClosed (pt '' K) := (hK.image OnePoint.continuous_coe).isClosed
  have hTI : T ∈ Icc (0:ℝ) 1 := ⟨hT.1.le, hT.2.le⟩
  have h1 : ∀ᶠ t in 𝓝[Icc (0:ℝ) 1] T, I.logPoint (value (A.run t)) ∉ pt '' K :=
    (read_contOn hI htr T hTI).eventually (hcl.isOpen_compl.mem_nhds (hoff T ⟨hT.1.le, le_rfl⟩))
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  obtain ⟨T₁, hT₁, hstr⟩ := leaves_base hI hL hD hT.1.le (show T < min (T + δ / 2) ((T + 1) / 2) from
    lt_min (by linarith) (by linarith [hT.2])) ((min_le_right _ _).trans (by linarith [hT.2]))
  have hT1 : T₁ ∈ Ioo (0:ℝ) 1 := ⟨hT.1.trans hT₁.1, (hT₁.2.trans (min_le_right _ _)).trans_lt (by linarith [hT.2])⟩
  have hoff1 : ∀ t ∈ Icc (0:ℝ) T₁, I.logPoint (value (A.run t)) ∉ pt '' K := fun t ht => by
    rcases le_total t T with h | h
    · exact hoff t ⟨ht.1, h⟩
    · refine h2 ⟨?_, ⟨ht.1, ht.2.trans hT1.2.le⟩⟩
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
      have := ht.2.trans (hT₁.2.trans (min_le_left _ _))
      linarith
  have hB : I.lineBefore p y false (A.part 0 T₁) := by
    refine ⟨N4_5B.simple_part hA.1 le_rfl hT1.1 hT1.2.le, ?_, ?_, ?_, follows_move hI hK e hA.1 hF htr hT1 hoff1⟩
    · rw [N31_6.start_part]; exact hA.2.1
    · rw [N31_6.finish_part]; exact hstr
    · rw [N15_1.trace_part A le_rfl hT1.1.le hT1.2.le]
      exact (image_mono (Icc_subset_Icc le_rfl hT1.2.le)).trans htr
  have hq : T / T₁ ∈ Ioo (0:ℝ) 1 := ⟨div_pos hT.1 hT1.1, (div_lt_one hT1.1).2 hT₁.1⟩
  have hpp : (A.part 0 T₁).part 0 (T / T₁) = A.part 0 T := by
    rw [N50_2Fin.TailE.part_part A ⟨hT1.1.le, hT1.2.le⟩ ⟨le_rfl, zero_le_one⟩ ⟨hq.1.le, hq.2.le⟩, mul_zero, mul_div_cancel₀ _ hT1.1.ne']
  have hc : I.growthCut (A.part 0 T₁) s J :=
    ⟨ho, hm, hmod, ht, hpre, T / T₁, hq, by rw [hpp]; exact hstub, by rw [hpp]; exact hgr⟩
  exact (growth_det p I J J' y s _ A' hI hsep hB hA' (hy _ hB) (hy _ hA') (hn _ _ hB hA') hc hc').symm

end IGBlueprint.Lib.N79_1Clo
