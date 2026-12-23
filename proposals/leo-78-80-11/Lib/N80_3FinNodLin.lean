import IGBlueprint.Lib.N80_3FinNodTip
import IGBlueprint.Lib.N79_1TwoGraphs
import IGBlueprint.Lib.N79_1Nest
import IGBlueprint.Lib.N80_3FinFolRed
import IGBlueprint.Lib.N79_1PosPts
import IGBlueprint.Lib.RepDisk
import IGBlueprint.Lib.N34_2_Angles

/-!
# Node 80.3: the clauses of `linesGiven` which it uses

`linesExist_of`: both lines exist up to every level (from `ref_follows` for the first line, from `line_reference_second` for the second).
`graph_unique`: a field has one graph for each path (from `lines_nested`). No cut has to be matched here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin.Nod

open IGBlueprint IGBlueprint.QLines
open N79_1Graphs (cl isClosed_cl pt_mem_cl Geom)

variable {p : PairParameters} {I : AnnularCut} {h : Fld I.window} {s : Bool}

/-- The initial piece up to the first visit visits the set only at its end. -/
theorem first_part {A : Curve} {S : Set Sph} (h0 : 0 < A.firstTime S) (h1 : A.firstTime S ≤ 1) : (A.part 0 (A.firstTime S)).firstTime S = 1 := by
  refine le_antisymm (csInf_le ⟨0, ?_⟩ (mem_insert _ _)) (le_csInf ⟨1, mem_insert _ _⟩ ?_)
  · rintro x (rfl | hx)
    exacts [zero_le_one, hx.1.1]
  · rintro t (rfl | ⟨ht, hr⟩)
    · exact le_rfl
    · rw [N1_1.part_run A ⟨h0.le, h1⟩ ht] at hr
      have h2 : A.firstTime S ≤ A.firstTime S * t := csInf_le ⟨0, by rintro x (rfl | hx); exacts [zero_le_one, hx.1.1]⟩
        (mem_insert_of_mem _ ⟨⟨mul_nonneg h0.le ht.1, (mul_le_mul h1 ht.2 ht.1 zero_le_one).trans_eq (one_mul 1)⟩, hr⟩)
      by_contra hc
      nlinarith [not_le.1 hc]

theorem start_re : ((if s then I.force else I.driver) * Complex.I : ℂ).re = 0 := by simp

/-- A graph, without the field, is `Geom`. -/
theorem geom_of {A : Curve} (hA : I.graphAt p h s A) : Geom I.modulus ((if s then I.force else I.driver) * Complex.I) A :=
  ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1⟩

/-- **A field has one graph for each path**, if its lines are nested. -/
theorem graph_unique (hm : 0 < I.modulus) (hn : ∀ A B, I.lineBefore p h s A → I.lineBefore p h s B → A.Prefix B ∨ B.Prefix A) {A B : Curve}
    (hA : I.graphAt p h s A) (hB : I.graphAt p h s B) : A = B := by
  have stop : ∀ {C : Curve}, I.graphAt p h s C → ∀ x ∈ Ioo 0 I.modulus, C.firstTime (cl x) ∈ Ioo (0 : ℝ) 1 ∧
      I.lineBefore p h s (C.part 0 (C.firstTime (cl x))) ∧ (C.part 0 (C.firstTime (cl x))).finish ∈ cl x ∧
        (C.part 0 (C.firstTime (cl x))).firstTime (cl x) = 1 := fun {C} hC x hx => by
    obtain ⟨h1, h2, -, h4⟩ := N79_1Graphs.stop_of_geom hm start_re (geom_of hC) hx
    refine ⟨h1, ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, N79_1RulWll.follows_part hC.1 hC.2.2.2.2.2 h1⟩, ?_, first_part h1.1 h1.2.le⟩
    rw [N60_4Fin.part_finish]
    obtain ⟨w, hw, e⟩ := h2
    rw [← e]; exact pt_mem_cl.2 hw
  have same : ∀ x ∈ Ioo 0 I.modulus, A.part 0 (A.firstTime (cl x)) = B.part 0 (B.firstTime (cl x)) := fun x hx => by
    obtain ⟨-, a1, a2, a3⟩ := stop hA x hx
    obtain ⟨-, b1, b2, b3⟩ := stop hB x hx
    rcases hn _ _ a1 b1 with h1 | h1
    · exact N79_1Nest.eq_of_prefix_of_firstTime a2 b3 h1
    · exact (N79_1Nest.eq_of_prefix_of_firstTime b2 a3 h1).symm
  have sub : ∀ {C E : Curve}, I.graphAt p h s C → I.graphAt p h s E →
      (∀ x ∈ Ioo 0 I.modulus, C.part 0 (C.firstTime (cl x)) = E.part 0 (E.firstTime (cl x))) → C.run '' Icc 0 1 ⊆ E.run '' Icc 0 1 := by
    intro C E hC hE he
    have hcl : IsClosed (E.run '' Icc (0 : ℝ) 1) := (isCompact_Icc.image (N60_4Fin.run_cont E)).isClosed
    have h1 : ∀ t ∈ Ico (0 : ℝ) 1, C.run t ∈ E.run '' Icc 0 1 := fun t ht => by
      have h2 : ∀ n : ℕ, I.modulus - I.modulus / ((n : ℝ) + 2) ∈ Ioo 0 I.modulus := fun n => by
        have h3 : (1 : ℝ) < (n : ℝ) + 2 := by have := n.cast_nonneg (α := ℝ); linarith
        have h4 := div_lt_self hm h3
        have h5 : 0 < I.modulus / ((n : ℝ) + 2) := div_pos hm (by linarith)
        exact ⟨by linarith, by linarith⟩
      have h3 : Tendsto (fun n : ℕ => I.modulus - I.modulus / ((n : ℝ) + 2)) atTop (𝓝 I.modulus) := by
        have h4 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop h4)
      obtain ⟨n, hn⟩ := ((N79_1Graphs.stop_tendsto hm start_re (geom_of hC) h2 h3).eventually (lt_mem_nhds ht.2)).exists
      have c1 := (stop hC _ (h2 n)).1
      have e1 := (stop hE _ (h2 n)).1
      have h4 : C.run t ∈ (C.part 0 (C.firstTime (cl (I.modulus - I.modulus / ((n : ℝ) + 2))))).trace := by
        rw [N60_4Fin.part_tr C le_rfl c1.1.le c1.2.le]; exact ⟨t, ⟨ht.1, hn.le⟩, rfl⟩
      rw [he _ (h2 n), N60_4Fin.part_tr E le_rfl e1.1.le e1.2.le] at h4
      exact image_mono (Icc_subset_Icc_right e1.2.le) h4
    have h2 : Icc (0 : ℝ) 1 ⊆ C.run ⁻¹' (E.run '' Icc 0 1) := by
      have h3 := closure_minimal (s := Ico (0 : ℝ) 1) h1 (hcl.preimage (N60_4Fin.run_cont C))
      rwa [closure_Ico (zero_ne_one (α := ℝ))] at h3
    exact image_subset_iff.2 h2
  have h0 : A.run 0 = B.run 0 := hA.2.1.trans hB.2.1.symm
  have h1 := N79_1Nest.part_eq_part hA.1 hB.1 (s := 1) (t := 1) ⟨one_pos, le_rfl⟩ ⟨one_pos, le_rfl⟩
    ((sub hA hB same).antisymm (sub hB hA fun x hx => (same x hx).symm)) h0
  rwa [N60_4Fin.part_all, N60_4Fin.part_all] at h1

/-- A line which ends at a level has an initial piece which visits the level only at its end. -/
theorem stopped_of {A : Curve} {x : ℝ} (hx : x ∈ Ioo 0 I.modulus) (hA : I.lineBefore p h s A) (hf : A.finish ∈ QLines.level x) :
    ∃ B, StoppedLine p I h s x B := by
  have hp : ∀ t ∈ Icc (0 : ℝ) 1, (A.run t ∈ cl x ↔ A.run t ∈ QLines.level x) := fun t ht => by
    rcases hA.2.2.2.1 ⟨t, ht, rfl⟩ with ⟨w, -, e⟩ | ⟨w, -, e⟩ <;>
    · rw [← e]; exact pt_mem_cl.trans (N79_1Graphs.pt_mem_level (x := x)).symm
  have he : A.firstTime (cl x) = A.firstTime (QLines.level x) := by
    unfold Curve.firstTime
    congr 2
    ext t
    exact and_congr_right fun ht => hp t ht
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  obtain ⟨h2, h3, -⟩ := N79_1Graphs.firstTime_mem (isClosed_cl x) ⟨1, h1, (hp 1 h1).2 hf⟩
  rw [hp _ h2, he] at h3
  rw [he] at h2
  have h4 : A.firstTime (QLines.level x) ≠ 0 := fun h0 => by
    rw [h0, show A.run 0 = I.start s from hA.2.1] at h3
    have := (N79_1Graphs.pt_mem_level (x := x)).1 h3
    rw [start_re] at this
    exact hx.1.ne this
  refine ⟨A.part 0 (A.firstTime (QLines.level x)), line_prefix hA ⟨_, h2, rfl⟩ ?_, ?_, first_part (lt_of_le_of_ne h2.1 h4.symm) h2.2⟩
  · rw [N60_4Fin.part_finish]
    obtain ⟨w, hw, e⟩ := h3
    exact ⟨w, by show w.re ∈ Ioo 0 I.modulus; rw [show w.re = x from hw]; exact hx, e⟩
  · rw [N60_4Fin.part_finish]; exact h3

/-- **The first line exists up to every level.** -/
theorem first_exists (hT : Fol.TipLine) (hp : p.good) (hI : I.marked) (hs : I.separated) {x : ℝ} (hx : x ∈ Ioo 0 I.modulus) :
    ∀ᵐ h ∂I.gaussian p, ∃ A, StoppedLine p I h false x A := by
  have ht : TipRead I := hI.2.2.2.2.2.2.2.1
  have hx' : mid I x ∈ Ioo 0 I.modulus := by unfold mid; exact ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  have hk := RepDisk.diskKernels_diskK (b := 0) (C := refC p) hp.1.1
  have ha := ref_ordered p I hp hI hs ht
  have h1 : (diskK p.q 0 (refC p) (refWord p I)).map Prod.fst = radial p.q 0 (refWord p I) := by
    have := N34_2.diskKernels_fst hk ha
    rwa [zero_div] at this
  have h2 : (diskK p.q 0 (refC p) (refWord p I)).map Prod.snd = refLaw p I := (hk.2 _ ha).1.2
  have hprob : IsProbabilityMeasure (diskK p.q 0 (refC p) (refWord p I)) := hk.1.2 _ ha
  have hcont : ∀ᵐ y ∂diskK p.q 0 (refC p) (refWord p I), Continuous y.1.W ∧ ∀ i, Continuous (y.1.V i) := by
    have h := N24_2.ae_radial_cont (μ := 0) hp.1.1 (N79_1Fed.ref_legal hp hI hs ht)
    rw [← h1] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  obtain ⟨-, hle, hac⟩ := collar_equivalent p I hp hI hs ht _ hx'
  obtain ⟨hd, hi, hm, hb⟩ := ref_chart p I hp hI hs ht _ hx'
  have hT' : Measurable (toCollar p I (mid I x)) := N27_1.measurable_pullAdd_fixed hd hi hm hb
  have : StandardBorelSpace (Fld (collar I (mid I x))) := LQGMetric.standardBorelSpace_distOn _
  have h6 := ae_map_pair (hT'.comp measurable_snd) hcont
    (q := fun c => ∀ k : Fld I.window, restrictField (collar I (mid I x)) k = c → ∃ A, StoppedLine p I k false x A) (by
      filter_upwards [hT p I hp hI hs ht x hx _ hk] with y hy k hk'
      obtain ⟨τ, hτ, P, g1, g2, -, g4, g5⟩ := hy
      have g6 : 0 < (P τ).re := g4 ▸ hx.1
      have g7 := (g5 k hk' τ le_rfl hτ g6).1
      refine stopped_of hx g7 ?_
      have hc : ContinuousOn (fun s : ℝ => pt (P (s.toNNReal * τ))) unitInterval :=
        OnePoint.continuous_coe.comp_continuousOn (g1.comp (continuous_real_toNNReal.mul continuous_const).continuousOn fun v hv =>
          ⟨zero_le, mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 hv.2)⟩)
      obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked hc
      rw [show (Curve.ofFun fun s : ℝ => pt (P (s.toNNReal * τ))).finish = pt (P τ) from hκ.finish.trans (by simp)]
      exact ⟨P τ, g4, rfl⟩)
  rw [← Measure.map_map hT' measurable_snd, h2] at h6
  exact (ae_of_ae_map (N25_2.measurable_restrictField hle).aemeasurable (hac.ae_le h6)).mono fun k hk' => hk' k rfl

/-- **The second line exists up to every level.** -/
theorem second_exists (hS : type_of% @QLines.line_reference_second) (hp : p.good) (hI : I.marked) (hs : I.separated) {x : ℝ}
    (hx : x ∈ Ioo 0 I.modulus) : ∀ᵐ h ∂I.gaussian p, ∃ A, StoppedLine p I h true x A := by
  have ht : TipRead I := hI.2.2.2.2.2.2.2.1
  have hx' : (x + I.modulus) / 2 ∈ Ioo 0 I.modulus := ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  obtain ⟨hμ, hle, hac⟩ := collar_equivalent p I hp hI hs ht _ hx'
  obtain ⟨ν', hν', hf, hR⟩ := hS p I hp hI hs ht x hx
  rw [← hf] at hac
  obtain ⟨ν, hν, hfst, hR'⟩ := transfer (I.gaussian p) (restrictField (collar I ((x + I.modulus) / 2)))
    (IGBlueprint.Lib.N25_2.measurable_restrictField hle) ν' hac (R := fun h A => StoppedLine p I h true x A) hR
  rw [← ν.disintegrate ν.condKernel, ] at hR'
  have h1 := Measure.ae_ae_of_ae_compProd hR'
  rw [hfst] at h1
  exact h1.mono fun h hh => hh.exists

/-- **Both lines exist up to every level**, the second clause of `linesGiven`. -/
theorem linesExist_of (hT : Fol.TipLine) (hS : type_of% @QLines.line_reference_second) (hp : p.good) (hI : I.marked) (hs : I.separated) :
    N79_1Pos.LinesExist p I := by
  intro s n hn
  have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hx : I.modulus - 1 / ((n : ℝ) + 1) ∈ Ioo 0 I.modulus := ⟨by linarith, by linarith⟩
  have key : ∀ᵐ h ∂I.gaussian p, ∃ A, StoppedLine p I h s (I.modulus - 1 / ((n : ℝ) + 1)) A := by
    cases s
    exacts [first_exists hT hp hI hs hx, second_exists hS hp hI hs hx]
  filter_upwards [key] with h ⟨A, h1, ⟨w, hw, e⟩, h3⟩
  exact ⟨A, h1, ⟨w, e.symm, hw⟩, h3⟩

end IGBlueprint.Lib.N80_3Fin.Nod
