import IGBlueprint.Lib.N42_4FinLin

/-!
# Node 42.4: the assembly for one field

`ranges_of`: for one field for which the walls and the lines have their properties, the lines run on the chords and exhaust them,
the three clauses of node 42.4 hold.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.PlaneDictionary (dense)
open IGBlueprint.StrictPlan (line)
open IGBlueprint.Lib.N40_4Fin (walls Two LineP isClosed_rg)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below lineArc lineArc_zero lineArc_one lineArc_mid lineArc_continuousOn arc_mem_Adm Adm Diam pk pk_mem_Adm packed_trace mem_closure_upSet mem_closure_downSet continuous_pk Icc_cases packed_eq neg_one_mem_Adm one_mem_Adm range_notMem_sides mem_range_of_notMem)
open IGBlueprint.Lib.N29_7Fin (lift_open)

variable {p : Seed} {K : ℝ} {h : PlaneField} {D : PlaneDictionary} {u : StrictPlan} {f g x : ℝ → ℂ}

/-- A path without an arc on two lines is off both lines at rational times in every interval. -/
theorem off_rat (hf : ProperLine f) (hg : ProperLine g) (hx : Continuous x)
    (H : ∀ a b, a < b → ¬ x '' Icc a b ⊆ range f ∧ ¬ x '' Icc a b ⊆ range g) {a b : ℝ} (hab : a < b) :
    ∃ s : ℚ, (s : ℝ) ∈ Ioo a b ∧ x s ∉ range f ∧ x s ∉ range g := by
  have hO : ∀ {k : ℝ → ℂ}, ProperLine k → IsOpen {t | x t ∉ range k} := fun hk =>
    ((isClosed_rg hk).isOpen_compl).preimage hx
  have key : ∀ {k : ℝ → ℂ}, (∀ a b, a < b → ¬ x '' Icc a b ⊆ range k) → ∀ {O : Set ℝ}, IsOpen O → O.Nonempty →
      ∃ t ∈ O, x t ∉ range k := by
    rintro k hk O hO ⟨t, ht⟩
    obtain ⟨e, he, h1⟩ := Metric.isOpen_iff.1 hO t ht
    obtain ⟨_, ⟨s, hs, rfl⟩, h2⟩ := not_subset.1 (hk t (t + e/2) (by linarith))
    exact ⟨s, h1 (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]), h2⟩
  obtain ⟨t, ht, h1⟩ := key (fun a b h => (H a b h).1) isOpen_Ioo (nonempty_Ioo.2 hab)
  obtain ⟨t', ht', h2⟩ := key (fun a b h => (H a b h).2) (isOpen_Ioo.inter (hO hf)) ⟨t, ht, h1⟩
  obtain ⟨_, ⟨h3, h4⟩, s, rfl⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).inter_open_nonempty _ ((isOpen_Ioo.inter (hO hf)).inter (hO hg)) ⟨t', ht', h2⟩
  exact ⟨s, h3.1, h3.2, h4⟩

/-- The plan of the angle `3` without changes. -/
theorem offers_three (D : PlaneDictionary) : D.offers rationalAngles ⟨3, []⟩ := by
  refine ⟨⟨⟨?_, ?_⟩, 3, by norm_num⟩, fun i => i.elim0⟩
  · show π / 2 < 3
    linarith [Real.pi_lt_four]
  · show (3 : ℝ) < 3 * π / 2
    linarith [Real.pi_gt_three]

theorem mem_gap (hW : Wls p h) (hF : Fct p u h) {t : ℝ} (h1 : (line u p h).pos t ∉ range (lw p h).pos)
    (h2 : (line u p h).pos t ∉ range (uw p h).pos) : (line u p h).pos t ∈ sectorInterior p (sectorWalls p h) := by
  refine ⟨?_, ?_⟩
  · by_contra h3
    exact h1 (mem_range_of_notMem hW.two.lo h3 (hF.lo.up hF.line t))
  · by_contra h3
    exact h2 (mem_range_of_notMem hW.two.up (hF.up.down hF.line t) h3)

theorem trace_line (hF : Fct p u h) : (line u p h).packedLine.trace = pt '' (lineArc (line u p h).pos '' Icc 0 1) :=
  packed_trace hF.line

/-- The path of the run is the packed line under `expPacked`. -/
theorem path_trace (hF : Fct p u h) : (run u p h).e.path.trace = expPacked '' (line u p h).packedLine.trace := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, (if t ≤ 0 then pt 0 else if t < 1 then pt ((run u p h).e.η (Real.log (t / (1 - t))))
      else pole) = expPacked (pt (lineArc (line u p h).pos t)) := by
    intro t ht
    rcases Icc_cases ht with rfl | rfl | h2
    · rw [ite_eq_left le_rfl, lineArc_zero, expPacked_neg]
    · rw [ite_eq_right (by norm_num), ite_eq_right (lt_irrefl _), lineArc_one, expPacked_one]
    · rw [ite_eq_right (not_le.2 h2.1), ite_eq_left h2.2, lineArc_mid h2, N34_5FinPrj.expPacked_pk, hF.exp]
      rfl
  have h2 : ContinuousOn (fun t => expPacked (pt (lineArc (line u p h).pos t))) (Icc 0 1) :=
    expPacked_cont.comp (lineArc_continuousOn hF.line) fun t ht => (arc_mem_Adm hF.line (Below.refl _) (Below.refl _) ht).1
  have h3 := N5_2.trace_ofFun (h2.congr h1)
  rw [trace_line hF, image_image, image_image]
  exact h3.trans (image_congr h1)

/-- The closed sector is the admissible region. -/
theorem sector_adm (hW : Wls p h) : packedSector p (sectorWalls p h) = pt '' Adm (lw p h).pos (uw p h).pos := by
  have h1 : ∀ z, z ∈ sectorClosed p (sectorWalls p h) ↔ z ∉ downSet (lw p h).pos ∧ z ∉ upSet (uw p h).pos := fun z =>
    and_congr (mem_closure_upSet hW.two.lo) (mem_closure_downSet hW.two.up)
  refine Subset.antisymm ?_ ?_
  · rintro _ (rfl | rfl | ⟨z, hz, rfl⟩)
    · exact ⟨-1, neg_one_mem_Adm, rfl⟩
    · exact ⟨1, one_mem_Adm, rfl⟩
    · exact ⟨pk z, pk_mem_Adm ((h1 z).1 hz).2 ((h1 z).1 hz).1, rfl⟩
  · rintro _ ⟨w, ⟨hw | rfl | rfl, h2, h3⟩, rfl⟩
    · obtain ⟨z, rfl⟩ : w ∈ range pk := by rw [N29_5Fin.range_pk]; exact hw
      exact Or.inr (Or.inr ⟨z, (h1 z).2 ⟨fun h => h3 ⟨z, h, rfl⟩, fun h => h2 ⟨z, h, rfl⟩⟩, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl

/-- The trace of the chord of a gap. -/
theorem gap_trace {l : Lens} (hv : l.valid) (hq : (gchord K (l.field p 0 h)).trace ⊆ closure half) :
    (l.gapChord K p h).trace = l.chart '' (gchord K (l.field p 0 h)).trace := by
  set q := graphPath K (criticalPair K) (signedIn (dual K) (shift (l.field p 0 h) (π * chi (dual K)))) with hqd
  have h1 : (gchord K (l.field p 0 h)).trace = exchange '' q.trace :=
    N6_3Fin.map_trace_of N17_2Rev.continuous_exchange q
  have h2 : ContinuousOn ((l.chart ∘ exchange) ∘ q.run) unitInterval :=
    hv.2.2.1.comp (N17_2Rev.continuous_exchange.comp_continuousOn (N1_2.continuousOn_run q)) fun t ht =>
      hq (by rw [h1]; exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
  rw [h1, image_image]
  show (Curve.ofFun ((l.chart ∘ exchange) ∘ q.run)).trace = _
  rw [N5_2.trace_ofFun h2, image_comp]
  rfl

/-- **The assembly for one field.** -/
theorem ranges_of (hW : Wls p h) (hS : sectorShape K p (sectorWalls p h))
    (hF : ∀ u, D.offers rationalAngles u → Fct p u h)
    (hin : ∀ l : Lens, l.occupied p (sectorWalls p h) → l.scaled → ∀ u, D.offers rationalAngles u →
      ∀ s : ℚ, ∀ w ∈ H, l.liftMap w = (line u p h).pos s → pt w ∈ (gchord K (l.field p 0 h)).trace)
    (hout : ∀ l : Lens, l.occupied p (sectorWalls p h) → l.scaled → ∀ w ∈ H, pt w ∈ (gchord K (l.field p 0 h)).trace →
      ∀ ε > 0, ∃ u, D.offers rationalAngles u ∧ ∃ s : ℚ, ‖l.liftMap w - (line u p h).pos s‖ < ε)
    (hch : ∀ l : Lens, l.occupied p (sectorWalls p h) → l.scaled → ChordOK K (gchord K (l.field p 0 h))) :
    strictRanges D p h = gapRanges K p h ∧ strictPhysical D p h = expPacked '' gapRanges K p h ∧
      (8 ≤ K → gapRanges K p h = packedSector p (sectorWalls p h)) := by
  obtain ⟨-, -, -, -, hlens, h8, -⟩ := hS
  have hpk : Continuous fun z => pt (pk z) := OnePoint.continuous_coe.comp continuous_pk
  have hRc : IsClosed (gapRanges K p h) := isClosed_closure
  have hval : ∀ {l : Lens}, l.occupied p (sectorWalls p h) → l.valid := fun hl => hl.1.1
  -- the point of a gap
  have hpt : ∀ z ∈ sectorInterior p (sectorWalls p h), ∃ l : Lens, l.occupied p (sectorWalls p h) ∧ l.scaled ∧
      ∃ w ∈ H, l.liftMap w = z := by
    intro z hz
    obtain ⟨l, h1, h2, h3⟩ := hlens _ ⟨z, hz, rfl⟩
    have h4 : z ∈ l.liftMap '' H := by
      rw [N29_8Lens.dom_image (hval h1), h3]; exact mem_connectedComponentIn hz
    obtain ⟨w, hw, rfl⟩ := h4
    exact ⟨l, h1, h2, w, hw, rfl⟩
  have hR : ∀ {l : Lens} {w : ℂ}, l.occupied p (sectorWalls p h) → l.scaled → w ∈ H →
      pt w ∈ (gchord K (l.field p 0 h)).trace → pt (pk (l.liftMap w)) ∈ gapRanges K p h := fun {l w} h1 h2 hw h3 => by
    refine subset_closure (Or.inr (Or.inr ⟨l, h1, h2, ?_⟩))
    rw [gap_trace (hval h1) (hch l h1 h2).half, ← (lift_open (hval h1) hw).2]
    exact mem_image_of_mem _ h3
  -- the lines run on the chords
  have hSR : strictRanges D p h ⊆ gapRanges K p h := by
    refine closure_minimal ?_ hRc
    rintro z ⟨u, hu, hz⟩
    have hf := hF u hu
    have hmid : ∀ s : ℝ, pt (pk ((line u p h).pos s)) ∈ gapRanges K p h := by
      have hcl : IsClosed {s : ℝ | pt (pk ((line u p h).pos s)) ∈ gapRanges K p h} := hRc.preimage (hpk.comp hf.line.cont)
      have hd : Dense {s : ℝ | pt (pk ((line u p h).pos s)) ∈ gapRanges K p h} := by
        refine dense_iff_exists_between.2 fun {a b} hab => ?_
        obtain ⟨s, hs, h1, h2⟩ := off_rat hW.two.lo hW.two.up hf.line.cont hf.free hab
        obtain ⟨l, h3, h4, w, hw, h5⟩ := hpt _ (mem_gap hW hf h1 h2)
        refine ⟨s, ?_, hs⟩
        show pt (pk ((line u p h).pos s)) ∈ gapRanges K p h
        rw [← h5]
        exact hR h3 h4 hw (hin l h3 h4 u hu s w hw h5)
      intro s
      have h9 := hd s
      rw [hcl.closure_eq] at h9; exact h9
    rw [trace_line hf] at hz
    obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hz
    rcases Icc_cases ht with rfl | rfl | h2
    · rw [lineArc_zero]; exact subset_closure (Or.inl rfl)
    · rw [lineArc_one]; exact subset_closure (Or.inr (Or.inl rfl))
    · rw [lineArc_mid h2]; exact hmid _
  -- the lines exhaust the chords
  have hRS : gapRanges K p h ⊆ strictRanges D p h := by
    have h3 := hF _ (offers_three D)
    have hends : pt (-1) ∈ strictRanges D p h ∧ pt 1 ∈ strictRanges D p h := by
      constructor
      · refine subset_closure ⟨_, offers_three D, ?_⟩
        rw [trace_line h3]
        exact ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, by rw [lineArc_zero]⟩
      · refine subset_closure ⟨_, offers_three D, ?_⟩
        rw [trace_line h3]
        exact ⟨_, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, by rw [lineArc_one]⟩
    refine closure_minimal ?_ isClosed_closure
    rintro z (rfl | rfl | ⟨l, h1, h2, hz⟩)
    · exact hends.1
    · exact hends.2
    · have ho := hch l h1 h2
      rw [gap_trace (hval h1) ho.half] at hz
      have hsub : (gchord K (l.field p 0 h)).trace ∩ pt '' H ⊆ closure half := inter_subset_left.trans ho.half
      have hc : ContinuousOn l.chart (closure ((gchord K (l.field p 0 h)).trace ∩ pt '' H)) :=
        (hval h1).2.2.1.mono (closure_minimal hsub isClosed_closure)
      refine closure_minimal ?_ isClosed_closure (hc.image_closure (image_mono ho.dense hz))
      rintro _ ⟨_, ⟨hw1, w, hw, rfl⟩, rfl⟩
      rw [(lift_open (hval h1) hw).2]
      have h4 : l.liftMap w ∈ closure {z | ∃ u, D.offers rationalAngles u ∧ ∃ s : ℚ, z = (line u p h).pos s} := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨u, hu, s, hs⟩ := hout l h1 h2 w hw hw1 ε hε
        exact ⟨_, ⟨u, hu, s, rfl⟩, by rwa [dist_eq_norm]⟩
      refine closure_minimal ?_ isClosed_closure (image_closure_subset_closure_image hpk (mem_image_of_mem _ h4))
      rintro _ ⟨_, ⟨u, hu, s, rfl⟩, rfl⟩
      refine subset_closure ⟨u, hu, ?_⟩
      rw [trace_line (hF u hu)]
      obtain ⟨t, ht, h5⟩ := N29_5Fin.exists_lt (s : ℝ)
      exact ⟨_, ⟨t, Ioo_subset_Icc_self ht, rfl⟩, by rw [lineArc_mid ht, h5]⟩
  have hE : strictRanges D p h = gapRanges K p h := hSR.antisymm hRS
  -- the closed sector
  set C : Set Sph := pt '' Adm (lw p h).pos (uw p h).pos with hC
  have hCc : IsCompact C := (isCompact_adm hW.two.lo hW.two.up).image OnePoint.continuous_coe
  have hEc : ContinuousOn expPacked C := by
    rintro _ ⟨w, hw, rfl⟩
    have h1 : ContinuousWithinAt (fun w : ℂ => expPacked (pt w)) (Adm (lw p h).pos (uw p h).pos) w :=
      (expPacked_cont.mono fun w hw => hw.1) w hw
    show Tendsto expPacked (𝓝[pt '' Adm (lw p h).pos (uw p h).pos] (pt w)) _
    rw [show 𝓝[pt '' Adm (lw p h).pos (uw p h).pos] (pt w) = map pt (𝓝[Adm (lw p h).pos (uw p h).pos] w) from
      (OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq _ _).symm]
    exact h1
  have hT : {z | ∃ u, D.offers rationalAngles u ∧ z ∈ (line u p h).packedLine.trace} ⊆ C := by
    rintro z ⟨u, hu, hz⟩
    rw [trace_line (hF u hu)] at hz
    obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hz
    exact ⟨_, arc_mem_Adm (hF u hu).line (hF u hu).lo (hF u hu).up ht, rfl⟩
  have hTC : strictRanges D p h ⊆ C := closure_minimal hT hCc.isClosed
  refine ⟨hE, ?_, fun hK => ?_⟩
  · have e : {z | ∃ u, D.offers rationalAngles u ∧ z ∈ (run u p h).e.path.trace} =
        expPacked '' {z | ∃ u, D.offers rationalAngles u ∧ z ∈ (line u p h).packedLine.trace} := by
      ext z
      constructor
      · rintro ⟨u, hu, hz⟩
        rw [path_trace (hF u hu)] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        exact ⟨y, ⟨u, hu, hy⟩, rfl⟩
      · rintro ⟨y, ⟨u, hu, hy⟩, rfl⟩
        exact ⟨u, hu, by rw [path_trace (hF u hu)]; exact mem_image_of_mem _ hy⟩
    rw [← hE]
    unfold strictPhysical
    rw [e]
    refine Subset.antisymm (closure_minimal (image_mono subset_closure) ?_) (hEc.mono hTC).image_closure
    exact ((hCc.of_isClosed_subset isClosed_closure hTC).image_of_continuousOn (hEc.mono hTC)).isClosed
  · refine Subset.antisymm (by rw [sector_adm hW, ← hE]; exact hTC) ?_
    obtain ⟨hZ, -⟩ := h8 hK
    have hG : ∀ z ∈ sectorInterior p (sectorWalls p h), pt (pk z) ∈ gapRanges K p h := fun z hz => by
      obtain ⟨l, h1, h2, w, hw, rfl⟩ := hpt z hz
      exact hR h1 h2 hw ((hch l h1 h2).full hK w hw)
    have hG' : ∀ z ∈ closure (sectorInterior p (sectorWalls p h)), pt (pk z) ∈ gapRanges K p h := fun z hz =>
      closure_minimal (s := sectorInterior p (sectorWalls p h)) (t := {z | pt (pk z) ∈ gapRanges K p h}) hG (hRc.preimage hpk) hz
    rintro _ (rfl | rfl | ⟨z, hz, rfl⟩)
    · exact subset_closure (Or.inl rfl)
    · exact subset_closure (Or.inr (Or.inl rfl))
    · have a1 : z ∉ downSet (lw p h).pos := (mem_closure_upSet hW.two.lo).1 hz.1
      have a2 : z ∉ upSet (uw p h).pos := (mem_closure_downSet hW.two.up).1 hz.2
      refine hG' z ?_
      by_cases h1 : z ∈ upSet (lw p h).pos
      · have h2 : z ∈ upSet (lw p h).pos ∩ closure (downSet (uw p h).pos) := ⟨h1, hz.2⟩
        exact hW.two.lo.sides.1.inter_closure h2
      · have h2 := mem_range_of_notMem hW.two.lo h1 a1
        have h3 : z ∈ downSet (uw p h).pos := by
          by_contra h3
          have h4 : z ∈ range (lw p h).pos ∩ range (uw p h).pos := ⟨h2, mem_range_of_notMem hW.two.up a2 h3⟩
          rw [show range (lw p h).pos ∩ range (uw p h).pos = ∅ from hZ] at h4
          exact h4
        exact hW.two.up.sides.2.1.closure_inter ⟨hz.1, h3⟩

end IGBlueprint.Lib.N42_4Fin
