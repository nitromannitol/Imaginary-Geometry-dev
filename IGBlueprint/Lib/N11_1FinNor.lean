import IGBlueprint.Lib.N11_1FinWord
import IGBlueprint.Lib.N7_1Norm
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N4_1Parts
import IGBlueprint.Lib.N5_2FinL
import IGBlueprint.Lib.N8_1FinTv

/-! # Node 11.1: normal words -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1FinWord

open IGBlueprint IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N11_1FinKer
open IGBlueprint.Lib.N7_1N
open InteractingSLE

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} {w w' : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {β : ℝ≥0 → Ω → ℝ}

/-- Two words with the same heights that are carried by one evolution have the same coupling. -/
theorem paired_of_evo (hk : 0 < k) (hw : w.ordered) (hw' : w'.ordered) (hG : Good k w P F X β)
    {VL : Fin w'.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w'.right.length → ℝ≥0 → Ω → ℝ}
    (hE : IsIntegratedSLEEvolution k w'.xL w'.xR w'.ρL w'.ρR P F
      (fun t ω => (X ω).W t) VL VR β (fun ω => (X ω).life))
    (hh : w.heights k = w'.heights k) : paired k w = paired k w' := by
  have hP : IsProbabilityMeasure P := hG.evol.1
  let Y : Ω → Stage := fun ω =>
    { toDrive := StageLaw.driveOf w' (fun t ω => (X ω).W t) VL VR (fun ω => (X ω).life) ω,
      η := (X ω).η }
  have hS : Measurable (fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))) :=
    comap_measurable _
  have mη : Measurable fun ω => (X ω).η :=
    (measurable_fst.comp (measurable_snd.comp hS)).comp hG.meas
  have mdη : Measurable fun ω => decide (Continuous (X ω).η) :=
    (measurable_snd.comp (measurable_snd.comp hS)).comp hG.meas
  have hYm : Measurable Y := by
    refine StageLaw.measurable_of_comap ?_
    exact (StageLaw.measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1).prodMk (mη.prodMk mdη)
  obtain ⟨hEv, hfr⟩ := StageLaw.evolves_driveOf hk hE
  have hgood : ∀ᵐ ω ∂P, StageLaw.Good k w' (fun t => β t ω) (X ω).life (fun t => (X ω).W t)
      (fun i t => VL i t ω) (fun j t => VR j t ω) := by
    filter_upwards [hE.2.2.2.2, InteractingSLE.IsIntegratedSLEEvolution.ae_tendsto_threshold hE hk]
      with ω hp hl
    exact StageLaw.mkDrive_good hp fun x hx hT => by
      obtain ⟨a, b, c, hh, -⟩ := hl x hx hT
      exact ⟨a, b, c, hh⟩
  have hG' : Good k w' P (usualAugmentation F P) Y β := by
    refine ⟨hYm, hEv, ?_⟩
    filter_upwards [hfr, hG.reg.mono fun _ h => h.2, hgood] with ω h1 h2 h3
    obtain ⟨g1, g2, g3, g4⟩ := h2
    exact ⟨h1, InteractingSLE.Sec7.IsGeneratingTrace.congr_lt g1 fun t ht => (h3.2.2 t ht).1,
      g2, g3, g4⟩
  refine law_eq hk hw hw' hG hG' ?_ (fun _ => rfl) (fun _ => rfl) ?_ hh
  · show usualAugmentation (usualAugmentation F P) P = usualAugmentation F P
    rw [Ito.usualAugmentation_eq_rightCont, Ito.nullAugmented_usualAugmentation]
    exact Filtration.IsRightContinuous.eq
  · filter_upwards [hgood] with ω h t ht
    exact (h.2.2 t ht).1

/-- **An ordered word may be replaced by its flow-line word.** -/
theorem paired_norm (hk : 0 < k) (hw : w.ordered) : paired k (fw k w) = paired k w := by
  obtain ⟨hord, hcum, -⟩ := norm_word hk hw
  set W := N6_3.seeded w with hWdef
  have hW : W.ordered := N6_3.ordered_more hw
  obtain ⟨Ω, mΩ, P, F, X, β, hG⟩ := IGBlueprint.Lib.N4_1Parts.exists_good hk hW
  have hE := hG.evol.2
  -- dropping the seeds
  have h1 : paired k W = paired k w := by
    have hL : ∀ i, i ∉ Set.range (Fin.succOrderEmb w.left.length) → W.ρL i = 0 := by
      rintro ⟨n, hn⟩ hi
      cases n with
      | zero => rfl
      | succ m => exact absurd ⟨⟨m, Nat.lt_of_succ_lt_succ hn⟩, rfl⟩ hi
    have hR' : ∀ i, i ∉ Set.range (Fin.succOrderEmb w.right.length) → W.ρR i = 0 := by
      rintro ⟨n, hn⟩ hi
      cases n with
      | zero => rfl
      | succ m => exact absurd ⟨⟨m, Nat.lt_of_succ_lt_succ hn⟩, rfl⟩ hi
    have hd := N1_1.evo_congr (xL' := w.xL) (xR' := w.xR) (ρL' := w.ρL) (ρR' := w.ρR) rfl rfl rfl
      rfl (hE.compEmb (Fin.succOrderEmb w.left.length) (Fin.succOrderEmb w.right.length) hL hR')
    exact paired_of_evo hk hW hw hG hd
      (N14_1.heights_eq_of_cum hW hw fun s r _ => N6_3.cum_more w s r)
  -- merging the marks
  obtain ⟨LM, LW, LR, LN⟩ := XL_facts hk hw
  obtain ⟨RM, RW, RR, RN⟩ := XR_facts hk hw
  have exL := N5_2.word_xL (N7_1H.stepsOf k w) k 0 0
  have exR := N5_2.word_xR (N7_1H.stepsOf k w) k 0 0
  have erL := N5_2.word_ρL (N7_1H.stepsOf k w) k 0 0
  have erR := N5_2.word_ρR (N7_1H.stepsOf k w) k 0 0
  have hlL := N5_2.word_left_length (N7_1H.stepsOf k w) k 0 0
  have hlR := N5_2.word_right_length (N7_1H.stepsOf k w) k 0 0
  have hyL : StrictAnti (fw k w).xL := fun i i' h => by
    rw [exL]
    exact InteractingSLE.Theorem14.GW0.flowLineXL_lt _ _ _ h
  have hyR : StrictMono (fw k w).xR := fun i i' h => by
    rw [exR]
    exact InteractingSLE.Theorem14.GW0.flowLineXR_lt _ _ _ h
  obtain ⟨eL, h1L, h2L, h3L⟩ := embL W.xL W.ρL (fw k w).xL (fw k w).ρL hyL
    (fun i => by rw [exL]; exact LM _) (fun i => by rw [erL, exL]; exact LW _)
    (fun j hj => by
      obtain ⟨i, hi⟩ := LR j hj
      refine ⟨Fin.cast hlL.symm i, ?_⟩
      rw [exL]
      exact (congrArg (InteractingSLE.flowLineXL (w.heights k) (N7_1H.marksF w) 0)
        (Fin.ext rfl)).trans hi)
  obtain ⟨eR, h1R, h2R, h3R⟩ := embR W.xR W.ρR (fw k w).xR (fw k w).ρR hyR
    (fun i => by rw [exR]; exact RM _) (fun i => by rw [erR, exR]; exact RW _)
    (fun j hj => by
      obtain ⟨i, hi⟩ := RR j hj
      refine ⟨Fin.cast hlR.symm i, ?_⟩
      rw [exR]
      exact (congrArg (InteractingSLE.flowLineXR (w.heights k) (N7_1H.marksF w) 0)
        (Fin.ext rfl)).trans hi)
  have ham := (hE.amalgamate hW).compEmb eL eR h3L h3R
  have hd := N1_1.evo_congr (xL' := (fw k w).xL) (xR' := (fw k w).xR) (ρL' := (fw k w).ρL)
    (ρR' := (fw k w).ρR) (funext h1L) (funext h1R) (funext h2L) (funext h2R) ham
  rw [← h1]
  exact (paired_of_evo hk hW hord hG hd (N14_1.heights_eq_of_cum hW hord fun s r _ =>
    (N6_3.cum_more w s r).trans (hcum s r).symm)).symm

theorem heights_norm (hk : 0 < k) (hw : w.ordered) : (fw k w).heights k = w.heights k := by
  obtain ⟨hord, hcum, -⟩ := norm_word hk hw
  exact N14_1.heights_eq_of_cum hord hw fun s r _ => hcum s r

/-- The marks of a flow-line word are the root and the genuine jumps. -/
theorem marks_norm (hk : 0 < k) (hw : w.ordered) {x : ℝ} (hx : x ≠ 0) :
    x ∈ (fw k w).marks ↔
      PiecewiseConstantBoundaryData.rightLim (w.heights k) x -
        PiecewiseConstantBoundaryData.leftLim (w.heights k) x ≠ 0 := by
  have hlam := lam_ne hk
  obtain ⟨-, -, LR, -⟩ := XL_facts hk hw
  obtain ⟨-, -, RR, -⟩ := XR_facts hk hw
  have exL := N5_2.word_xL (N7_1H.stepsOf k w) k 0 0
  have exR := N5_2.word_xR (N7_1H.stepsOf k w) k 0 0
  have hlL := N5_2.word_left_length (N7_1H.stepsOf k w) k 0 0
  have hlR := N5_2.word_right_length (N7_1H.stepsOf k w) k 0 0
  constructor
  · rintro (h | ⟨i, h⟩ | ⟨i, h⟩)
    · exact absurd h hx
    · rw [exL] at h
      set SL := (PiecewiseConstantBoundaryData.jumpSet (w.heights k) (N7_1H.marksF w)).filter
        (· < 0) with hSL
      have h0 : ∀ i : Fin (SL.card + 1),
          InteractingSLE.flowLineXL (w.heights k) (N7_1H.marksF w) 0 i = x → x ∈ SL := by
        intro i
        refine Fin.cases (fun h => absurd h.symm hx) (fun i h => ?_) i
        have h2 : SL.orderEmbOfFin rfl (Fin.rev i) - 0 = x := h
        rw [sub_zero] at h2
        exact h2 ▸ SL.orderEmbOfFin_mem rfl _
      have h1 := (mem_SL hk w).1 (h0 _ h)
      rw [jump_neg hk w h1.1]
      exact mul_ne_zero hlam h1.2
    · rw [exR] at h
      set SR := (PiecewiseConstantBoundaryData.jumpSet (w.heights k) (N7_1H.marksF w)).filter
        (0 < ·) with hSR
      have h0 : ∀ i : Fin (SR.card + 1),
          InteractingSLE.flowLineXR (w.heights k) (N7_1H.marksF w) 0 i = x → x ∈ SR := by
        intro i
        refine Fin.cases (fun h => absurd h.symm hx) (fun i h => ?_) i
        have h2 : SR.orderEmbOfFin rfl i - 0 = x := h
        rw [sub_zero] at h2
        exact h2 ▸ SR.orderEmbOfFin_mem rfl _
      have h1 := (mem_SR hk w).1 (h0 _ h)
      rw [jump_pos hk w h1.1]
      exact mul_ne_zero hlam h1.2
  · intro h
    rcases lt_or_gt_of_ne hx with hn | hp
    · rw [jump_neg hk w hn] at h
      have hS := (mul_ne_zero_iff.1 h).2
      obtain ⟨j, hj⟩ := exists_xL_of_S (w := N6_3.seeded w) (by rwa [S_seeded_L])
      obtain ⟨i, hi⟩ := LR j (by rwa [hj, S_seeded_L])
      refine Or.inr (Or.inl ⟨Fin.cast hlL.symm i, ?_⟩)
      rw [exL, ← hj]
      exact (congrArg (InteractingSLE.flowLineXL (w.heights k) (N7_1H.marksF w) 0)
        (Fin.ext rfl)).trans hi
    · rw [jump_pos hk w hp] at h
      have hS := (mul_ne_zero_iff.1 h).2
      obtain ⟨j, hj⟩ := exists_xR_of_S (w := N6_3.seeded w) (by rwa [S_seeded_R])
      obtain ⟨i, hi⟩ := RR j (by rwa [hj, S_seeded_R])
      refine Or.inr (Or.inr ⟨Fin.cast hlR.symm i, ?_⟩)
      rw [exR, ← hj]
      exact (congrArg (InteractingSLE.flowLineXR (w.heights k) (N7_1H.marksF w) 0)
        (Fin.ext rfl)).trans hi

theorem zero_mem_marks (w : Word) : (0 : ℝ) ∈ w.marks := mem_insert _ _

theorem ready_norm (hk : 0 < k) (hw : w.ready) : (fw k w).ready := by
  obtain ⟨hord, hcum, -⟩ := norm_word hk hw.1
  exact N5_2Fin.ready_of_cum hord fun s => by rw [hcum]; exact N8_1Fin.cum_of_ready hw s

theorem heights_right (k : ℝ) (w : Word) (x : ℝ) : ∃ c, ∀ᶠ y in 𝓝[>] x, w.heights k y = c := by
  have h1 : ∀ l : List (ℝ × ℝ), ∀ᶠ y in 𝓝[>] x, ∀ m ∈ l, (m.1 ≤ y ↔ m.1 ≤ x) := by
    intro l
    have h := (Filter.eventually_all_finite (l := 𝓝[>] x) (Finset.finite_toSet l.toFinset)
      (p := fun m y => (m.1 ≤ y ↔ m.1 ≤ x))).2 fun m _ => by
        rcases le_or_gt m.1 x with h | h
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact ⟨fun _ => h, fun _ => h.trans (le_of_lt hy)⟩
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy
          exact ⟨fun h2 => absurd hy (not_lt.2 h2), fun h2 => absurd h (not_lt.2 h2)⟩
    filter_upwards [h] with y hy m hm using hy m (by simpa using hm)
  refine ⟨w.heights k x, ?_⟩
  have hs : ∀ᶠ y in 𝓝[>] x, (y < 0 ↔ x < 0) := by
    rcases lt_or_ge x 0 with h | h
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy
      exact ⟨fun _ => h, fun _ => hy⟩
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact ⟨fun h2 => absurd h2 (not_lt.2 (h.trans (le_of_lt hy))), fun h2 => absurd h2 (not_lt.2 h)⟩
  filter_upwards [h1 w.left, h1 w.right, hs] with y h2 h3 h4
  rw [N7_1H.heights_eq, N7_1H.heights_eq]
  have e1 : (w.left.map fun m => if y < m.1 then m.2 else 0) =
      w.left.map fun m => if x < m.1 then m.2 else 0 := by
    refine List.map_congr_left fun m hm => ?_
    simp only [← not_le, h2 m hm]
  have e2 : (w.right.map fun m => if m.1 ≤ y then m.2 else 0) =
      w.right.map fun m => if m.1 ≤ x then m.2 else 0 := by
    refine List.map_congr_left fun m hm => ?_
    simp only [h3 m hm]
  rw [e1, e2]
  simp only [h4]

theorem heights_left (k : ℝ) (w : Word) (x : ℝ) : ∃ c, ∀ᶠ y in 𝓝[<] x, w.heights k y = c := by
  have h1 : ∀ l : List (ℝ × ℝ), ∀ᶠ y in 𝓝[<] x, ∀ m ∈ l, (m.1 ≤ y ↔ m.1 < x) := by
    intro l
    have h := (Filter.eventually_all_finite (l := 𝓝[<] x) (Finset.finite_toSet l.toFinset)
      (p := fun m y => (m.1 ≤ y ↔ m.1 < x))).2 fun m _ => by
        rcases lt_or_ge m.1 x with h | h
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with y hy
          exact ⟨fun _ => h, fun _ => le_of_lt hy⟩
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact ⟨fun h2 => lt_of_le_of_lt h2 hy, fun h2 => absurd h2 (not_lt.2 h)⟩
    filter_upwards [h] with y hy m hm using hy m (by simpa using hm)
  refine ⟨if x ≤ 0 then
      -(Real.pi / Real.sqrt k) * (1 + (w.left.map fun m => if x ≤ m.1 then m.2 else 0).sum)
    else (Real.pi / Real.sqrt k) * (1 + (w.right.map fun m => if m.1 < x then m.2 else 0).sum), ?_⟩
  have hs : ∀ᶠ y in 𝓝[<] x, (y < 0 ↔ x ≤ 0) := by
    rcases le_or_gt x 0 with h | h
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact ⟨fun _ => h, fun _ => lt_of_lt_of_le hy h⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with y hy
      exact ⟨fun h2 => absurd h2 (not_lt.2 (le_of_lt hy)), fun h2 => absurd h (not_lt.2 h2)⟩
  filter_upwards [h1 w.left, h1 w.right, hs] with y h2 h3 h4
  rw [N7_1H.heights_eq]
  have e1 : (w.left.map fun m => if y < m.1 then m.2 else 0) =
      w.left.map fun m => if x ≤ m.1 then m.2 else 0 := by
    refine List.map_congr_left fun m hm => ?_
    have : y < m.1 ↔ x ≤ m.1 := by rw [← not_le, h2 m hm, not_lt]
    simp only [this]
  have e2 : (w.right.map fun m => if m.1 ≤ y then m.2 else 0) =
      w.right.map fun m => if m.1 < x then m.2 else 0 := by
    refine List.map_congr_left fun m hm => ?_
    simp only [h3 m hm]
  rw [e1, e2]
  simp only [h4]

/-- **The marks of normal words correspond where the heights correspond.** -/
theorem marks_congr (hk : 0 < k) (hw : w.ordered) (hw' : w'.ordered) {φ : ℝ → ℝ} {x x' : ℝ}
    (hr : Tendsto φ (𝓝[>] x) (𝓝[>] x')) (hl : Tendsto φ (𝓝[<] x) (𝓝[<] x'))
    (hh : ∀ᶠ y in 𝓝[≠] x, w.heights k y = w'.heights k (φ y)) (hx : x ≠ 0) (hx' : x' ≠ 0) :
    x ∈ (fw k w).marks ↔ x' ∈ (fw k w').marks := by
  obtain ⟨a, ha⟩ := heights_right k w' x'
  obtain ⟨b, hb⟩ := heights_left k w' x'
  have hr0 : ∀ᶠ y in 𝓝[>] x, w.heights k y = a := by
    filter_upwards [hr.eventually ha, hh.filter_mono (nhdsWithin_mono x fun y hy => ne_of_gt hy)]
      with y h1 h2 using h2.trans h1
  have hl0 : ∀ᶠ y in 𝓝[<] x, w.heights k y = b := by
    filter_upwards [hl.eventually hb, hh.filter_mono (nhdsWithin_mono x fun y hy => ne_of_lt hy)]
      with y h1 h2 using h2.trans h1
  have e : ∀ {f : ℝ → ℝ} {l : Filter ℝ} [NeBot l] {c : ℝ}, (∀ᶠ y in l, f y = c) →
      limUnder l f = c := fun {f l _ c} h =>
    (tendsto_const_nhds.congr' (h.mono fun y hy => hy.symm)).limUnder_eq
  rw [marks_norm hk hw hx, marks_norm hk hw' hx']
  have h1 : PiecewiseConstantBoundaryData.rightLim (w.heights k) x = a := e hr0
  have h2 : PiecewiseConstantBoundaryData.leftLim (w.heights k) x = b := e hl0
  have h3 : PiecewiseConstantBoundaryData.rightLim (w'.heights k) x' = a := e ha
  have h4 : PiecewiseConstantBoundaryData.leftLim (w'.heights k) x' = b := e hb
  rw [h1, h2, h3, h4]

end IGBlueprint.Lib.N11_1FinWord
