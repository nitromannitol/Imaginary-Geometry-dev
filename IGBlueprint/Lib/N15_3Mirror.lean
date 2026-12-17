import IGBlueprint.Lib.N15_3Visit
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N1_3

/-!
# Node 15.3: the left upper bound, by mirror symmetry

The swapped word `w.swap` puts the right marks of `w`, negated, on the left and conversely.
Reflecting a run of `w` (`reflDrive`, `reflStage`, and Leo's `IsIntegratedSLEEvolution.reflect`)
gives a run of `w.swap`. So the chordal law of `w.swap` is the mirror image of the chordal law
of `w` (`chordal_swap`). The right upper bound for `w.swap` is then the left upper bound for `w`
(`upper_left`), and both sides together give `upper`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N15_3

open IGBlueprint IGBlueprint.Lib.N1_1

/-! ### The swapped word -/

theorem len_swap_left (w : Word) : w.swap.left.length = w.right.length := List.length_map _

theorem len_swap_right (w : Word) : w.swap.right.length = w.left.length := List.length_map _

theorem get_map' (l : List (ℝ × ℝ)) (g : ℝ × ℝ → ℝ × ℝ) (i : Fin (l.map g).length) :
    (l.map g).get i = g (l.get (Fin.cast (List.length_map _) i)) := by
  simp [List.get_eq_getElem]

theorem xL_swap (w : Word) (i : Fin w.swap.left.length) :
    w.swap.xL i = -w.xR (Fin.cast (len_swap_left w) i) :=
  congrArg Prod.fst (get_map' w.right (fun p : ℝ × ℝ => (-p.1, p.2)) i)

theorem xR_swap (w : Word) (i : Fin w.swap.right.length) :
    w.swap.xR i = -w.xL (Fin.cast (len_swap_right w) i) :=
  congrArg Prod.fst (get_map' w.left (fun p : ℝ × ℝ => (-p.1, p.2)) i)

theorem ρL_swap (w : Word) (i : Fin w.swap.left.length) :
    w.swap.ρL i = w.ρR (Fin.cast (len_swap_left w) i) := by
  have := get_map' w.right (fun p : ℝ × ℝ => (-p.1, p.2)) i
  have h2 := congrArg Prod.snd this
  exact h2

theorem ρR_swap (w : Word) (i : Fin w.swap.right.length) :
    w.swap.ρR i = w.ρL (Fin.cast (len_swap_right w) i) := by
  have := get_map' w.left (fun p : ℝ × ℝ => (-p.1, p.2)) i
  have h2 := congrArg Prod.snd this
  exact h2

theorem ordered_swap {w : Word} (hw : w.ordered) : w.swap.ordered := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · rw [xL_swap, xL_swap]
    exact neg_le_neg (h3 (show Fin.cast (len_swap_left w) i ≤ Fin.cast (len_swap_left w) j
      from hij))
  · rw [xL_swap]
    linarith [h4 (Fin.cast (len_swap_left w) i)]
  · rw [xR_swap, xR_swap]
    exact neg_le_neg (h1 (show Fin.cast (len_swap_right w) i ≤ Fin.cast (len_swap_right w) j
      from hij))
  · rw [xR_swap]
    linarith [h2 (Fin.cast (len_swap_right w) i)]

theorem sum_map_get (l : List (ℝ × ℝ)) (f : ℝ × ℝ → ℝ × ℝ) (F : ℝ × ℝ → ℝ) :
    ∑ i : Fin (l.map f).length, F ((l.map f).get i) = ∑ i : Fin l.length, F (f (l.get i)) := by
  simp only [List.get_eq_getElem]
  rw [Fin.sum_univ_fun_getElem (l.map f) F, Fin.sum_univ_fun_getElem l (fun x => F (f x)),
    List.map_map]
  rfl

theorem cum_swap_right (w : Word) (r : ℝ) : w.swap.cum .right r = w.cum .left r := by
  exact (sum_map_get w.left (fun p : ℝ × ℝ => (-p.1, p.2))
    (fun p : ℝ × ℝ => if |p.1| ≤ r then p.2 else 0)).trans
    (Finset.sum_congr rfl fun i _ => by simp only [abs_neg]; rfl)

theorem marks_swap {w : Word} {y : ℝ} (h : y ∈ w.swap.marks) : -y ∈ w.marks := by
  simp only [Word.marks, InteractingSLE.forceJumpSet, mem_insert_iff, mem_union,
    mem_range] at h ⊢
  rcases h with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · left; exact neg_zero
  · right; right
    exact ⟨Fin.cast (len_swap_left w) i, by rw [xL_swap, neg_neg]⟩
  · right; left
    exact ⟨Fin.cast (len_swap_right w) i, by rw [xR_swap, neg_neg]⟩

/-! ### Reflected runs -/

theorem evo_cast {a : ℝ} {nL nL' nR nR' : ℕ} (hL : nL = nL') (hR : nR = nR')
    {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (h : InteractingSLE.IsIntegratedSLEEvolution a xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    InteractingSLE.IsIntegratedSLEEvolution a (fun i => xL (Fin.cast hL.symm i))
      (fun i => xR (Fin.cast hR.symm i)) (fun i => ρL (Fin.cast hL.symm i))
      (fun i => ρR (Fin.cast hR.symm i)) P 𝓕 W (fun i => VL (Fin.cast hL.symm i))
      (fun i => VR (Fin.cast hR.symm i)) B ζ := by
  subst hL hR
  exact h

theorem evo_eq {a : ℝ} {nL nR : ℕ} {xL xL' ρL ρL' : Fin nL → ℝ} {xR xR' ρR ρR' : Fin nR → ℝ}
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {W W' : ℝ≥0 → Ω → ℝ} {VL VL' : Fin nL → ℝ≥0 → Ω → ℝ} {VR VR' : Fin nR → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ ζ' : Ω → ℝ≥0∞}
    (h1 : xL = xL') (h2 : xR = xR') (h3 : ρL = ρL') (h4 : ρR = ρR') (h5 : W = W')
    (h6 : VL = VL') (h7 : VR = VR') (h8 : ζ = ζ')
    (h : InteractingSLE.IsIntegratedSLEEvolution a xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    InteractingSLE.IsIntegratedSLEEvolution a xL' xR' ρL' ρR' P 𝓕 W' VL' VR' B ζ' := by
  subst h1 h2 h3 h4 h5 h6 h7 h8
  exact h

theorem evolves_swap {q : ℝ} {w : Word} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {X : Ω → Drive} {B : ℝ≥0 → Ω → ℝ}
    (h : Evolves q w P 𝓕 X B) : Evolves q w.swap P 𝓕 (reflDrive ∘ X) (-B) := by
  refine ⟨h.1, ?_⟩
  have h2 := evo_cast (len_swap_left w).symm (len_swap_right w).symm h.2.reflect
  refine evo_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h2
  · funext i; rw [xL_swap]; rfl
  · funext i; rw [xR_swap]; rfl
  · funext i; rw [ρL_swap]
  · funext i; rw [ρR_swap]
  · rfl
  · rfl
  · rfl
  · rfl

theorem frozen_swap {w : Word} {d : Drive} (h : d.frozen w) : (reflDrive d).frozen w.swap := by
  obtain ⟨hW, hV, hpad, hfr⟩ := h
  refine ⟨hW.neg, fun s i => (hV s.opp i).neg, fun s i hi => ?_, fun t ht => ?_⟩
  · have hl : (w.swap.atSide s).length = (w.atSide s.opp).length := by
      cases s
      · exact len_swap_left w
      · exact len_swap_right w
    rw [hl] at hi
    funext t
    show -d.V s.opp i t = 0
    rw [hpad s.opp i hi]
    simp
  · obtain ⟨h1, h2⟩ := hfr t ht
    exact ⟨by simp [reflDrive, h1], fun s i => by simp [reflDrive, h2]⟩

/-- **Reflection of a stage law** swaps the word. -/
theorem isStageLaw_swap {q : ℝ} {w : Word} {ν : Measure Stage} (h : IsStageLaw q w ν) :
    IsStageLaw q w.swap (ν.map reflStage) := by
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hE⟩, hae⟩, hlaw⟩ := h
  refine ⟨e, reflStage ∘ X, ⟨measurable_reflStage.comp hXm, ⟨F, -B, evolves_swap hE⟩, ?_⟩, ?_⟩
  · filter_upwards [hae] with ω hω
    exact ⟨frozen_swap hω.1, generated_refl hω.2⟩
  · refine ⟨(measurable_reflStage.comp hXm).aemeasurable, ?_⟩
    rw [← Measure.map_map measurable_reflStage hXm, hlaw.2]

/-- **Mirror symmetry of chords**: the chordal law of the swapped word is the mirror image. -/
theorem chordal_swap {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    chordal k w.swap = (chordal k w).map (cmap iso_mirror) := by
  set ν := stageLaw k w with hνdef
  have hν : IsStageLaw k w ν := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw)
  have hν' := isStageLaw_swap hν
  have hrg : ∀ᵐ x ∂ν, reflStage x ∈ PathMeasurable.good :=
    (ae_map_iff measurable_reflStage.aemeasurable PathMeasurable.measurableSet_good).1
      (N3_2.ae_good hν')
  calc chordal k w.swap = (ν.map reflStage).map Stage.path :=
        N3_2.chordal_eq hk (ordered_swap hw) hν'
    _ = (ν.map reflStage).map (fun x => Curve.ofRaw (PathMeasurable.raw x)) :=
        Measure.map_congr ((N3_2.ae_good hν').mono fun x hx => PathMeasurable.path_eq_raw hx)
    _ = ν.map ((fun x => Curve.ofRaw (PathMeasurable.raw x)) ∘ reflStage) :=
        Measure.map_map PathMeasurable.measurable_path' measurable_reflStage
    _ = ν.map (cmap iso_mirror ∘ Stage.path) := by
        refine Measure.map_congr ?_
        filter_upwards [N3_2.ae_good hν, hrg] with x h1 h2
        show Curve.ofRaw (PathMeasurable.raw (reflStage x)) = cmap iso_mirror x.path
        rw [← PathMeasurable.path_eq_raw h2, path_refl h1]
    _ = (ν.map Stage.path).map (cmap iso_mirror) :=
        (AEMeasurable.map_map_of_aemeasurable (measurable_cmap iso_mirror).aemeasurable
          (PathMeasurable.aemeasurable_path hk hw)).symm

/-! ### Mirrored curves -/

theorem finish_cmap (c : Curve) : (cmap iso_mirror c).finish = mirror c.finish :=
  N1_3.run_cmap iso_mirror c 1

theorem realTrace_cmap {c : Curve} {I : Set ℝ} (h : I ⊆ c.realTrace) :
    Neg.neg ⁻¹' I ⊆ (cmap iso_mirror c).realTrace := by
  intro y hy
  obtain ⟨t, ht, hct⟩ := h hy
  refine ⟨t, ht, ?_⟩
  rw [N1_3.run_cmap, hct]
  show mirror (pt ((-y : ℝ) : ℂ)) = pt (y : ℂ)
  rw [mirror_pt]
  congr 1
  simp

/-! ### The upper bound on both sides -/

/-- **The left upper bound.** -/
theorem upper_left {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) {I : Set ℝ} (hIo : IsOpen I)
    (hs : I ⊆ Side.left.ray) (hIm : Disjoint I w.marks)
    (hf : ∀ᵐ c ∂chordal K w, I ⊆ c.realTrace) {x : ℝ} (hx : x ∈ I) :
    w.cum .left |x| ≤ crit K := by
  have hsw := chordal_swap hK hw
  have hinv : ∀ c, cmap iso_mirror (cmap iso_mirror c) = c := cmap_invol iso_mirror mirror_mirror
  have hc' : ∀ᵐ c ∂chordal K w.swap, c.finish = pole := by
    rw [hsw]
    refine ae_map_invol (measurable_cmap iso_mirror) hinv ?_
    filter_upwards [hc] with c h
    rw [finish_cmap, h, mirror_pole]
  have hf' : ∀ᵐ c ∂chordal K w.swap, Neg.neg ⁻¹' I ⊆ c.realTrace := by
    rw [hsw]
    refine ae_map_invol (measurable_cmap iso_mirror) hinv ?_
    filter_upwards [hf] with c h
    exact realTrace_cmap h
  have hs' : Neg.neg ⁻¹' I ⊆ Side.right.ray := fun y hy => by
    have h1 : 0 < Side.left.sign * -y := hs hy
    show 0 < Side.right.sign * y
    simp only [Side.sign] at h1 ⊢
    linarith
  have hIm' : Disjoint (Neg.neg ⁻¹' I) w.swap.marks :=
    Set.disjoint_left.2 fun y hy hm => Set.disjoint_left.1 hIm hy (marks_swap hm)
  have hx' : -x ∈ Neg.neg ⁻¹' I := by
    show - -x ∈ I
    rw [neg_neg]
    exact hx
  have h := upper_right_of_pole hK (ordered_swap hw) hc' (hIo.preimage continuous_neg) hs' hIm'
    hf' hx'
  rwa [abs_neg, cum_swap_right] at h

/-- **The upper bound on either side.** -/
theorem upper {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) (s : Side) {I : Set ℝ} (hIo : IsOpen I)
    (hs : I ⊆ s.ray) (hIm : Disjoint I w.marks)
    (hf : ∀ᵐ c ∂chordal K w, I ⊆ c.realTrace) {x : ℝ} (hx : x ∈ I) :
    w.cum s |x| ≤ crit K := by
  cases s
  · exact upper_left hK hw hc hIo hs hIm hf hx
  · exact upper_right_of_pole hK hw hc hIo hs hIm hf hx

end IGBlueprint.Lib.N15_3
