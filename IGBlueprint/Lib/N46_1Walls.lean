import IGBlueprint.SectorGaps
import IGBlueprint.S42OccupiedData
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N34_3_StripChart
import IGBlueprint.Lib.N40_3FinAsm
import IGBlueprint.Lib.N28_4FinPolar
/-!
Node 46.1, the walls of a sector without contacts.  The closure of the packed gap is the
packed sector, and a fixed point of a sector is a.s. off both walls.
-/
set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

/-- A point of the closed upper side off the line is in the upper side. -/
theorem up_of_closure {f : ℝ → ℂ} (hf : ProperLine f) {w : ℂ} (hw : w ∈ closure (upSet f))
    (hr : w ∉ range f) : w ∈ upSet f := by
  obtain ⟨-, hdo, hd, hcov, -⟩ := hf.sides'
  have h : w ∈ upSet f ∪ downSet f := by rw [hcov]; exact hr
  refine h.resolve_right fun hwd => ?_
  obtain ⟨y, hyd, hyu⟩ := mem_closure_iff.1 hw _ hdo hwd
  exact disjoint_left.1 hd hyu hyd

/-- A point of the closed lower side off the line is in the lower side. -/
theorem down_of_closure {f : ℝ → ℂ} (hf : ProperLine f) {w : ℂ} (hw : w ∈ closure (downSet f))
    (hr : w ∉ range f) : w ∈ downSet f := by
  obtain ⟨huo, -, hd, hcov, -⟩ := hf.sides'
  have h : w ∈ upSet f ∪ downSet f := by rw [hcov]; exact hr
  refine h.resolve_left fun hwu => ?_
  obtain ⟨y, hyu, hyd⟩ := mem_closure_iff.1 hw _ huo hwu
  exact disjoint_left.1 hd hyu hyd

/-- Two disjoint lines with a nonempty gap: each lies on the gap side of the other. -/
theorem gap_sides {a c : ℝ → ℂ} (ha : ProperLine a) (hc : ProperLine c)
    (hZ : Disjoint (range a) (range c)) (hG : (upSet a ∩ downSet c).Nonempty) :
    range c ⊆ upSet a ∧ range a ⊆ downSet c := by
  obtain ⟨y, hya, hyc⟩ := hG
  obtain ⟨huo, hdo, hd, hcov, hup, hdn, ⟨Y, hY⟩, ⟨Y', hY'⟩, -⟩ := ha.sides'
  obtain ⟨huo2, hdo2, hd2, hcov2, hup2, hdn2, ⟨Z, hZu⟩, ⟨Z', hZd⟩, -⟩ := hc.sides'
  constructor
  · have h : range c ⊆ upSet a ∪ downSet a := by
      rw [hcov]; exact fun w hw h => disjoint_left.1 hZ h hw
    refine (IsPreconnected.subset_or_subset huo hdo hd h
      (isPreconnected_range hc.1)).resolve_right fun hbad => ?_
    have h2 : upSet a ⊆ upSet c ∪ downSet c := by
      rw [hcov2]
      exact fun w hw h => disjoint_left.1 hd hw (hbad h)
    have h3 : upSet a ⊆ upSet c :=
      hup.subset_left_of_subset_union huo2 hdo2 hd2 h2
        ⟨_, hY (max Y Z) (le_max_left _ _), hZu _ (le_max_right _ _)⟩
    exact disjoint_left.1 hd2 (h3 hya) hyc
  · have h : range a ⊆ upSet c ∪ downSet c := by
      rw [hcov2]; exact fun w hw h => disjoint_left.1 hZ hw h
    refine (IsPreconnected.subset_or_subset huo2 hdo2 hd2 h
      (isPreconnected_range ha.1)).resolve_left fun hbad => ?_
    have h2 : downSet c ⊆ downSet a ∪ upSet a := by
      rw [union_comm, hcov]
      exact fun w hw h => disjoint_left.1 hd2 (hbad h) hw
    have h3 : downSet c ⊆ downSet a :=
      hdn2.subset_left_of_subset_union hdo huo hd.symm h2
        ⟨_, hZd (min Y' Z') (min_le_right _ _), hY' _ (min_le_left _ _)⟩
    exact disjoint_left.1 hd hya (h3 hyc)

/-- The closure of the packed gap is the packed sector. -/
theorem closure_gap (K : ℝ) (p : Seed) (hK : 8 ≤ K) (_hp : p.sector K) (d : Walls) (l : Lens)
    (hs : sectorShape K p d) (_ho : l.occupied p d) (hd : points l.dom = sectorInterior p d) :
    closure l.room = packedSector p d := by
  obtain ⟨hl1, hl2, hG, -, -, h8, -⟩ := hs
  set a := (wallLines p d).1.pos with haa
  set c := (wallLines p d).2.pos with hcc
  have ha : ProperLine a := ⟨hl1.2.1, hl1.2.2.1, hl1.2.2.2.1, hl1.2.2.2.2⟩
  have hc : ProperLine c := ⟨hl2.2.1, hl2.2.2.1, hl2.2.2.2.1, hl2.2.2.2.2⟩
  have hZ : Disjoint (range a) (range c) := disjoint_iff_inter_eq_empty.2 (h8 hK).1
  have hGe : sectorInterior p d = upSet a ∩ downSet c := rfl
  have hCe : sectorClosed p d = closure (upSet a) ∩ closure (downSet c) := rfl
  obtain ⟨hcU, haD⟩ := gap_sides ha hc hZ (hGe ▸ hG)
  obtain ⟨huo, -, -, -, -, -, -, -, hfa⟩ := ha.sides'
  obtain ⟨-, hdo, -, -, -, -, -, -, hfc⟩ := hc.sides'
  set G := upSet a ∩ downSet c with hGG
  -- the two walls are in the closure of the gap
  have hA : range a ⊆ closure G := by
    intro w hw
    have h := hdo.inter_closure ⟨haD hw, (hfa hw).1⟩
    rwa [inter_comm] at h
  have hsub : sectorClosed p d ⊆ closure G := by
    rw [hCe]
    rintro w ⟨h1, h2⟩
    by_cases hwa : w ∈ range a
    · exact hA hwa
    have hu := up_of_closure ha h1 hwa
    by_cases hwc : w ∈ range c
    · exact huo.inter_closure ⟨hu, (hfc hwc).2⟩
    exact subset_closure ⟨hu, down_of_closure hc h2 hwc⟩
  have hsur : Function.Surjective (Complex.re ∘ a) :=
    (Complex.continuous_re.comp ha.1).surjective hl1.2.2.2.2 hl1.2.2.2.1
  -- the gap reaches both ends
  have hbig : ∀ x : ℝ, ∃ y ∈ G, x < y.re := by
    intro x
    obtain ⟨t, ht⟩ := hsur (x + 1)
    have htx : x < (a t).re := by
      change (a t).re = x + 1 at ht
      linarith
    obtain ⟨y, hy, hyG⟩ := mem_closure_iff.1 (hA ⟨t, rfl⟩) {w : ℂ | x < w.re}
      (isOpen_lt continuous_const Complex.continuous_re) htx
    exact ⟨y, hyG, hy⟩
  have hsmall : ∀ x : ℝ, ∃ y ∈ G, y.re < x := by
    intro x
    obtain ⟨t, ht⟩ := hsur (x - 1)
    have htx : (a t).re < x := by
      change (a t).re = x - 1 at ht
      linarith
    obtain ⟨y, hy, hyG⟩ := mem_closure_iff.1 (hA ⟨t, rfl⟩) {w : ℂ | w.re < x}
      (isOpen_lt Complex.continuous_re continuous_const) htx
    exact ⟨y, hyG, hy⟩
  have h1 : pt 1 ∈ closure (packed '' G) := by
    choose g hg hgr using fun n : ℕ => hbig n
    have hw : Tendsto (fun n => (g n).re) atTop atTop :=
      tendsto_atTop_mono (fun n => (hgr n).le) tendsto_natCast_atTop_atTop
    have h := N34_3.tendsto_packed (s := 1) (by norm_num) N34_3.tendsto_squeeze_atTop hw
    have h' := mem_closure_of_tendsto h
      (Eventually.of_forall fun n => mem_image_of_mem packed (hg n))
    simpa using h'
  have h2 : pt (-1) ∈ closure (packed '' G) := by
    choose g hg hgr using fun n : ℕ => hsmall (-(n : ℝ))
    have hw : Tendsto (fun n => (g n).re) atTop atBot :=
      tendsto_atBot_mono (fun n => (hgr n).le)
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have h := N34_3.tendsto_packed (s := -1) (by norm_num) N34_3.tendsto_squeeze_atBot hw
    have h' := mem_closure_of_tendsto h
      (Eventually.of_forall fun n => mem_image_of_mem packed (hg n))
    simpa using h'
  have hroom : l.room = packed '' G := by
    show packed '' points l.dom = packed '' G
    rw [hd, hGe]
  rw [hroom]
  apply Subset.antisymm
  · intro w hw
    rcases N34_3.closure_packed_gap ha hc hw with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (image_mono ?_ h))
      rw [hCe]
      exact closure_inter_subset_inter_closure _ _
  · rintro w (rfl | rfl | h)
    · exact h2
    · exact h1
    · exact (image_mono hsub).trans (image_closure_subset_closure_image N34_3.continuous_packed) h

/-- A fixed point of a sector is a.s. off its walls. -/
theorem walls_miss (K : ℝ) (p : Seed) (_hK : 8 ≤ K) (hp : p.sector K) (z : ℂ) (hz : z ≠ 0) :
    ∀ᵐ x ∂wpField p.r, ∀ w : ℂ, Complex.exp w = z → w ∈ sectorClosed p (sectorWalls p x.rep) →
      w ∈ sectorInterior p (sectorWalls p x.rep) := by
  have hg := hp.2.2.1
  have hk := N40_2Rep.sector_q_lt hp
  have off : ∀ α : ℝ, ∀ᵐ h ∂wpField p.r, ∀ w : ℂ, Complex.exp w = z →
      w ∉ range (N40_3Fin.wl p α h.rep) := by
    intro α
    have hΦ := N40_2Rep.planeVersion_spec hg hk
    obtain ⟨S, hS, hSo⟩ := N40_3Fin.exists_wall hg hk α
    have hm : ∀ᵐ y ∂entrance p, z ∉ range y.1.η := by
      have h := ae_notMem_range hg hk hz
      rw [← N24_5.Closed.map_fst_entrance hg] at h
      exact ae_of_ae_map measurable_fst.aemeasurable h
    have hz' : ∀ᵐ h ∂plaw p, z ∉ range (con (planeVersion p) α h).η :=
      ae_read hg hΦ 0 _ (Q := fun y => z ∉ range y.1.η) hm
    filter_upwards [hSo, N40_3Fin.of_plaw hg hS.seq, N40_3Fin.of_plaw hg (ae_con hg hk hΦ α),
      N40_3Fin.of_plaw hg hz'] with h h1 h2 h3 h4
    obtain ⟨j, h2⟩ := h2
    rintro w hw ⟨t, ht⟩
    have e : N40_3Fin.wl p α h.rep = line (con (planeVersion p) α h.rep) (j + 0) := by
      rw [← lf_eq (S := fun _ => S) h3 h2 0]
      show (sheets p α (originRay p α h.rep).sequence 0).pos = (sheets p α (S h.rep) 0).pos
      rw [h1]
    refine h4 ⟨t, ?_⟩
    rw [← hw, ← ht, e]
    unfold line
    rw [N29_1.exp_deck, N29_1.exp_tipLog ((logProps h3).tip t) ((logProps h3).ne t)]
  filter_upwards [off (π/2), off (3*π/2), N40_3Fin.ae_lines hp] with x h1 h2 h3
  intro w hw hc
  exact ⟨up_of_closure h3.1 hc.1 (h1 w hw), down_of_closure h3.2 hc.2 (h2 w hw)⟩

end IGBlueprint.Lib.N46_1
