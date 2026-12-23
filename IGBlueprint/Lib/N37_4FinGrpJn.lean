import IGBlueprint.Lib.N37_4FinGrpVis
import IGBlueprint.Lib.N37_4FinRay

/-!
# Node 37.4: the parts determine the ray

`geometry_eq`: two rays which run through the faces of the first ray in the order of the faces, visit the same faces and have the same
parts there, have the same geometry. `joinStep` follows from `PassStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin
open IGBlueprint.Lib.N28_2Fin (Fine low_alive isOpen_alive)

variable {p : Seed} {U : Window} {a q q' : Ray} {D₀ : Window → SlitFace}

theorem geometry_apply (h : Fine U q) (n : ℕ) : Ray.geometry U 0 q n = Ray.betweenCuts U q none (Ray.endTime U q n) := by
  rw [cut_none h (endTime_alive n) (head_cont h (endTime_alive n))]
  show ((q n).prefixTo ((q n).exitTime (exhauster (around U 0) n))).map (translate 0) = _
  rw [map_zero, N25_6Fin.around_zero]
  refine N62_7Fin.ofFun_congr (head_cont h (endTime_alive n)) fun u hu => ?_
  unfold headF
  by_cases h0 : u ≤ 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0]
    rw [(h.walks.read (show Ray.endTime U q n + Real.log u ≤ Ray.endTime U q n by linarith [log_nonpos' hu.2 (not_le.1 h0)])).2]
    rfl

/-- A visited point off the first ray lies in a face. -/
theorem face_of {t : ℝ} (ht : t ∈ Alive U q) (hoff : posAt U q t ∈ points U \ Ray.rangeAt U 0 a)
    (ho : IsOpen (points U \ Ray.rangeAt U 0 a)) : ∃ C, Face U a C ∧ t ∈ Ray.inFace U q C :=
  ⟨⟨connectedComponentIn (points U \ Ray.rangeAt U 0 a) (posAt U q t), ho.connectedComponentIn⟩, ⟨_, hoff, rfl⟩,
    mem_inFace.2 ⟨ht, mem_connectedComponentIn hoff⟩⟩

section Pair

variable (h : Fine U q) (h' : Fine U q') (hD : SlitFace.decomposition p U a D₀) (P : Passes U a q D₀) (P' : Passes U a q' D₀)
  (ho : IsOpen (points U \ Ray.rangeAt U 0 a))
include h P ho

omit h in
/-- The visits of the faces are dense in an open set of times. -/
theorem visits_dense {T : Set ℝ} (hT : IsOpen T) (hTA : T ⊆ Alive U q) :
    T ⊆ closure (⋃ C : {C : Window // Face U a C ∧ Enters U q C}, Ray.inFace U q C.1 ∩ T) := by
  intro t ht
  refine mem_closure_iff.2 fun O hO htO => ?_
  obtain ⟨s, hs, hs1, hs2⟩ := mem_closure_iff.1 (P.dense (hTA ht)) (O ∩ T) (hO.inter hT) ⟨htO, ht⟩
  rw [N27_6Fin.atPoint_zero] at hs2
  obtain ⟨C, hC, hsC⟩ := face_of hs1 hs2 ho
  exact ⟨s, hs.1, mem_iUnion.2 ⟨⟨C, hC, s, hsC⟩, hsC, hs.2⟩⟩

include h' hD P' in
/-- **Two rays with the same parts, up to a time**: a change of clock. -/
theorem clk_faces (hE : ∀ C, Face U a C → (Enters U q C ↔ Enters U q' C)) {T T' : Set ℝ} (hT : IsOpen T) (hT' : IsOpen T')
    (hTA : T ⊆ Alive U q) (hTA' : T' ⊆ Alive U q') (hTc : T.OrdConnected) (hTc' : T'.OrdConnected)
    (hφ : ∀ C, Face U a C → Enters U q C → ∃ φ : ℝ → ℝ, StrictMonoOn φ (Ray.inFace U q C ∩ T) ∧
      φ '' (Ray.inFace U q C ∩ T) = Ray.inFace U q' C ∩ T' ∧ ∀ t ∈ Ray.inFace U q C ∩ T, posAt U q' (φ t) = posAt U q t) :
    ∃ Φ : ℝ → ℝ, StrictMonoOn Φ T ∧ Φ '' T = T' ∧ ∀ t ∈ T, posAt U q' (Φ t) = posAt U q t := by
  let ι := {C : Window // Face U a C ∧ Enters U q C}
  choose φ h1 h2 h3 using fun C : ι => hφ C.1 C.2.1 C.2.2
  have hord : ∀ C V : ι, C ≠ V →
      ((∀ s ∈ Ray.inFace U q C.1 ∩ T, ∀ t ∈ Ray.inFace U q V.1 ∩ T, s < t) ∧
        ∀ s ∈ Ray.inFace U q' C.1 ∩ T', ∀ t ∈ Ray.inFace U q' V.1 ∩ T', s < t) ∨
      ((∀ s ∈ Ray.inFace U q C.1 ∩ T, ∀ t ∈ Ray.inFace U q V.1 ∩ T, t < s) ∧
        ∀ s ∈ Ray.inFace U q' C.1 ∩ T', ∀ t ∈ Ray.inFace U q' V.1 ∩ T', t < s) := fun C V hne => by
    have hne' : C.1 ≠ V.1 := fun he => hne (Subtype.ext he)
    rcases hD.2 C.1 V.1 C.2.1 V.2.1 hne' with ho | ho
    · exact Or.inl ⟨fun s hs t ht => P.order _ _ C.2.1 V.2.1 ho s hs.1 t ht.1, fun s hs t ht => P'.order _ _ C.2.1 V.2.1 ho s hs.1 t ht.1⟩
    · exact Or.inr ⟨fun s hs t ht => P.order _ _ V.2.1 C.2.1 ho t ht.1 s hs.1, fun s hs t ht => P'.order _ _ V.2.1 C.2.1 ho t ht.1 s hs.1⟩
  have hd' : T' ⊆ closure (⋃ C : ι, Ray.inFace U q' C.1 ∩ T') := by
    refine (visits_dense P' ho hT' hTA').trans (closure_mono (iUnion_subset fun C => ?_))
    exact subset_iUnion (fun C : ι => Ray.inFace U q' C.1 ∩ T') ⟨C.1, C.2.1, (hE C.1 C.2.1).2 C.2.2⟩
  obtain ⟨Φ, k1, k2, k3, -⟩ := join_pieces hT hTc hT' hTc'
    (fun t ht => (h.walks.continuousAt_pos (hTA ht)).continuousWithinAt)
    (fun t ht => (h'.walks.continuousAt_pos (hTA' ht)).continuousWithinAt)
    (I := fun C : ι => Ray.inFace U q C.1 ∩ T) (I' := fun C : ι => Ray.inFace U q' C.1 ∩ T')
    (fun _ => inter_subset_right) (fun _ => inter_subset_right) (visits_dense P ho hT hTA) hd'
    hord h1 h2 h3
  exact ⟨Φ, k1, k2, k3⟩

omit ho in
include hD in
/-- The other visits come before the cut of an unfinished visit. -/
theorem before_cut {L C : Window} (hL : Face U a L) (hC : Face U a C) (hLe : Enters U q L) (hCe : Enters U q C) (hl : ¬ Leaves U q L)
    (hne : C ≠ L) (n : ℕ) : Leaves U q C ∧ Ray.inFace U q C ⊆ Iio (upto U q L n) := by
  have hCL : (D₀ C).inOrder (D₀ L) := by
    rcases hD.2 C L hC hL hne with h1 | h1
    · exact h1
    · exact absurd (P.before C L hC hL h1 hCe).2 hl
  refine ⟨(P.before L C hL hC hCL hLe).2, fun t ht => ?_⟩
  obtain ⟨s, hs, hts⟩ := exists_above (inFace_open h) ht
  have h1 : ∀ r ∈ Ray.visitTimes U q L, s ≤ r := lower_visit fun r hr => (P.order C L hC hL hCL s hs r hr).le
  have hb : BddBelow (Ray.visitTimes U q L) := ⟨s, h1⟩
  obtain ⟨r, hr⟩ := hLe
  have h2 := (upto_stays (n := n) h ⟨r, hr⟩ hl).2.2 _ (entry_some hb)
  exact (hts.trans_le (le_csInf ⟨r, inFace_visit hr⟩ h1)).trans_le h2

include h' hD P' in
/-- **The parts determine the geometry.** -/
theorem geometry_eq (hE : ∀ C, Face U a C → (Enters U q C ↔ Enters U q' C))
    (hR : ∀ C, Face U a C → Enters U q C → resp U q C = resp U q' C) : Ray.geometry U 0 q = Ray.geometry U 0 q' := by
  funext n
  -- the sets of times
  obtain ⟨T, T', hT, hT', hlow, hlow', hTA, hTA', hn, Φ, k1, k2, k3⟩ : ∃ T T' : Set ℝ, IsOpen T ∧ IsOpen T' ∧
      (∀ t ∈ T, Iic t ⊆ T) ∧ (∀ t ∈ T', Iic t ⊆ T') ∧ T ⊆ Alive U q ∧ T' ⊆ Alive U q' ∧ Ray.endTime U q n ∈ T ∧ ∃ Φ : ℝ → ℝ,
        StrictMonoOn Φ T ∧ Φ '' T = T' ∧ ∀ t ∈ T, posAt U q' (Φ t) = posAt U q t := by
    by_cases hc : ∃ L, Face U a L ∧ Enters U q L ∧ ¬ Leaves U q L
    · obtain ⟨L, hL, hLe, hl⟩ := hc
      have hLe' := (hE L hL).1 hLe
      have hl' : ¬ Leaves U q' L := fun hx => hl ((leaves_iff (hR L hL hLe)).2 hx)
      have hup := upto_stays (n := n + 1) h hLe hl
      have low : ∀ (r : Ray) (u : ℝ), ∀ t ∈ Alive U r ∩ Iio u, Iic t ⊆ Alive U r ∩ Iio u := fun r u t ht s hs =>
        ⟨low_alive ht.1 hs, lt_of_le_of_lt (mem_Iic.1 hs) ht.2⟩
      refine ⟨Alive U q ∩ Iio (upto U q L (n + 1)), Alive U q' ∩ Iio (upto U q' L (n + 1)), (isOpen_alive h.walks).inter isOpen_Iio,
        (isOpen_alive h'.walks).inter isOpen_Iio, low _ _, low _ _, inter_subset_left, inter_subset_left,
        ⟨endTime_alive n, (h.walks.strict n).trans_le hup.2.1⟩, clk_faces h h' hD P P' ho hE ((isOpen_alive h.walks).inter isOpen_Iio)
          ((isOpen_alive h'.walks).inter isOpen_Iio) inter_subset_left inter_subset_left (ordConnected_alive.inter ordConnected_Iio)
          (ordConnected_alive.inter ordConnected_Iio) fun C hC hCe => ?_⟩
      have hsub : ∀ (r : Ray) (u : ℝ), Ray.inFace U r C ∩ (Alive U r ∩ Iio u) = Ray.inFace U r C ∩ Iio u := fun r u => by
        ext t; exact ⟨fun ht => ⟨ht.1, ht.2.2⟩, fun ht => ⟨ht.1, ht.1.1, ht.2⟩⟩
      rw [hsub, hsub]
      by_cases hCL : C = L
      · subst hCL
        exact clk_stays h h' hCe ((hE C hC).1 hCe) hl (hR C hC hCe) (n + 1)
      · obtain ⟨j1, j2⟩ := before_cut h hD P hL hC hLe hCe hl hCL (n + 1)
        obtain ⟨-, j3⟩ := before_cut h' hD P' hL hC hLe' ((hE C hC).1 hCe) hl' hCL (n + 1)
        rw [inter_eq_left.2 j2, inter_eq_left.2 j3]
        exact clk_leaves h h' hCe ((hE C hC).1 hCe) j1 (hR C hC hCe)
    · push Not at hc
      refine ⟨Alive U q, Alive U q', isOpen_alive h.walks, isOpen_alive h'.walks, fun t ht => low_alive ht, fun t ht => low_alive ht,
        Subset.rfl, Subset.rfl, endTime_alive n, clk_faces h h' hD P P' ho hE (isOpen_alive h.walks) (isOpen_alive h'.walks)
          Subset.rfl Subset.rfl ordConnected_alive ordConnected_alive fun C hC hCe => ?_⟩
      have hsub : ∀ r : Ray, Ray.inFace U r C ∩ Alive U r = Ray.inFace U r C := fun r => inter_eq_left.2 fun t ht => ht.1
      rw [hsub, hsub]
      exact clk_leaves h h' hCe ((hE C hC).1 hCe) (hc C hC hCe) (hR C hC hCe)
  -- the exits from the window agree
  have hΦT : ∀ t ∈ T, Φ t ∈ T' := fun t ht => k2 ▸ mem_image_of_mem Φ ht
  have hexit : Φ (Ray.endTime U q n) = Ray.endTime U q' n := by
    have h1 : Ray.endTime U q' n ≤ Φ (Ray.endTime U q n) := by
      by_contra h2
      have h3 := before_exit h' (not_le.1 h2)
      rw [k3 _ hn] at h3
      exact at_exit h h3
    refine le_antisymm ?_ h1
    have h2 : Ray.endTime U q' n ∈ Φ '' T := by rw [k2]; exact hlow' _ (hΦT _ hn) h1
    obtain ⟨t, ht, h3⟩ := h2
    rw [← h3]
    refine k1.monotoneOn hn ht (not_lt.1 fun h4 => ?_)
    have h5 := before_exit h h4
    rw [← k3 t ht, h3] at h5
    exact at_exit h' h5
  rw [geometry_apply h, geometry_apply h']
  refine front_of_clk h h' (endTime_alive n) (endTime_alive n) (φ := Φ) (k1.mono (hlow _ hn)) (Subset.antisymm ?_ fun w hw => ?_)
    fun t ht => k3 t (hlow _ hn ht)
  · rintro _ ⟨t, ht, rfl⟩
    rw [← hexit]; exact k1.monotoneOn (hlow _ hn ht) hn ht
  · have h2 : w ∈ Φ '' T := by rw [k2]; exact hlow' _ (hexit ▸ hΦT _ hn) hw
    obtain ⟨t, ht, rfl⟩ := h2
    rw [← hexit] at hw
    exact ⟨t, (k1.le_iff_le ht hn).1 hw, rfl⟩

end Pair

/-- The good second rays for a first ray. -/
def Good (p : Seed) (U : Window) (a : Ray) : Set Ray :=
  {q | Fine U q ∧ IsOpen (points U \ Ray.rangeAt U 0 a) ∧ (∃ D₀, SlitFace.decomposition p U a D₀) ∧
    ∀ D₀, SlitFace.decomposition p U a D₀ → Passes U a q D₀}

/-- **`JoinStep`**, from the passage through the faces. -/
theorem joinStep (hP : PassStep) : JoinStep := by
  refine ⟨Good, ?_, ?_⟩
  · intro p U Ω _ d m P hd
    filter_upwards [hP d m P hd, ae_pairs d m P hd, ae_rays d m P hd] with x h1 h2 h3
    exact ⟨(h2.1 1).2.1, h3.open_off, h3.decomposition p, h1⟩
  · rintro p U a q ⟨h, ho, ⟨D₀, hD⟩, hP⟩ q' ⟨h', -, -, hP'⟩ hE hR
    exact geometry_eq h h' hD (hP D₀ hD) (hP' D₀ hD) ho hE hR

end IGBlueprint.Lib.N37_4Fin
