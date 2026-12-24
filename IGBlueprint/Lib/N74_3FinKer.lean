import IGBlueprint.Lib.N74_3FinLow
import IGBlueprint.Lib.N48_6Fin

/-!
# Node 74.3: the conditional law of the projected path

`cp K p h`: the projection of the path which is read from the section `h` of the field. `cp_same`: it does not depend on the section.
`ker_push`: the conditional law of the field gives the conditional law of the projected path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N74_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N36_2Fin (dl dk scaled_dl)
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N40_4Fin (walls)
open IGBlueprint.Lib.N53_5Fin (Two two_ae)
open IGBlueprint.Lib.N22_1Fin (StdAe)

variable {K : ℝ} {p : Seed} {l l' : Lens} {a c a' c' : Passage}

/-- The projection of the path in the section `h`. -/
def cp (K : ℝ) (p : Seed) (h : PlaneField) : Curve := (conicalPath K p h).map expPacked

theorem gapChord_one (K : ℝ) (p : Seed) (h : PlaneField) (l : Lens) : (l.gapChord K p h).map expPacked = one l (crd K p h l) := rfl

/-- The lens from eight on. -/
theorem strip_spec {g : PlaneField} (hK : 8 ≤ K) (H : Two K p g) : (occupiedStrip p (sectorWalls p g)).occupied p (sectorWalls p g) ∧
    (occupiedStrip p (sectorWalls p g)).scaled := by
  have h1 := H.shape.2.2.2.2.2.1 hK
  obtain ⟨z,hz⟩ := h1.2.nonempty
  obtain ⟨l,h2,h3,-⟩ := H.shape.2.2.2.2.1 _ ⟨z,hz,rfl⟩
  exact Classical.epsilon_spec (p := fun l : Lens => l.occupied p (sectorWalls p g) ∧ l.scaled) ⟨l,h2,h3⟩

/-- **The projection does not depend on the section.** -/
theorem cp_same (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, cp K p (sectorField p x) = prj K p x := by
  rcases lt_or_ge K 8 with h8 | h8
  · filter_upwards [(N48_6Fin.n48_6_low ⟨hp.1,h8⟩ hp).2.2] with x hx
    obtain ⟨m,hm⟩ := N40_4Fin.sector_shift p x
    have h1 := (hx m).2.2
    show (conicalPath K p _).map expPacked = (conicalPath K p _).map expPacked
    unfold conicalPath
    rw [ite_eq_left h8,ite_eq_left h8,hm]; exact h1
  · filter_upwards [two_ae hp,N48_6Fin.shf_ae hp] with x ⟨H,H'⟩ hs
    obtain ⟨m,hm⟩ := N40_4Fin.sector_shift p x
    obtain ⟨b1,b2⟩ := hs m
    rw [hm] at H'
    show (conicalPath K p _).map expPacked = (conicalPath K p _).map expPacked
    unfold conicalPath
    rw [ite_eq_right (not_lt.2 h8),ite_eq_right (not_lt.2 h8),hm]
    obtain ⟨o1,o2⟩ := strip_spec h8 H
    obtain ⟨o1',o2'⟩ := strip_spec h8 H'
    unfold highStrip
    rw [gapChord_one,gapChord_one]
    set l := occupiedStrip p (sectorWalls p x.rep)
    set l' := occupiedStrip p (sectorWalls p (shift x.rep (m*p.r)))
    have o3 := occ_shf H.shape b1 b2 o1
    have o4 : (dl l m).scaled := scaled_dl.2 o2
    have hG := (H'.shape.2.2.2.2.2.1 h8).2
    have hd : points (dl l m).dom = points l'.dom := (N46_3Fin.dom_full hG o3.1).trans (N46_3Fin.dom_full hG o1'.1).symm
    obtain ⟨-,e0,e1⟩ := H'.str.twin o1'.1 o3.1 hd
    obtain ⟨g1,g2⟩ := gapChord_same (N40_4Fin.gap_injOn H'.str.la H'.str.h1 H'.str.h2) H'.str.la H'.str.lc H'.shape.1.1 o3.1 o3.2 o4 o1'.1 o1'.2 o2'
      hd e0 e1 p (shift x.rep (m*p.r))
    have h1 : crd K p (shift x.rep (m*p.r)) l' = crd K p x.rep l := by
      rw [←N48_6Fin.crd_shf H.shape o1 m x.rep]
      unfold crd; rw [g1]
    have hb := (H.chd l o1 o2).sub
    rw [h1,one_eq H'.str o1'.1 hb,one_eq H.str o1.1 hb]
    refine N1_2.ofFun_congr fun t ht => ?_
    rw [←g2 (fr_half hb t ht)]
    exact N36_2Fin.expPacked_dk m _

/-- **The conditional law of the projected path.** -/
theorem ker_push (hp : p.sector K) {J : Walls → Measure PlaneField} (h : Given (wpField p.r) (walls p) (sectorField p) J)
    (hm : AEMeasurable (prj K p) (wpField p.r)) : ∃ f : PlaneField → Curve, Measurable f ∧
      Given (wpField p.r) (walls p) (prj K p) (fun d => (J d).map f) ∧
      ∀ᵐ x ∂wpField p.r, ∀ᵐ g ∂J (walls p x), f g = cp K p g := by
  have := N40_4Fin.prob_wp hp
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hr := N21_2.seed_r_pos hp.2.2.1
  have hP : StdAe (wpField p.r) := N40_4Fin.stdAe_wp hr
  have hs := cp_same hp
  have h1 : AEMeasurable (cp K p) ((wpField p.r).map (sectorField p)) :=
    N77_1Fin.aem_of_comp hP h.2.1 (hm.congr (hs.mono fun _ h => h.symm))
  have h2 : ∀ᵐ x ∂wpField p.r, h1.mk _ (sectorField p x) = cp K p (sectorField p x) := (ae_of_ae_map h.2.1 h1.ae_eq_mk).mono fun _ h => h.symm
  have mf := h1.measurable_mk
  have h3 : ∀ᵐ x ∂wpField p.r, h1.mk _ (sectorField p x) = prj K p x := by filter_upwards [h2,hs] with x a1 a2 using a1.trans a2
  refine ⟨h1.mk _,mf,⟨h.1,hm,?_,?_,fun A B hA hB => ?_⟩,?_⟩
  · exact (Measure.measurable_map _ mf).comp_aemeasurable h.2.2.1
  · exact h.2.2.2.1.mono fun d hd => (by have := hd; exact (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).2 hd)
  · have h4 := h.2.2.2.2 A _ hA (mf hB)
    have h5 : ∀ d, (J d).map (h1.mk _) B = J d (h1.mk _ ⁻¹' B) := fun d => Measure.map_apply mf hB
    simp only [h5]
    rw [←h4]
    refine measure_congr ?_
    filter_upwards [h3] with x hx
    refine propext ?_
    show (_ ∧ _ ∈ B) ↔ (_ ∧ h1.mk _ (sectorField p x) ∈ B)
    rw [hx]
  · exact ae_of_ae_map h.1 (N40_4Fin.trans_ae h hP (N40_4Fin.std_walls hp h.1) (q := fun _ g => h1.mk _ g = cp K p g) h2)

/-- The walls in the section of the field are lifts of the projected walls. -/
theorem lifts_of {n : ℤ} (h : Shf n a a') (ha : ProperLine a.pos) (hl : a'.line) : a'.lifts (a.packedLine.map expPacked) := by
  refine ⟨hl,?_⟩
  have pa := h.line ha
  rw [N77_2Fin.exp_fun ha,N77_2Fin.exp_fun pa]
  refine N1_2.ofFun_congr fun t _ => ?_
  rw [N36_2Fin.arc_deck h.pos,N36_2Fin.expPacked_dk]

theorem wall_lifts (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, (wallLines p (walls p x)).1.lifts (prs p x).1 ∧ (wallLines p (walls p x)).2.lifts (prs p x).2 := by
  filter_upwards [two_ae hp,N48_6Fin.shf_ae hp] with x ⟨H,H'⟩ hs
  obtain ⟨m,hm⟩ := N40_4Fin.sector_shift p x
  obtain ⟨b1,b2⟩ := hs m
  have e : walls p x = sectorWalls p (shift x.rep (m*p.r)) := by rw [←hm]; rfl
  rw [hm] at H'
  rw [e]
  exact ⟨lifts_of b1 H.str.la H'.shape.1,lifts_of b2 H.str.lc H'.shape.2.1⟩

end IGBlueprint.Lib.N74_3Fin
