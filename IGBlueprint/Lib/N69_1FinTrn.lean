import IGBlueprint.Lib.N29_8PropWalls
import IGBlueprint.Lib.N54_2FinLin

/-!
# Node 69.1: a lens on another sheet

`tl j n`: the lens `j` moved by `n` turns. `tl_inc`: it is incident to the lines moved by `n` turns, if the domain of `j` is bounded.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N69_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Prop
open IGBlueprint.Lib.N29_8Lens

/-- The passage moved by `n` turns. -/
def trn (n : ℤ) (a : Passage) : Passage := { a with pos := deck n ∘ a.pos }

/-- The lens moved by `n` turns. -/
def tl (j : Lens) (n : ℤ) : Lens := shL j (-((n : ℂ) * fullTurn * I))

variable {j : Lens} {a c : Passage} {n : ℤ}

theorem deck_sub (z : ℂ) : z - -((n : ℂ) * fullTurn * I) = deck n z := by unfold deck; ring

theorem tl_lift (z : ℂ) : (tl j n).liftMap z = deck n (j.liftMap z) := by
  unfold tl; rw [liftMap_shL, deck_sub]

theorem tl_dom : points (tl j n).dom = deck n '' points j.dom := by
  unfold tl; rw [dom_shL]; exact image_congr fun z _ => deck_sub z

theorem mid_shp {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    pt (lineArc (trn n a).pos t) = shp (-((n : ℂ) * fullTurn * I)) (pt (lineArc a.pos t)) := by
  rw [lineArc_mid ht, lineArc_mid ht, shp_pk, deck_sub]; rfl

theorem wall_tl (hv : j.valid) (hK : IsCompact (closure (points j.dom))) (ha : ProperLine a.pos) {s : Side}
    (hp : a.packedLine.precedes j.entry j.exit) (hb : (a.packedLine.between j.entry j.exit).openTrace = bank j.chart s) :
    (trn n a).packedLine.precedes (tl j n).entry (tl j n).exit ∧
      ((trn n a).packedLine.between (tl j n).entry (tl j n).exit).openTrace = bank (tl j n).chart s := by
  have haa : ProperLine (trn n a).pos := N29_2.properLine_deck ha n
  obtain ⟨φ, h⟩ := packed_par ha
  obtain ⟨φ', h'⟩ := packed_par haa
  have hee := entry_ne_exit hv
  have hen := (chart_eq hv hK (N4_5.pt_mem_closure_half (z := 0) (by simp))).2
  have hex := (chart_eq hv hK N17_2Chart.pole_mem).2
  obtain ⟨u, hu, he⟩ := par_point h hp.1
  obtain ⟨w, hw, hx⟩ := par_point h hp.2.1
  have huw : u < w := by
    have h1 := hp.2.2
    rw [he, hx, par_first h hu, par_first h hw, h.mono.le_iff_le hu hw] at h1
    exact lt_of_le_of_ne h1 fun h2 => hee (by rw [he, hx, h2])
  have hu0 : 0 < u := by
    refine lt_of_le_of_ne hu.1 fun h0 => neg_one_notMem_Diam ?_
    have h1 : j.entry = pt (-1) := by rw [he, ← h0, lineArc_zero]
    have h2 : (-1 : ℂ) = pk (unpack j.entry) := OnePoint.coe_injective (h1.symm.trans hen)
    rw [h2]; exact pk_mem _
  have hw1 : w < 1 := by
    refine lt_of_le_of_ne hw.2 fun h0 => one_notMem_Diam ?_
    have h1 : j.exit = pt 1 := by rw [hx, h0, lineArc_one]
    have h2 : (1 : ℂ) = pk (unpack j.exit) := OnePoint.coe_injective (h1.symm.trans hex)
    rw [h2]; exact pk_mem _
  have e1 : (tl j n).entry = pt (lineArc (trn n a).pos u) := by
    rw [mid_shp ⟨hu0, huw.trans hw1⟩, ← he]; rfl
  have e2 : (tl j n).exit = pt (lineArc (trn n a).pos w) := by
    rw [mid_shp ⟨hu0.trans huw, hw1⟩, ← hx]; rfl
  rw [e1, e2]
  refine ⟨par_precedes h' hu hw huw.le, ?_⟩
  rw [par_open h' hu hw huw]
  rw [he, hx, par_open h hu hw huw] at hb
  unfold bank at hb ⊢
  rw [show (tl j n).chart = shp (-((n : ℂ) * fullTurn * I)) ∘ j.chart from rfl, image_comp, ← hb, image_image]
  exact image_congr fun x hx => mid_shp ⟨hu0.trans hx.1, hx.2.trans hw1⟩

theorem gap_trn (ha : ProperLine a.pos) (hc : ProperLine c.pos) (n : ℤ) : deck n '' a.gapRegion c ⊆ (trn n a).gapRegion (trn n c) := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨N54_2Fin.up_deck ha n hz.1, N54_2Fin.down_deck hc n hz.2⟩

theorem dkk (m n : ℤ) (z : ℂ) : deck m (deck n z) = deck (m + n) z := by simp only [deck]; push_cast; ring

theorem dk0 (z : ℂ) : deck 0 z = z := by simp [deck]

theorem trn_trn (m n : ℤ) : (trn m (trn n a)).pos = deck (m + n) ∘ a.pos := funext fun _ => dkk _ _ _

theorem gap_eqv (ha : ProperLine a.pos) (hc : ProperLine c.pos) (n : ℤ) : deck n '' a.gapRegion c = (trn n a).gapRegion (trn n c) := by
  refine (gap_trn ha hc n).antisymm fun z hz => ?_
  have h1 := gap_trn (N29_2.properLine_deck ha n) (N29_2.properLine_deck hc n) (-n) ⟨z, hz, rfl⟩
  have e : ∀ b : Passage, trn (-n) (trn n b) = b := fun b => by
    unfold trn; congr 1; funext t; show deck (-n) (deck n (b.pos t)) = _; rw [dkk, neg_add_cancel, dk0]
  rw [e, e] at h1
  exact ⟨_, h1, by rw [dkk, add_neg_cancel, dk0]⟩

theorem comp_trn (ha : ProperLine a.pos) (hc : ProperLine c.pos) (n : ℤ) {U : Set ℂ} (h : IsComp (a.gapRegion c) U) :
    IsComp ((trn n a).gapRegion (trn n c)) (deck n '' U) := by
  obtain ⟨z, hz, rfl⟩ := h
  have e : ∀ S : Set ℂ, deck n '' S = Homeomorph.addRight (fullTurn * n * I) '' S := fun _ => rfl
  refine ⟨deck n z, gap_trn ha hc n ⟨z, hz, rfl⟩, ?_⟩
  rw [← gap_eqv ha hc, e, e, Homeomorph.image_connectedComponentIn _ hz]; rfl

/-- **The moved lens is incident to the moved lines.** -/
theorem tl_inc (ha : ProperLine a.pos) (hc : ProperLine c.pos) (hj : j.incident a c) (hK : IsCompact (closure (points j.dom))) (n : ℤ) :
    (tl j n).incident (trn n a) (trn n c) := by
  obtain ⟨h1, h2⟩ := wall_tl (n := n) hj.1 hK ha hj.2.2.1 hj.2.2.2.2.1
  obtain ⟨h3, h4⟩ := wall_tl (n := n) hj.1 hK hc hj.2.2.2.1 hj.2.2.2.2.2
  exact ⟨valid_shL hj.1 hK _, by rw [tl_dom]; exact comp_trn ha hc n hj.2.1, h1, h3, h2, h4⟩

end IGBlueprint.Lib.N69_1Fin
