import IGBlueprint.Lib.N74_3FinDefs
import IGBlueprint.Lib.N48_6FinRea
import IGBlueprint.Lib.N77_2FinPrv

/-!
# Node 74.3: the walls and the lenses under a change of the lifts

`Str.time`, `Run.time`: a change of time of the walls. `Str.one_sheet`: two lifts of two walls in the same position are moved by the same
sheet. `chart_same`: scaled lenses of one component have the same chart. `Run.swap`: other lenses of the same components.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function

namespace IGBlueprint.Lib.N74_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N29_7Fin (exists_walls)
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N77_2Fin (below_congr range_time arc_time proper_time below_trans range_sub incident_time)

variable {a c a' c' : Passage} {T T' : Set Lens} {B B' : Lens → Curve} {φ φ' : Lens → ℝ → ℝ} {S S' : ℝ → ℂ} {l l' : Lens}

theorem str_time (H : Str a c) (o o' : ℝ ≃o ℝ) (ea : a'.pos = a.pos ∘ o) (ec : c'.pos = c.pos ∘ o') : Str a' c' := by
  have e : range (deck 1 ∘ a.pos) = range (deck 1 ∘ a'.pos) := by rw [ea,←Function.comp_assoc,range_time]
  have ra : range a.pos = range a'.pos := by rw [ea,range_time]
  have rc : range c.pos = range c'.pos := by rw [ec,range_time]
  refine ⟨ea ▸ proper_time H.la o,ec ▸ proper_time H.lc o',below_congr ra rc H.h1,below_congr rc e H.h2,fun u v huv h => ?_,fun u v huv h => ?_⟩
  · rw [ea,arc_time,←rc] at h; exact H.na _ _ (o.strictMono huv) h
  · rw [ec,arc_time,←ra] at h; exact H.nc _ _ (o'.strictMono huv) h

theorem gap_time (o o' : ℝ ≃o ℝ) (ea : a'.pos = a.pos ∘ o) (ec : c'.pos = c.pos ∘ o') : a'.gapRegion c' = a.gapRegion c := by
  have e1 : a'.above = a.above := N77_2Fin.up_congr (by rw [ea,range_time])
  have e2 : c'.below = c.below := N77_2Fin.down_congr (by rw [ec,range_time])
  unfold Passage.gapRegion; rw [e1,e2]

theorem symm_time {f g : ℝ → ℂ} {o : ℝ ≃o ℝ} (h : g = f ∘ o) : f = g ∘ o.symm := by rw [h]; funext t; simp

/-- **A change of time of the walls**, with other names of the chords. -/
theorem run_time (H : Run a c T B φ S) (o o' : ℝ ≃o ℝ) (ea : a'.pos = a.pos ∘ o) (ec : c'.pos = c.pos ∘ o') (hB : ∀ l ∈ T, B' l = B l) :
    Run a' c' T B' φ S := by
  have hS := str_time H.str o o' ea ec
  refine ⟨⟨hS,fun l hl => incident_time H.str.la H.str.lc o o' ea ec (H.inc l hl),
    fun l hl => H.all l (incident_time hS.la hS.lc o.symm o'.symm (symm_time ea) (symm_time ec) hl),H.one,H.cpt,H.cS,H.top,H.bot,H.mono,H.cont,H.dens,
    H.disj,fun l hl => hB l hl ▸ H.ch l hl⟩,fun l hl v hv => ?_,fun s => ?_⟩
  · show _ = unpack (l.chart (exchange ((B' l).run v)))
    rw [hB l hl]; exact H.path l hl v hv
  · rw [ea,ec,range_time,range_time]; exact H.cov s

/-- The upper wall cannot be one sheet higher. -/
theorem no_sheet (H : Str a c) {k : ℤ} (hk : 1 ≤ k) (h : Below (deck k ∘ c.pos) (deck 1 ∘ a.pos)) : False := by
  have hd := N77_2Fin.proper_deck H.la 1
  have h1 := below_trans H.la H.lc H.h1 1
  have hcc : Below c.pos (deck 1 ∘ c.pos) := H.h2.trans h1
  have h2 : Below (deck 1 ∘ c.pos) (deck 1 ∘ a.pos) := (N29_5Fin.below_deck H.lc hcc hk).trans h
  have h3 := range_sub (N77_2Fin.proper_deck H.lc 1) hd h2 h1
  refine H.nc 0 1 one_pos ?_
  rw [←N77_2Fin.sub_trans 1]
  exact (image_subset_range _ _).trans h3

/-- **The two walls are moved by the same sheet.** -/
theorem one_sheet (H : Str a c) (H' : Str a' c') {n m : ℤ} {o o' : ℝ ≃o ℝ} (ea : a'.pos = deck n ∘ a.pos ∘ o) (ec : c'.pos = deck m ∘ c.pos ∘ o') :
    n = m := by
  have ra : range a'.pos = range (deck n ∘ a.pos) := by rw [ea,←Function.comp_assoc,range_time]
  have rc : range c'.pos = range (deck m ∘ c.pos) := by rw [ec,←Function.comp_assoc,range_time]
  have rd : range (deck 1 ∘ a'.pos) = range (deck 1 ∘ deck n ∘ a.pos) := by rw [range_comp,ra,←range_comp]
  have q (i j : ℤ) (f : ℝ → ℂ) : deck i ∘ deck j ∘ f = deck (i+j) ∘ f := by
    rw [N77_2Fin.deck_comp]
  rcases lt_trichotomy n m with h | h | h
  · exfalso
    have h1 := below_congr rc rd H'.h2
    have h2 := below_trans (N77_2Fin.proper_deck H.lc m) (N77_2Fin.proper_deck (N77_2Fin.proper_deck H.la n) 1) h1 (-n)
    rw [q,q,q] at h2
    refine no_sheet H (k := -n+m) (by omega) ?_
    rwa [show -n+1+n = 1 by ring] at h2
  · exact h
  · exfalso
    have ra' : range (deck 1 ∘ a.pos) = range (deck (1-n) ∘ a'.pos) := by
      rw [range_comp (deck (1-n)),ra,←range_comp,q]; congr 3; ring
    have rc' : range c.pos = range (deck (-m) ∘ c'.pos) := by
      rw [range_comp (deck (-m)),rc,←range_comp,q,neg_add_cancel,N29_5Fin.deck_zero_comp]
    have h1 := below_congr rc' ra' H.h2
    have h2 := below_trans (N77_2Fin.proper_deck H'.lc _) (N77_2Fin.proper_deck H'.la _) h1 n
    rw [q,q,show n+(1-n) = 1 by ring] at h2
    refine no_sheet H' (k := n+-m) (by omega) ?_
    exact h2

/-- **Scaled lenses of one component have the same chart.** -/
theorem chart_same (H : Str a c) (h : l.incident a c) (hs : l.scaled) (h' : l'.incident a c) (hs' : l'.scaled) (e : points l.dom = points l'.dom) :
    EqOn l.chart l'.chart (closure half) := by
  have hG := N40_4Fin.gap_injOn H.la H.h1 H.h2
  obtain ⟨-,e0,e1⟩ := H.twin h' h e
  have hp := occ_project hG H.la H.lc h hs h' hs' e e0 e1
  obtain ⟨hL,-⟩ := exists_walls H.la H.lc h.1 h.2.2
  obtain ⟨hL',-⟩ := exists_walls H.la H.lc h'.1 h'.2.2
  have sub : points l.dom ⊆ a.gapRegion c := by
    obtain ⟨z,-,e⟩ := h.2.1
    rw [e]; exact connectedComponentIn_subset _ _
  have hch : EqOn l.chart l'.chart half := by
    rintro _ ⟨z,hz,rfl⟩
    show l.chart (pt z) = l'.chart (pt z)
    rw [hL.chart z (N36_2Fin.H_sub hz),hL'.chart z (N36_2Fin.H_sub hz),hG (sub (hL.maps hz)) (sub (e ▸ hL'.maps hz)) (hp hz)]
  exact hch.of_subset_closure h.1.2.2.1 h'.1.2.2.1 subset_closure subset_rfl

/-- **Other lenses of the same components.** -/
theorem run_swap (H : Run a c T B φ S) (hT : ∀ l ∈ T, l.scaled) (hi : ∀ l ∈ T', l.incident a c) (hT' : ∀ l ∈ T', l.scaled)
    (h1 : ∀ l ∈ T, ∃ l' ∈ T', points l'.dom = points l.dom) (h2 : ∀ l ∈ T', ∀ l' ∈ T', points l.dom = points l'.dom → l = l')
    (hB : ∀ l ∈ T, ∀ l' ∈ T', points l.dom = points l'.dom → B' l' = B l) : ∃ φ', Run a c T' B' φ' S := by
  classical
  have g : ∀ l' : Lens, ∃ l, l' ∈ T' → l ∈ T ∧ points l.dom = points l'.dom := fun l' => by
    by_cases hl : l' ∈ T'
    · obtain ⟨l,h3,h4⟩ := H.all l' (hi l' hl)
      exact ⟨l,fun _ => ⟨h3,h4⟩⟩
    · exact ⟨l',fun h => absurd h hl⟩
  choose G hG using g
  have hr : ∀ l ∈ T, ∃ l' ∈ T', G l' = l := fun l hl => by
    obtain ⟨l',h3,h4⟩ := h1 l hl
    exact ⟨l',h3,H.one _ (hG l' h3).1 _ hl ((hG l' h3).2.trans h4)⟩
  have hb : ∀ l ∈ T', B' l = B (G l) := fun l hl => hB _ (hG l hl).1 _ hl (hG l hl).2
  refine ⟨fun l => φ (G l),⟨⟨H.str,hi,fun l hl => ?_,h2,fun l hl => ?_,H.cS,H.top,H.bot,fun l hl => H.mono _ (hG l hl).1,fun l hl => H.cont _ (hG l hl).1,
    fun s t hst => ?_,fun l hl l' hl' h => ?_,fun l hl => hb l hl ▸ H.ch _ (hG l hl).1⟩,fun l hl v hv => ?_,fun s => ?_⟩⟩
  · obtain ⟨l₁,h3,h4⟩ := H.all l hl
    obtain ⟨l₂,h5,h6⟩ := h1 l₁ h3
    exact ⟨l₂,h5,h6.trans h4⟩
  · rw [←(hG l hl).2]; exact H.cpt _ (hG l hl).1
  · obtain ⟨l,hl,h⟩ := H.dens s t hst
    obtain ⟨l',h3,rfl⟩ := hr l hl
    exact ⟨l',h3,h⟩
  · refine h2 l hl l' hl' ?_
    rw [←(hG l hl).2,←(hG l' hl').2,H.disj _ (hG l hl).1 _ (hG l' hl').1 h]
  · show S (φ (G l) v) = _
    rw [H.path _ (hG l hl).1 v hv]
    show unpack ((G l).chart (exchange ((B (G l)).run v))) = unpack (l.chart (exchange ((B' l).run v)))
    rw [hb l hl,chart_same H.str (H.inc _ (hG l hl).1) (hT _ (hG l hl).1) (hi l hl) (hT' l hl) (hG l hl).2 (H.mem_cl (hG l hl).1 hv)]
  · rcases H.cov s with ⟨l,hl,h⟩ | h
    · obtain ⟨l',h3,rfl⟩ := hr l hl
      exact .inl ⟨l',h3,h⟩
    · exact .inr h

end IGBlueprint.Lib.N74_3Fin
