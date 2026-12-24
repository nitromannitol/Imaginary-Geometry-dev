import IGBlueprint.Lib.N78_MwcCon
import IGBlueprint.Lib.N78_MwcPla
import IGBlueprint.Lib.N78_MubLst
import IGBlueprint.Lib.N78_MokTxt

/-!
# Node 78.1, `CoverStep`: the last chamber is entered at the gate of a lens

`hit_of`, for one cut with its crossing pair and its readings in the log plane: if there is a complete chamber, then the last chamber lies in a lens of the held
path and its entrance is the gate of this lens.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mwc
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_CrossPath IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N78_FlfFin (Fine)
open IGBlueprint.Lib.N78_Mok (full)

variable {I : AnnularCut} {A B Xh Xm : Curve} {second s s' : Bool} {Λ : ℂ → ℂ} {f g : ℝ → ℂ} {n k : ℤ} {βA βB : ℝ → ℂ} {t₁ t₂ r₁ r₂ : ℝ}

/-- A point of the closure of a component which is in the set is in the component. -/
theorem comp_closed {S U : Set Sph} (hU : IsComp S U) {p : Sph} (h : p ∈ closure U) (hp : p ∈ S) : p ∈ U := by
  obtain ⟨x, hx, e⟩ := hU
  have hs : U ⊆ insert p U := subset_insert _ _
  have h1 : IsPreconnected (insert p U) := (e ▸ isPreconnected_connectedComponentIn : IsPreconnected U).subset_closure hs
    (insert_subset h subset_closure)
  have h2 : insert p U ⊆ S := insert_subset hp (e ▸ connectedComponentIn_subset _ _)
  have h3 : x ∈ insert p U := Or.inr (e ▸ mem_connectedComponentIn hx)
  have h4 := h1.subset_connectedComponentIn h3 h2 (Or.inl rfl)
  rwa [← e] at h4

/-- The gap of the strip is read between two turns of the held line. -/
theorem gap_read (hI : I.marked) (hΛ : Lg I Λ) (lA : Lifted I s Xh t₁ t₂ βA) (hf : ProperLine f)
    (side : ∀ w ∈ I.openStrip, (w ∈ upSet (N77_4.extPath βA) → Λ w ∈ upSet (deck n ∘ f)) ∧
      (w ∈ downSet (N77_4.extPath βA) → Λ w ∈ downSet (deck n ∘ f)))
    {w : ℂ} (hw : w ∈ I.openStrip) (hg : w ∈ I.gap (liftCurve βA) second) :
    Λ w ∈ upSet (deck (low second n) ∘ f) ∧ Λ w ∈ downSet (deck (low second n + 1) ∘ f) := by
  have hm := hI.2.2.2.1
  have sub := N78_FlfFin.open_fine hI
  obtain ⟨o, ho⟩ := N78_OlfFin.extended_time lA
  have C : N77_4.Cross I.modulus (mark I s) βA := ⟨lA.cont, lA.inj, lA.start, lA.closed, lA.finish⟩
  have hL : ProperLine (I.extendedLine (liftCurve βA)).pos := by
    have hx := C.properLine hm
    rw [ho]
    refine ⟨hx.cont.comp o.continuous, hx.inj.comp o.injective, ?_, ?_⟩
    · exact hx.lo.comp o.tendsto_atBot
    · exact hx.hi.comp o.tendsto_atTop
  have er : range (I.extendedLine (liftCurve βA)).pos = range (N77_4.extPath βA) := by rw [ho, o.surjective.range_comp]
  have eu : upSet (I.extendedLine (liftCurve βA)).pos = upSet (N77_4.extPath βA) := by unfold upSet; rw [er]
  have ed : downSet (I.extendedLine (liftCurve βA)).pos = downSet (N77_4.extPath βA) := by unfold downSet; rw [er]
  set a := (I.extendedLine (liftCurve βA)).pos with ha
  have opn : ∀ j : ℤ, deck j w ∈ I.openStrip := fun j => I.deck_mem_openStrip _ hw
  have tu : ∀ j : ℤ, w ∈ upSet (deck j ∘ a) → Λ w ∈ upSet (deck (n + j) ∘ f) := fun j h => by
    have h1 := (side_deck hL 0 j (deck (-j) w)).1.1 (by rw [N78_FlfFin.deck_deck, add_neg_cancel, N78_FlfFin.deck_zero, zero_add]; exact h)
    rw [deck_zero_comp, eu] at h1
    have h2 := (side _ (opn (-j))).1 h1
    rw [hΛ.turn w (sub hw)] at h2
    have h3 := (side_deck hf n j _).1.2 h2
    rwa [N78_FlfFin.deck_deck, add_neg_cancel, N78_FlfFin.deck_zero] at h3
  have td : ∀ j : ℤ, w ∈ downSet (deck j ∘ a) → Λ w ∈ downSet (deck (n + j) ∘ f) := fun j h => by
    have h1 := (side_deck hL 0 j (deck (-j) w)).2.1 (by rw [N78_FlfFin.deck_deck, add_neg_cancel, N78_FlfFin.deck_zero, zero_add]; exact h)
    rw [deck_zero_comp, ed] at h1
    have h2 := (side _ (opn (-j))).2 h1
    rw [hΛ.turn w (sub hw)] at h2
    have h3 := (side_deck hf n j _).2.2 h2
    rwa [N78_FlfFin.deck_deck, add_neg_cancel, N78_FlfFin.deck_zero] at h3
  cases second
  · have hg : w ∈ upSet (deck (-1) ∘ a) ∩ downSet a := hg
    refine ⟨tu (-1) hg.1, ?_⟩
    have := td 0 (by rw [deck_zero_comp]; exact hg.2)
    show Λ w ∈ downSet (deck (n - 1 + 1) ∘ f)
    rwa [sub_add_cancel, ← add_zero n]
  · have hg : w ∈ upSet a ∩ downSet (deck 1 ∘ a) := hg
    refine ⟨?_, td 1 hg.2⟩
    have := tu 0 (by rw [deck_zero_comp]; exact hg.1)
    rwa [add_zero] at this

/-- The turn of the moving line. -/
theorem turn_eq {N : ℤ} (hf : ProperLine f) (hg : ProperLine g) (h1 : Below f g) (h2 : Below g (deck 1 ∘ f)) {t : ℝ}
    (hu : deck k (g t) ∈ upSet (deck N ∘ f)) (hd : deck k (g t) ∈ downSet (deck (N + 1) ∘ f)) : k = N := by
  have pg := N77_2Fin.proper_deck hg k
  have hff : Below f (deck 1 ∘ f) := h1.trans h2
  rcases lt_trichotomy k N with h | h | h
  · exfalso
    have b := N77_2Fin.below_trans hg (N77_2Fin.proper_deck hf 1) h2 k
    rw [N77_2Fin.deck_comp] at b
    exact (b.trans (below_deck hf hff (by omega : k + 1 ≤ N))).down pg t hu
  · exact h
  · exfalso
    exact ((below_deck hf hff (by omega : N + 1 ≤ k)).trans (N77_2Fin.below_trans hf hg h1 k)).up pg t hd

end IGBlueprint.Lib.N78_Mwc
