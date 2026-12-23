import IGBlueprint.Lib.N51_2FinDefs
import IGBlueprint.Lib.N51_2FinTop
import IGBlueprint.Lib.N38_1FinVis

/-!
# Node 51.2: the suffixes

`ce_ge`: the common part of a branch with the earlier ones lasts at least until the first visit of a set before which it agrees with one of
them.  `diam_near`: a suffix whose image is near one point is small.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

theorem ce_bdd (T : BoundaryTree) (m i : ℕ) : BddAbove (insert 0 {s ∈ I | ∃ j < m, ((T i).part 0 s).Prefix (T j)}) :=
  ⟨1, by
    rintro x (rfl | hx)
    · exact zero_le_one
    · exact hx.1.2⟩

theorem ce_mem (T : BoundaryTree) (m i : ℕ) : T.commonEnd m i ∈ I := by
  refine ⟨le_csSup (ce_bdd T m i) (mem_insert _ _), csSup_le (insert_nonempty _ _) ?_⟩
  rintro x (rfl | hx)
  · exact zero_le_one
  · exact hx.1.2

theorem ce_le (T : BoundaryTree) {m i j : ℕ} (hj : j < m) {s : ℝ} (hs : s ∈ I) (h : ((T i).part 0 s).Prefix (T j)) : s ≤ T.commonEnd m i :=
  le_csSup (ce_bdd T m i) (mem_insert_of_mem _ ⟨hs, j, hj, h⟩)

theorem ce_dup (T : BoundaryTree) {m i j : ℕ} (hj : j < m) (h : T j = T i) : T.commonEnd m i = 1 := by
  refine le_antisymm (ce_mem T m i).2 (ce_le T hj ⟨zero_le_one, le_rfl⟩ ?_)
  rw [h]
  exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

theorem ce_ge (T : BoundaryTree) {m i j : ℕ} (hj : j < m) {S : Set Sph}
    (h : ∀ t ∈ I, (∀ s ∈ Icc 0 t, (T i).run s ∉ S) → ((T i).part 0 t).Prefix (T j)) : (T i).firstTime S ≤ T.commonEnd m i := by
  by_contra hcon
  have h1 := not_le.1 hcon
  have h2 := ce_mem T m i
  have h3 := N15_4Fin.ft_mem S (T i)
  set s := (T.commonEnd m i + (T i).firstTime S) / 2 with hs
  have hsI : s ∈ I := ⟨by linarith [h2.1, h3.1], by linarith [h2.2, h3.2]⟩
  have h4 := ce_le T hj hsI (h s hsI fun u hu h5 => by
    have := ft_le' ⟨hu.1, hu.2.trans hsI.2⟩ h5
    linarith [hu.2])
  linarith

theorem trace_suffix (T : BoundaryTree) (m i : ℕ) : (T.suffix m i).trace = (T i).run '' Icc (T.commonEnd m i) 1 :=
  N15_1.trace_part (T i) (ce_mem T m i).1 (ce_mem T m i).2 le_rfl

theorem diam_le {A : Set Sph} {d : ℝ} (hd : 0 ≤ d) (h : ∀ x ∈ A, ∀ y ∈ A, sdist x y ≤ d) : sDiam A ≤ d := by
  refine Real.sSup_le ?_ hd
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact h x hx y hy

theorem le_diam {A : Set Sph} {x y : Sph} (hx : x ∈ A) (hy : y ∈ A) : sdist x y ≤ sDiam A := by
  refine le_csSup ⟨Real.pi, ?_⟩ ⟨x, hx, y, hy, rfl⟩
  rintro _ ⟨x, _, y, _, rfl⟩
  exact IGBlueprint.Lib.sdist_le_pi x y

theorem diam_dup (T : BoundaryTree) {m i j : ℕ} (hj : j < m) (h : T j = T i) (f : SphereMap) : sDiam (f '' (T.suffix m i).trace) ≤ 0 := by
  rw [trace_suffix, ce_dup T hj h, Icc_self, image_singleton, image_singleton]
  refine diam_le le_rfl ?_
  rintro x rfl y rfl
  exact (IGBlueprint.Lib.sdist_self _).le

theorem diam_near {f : SphereMap} {A : Set Sph} {p : Sph} {ε : ℝ} (hε : 0 < ε) (h : ∀ x ∈ A, sdist (f x) (f p) < ε / 3) : sDiam (f '' A) < ε := by
  refine (diam_le (d := 2 * ε / 3) (by positivity) ?_).trans_lt (by linarith)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have h1 := IGBlueprint.Lib.sdist_triangle (f x) (f p) (f y)
  have h2 := h y hy
  rw [IGBlueprint.Lib.sdist_comm] at h2
  linarith [h x hx]

/-- The second clause: a small suffix does not reach a compact part of the domain. -/
theorem clause_two {T : BoundaryTree} {U : Region} {f : SphereMap} {a b : Sph} (hf : StripChart f U a b) (hT : ∀ i, (T i).run 1 ∈ frontier half)
    (h1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ i, m ≤ i → sDiam (f '' (T.suffix m i).trace) < ε) (E : Set Sph) (hEU : E ⊆ U) (hE : IsCompact E) :
    ∀ᶠ m in atTop, ∀ i, m ≤ i → Disjoint E (f '' (T.suffix m i).trace) := by
  obtain ⟨⟨⟨⟨_, _, hbij, _⟩, hcont⟩, _⟩, hinj⟩ := hf
  have hdj : ∀ q ∈ frontier half, f q ∉ U := by
    intro q hq h
    obtain ⟨q', h2, h3⟩ := hbij.surjOn h
    have h4 := hinj (subset_closure h2) (frontier_subset_closure hq) h3
    rw [N1_1.isOpen_half.frontier_eq] at hq
    exact hq.2 (h4 ▸ h2)
  have hB : IsCompact (f '' frontier half) := isClosed_frontier.isCompact.image_of_continuousOn (hcont.mono frontier_subset_closure)
  have hδ : ∃ δ > 0, ∀ x ∈ E, ∀ q ∈ frontier half, δ ≤ sdist x (f q) := by
    rcases E.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun x hx => hx.elim⟩
    · have hne' : (E ×ˢ (f '' frontier half)).Nonempty := hne.prod ⟨_, mem_image_of_mem f (hT 0)⟩
      obtain ⟨z, hz, hmin⟩ := (hE.prod hB).exists_isMinOn hne' N17_2Moves.continuous_sdist.continuousOn
      refine ⟨sdist z.1 z.2, N38_1Fin.sdist_pos fun h => ?_, fun x hx q hq => hmin (a := (x, f q)) ⟨hx, mem_image_of_mem f hq⟩⟩
      obtain ⟨q, hq, h2⟩ := hz.2
      exact hdj q hq (by rw [h2, ← h]; exact hEU hz.1)
  obtain ⟨δ, hδ0, hδ⟩ := hδ
  filter_upwards [h1 δ hδ0] with m hm i hi
  rw [disjoint_left]
  intro x hx hx'
  have h2 : f ((T i).run 1) ∈ f '' (T.suffix m i).trace := by
    rw [trace_suffix]
    exact mem_image_of_mem f ⟨1, ⟨(ce_mem T m i).2, le_rfl⟩, rfl⟩
  exact absurd ((hδ x hx _ (hT i)).trans (le_diam hx' h2)) (not_le.2 (hm i hi))

end IGBlueprint.Lib.N51_2Fin
