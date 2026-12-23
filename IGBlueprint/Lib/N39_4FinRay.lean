import IGBlueprint.Lib.N39_4FinFct
import IGBlueprint.Lib.N26_1FinRecover
import IGBlueprint.Lib.N39_1Thin

/-!
# Node 39.4: the traces of the ray

`fr U z γ T`: the points of the ray up to the time `T`. `Tr.seen_iff`: the sets which are seen are these traces at live rational times.
`factStep : FactStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin N28_2Fin
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N39_2Fin (graph2 fl2)

variable {θ : ℝ} {U : Window} {z : ℂ} {m : ℂ → ℝ} {γ : Ray} {h : Fld U}

theorem capacity_mono {K K' : Set ℂ} (hK : IsCompact K') (hU : K' ⊆ points U) (h : K ⊆ K') : capacity U K ≤ capacity U K' := by
  obtain ⟨g, hg⟩ := N26_1Fin.exists_plateau hK hU
  refine csInf_le_csInf ⟨0, ?_⟩ ⟨_, g, hg, rfl⟩ ?_
  · rintro c ⟨g, -, rfl⟩
    exact Lib.N39_1.energy_nonneg _ _
  · rintro c ⟨g, ⟨h1, h2, h3, V, h4, h5, h6⟩, rfl⟩
    exact ⟨g, ⟨h1, h2, h3, V, h4, h.trans h5, h6⟩, rfl⟩

/-- The points of the ray up to the time `T`. -/
def fr (U : Window) (z : ℂ) (γ : Ray) (T : ℝ) : Set ℂ := (Ray.front U z γ T).finiteTrace

theorem Tr.fr_eq (H : Tr θ U z γ h) {T : ℝ} (hT : T ∈ Alive (around U z) γ) :
    fr U z γ T = insert z ((fun s => posAt (around U z) γ s + z) '' Iic T) := by
  obtain ⟨n, hn⟩ := H.fine.walks.level hT
  have h1 : fr U z γ T = (· + z) '' (γ (sInf {n | T ≤ Ray.endTime (around U z) γ n})).trace T := N30_3FinAdv.front_eq H.rg T
  have hi : T ≤ Ray.endTime (around U z) γ (sInf {n | T ≤ Ray.endTime (around U z) γ n}) :=
    N30_1SelectedCut.selected_level_live hT
  rw [h1]
  show (· + z) '' insert 0 _ = _
  rw [image_insert_eq, zero_add, image_image]
  congr 1
  exact image_congr fun s hs => by rw [(H.fine.walks.read (le_trans hs hi)).2]

theorem Tr.cpt (H : Tr θ U z γ h) (T : ℝ) : IsCompact (fr U z γ T) ∧ IsConnected (fr U z γ T) := by
  obtain ⟨h1, h2, h3⟩ := N39_2Fin.clock_facts (T := T) H.rg
  unfold fr
  rw [h3]
  exact ⟨h1.image (by fun_prop), h2.image _ (by fun_prop)⟩

theorem Tr.sub (H : Tr θ U z γ h) (hz : z ∈ points U) {T : ℝ} (hT : T ∈ Alive (around U z) γ) : fr U z γ T ⊆ points U := by
  rw [H.fr_eq hT]
  rintro _ (rfl | ⟨s, hs, rfl⟩)
  · exact hz
  · exact N25_1Fin.mem_around.1 (H.fine.walks.pos_mem (by obtain ⟨n, hn⟩ := hT; exact ⟨n, le_trans hs hn⟩))

theorem Tr.mem (H : Tr θ U z γ h) {T : ℝ} (hT : T ∈ Alive (around U z) γ) : z ∈ fr U z γ T := by
  rw [H.fr_eq hT]; exact mem_insert _ _

theorem Tr.mono (H : Tr θ U z γ h) {S T : ℝ} (hT : T ∈ Alive (around U z) γ) (hST : S ≤ T) :
    S ∈ Alive (around U z) γ ∧ fr U z γ S ⊆ fr U z γ T := by
  have hS : S ∈ Alive (around U z) γ := by obtain ⟨n, hn⟩ := hT; exact ⟨n, hST.trans hn⟩
  refine ⟨hS, ?_⟩
  rw [H.fr_eq hS, H.fr_eq hT]
  exact insert_subset_insert (image_mono (Iic_subset_Iic.2 hST))

theorem union_const (Y : Curve) : Fork.union (fun _ => Y) = Y.finiteTrace := by
  rw [N39_2Fin.fork_union, iUnion_const]

/-- **What is seen.** -/
theorem Tr.seen_iff (H : Tr θ U z γ h) (hz : z ∈ points U) {K : Set ℂ} :
    Seen θ U z h K ↔ ∃ T : ℚ, (T : ℝ) ∈ Alive (around U z) γ ∧ K = fr U z γ T := by
  constructor
  · rintro ⟨T, s, hs, Y, hY, rfl⟩
    rw [H.read T s fun w hw => hs.2 (subset_closure hw)] at hY
    split_ifs at hY with h1
    exact ⟨T, h1.1, by rw [← Option.some_injective _ hY, union_const]; rfl⟩
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨s, h1, -, h3⟩ := exists_cw (H.cpt T).1 (H.cpt T).2 U.isOpen (H.sub hz hT)
    refine ⟨T, s, ⟨compact_cw s, h3⟩, _, ?_, union_const _⟩
    rw [H.read T s fun w hw => h3 (subset_closure hw), ite_eq_left ⟨hT, h1⟩]

/-- **The readings are traces of paths from `z`.** -/
theorem factStep : FactStep := by
  intro θ U m hm z hz
  filter_upwards [exists_tr θ hm hz] with h ⟨γ, H⟩ K hK
  obtain ⟨T, hT, rfl⟩ := (H.seen_iff hz).1 hK
  exact ⟨(H.cpt T).1, (H.cpt T).2, H.mem hT, H.sub hz hT⟩

end IGBlueprint.Lib.N39_4Fin
