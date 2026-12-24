import IGBlueprint.Lib.N11_4SqfReg

/-! # Node 11.4, the middle of a walk, `RecStep`: pieces of the line on which nothing changes

`split`: a curve lies, on a smaller interval, inside or outside each of finitely many closed sets. `rdg_sets`: the reading of the flank is a function of finitely many of them. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sde

theorem split {h : ℝ → Sph} (hc : Continuous h) (l : List (Set Sph)) (hl : ∀ K ∈ l, IsClosed K) {a b : ℝ} (hab : a < b) :
    ∃ a' b', a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ ∀ K ∈ l, ∀ w ∈ Ioo a' b', ∀ w' ∈ Ioo a' b', (h w ∈ K ↔ h w' ∈ K) := by
  induction l with
  | nil => exact ⟨a, b, le_rfl, hab, le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | cons K t ih =>
    obtain ⟨a', b', h1, h2, h3, h4⟩ := ih fun K hK => hl K (List.mem_cons_of_mem _ hK)
    by_cases k : ∀ w ∈ Ioo a' b', h w ∈ K
    · refine ⟨a', b', h1, h2, h3, fun K' hK' => ?_⟩
      rcases List.mem_cons.1 hK' with rfl | hK'
      · exact fun w hw w' hw' => ⟨fun _ => k w' hw', fun _ => k w hw⟩
      · exact h4 K' hK'
    · push Not at k
      obtain ⟨w, hw, hn⟩ := k
      have ho : IsOpen (Ioo a' b' ∩ h ⁻¹' Kᶜ) := isOpen_Ioo.inter ((hl K List.mem_cons_self).isOpen_compl.preimage hc)
      obtain ⟨a'', b'', ⟨h5, h6⟩, h7⟩ := mem_nhds_iff_exists_Ioo_subset.1 (ho.mem_nhds ⟨hw, hn⟩)
      have h8 : Ioo a'' b'' ⊆ Ioo a' b' := fun x hx => (h7 hx).1
      obtain ⟨h9, h10⟩ := (Ioo_subset_Ioo_iff (h5.trans h6)).1 h8
      refine ⟨a'', b'', h1.trans h9, h5.trans h6, h10.trans h3, fun K' hK' => ?_⟩
      rcases List.mem_cons.1 hK' with rfl | hK'
      · exact fun w hw w' hw' => ⟨fun h => absurd h (h7 hw).2, fun h => absurd h (h7 hw').2⟩
      · exact fun w hw w' hw' => h4 K' hK' w (h8 hw) w' (h8 hw')

/-- The points at distance at least `p` from `0`. -/
def outr (p : ℝ) : Set Sph := (pt '' Metric.ball (0 : ℂ) p)ᶜ

theorem outr_closed (p : ℝ) : IsClosed (outr p) := (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).isClosed_compl

theorem mem_outr {p : ℝ} {q : Sph} (h : q ≠ pole) : q ∈ outr p ↔ p ≤ ‖value q‖ := by
  rw [← not_lt, outr, mem_compl_iff, not_iff_not]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact mem_ball_zero_iff.1 hw
  · exact fun k => ⟨value q, mem_ball_zero_iff.2 k, N17_2Chart.pt_value h⟩

variable {A : Scheme}

/-- The closed sets which determine the reading. -/
def rset (Φ : Strand A) : List (Set Sph) := {pole} :: closure Φ.s.physicalRay :: List.ofFn fun i => outr (Φ.u.pos i)

theorem rset_closed (Φ : Strand A) : ∀ K ∈ rset Φ, IsClosed K := by
  intro K hK
  rcases List.mem_cons.1 hK with rfl | hK
  · exact isClosed_singleton
  rcases List.mem_cons.1 hK with rfl | hK
  · exact isClosed_closure
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hK
    exact outr_closed _

theorem rdg_sets (Φ : Strand A) {q q' : Sph} (h : ∀ K ∈ rset Φ, (q ∈ K ↔ q' ∈ K)) : rdg Φ q = rdg Φ q' := by
  have h0 := h {pole} List.mem_cons_self
  have h1 := h (closure Φ.s.physicalRay) (List.mem_cons_of_mem _ List.mem_cons_self)
  by_cases hp : q = pole
  · rw [hp, h0.1 hp]
  · have hp' : q' ≠ pole := fun k => hp (h0.2 k)
    have hv : Φ.u.val ‖value q‖ = Φ.u.val ‖value q'‖ := by
      unfold Wall.val
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 := h (outr (Φ.u.pos i)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))
      rw [mem_outr hp, mem_outr hp'] at h2
      simp only [h2]
    unfold rdg
    simp only [hv, h1]

end IGBlueprint.Lib.N11_4Sqf
