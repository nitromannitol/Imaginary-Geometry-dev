import IGBlueprint.Lib.N57_1FinCrv
import IGBlueprint.Lib.N47_2FinBanGap
import IGBlueprint.Lib.N17_3FinDet

/-!
# Node 57.1: a common point of the two walks is a separating cut

`cut_of_contact`: let `z` be a common point of the walks other than the ends. The path visits it once, at `τ`. If the path were at one point `y` before
and after `τ`, then `y` is off the walks, so all its visits lie in one gap (15.1). So `z` is on the frontier of this gap and is one of its two
ends (`gap_contact`), and the path visits the ends of the gap only at the ends of the interval. `early_of`: contacts near infinity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N57_1Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

variable {L R c : Curve} {z : Sph}

theorem gap_off {C : Chamber} (hC : C.gap L R) (hz : z ∈ L.trace) : z ∉ C.U := by
  obtain ⟨-, ⟨V, hV, hU⟩, -⟩ := hC
  rw [hU]
  rintro ⟨w, hw, rfl⟩
  obtain ⟨x, -, -, -, rfl⟩ := hV
  exact (connectedComponentIn_subset _ _ hw).2 (Or.inr hz)

/-- **A common point of the walks is a cut.** -/
theorem cut_of_contact (h : frontierOrder L R c) (h0 : c.start ≠ z) (h1 : c.finish ≠ z) (hzL : z ∈ L.trace) (hzR : z ∈ R.trace)
    {τ : ℝ} (hτ : τ ∈ I) (he : c.run τ = z) : Cut c.run τ := by
  have hv := h.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨⟨lt_of_le_of_ne hτ.1 fun e => h0 (by rw [← he, ← e]; rfl), lt_of_le_of_ne hτ.2 fun e => h1 (by rw [← he, e]; rfl)⟩,
    fun a ha b hb hab => ?_⟩
  have haI : a ∈ I := ⟨ha.1, ha.2.trans hτ.2⟩
  have hbI : b ∈ I := ⟨hτ.1.trans hb.1, hb.2⟩
  by_cases hZ : c.run a ∈ L.trace ∩ R.trace
  · have e := N17_3Fin.visit_unique (hv _ hZ) haI hbI rfl hab.symm
    have e1 : a = τ := le_antisymm ha.2 (e ▸ hb.1)
    exact ⟨e1, e ▸ e1⟩
  · exfalso
    have ha1 : a < τ := lt_of_le_of_ne ha.2 fun e => hZ (by rw [e, he]; exact ⟨hzL, hzR⟩)
    have hb1 : τ < b := lt_of_le_of_ne hb.1 fun e => hZ (by rw [hab, ← e, he]; exact ⟨hzL, hzR⟩)
    obtain ⟨C, ⟨hC, -, h3⟩, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2 _ ⟨⟨a, haI, rfl⟩, hZ⟩
    have hC' : C.gap L R := hC
    obtain ⟨-, g1, g2, g3, g4, -⟩ := h.2.2.2.2.2.2.2.1.1 C hC
    have ha2 := h3 ⟨haI, rfl⟩
    have hb2 := h3 ⟨hbI, hab.symm⟩
    have s1 := N17_2Step.firstTime_spec g1
    have s2 := N17_2Step.firstTime_spec g2
    have hmem : z ∈ (C.piece c).trace := by
      show z ∈ (c.part (C.first c) (C.last c)).trace
      rw [N15_1.trace_part c (show 0 ≤ C.first c from s1.1.1) g3.le (show C.last c ≤ 1 from s2.1.2), ← he]
      exact mem_image_of_mem _ ⟨ha2.1.trans ha1.le, hb1.le.trans hb2.2⟩
    have hfr : z ∈ frontier C.U := ⟨g4 hmem, fun hi => gap_off hC' hzL (interior_subset hi)⟩
    have hz1 : c.visits z = 1 := hv _ ⟨hzL, hzR⟩
    have hne : C.leave ≠ C.enter := fun e => by
      have : C.first c = C.last c := by unfold Chamber.first Chamber.last; rw [e]
      exact absurd g3 (by rw [this]; exact lt_irrefl _)
    rcases N47_2Fin.gap_contact h hC' hne hfr hzL hzR with e | e
    · have h4 := N17_3Fin.visit_unique hz1 hτ s2.1 he (s2.2.trans e.symm)
      exact absurd (hb1.trans_le hb2.2) (by rw [h4]; exact lt_irrefl _)
    · have h4 := N17_3Fin.visit_unique hz1 hτ s1.1 he (s1.2.trans e.symm)
      exact absurd (ha2.1.trans_lt ha1) (by rw [h4]; exact lt_irrefl _)

/-- Contacts of the walks in every neighborhood of infinity. -/
def FarContact (L R : Curve) : Prop := ∀ r : ℝ, ∃ z : ℂ, r < ‖z‖ ∧ pt z ∈ L.trace ∧ pt z ∈ R.trace

/-- **Contacts near infinity give early cuts** of a path from infinity to zero. -/
theorem early_of (h : frontierOrder L R c) (h0 : c.start = pole) (h1 : c.finish = pt 0) (hc : FarContact L R) : Early c := by
  have hpL : pole ∈ L.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, h.2.2.1.2.1⟩
  have hpR : pole ∈ R.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, h.2.2.2.1.2.1⟩
  have hv := h.2.2.2.2.2.2.2.2.2.2.2.1
  intro ε hε
  have hcpt : IsClosed (c.run '' Icc ε 1) := (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed
  have hn : pole ∉ c.run '' Icc ε 1 := by
    rintro ⟨b, hb, e⟩
    have := N17_3Fin.visit_unique (hv _ ⟨hpL, hpR⟩) ⟨hε.le.trans hb.1, hb.2⟩ (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ I) e h0
    exact absurd (hε.trans_le hb.1) (by rw [this]; exact lt_irrefl _)
  have h3 : Tendsto pt (cocompact ℂ) (𝓝 pole) := by
    rw [← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty
  have h2 : ∀ᶠ z : ℂ in cocompact ℂ, pt z ∉ c.run '' Icc ε 1 :=
    h3.eventually (hcpt.isOpen_compl.mem_nhds hn)
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap] at h2
  obtain ⟨r, hr⟩ := eventually_atTop.1 h2
  obtain ⟨z, hz, hzL, hzR⟩ := hc (max r 0)
  have hzc : pt z ∈ c.trace := by
    by_contra hn
    have h3 : c.times (pt z) = ∅ := eq_empty_of_forall_notMem fun t ht => hn ⟨t, ht.1, ht.2⟩
    have h4 := hv _ ⟨hzL, hzR⟩
    unfold Curve.visits at h4
    rw [h3] at h4; simp at h4
  obtain ⟨τ, hτ, he⟩ := hzc
  have h5 := cut_of_contact h (by rw [h0]; exact (OnePoint.coe_ne_infty z).symm) (by
    rw [h1]; intro e
    have : z = 0 := (OnePoint.coe_injective e).symm
    rw [this, norm_zero] at hz
    exact absurd hz (not_lt.2 (le_max_right _ _))) hzL hzR hτ he
  refine ⟨τ, ⟨h5.1.1, ?_⟩, cut_iff.2 h5⟩
  by_contra hn
  exact hr ‖z‖ ((le_max_left _ _).trans hz.le) z rfl ⟨τ, ⟨not_lt.1 hn, hτ.2⟩, he⟩

end IGBlueprint.Lib.N57_1Fin
