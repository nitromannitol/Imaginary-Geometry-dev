import IGBlueprint.Lib.N63_5FinOcc

/-!
# Node 63.5: an occupied cover has the relation

`rel_of`: the other direction of `occ_of`. `occ_iff`: the paths which end at the target and have banks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N50_2Fin (Ot rgs trace_rep pairs_of)
open IGBlueprint.Lib.N47_2Fin (first_run run_mem contact_on contact_of)
open IGBlueprint.Lib.N60_4Fin (ft ft_mem)

attribute [local instance] CurveBorel.sph_secondCountable

local notation "I" => unitInterval

variable {X : Curve} {Z : BankPair}

theorem rel_of (h : Z.occupiedAt Complex.I X) (hf : X.finish = pt 0) : RelC X.rep (fun s => (Z s).rep) := by
  obtain ⟨hE, hcont, hinj, hcomp, -, hint, hacc⟩ := h
  have hP := pairs_of hE
  have ho := hE.1
  have hs := fun s => (ho.1 s).1
  have hback := ho.2.2.2.2.2.2.1
  have hvis := ho.2.2.2.2.2.2.2.2.1
  have hW := N64_5Fin.weak_of ho
  have eO : ∀ z, z ∉ Ot (range X.rep) → z ∈ Z.closed := fun z hz => by
    rw [hE.2.1]; show z ∈ (Ot X.trace)ᶜ; rw [trace_rep]; exact hz
  have eOc : ∀ z, z ∉ Ot (range X.rep) → z ∉ rgs (fun s => (Z s).rep) → z ∈ Z.occupied := fun z h1 h2 => (eO z h1).resolve_right (by rwa [rgs_rim] at h2)
  have rim : ∀ s (t : I), (Z s).rep t ∈ Z.rim := fun s t => N57_2Fin.rim_of (of_rep t)
  have hsub := fun s (a : I) => (hback s).1 (run_mem (Z s) a.2)
  refine ⟨hP.1, fun s => ?_, fun s => ?_, ?_, fun s a b hab e => ?_, fun s n m hnm => ?_, fun s a => ?_, fun s a b t hab e => ?_, fun a b t t' e1 e2 e3 => ?_,
    fun s a => ?_, fun n => ?_, fun z z' h1 h2 h3 h4 e => ?_, fun z s t h1 h2 e => ?_, fun s => ?_, fun n => ?_⟩
  · rw [rr, rr]; exact (ho.1 s).2.1
  · rw [rr, rr]; exact (ho.1 s).2.2
  · rw [rr]; exact hf
  · rw [rr, rr] at e; exact hab (Subtype.ext (hs s a.2 b.2 e))
  · obtain ⟨t, ht, hn⟩ := hW.free s _ (denseSeq I n).2 _ (denseSeq I m).2 hnm
    refine ⟨⟨t, (denseSeq I n).2.1.trans ht.1.le, ht.2.le.trans (denseSeq I m).2.2⟩, ⟨ht.1, ht.2⟩, fun t' e => hn ?_⟩
    rw [rr] at e
    refine contact_of (run_mem _ ⟨(denseSeq I n).2.1.trans ht.1.le, ht.2.le.trans (denseSeq I m).2.2⟩) (s' := s.opp) ?_ (by cases s <;> decide)
    rw [show (Z s).run t = _ from e]; exact of_rep t'
  · obtain ⟨t, ht⟩ := get (hsub s a)
    exact ⟨t, by rw [ht, rr]⟩
  · rw [rr, rr] at e
    have h1 : (Z s).precedes ((Z s).run a) ((Z s).run b) := (N47_2Fin.prec_iff (hs s) a.2 b.2).2 (show (a : ℝ) ≤ b from hab.le)
    have h2 := ((hback s).2 _ (run_mem _ a.2) _ (run_mem _ b.2)).1 h1
    refine ⟨⟨ft X ((Z s).run b), ft_mem _ _⟩, h2.2.2.trans (N4_1.firstTime_le t.2 e), ?_⟩
    rw [rr, rr]; exact first_run (hsub s b)
  · have hz : (Z .left).rep a ∈ Z.contacts := ⟨of_rep a, by rw [e1]; exact of_rep b⟩
    obtain ⟨c, hc⟩ := encard_eq_one.1 (hvis _ hz)
    rw [rr] at e2 e3
    have h1 : (t : ℝ) ∈ X.times ((Z .left).rep a) := ⟨t.2, e2⟩
    have h2 : (t' : ℝ) ∈ X.times ((Z .left).rep a) := ⟨t'.2, e3⟩
    rw [hc] at h1 h2
    exact Subtype.ext (h1.trans h2.symm)
  · exact hE.2.2.1 (.inr (rim s a))
  · have h0 : pt 0 ∈ Z.closed := .inr (N57_2Fin.rim_of (s := .left) (by rw [← hf, ← (ho.1 .left).2.1]; exact run_mem _ N47_2Fin.mem0))
    have hN : pt '' Metric.ball (0 : ℂ) (1 / ((n : ℝ) + 1)) ∈ 𝓝 (coverDisk Complex.I (pt 0)) := by
      rw [N57_2Fin.cov_zero]
      exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨0, Metric.mem_ball_self (by positivity), rfl⟩
    obtain ⟨V, hV, v0, hv⟩ := mem_nhdsWithin.1 (hcont _ h0 hN)
    have hV' : (OnePoint.some : ℂ → Sph) ⁻¹' V ∈ 𝓝 (0 : ℂ) := (hV.preimage OnePoint.continuous_coe).mem_nhds v0
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hV'
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine ⟨m, fun z _ hz hlt => ?_⟩
    obtain ⟨w, hw, e⟩ := hv ⟨hb (mem_ball_zero_iff.2 (hlt.trans hm)), eO _ hz⟩
    rw [show coverDisk Complex.I (pt z) = pt w from e.symm]; exact (mem_ball_zero_iff.1 hw).le
  · exact hinj (eOc z h1 h3) (eOc z' h2 h4) e
  · obtain ⟨C, hC, h3⟩ := mem_iUnion₂.1 (eOc z h1 h2)
    obtain ⟨p, -, h4⟩ := hcomp C hC
    have h5 : coverDisk Complex.I z ∈ coverDisk Complex.I '' C.U := ⟨z, h3, rfl⟩
    rw [h4] at h5
    exact (connectedComponentIn_subset _ _ h5).2 ⟨_, rim s t, e.symm⟩
  · obtain ⟨a, ha, h1⟩ := hint s
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ha.1
    refine ⟨n, fun t h2 h3 => ?_⟩
    rw [rr]
    refine h1 ⟨t, ⟨h2, h3.trans (le_trans ?_ hn.le)⟩, rfl⟩
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · have hl : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    obtain ⟨_, ⟨t, ht, rfl⟩, h1⟩ := hacc (1 / ((n : ℝ) + 2)) ⟨by positivity, hl⟩
    obtain ⟨t', e⟩ := get h1.2
    refine ⟨⟨t, ht.1.le, ht.2.le.trans hl.le⟩, t', ⟨ht.1, ht.2.trans ?_⟩, ?_⟩
    · exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    · rw [e, rr]

/-- **The paths with banks.** -/
theorem occ_iff (hf : X.finish = pt 0) : (∃ Z : BankPair, Z.occupiedAt Complex.I X) ↔ ∃ Z : BankPair, RelC X.rep (fun s => (Z s).rep) :=
  ⟨fun ⟨Z, h⟩ => ⟨Z, rel_of h hf⟩, fun ⟨Z, h⟩ => ⟨Z, occ_of h⟩⟩

end IGBlueprint.Lib.N63_5Fin
