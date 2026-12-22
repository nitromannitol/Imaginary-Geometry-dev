import IGBlueprint.Lib.N30_5FinMixRun
import IGBlueprint.Lib.N30_5FinCodEv
import IGBlueprint.Lib.N30_5FinRan

/-!
# Node 30.5, `Dec`: the complete rays which do not come back near the seeds

`tail_iff`: the condition `tailOut` on codes. `out_geo`: on the event `Out` the complete rays escape, and off the far region the
complement of the complete rays is that of the rays up to their exits number `K`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinMix

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_2Meas
  IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N30_5Fin IGBlueprint.Lib.N30_5FinFam IGBlueprint.Lib.N30_4FinCod

variable {n : ℕ} {Ω : Type} {d : Survey n} {L : Finset (Fin n)} {g : Fin n → Ray} {l : Fin n}

theorem cc_eta (hg : Rg d.p (around d.b.U (d.z l)) (g l)) (hl : l ∈ L) (a : ℕ) (t : ℝ) :
    (cc d L g l a).2.2 t = (g l a).η t := by
  unfold cc
  rw [ite_eq_left hl]
  exact cη_apply (N30_2Fin.good_addIndex (hg.adm a).good _) t

theorem okc_iff (hg : Rg d.p (around d.b.U (d.z l)) (g l)) (hl : l ∈ L) (a : ℕ) (t : ℝ) :
    okc d l (cc d L g l) a t ↔ t ≤ Ray.endTime (around d.b.U (d.z l)) (g l) a := by
  have hA := hg.adm a
  unfold okc
  simp only [cc_eta hg hl]
  constructor
  · intro h
    by_contra hh
    obtain ⟨s, h1, h2⟩ := exists_rat_btwn (not_le.1 hh)
    exact (hA.exit_le_iff s).1 h1.le (h s h2)
  · intro h s hs
    by_contra hh
    exact absurd ((hA.exit_le_iff s).2 hh) (not_le.2 (hs.trans_le h))

/-- **The condition on the tail**, at all times. -/
theorem tail_iff (hg : Rg d.p (around d.b.U (d.z l)) (g l)) (hl : l ∈ L) {N a : ℕ} :
    tailOut d l (cc d L g l) N a ↔ ∀ (b : ℕ) (u : ℝ), Ray.endTime (around d.b.U (d.z l)) (g l) a < u →
      u ≤ Ray.endTime (around d.b.U (d.z l)) (g l) b → (g l b).η u + d.z l ∉ points (nearW d N) := by
  unfold tailOut
  simp only [okc_iff hg hl, not_le, cc_eta hg hl]
  refine ⟨fun h b u hau hub hmem => ?_, fun h b q => h b q⟩
  have hO : IsOpen ((fun u => (g l b).η u + d.z l) ⁻¹' points (nearW d N)) :=
    (nearW d N).isOpen.preimage ((hg.adm b).continuous_η.add continuous_const)
  have h2 : ((fun u => (g l b).η u + d.z l) ⁻¹' points (nearW d N) ∩
      Ioo (Ray.endTime (around d.b.U (d.z l)) (g l) a) u).Nonempty := by
    have h3 : u ∈ closure (Ioo (Ray.endTime (around d.b.U (d.z l)) (g l) a) u) := by
      rw [closure_Ioo hau.ne]; exact right_mem_Icc.2 hau.le
    exact mem_closure_iff.1 h3 _ hO hmem
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (hO.inter isOpen_Ioo) h2
  exact h b q hq.2.1 (hq.2.2.le.trans hub) hq.1

/-! ### The windows near the seeds -/

theorem mem_nearW {N : ℕ} {y : ℂ} :
    y ∈ points (nearW d N) ↔ ∃ j, y - d.z j ∈ points (exhauster (around d.b.U (d.z j)) N) := by
  show y ∈ ⋃ j, _ ↔ _
  rw [mem_iUnion]; rfl

theorem nearW_mono (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (g i)) {M N : ℕ} (h : M ≤ N) : nearW d M ≤ nearW d N :=
  fun _ hy => mem_nearW.2 ((mem_nearW.1 hy).imp fun j hj => exhausts_mono (hg j).ex h hj)

theorem nearW_le (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (g i)) (N : ℕ) : nearW d N ≤ d.b.U := fun y hy => by
  obtain ⟨j, hj⟩ := mem_nearW.1 hy
  have h1 := mem_around.1 (((hg j).ex.1 N).1.2.2.2 (subset_closure hj))
  rwa [sub_add_cancel] at h1

/-- The near windows are compactly contained in one another. -/
theorem nearW_inside (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (g i)) (N : ℕ) :
    insideCompactly (nearW d N) (nearW d (N + 1)) := by
  have h1 : closure (points (nearW d N)) ⊆
      ⋃ j, (· + d.z j) '' closure (points (exhauster (around d.b.U (d.z j)) N)) := by
    refine closure_minimal (fun y hy => ?_) (isClosed_iUnion_of_finite fun j =>
      (((hg j).ex.1 N).2.1.image (continuous_id.add continuous_const)).isClosed)
    obtain ⟨j, hj⟩ := mem_nearW.1 hy
    exact mem_iUnion.2 ⟨j, _, subset_closure hj, sub_add_cancel _ _⟩
  refine ⟨(isCompact_iUnion fun j => ((hg j).ex.1 N).2.1.image (continuous_id.add continuous_const)).of_isClosed_subset
    isClosed_closure h1, fun y hy => ?_⟩
  obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 (h1 hy)
  refine mem_nearW.2 ⟨j, ?_⟩
  show w + d.z j - d.z j ∈ _
  rw [add_sub_cancel_right]
  exact ((hg j).ex.1 N).2.2 hw

theorem nearW_cover (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (g i)) (j : Fin n) {C : Set ℂ} (hC : IsCompact C)
    (hCU : C ⊆ points d.b.U) : ∃ N, C ⊆ points (nearW d N) := by
  refine hC.elim_directed_cover (fun N => points (nearW d N)) (fun N => (nearW d N).isOpen) (fun y hy => ?_)
    (directed_of_isDirected_le fun _ _ h => nearW_mono hg h)
  have h1 : y - d.z j ∈ ⋃ i, points (exhauster (around d.b.U (d.z j)) i) := by
    rw [(hg j).ex.2]
    exact mem_around.2 (by rw [sub_add_cancel]; exact hCU hy)
  obtain ⟨N, hN⟩ := mem_iUnion.1 h1
  exact mem_iUnion.2 ⟨N, mem_nearW.2 ⟨j, hN⟩⟩

/-- A ray whose tails avoid all near windows escapes. -/
theorem escapes_of_tail (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (g i)) (hl : l ∈ L)
    (h : ∀ N, ∃ a, tailOut d l (cc d L g l) N a) : Ray.escapes d.b.U (d.z l) (g l) := by
  intro C hCU hC
  obtain ⟨N, hN⟩ := nearW_cover hg l hC hCU
  obtain ⟨a, ha⟩ := h N
  refine ⟨a, fun t ht hat hmem => ?_⟩
  obtain ⟨b, hb⟩ := ht
  refine (tail_iff (hg l) hl).1 ha b t hat hb (hN ?_)
  have e : Ray.atPoint d.b.U (d.z l) (g l) t = (g l b).η t + d.z l :=
    congrArg (· + d.z l) (clock_eq (hg l) le_rfl ⟨b, hb⟩ hb)
  rwa [e] at hmem

/-- Conversely, the tails of an escaping ray avoid each near window after some exit. -/
theorem tail_of_escapes (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (g i)) (hl : l ∈ L)
    (h : Ray.escapes d.b.U (d.z l) (g l)) (N : ℕ) : ∃ a, ∀ a' ≥ a, tailOut d l (cc d L g l) N a' := by
  have h1 := nearW_inside hg N
  obtain ⟨a, ha⟩ := h _ (h1.2.trans (nearW_le hg _)) h1.1
  refine ⟨a, fun a' haa => (tail_iff (hg l) hl).2 fun b u h2 h3 hmem => ?_⟩
  refine ha u ⟨b, h3⟩ ((et_mono (hg l) haa).trans_lt h2) ?_
  have e : Ray.atPoint d.b.U (d.z l) (g l) u = (g l b).η u + d.z l :=
    congrArg (· + d.z l) (clock_eq (hg l) le_rfl ⟨b, h3⟩ h3)
  rw [e]; exact subset_closure hmem

/-! ### The complements -/

variable {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray} {k K : ℕ} {x : Ω}

/-- The open set left by the complete rays, if they escape. -/
theorem compl_C (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (γ x i)) (he : ∀ l ∈ L, Ray.escapes d.b.U (d.z l) (γ x l)) :
    points ((rC (d := d) L h γ).complement x) = points d.b.U \ ⋃ i, Ray.rangeAt d.b.U (d.z (en L i)) (γ x (en L i)) := by
  show points (Schedule.outside d.b.U d.z (γ x) _) = _
  rw [points_outside, closure_iUnion_of_finite]
  refine subset_antisymm (sdiff_subset_sdiff_right (iUnion_mono fun j => subset_closure)) ?_
  rintro y ⟨hy, hn⟩
  refine ⟨hy, fun h => hn ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  exact mem_iUnion.2 ⟨j, range_closed (fun C hC hc => range_local (hg _) (he _ (en_mem L j)) hC hc) ⟨hy, hj⟩⟩

theorem compl_A (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (γ x i)) (hz : ∀ i, d.z i ∈ points d.b.U) :
    points ((rA (d := d) L h γ K).complement x) = points d.b.U \
      ⋃ i, (Ray.front d.b.U (d.z (en L i)) (γ x (en L i)) (et d (γ x) (en L i) K)).finiteTrace :=
  Reg.points_complement (r := rA (d := d) L h γ K) ⟨hg, fun _ => ⟨K, le_rfl⟩, fun _ => by
    show RayCut.cut _ ≠ .full; simp, hz⟩

/-- **The geometry on the event `Out`.** -/
theorem out_geo (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (γ x i)) (hz : ∀ i, d.z i ∈ points d.b.U)
    (ho : Out d L k K (cc d L (γ x))) :
    (∀ l ∈ L, Ray.escapes d.b.U (d.z l) (γ x l)) ∧
      (rC (d := d) L h γ).complement x ≤ (rA (d := d) L h γ K).complement x ∧
      points ((rA (d := d) L h γ K).complement x) \ (points (nearW d (k + 2)))ᶜ ⊆
        points ((rC (d := d) L h γ).complement x) := by
  have he : ∀ l ∈ L, Ray.escapes d.b.U (d.z l) (γ x l) := fun l hl => escapes_of_tail hg hl (ho.2 l hl)
  refine ⟨he, ?_, ?_⟩
  · show points _ ⊆ points _
    rw [compl_C hg he, compl_A hg hz]
    refine sdiff_subset_sdiff_right (iUnion_mono fun i w hw => ?_)
    rw [N30_5FinCod.mem_range (hg _)]
    rcases (mem_front (hg _) ⟨K, le_rfl⟩).1 hw with h1 | ⟨u, hu, b, hb, h1⟩
    · exact Or.inl h1
    · exact Or.inr ⟨u, b, hu.trans hb, h1⟩
  · rw [compl_C hg he, compl_A hg hz]
    rintro y ⟨⟨hyU, hyA⟩, hyN⟩
    refine ⟨hyU, fun hy => hyA ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    refine mem_iUnion.2 ⟨i, (mem_front (hg _) ⟨K, le_rfl⟩).2 ?_⟩
    rcases (N30_5FinCod.mem_range (hg _)).1 hi with h1 | ⟨u, b, hu, h1⟩
    · exact Or.inl h1
    · rcases le_or_gt u (et d (γ x) (en L i) K) with h2 | h2
      · exact Or.inr ⟨u, h2, K, le_rfl, by rw [h1, levels_eq (hg _) hu h2]⟩
      · refine absurd (not_not.1 hyN) ?_
        rw [h1]
        exact (tail_iff (hg _) (en_mem L i)).1 (ho.1 _ (en_mem L i)) b u h2 hu

end IGBlueprint.Lib.N30_5FinMix
