import IGBlueprint.Lib.N47_2FinPasWdg
import IGBlueprint.Lib.N47_2FinPasClk
import IGBlueprint.Lib.N38_1FinRef
import IGBlueprint.Lib.N17_1FinCut

/-!
# Node 47.2: `PassStep`

Off a closed set where the path ends, an exposed arc of the path is an exposed arc of the shorter path. The order passes to the prefix;
the frontier is a local matter; and the chart of the exposed region is cut down to a thin sector at its bank, which misses the closed set.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-! ### The orders of a prefix -/

theorem prefix_first {X : Curve} {t : ℝ} (ht : t ∈ I) {x : Sph} (hx : x ∈ (X.part 0 t).trace) :
    x ∈ X.trace ∧ X.firstTime {x} = t * (X.part 0 t).firstTime {x} := by
  have hr : ∀ s ∈ I, (X.part 0 t).run s = X.run (t * s) := fun s hs => by
    rw [N17_1Fin.part_run X ht hs]
  have hm : ∀ s ∈ I, t * s ∈ I := fun s hs => ⟨mul_nonneg ht.1 hs.1, by nlinarith [ht.1, ht.2, hs.1, hs.2]⟩
  have h1 := N4_1.firstTime_mem (X.part 0 t) {x}
  have h2 := first_run hx
  rw [hr _ h1] at h2
  have hxX : x ∈ X.trace := ⟨_, hm _ h1, h2⟩
  refine ⟨hxX, le_antisymm (N4_1.firstTime_le (hm _ h1) h2) ?_⟩
  have h3 := N4_1.firstTime_mem X {x}
  have h4 := first_run hxX
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact h3.1
  have h5 : X.firstTime {x} ≤ t * (X.part 0 t).firstTime {x} := N4_1.firstTime_le (hm _ h1) h2
  have h6 : X.firstTime {x} / t ∈ I := ⟨div_nonneg h3.1 h0.le, by
    rw [div_le_one h0]; exact h5.trans (mul_le_of_le_one_right h0.le h1.2)⟩
  have h7 : (X.part 0 t).firstTime {x} ≤ X.firstTime {x} / t :=
    N4_1.firstTime_le h6 (by
      show (X.part 0 t).run _ = x
      rw [hr _ h6, mul_div_cancel₀ _ h0.ne', h4])
  rwa [le_div_iff₀ h0, mul_comm] at h7

theorem prefix_back {X Y a : Curve} (hY : Y.Prefix X) (h : BackwardsOn X a) (hs : a.trace ⊆ Y.trace) (hn : a.start ≠ a.finish) :
    BackwardsOn Y a := by
  obtain ⟨t, ht, rfl⟩ := hY
  have h0 : 0 < t := ht.1.lt_of_ne fun e => hn (by
    have hc : ∀ x ∈ (X.part 0 t).trace, x = X.run 0 := by
      rintro _ ⟨s, hs, rfl⟩
      rw [N17_1Fin.part_run X ht hs, ← e, zero_mul]
    exact (hc _ (hs (run_mem a ⟨le_rfl, zero_le_one⟩))).trans (hc _ (hs (run_mem a ⟨zero_le_one, le_rfl⟩))).symm)
  refine ⟨hs, fun x hx y hy => ?_⟩
  obtain ⟨h1, h2⟩ := prefix_first ht (hs hx)
  obtain ⟨h3, h4⟩ := prefix_first ht (hs hy)
  rw [h.2 x hx y hy]
  unfold Curve.precedes
  rw [h2, h4, mul_le_mul_iff_right₀ h0]
  simp only [h1, h3, hs hx, hs hy, true_and]

/-! ### Filled sets -/

theorem pole_not_mem_fill {A : Set Sph} (h : (frontier (planarFill A)).Nonempty) : pole ∉ planarFill A := by
  intro h1
  have h2 : pole ∉ Aᶜ := fun h2 => h1 (mem_connectedComponentIn h2)
  have h3 : planarFill A = univ := by
    unfold planarFill
    rw [connectedComponentIn_eq_empty h2, compl_empty]
  rw [h3, frontier_univ] at h
  exact not_nonempty_empty h

theorem frontier_local {F G B : Set Sph} (hB : IsClosed B) (h : F \ B = G \ B) {z : Sph} (hz : z ∉ B) (hf : z ∈ frontier F) :
    z ∈ frontier G := by
  have hn : Bᶜ ∈ 𝓝 z := hB.isOpen_compl.mem_nhds hz
  have key : ∀ {F G : Set Sph}, F \ B = G \ B → z ∈ closure F → z ∈ closure G := fun {F G} h hc => by
    rw [mem_closure_iff_nhds] at hc ⊢
    intro V hV
    obtain ⟨w, ⟨h1, h2⟩, h3⟩ := hc _ (inter_mem hV hn)
    exact ⟨w, h1, (h.subset ⟨h3, h2⟩).1⟩
  rw [frontier_eq_closure_inter_closure] at hf ⊢
  refine ⟨key h hf.1, key (F := Fᶜ) (G := Gᶜ) ?_ hf.2⟩
  ext w
  have := Set.ext_iff.1 h w
  simp only [Set.mem_sdiff, mem_compl_iff] at this ⊢
  tauto

theorem mem_iff_of_diff {F G B : Set Sph} (h : F \ B = G \ B) {z : Sph} (hz : z ∉ B) : z ∈ F ↔ z ∈ G := by
  have := Set.ext_iff.1 h z
  simp only [Set.mem_sdiff] at this
  tauto

theorem trace_ends (a : Curve) : a.trace = insert a.start (insert a.finish a.openTrace) := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; exact Or.inl rfl
    rcases ht.2.eq_or_lt with h' | h'
    · rw [h']; exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨t, ⟨h, h'⟩, rfl⟩)
  · rintro (rfl | rfl | ⟨t, ht, rfl⟩)
    · exact run_mem a ⟨le_rfl, zero_le_one⟩
    · exact run_mem a ⟨zero_le_one, le_rfl⟩
    · exact run_mem a (Ioo_subset_Icc_self ht)

/-- **The exposed arcs of a shorter path.** -/
theorem passStep : PassStep := by
  intro X Y B hB hYX htr hfl hfin s a ha hd
  obtain ⟨hs, hback, hdisc, hfr, U, f, hf, hbank, hU, B₀, hB₀, haB, hFB⟩ := ha
  have hsub : a.trace ⊆ Y.trace := fun x hx =>
    (mem_iff_of_diff htr (disjoint_left.1 hd hx)).1 (hback.1 hx)
  have hne : a.start ≠ a.finish := fun h => zero_ne_one (hs ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h)
  have hs0 : a.start ∈ a.trace := run_mem a ⟨le_rfl, zero_le_one⟩
  have hs1 : a.finish ∈ a.trace := run_mem a ⟨zero_le_one, le_rfl⟩
  have hpole : pole ∉ U := fun h => pole_not_mem_fill ⟨_, hfr hs0⟩ (interior_subset (hU h))
  have hfs := N38_1Fin.frontier_strip hf
  have hrh : s.physicalRay ⊆ closure half := by
    rintro _ ⟨t, -, rfl⟩; exact N9_8.realPt_mem_closure_half t
  set K : Set Sph := closure half ∩ f ⁻¹' B with hK
  have hKc : IsClosed K := hf.1.1.2.preimage_isClosed_of_isClosed isClosed_closure hB
  have hmiss : ∀ {x}, f x ∈ a.trace → x ∉ K := fun h hx => disjoint_left.1 hd h hx.2
  have hopen : a.openTrace ⊆ a.trace := by rw [trace_ends a]; exact fun x hx => Or.inr (Or.inr hx)
  have hray : ∀ x ∈ s.physicalRay, f x ∈ a.openTrace := fun x hx => hbank ▸ mem_image_of_mem f hx
  obtain ⟨g, V, hg, hV, hgb, hgK, M, hMc, hMh, hcov, hMr⟩ := exists_wedge s hKc inter_subset_left
    (hmiss (by rw [hf.1.2.1]; exact hs0)) (hmiss (by rw [hf.1.2.2]; exact hs1))
    (disjoint_left.2 fun x hx hx' => hmiss (hopen (hray x hx')) hx)
  have hgs := N38_1Fin.frontier_strip hg
  have hcomp := N17_2Comp.stripChart_comp hpole hf hg hV
  rw [hf.1.2.1, hf.1.2.2] at hcomp
  have hcs := N38_1Fin.frontier_strip hcomp
  have hgm := N17_2Comp.chart_mapsTo hg hV
  have hoff : ∀ x ∈ closure half, f (g x) ∉ B := fun x hx h =>
    disjoint_left.1 hgK ⟨hgm hx, h⟩ (mem_image_of_mem g hx)
  have hVU : f '' V ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩; exact hf.1.1.1.2.2.1.mapsTo (hV hx)
  have hoffU : ∀ x ∈ f '' V, x ∉ B := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hgs.2.2] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hoff y (subset_closure hy)
  have hfM : IsClosed (f '' M) := (hMc.isCompact.image_of_continuousOn (hf.1.1.2.mono hMh)).isClosed
  refine ⟨hs, prefix_back hYX hback hsub hne, fun x hx => ⟨(hdisc hx).1, fun h => ?_⟩, fun x hx => ?_,
    f '' V, f ∘ g, hcomp, ?_, ?_, B₀ ∩ Bᶜ ∩ (f '' M)ᶜ, ?_, ?_, ?_⟩
  · rw [mem_singleton_iff] at h
    exact disjoint_left.1 hd hx (h ▸ hfin)
  · exact frontier_local hB hfl (disjoint_left.1 hd hx) (hfr hx)
  · show (f ∘ g) '' s.physicalRay = _
    rw [image_comp, show g '' s.physicalRay = s.physicalRay from hgb]; exact hbank
  · refine interior_maximal (fun x hx => ?_) hcomp.1.1.1.2.1.1
    exact (mem_iff_of_diff hfl (hoffU x hx)).1 (interior_subset (hU (hVU hx)))
  · exact (hB₀.inter hB.isOpen_compl).inter hfM.isOpen_compl
  · intro x hx
    refine ⟨⟨haB hx, disjoint_left.1 hd (hopen hx)⟩, ?_⟩
    rintro ⟨y, hy, he⟩
    rw [← hbank] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact disjoint_left.1 hMr hy (hf.2 (hMh hy) (hrh hz) he ▸ hz)
  · ext x
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : x ∈ closure U ∩ B₀ := hFB ▸ ⟨(mem_iff_of_diff hfl h2.1.2).2 h1, h2.1.1⟩
      have h4 := h3.1
      rw [hfs.2.1] at h4
      obtain ⟨y, hy, rfl⟩ := h4
      refine ⟨?_, h2⟩
      rcases hcov hy with ⟨z, hz, rfl⟩ | h
      · rw [hcs.2.1]; exact ⟨z, hz, rfl⟩
      · exact absurd ⟨y, h, rfl⟩ h2.2
    · rintro ⟨h1, h2⟩
      have h3 : x ∈ planarFill X.trace ∩ B₀ := hFB ▸ ⟨closure_mono hVU h1, h2.1.1⟩
      exact ⟨(mem_iff_of_diff hfl h2.1.2).1 h3.1, h2⟩

end IGBlueprint.Lib.N47_2Fin
