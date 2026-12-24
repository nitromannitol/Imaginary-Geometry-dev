import IGBlueprint.Lib.N11_4TfaStr

/-! # Node 11.4, the third gate: the near flanks, the records and the cuts on the clock of the path

`F = pth J.e (J.deep D) c.run` is the flank `c` from the end, in the coordinates of the shields. `first_time`: the first visit of the level `20L`.
`near_eq`, `rec_eq`, `cut_eq`: the near flank, that of the record, and the part behind the cut as pieces of `F`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn

local notation "I" => unitInterval

/-- **The first visit of a level.** -/
theorem first_time (J : Junction) {F : ℝ → Sph} {T a : ℝ} (hF : ContinuousOn F I) (hT : T ∈ I) (h0 : F 0 = endPt J) (h1 : F T ∉ lev J a) :
    ∃ τ ∈ Icc 0 T, (∀ u ∈ Ico 0 τ, F u ∈ lev J a) ∧ F τ ∉ lev J a ∧ F τ ∈ extendedLevel J.e (-(a * J.L)) := by
  set A : Set ℝ := Icc 0 T ∩ F ⁻¹' (lev J a)ᶜ with hA
  have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset
    ((hF.mono (Icc_subset_Icc_right hT.2)).preimage_isClosed_of_isClosed isClosed_Icc (lev_open J a).isClosed_compl) inter_subset_left
  have wA : sInf A ∈ A := hAc.sInf_mem ⟨T, ⟨hT.1, le_rfl⟩, h1⟩
  have bef : ∀ v ∈ Ico 0 (sInf A), F v ∈ lev J a := fun v hv => by
    by_contra k
    exact absurd (csInf_le hAc.bddBelow ⟨⟨hv.1, hv.2.le.trans wA.1.2⟩, k⟩) (not_le.2 hv.2)
  have hc := first_cap J hF ⟨wA.1.1, wA.1.2.trans hT.2⟩ h0 bef
  exact ⟨_, wA.1, bef, wA.2, (mem_level J).2 ⟨hc.1, le_antisymm hc.2 (not_lev wA.2 hc.1)⟩⟩

theorem level_closed (J : Junction) (a : ℝ) : IsClosed (extendedLevel J.e (-(a * J.L))) := N14_1.isClosed_atLevel _

theorem seg_level (J : Junction) {F : ℝ → Sph} {s τ r : ℝ} (hF : ContinuousOn F I) (hs : 0 ≤ s) (hsτ : s ≤ τ) (hτr : τ ≤ r) (hsr : s < r) (hr : r ≤ 1)
    (h : ∀ u ∈ Ico 0 τ, F u ∈ lev J 20) (h1 : F τ ∈ extendedLevel J.e (-(20 * J.L))) :
    (seg F s r).through (extendedLevel J.e (-(20 * J.L))) = seg F s τ := by
  have h0 : 0 < r - s := sub_pos.2 hsr
  set x := (τ - s) / (r - s) with hx
  have e : s + (r - s) * x = τ := by rw [hx, mul_div_cancel₀ _ h0.ne']; ring
  have hxI : x ∈ I := ⟨div_nonneg (by linarith) h0.le, (div_le_one h0).2 (by linarith)⟩
  have := seg_through_eq hF ⟨hs, hsr.le.trans hr⟩ ⟨hs.trans hsr.le, hr⟩ (level_closed J 20) hxI (fun y hy hyx k => ?_) (e.symm ▸ h1)
  · rwa [e] at this
  · have h2 : s + (r - s) * y < τ := by rw [← e]; linarith [mul_lt_mul_of_pos_left hyx h0]
    have h3 := (mem_lev J).1 (h _ ⟨add_nonneg hs (mul_nonneg h0.le hy.1), h2⟩)
    exact h3.2.ne ((mem_level J).1 k).2

variable (J : Junction) (D : ℝ) (c : Curve)

/-- The flank from the end, in the coordinates of the shields. -/
def path : ℝ → Sph := pth J.e (J.deep D) c.run

theorem path_cont : ContinuousOn (path J D c) I := pth_cont _ _ (N11_3Fin.run_cont c)

/-- The clock of the path. -/
def dir (u : ℝ) : ℝ := if J.e = .bottom then u else 1 - u

theorem dir_mem {u : ℝ} (hu : u ∈ I) : dir J u ∈ I := by
  unfold dir; split_ifs
  · exact hu
  · exact flip_mem hu

theorem path_dn (u : ℝ) : path J D c u = dn J D (c.run (dir J u)) := rfl

theorem up_path (u : ℝ) : up J D (path J D c u) = c.run (dir J u) := up_dn _ _ _

/-- The flank as the set of its points from the end. -/
theorem trace_path {p : Sph} : p ∈ c.trace ↔ ∃ u ∈ I, c.run (dir J u) = p := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨dir J u, dir_mem J hu, ?_⟩
    unfold dir; split_ifs
    · rfl
    · rw [sub_sub_cancel]
  · rintro ⟨u, hu, rfl⟩; exact ⟨_, dir_mem J hu, rfl⟩

variable {J D c}

/-- **The near flank.** -/
theorem near_eq {τ : ℝ} (hτ : τ ∈ I) (h : ∀ u ∈ Ico 0 τ, path J D c u ∈ lev J 20) (h1 : path J D c τ ∈ extendedLevel J.e (-(20 * J.L))) :
    J.nearArc (J.deep D) c = seg (path J D c) 0 τ := by
  unfold Junction.nearArc
  rw [outward_zoom]
  exact seg_level J (path_cont J D c) le_rfl hτ.1 hτ.2 one_pos le_rfl h h1

/-- **The near flank of a record**: `s` is the last visit of the cut at this end, `r` the first of the other one. -/
theorem rec_eq {e' : End} (he : J.e ≠ e') {g : PairOfCuts} (hc : c.Simple) (h0 : ∀ e, IsClosed (g e)) {s τ r : ℝ} (hs : 0 ≤ s) (hsτ : s ≤ τ)
    (hτr : τ ≤ r) (hsr : s < r) (hr : r ≤ 1) (vs : c.run (dir J s) ∈ g J.e) (os : ∀ u ∈ I, s < u → c.run (dir J u) ∉ g J.e)
    (vr : c.run (dir J r) ∈ g e') (or : ∀ u ∈ I, u < r → c.run (dir J u) ∉ g e')
    (h : ∀ u ∈ Ico 0 τ, path J D c u ∈ lev J 20) (h1 : path J D c τ ∈ extendedLevel J.e (-(20 * J.L))) :
    J.nearArc (J.deep D) (c.betweenCuts g) = seg (path J D c) s τ ∧
      ∀ u ∈ Icc s r, c.run (dir J u) ∈ (c.betweenCuts g).trace := by
  have hsI : s ∈ I := ⟨hs, hsr.le.trans hr⟩
  have hrI : r ∈ I := ⟨hs.trans hsr.le, hr⟩
  have hcc := N11_3Fin.run_cont c
  have key : J.e.outward (zoomEnd J.e (J.deep D) (c.betweenCuts g)) = seg (path J D c) s r ∧
      ∀ u ∈ Icc s r, c.run (dir J u) ∈ (c.betweenCuts g).trace := by
    unfold path dir at *
    generalize J.deep D = h' at *
    generalize J.e = e at *
    cases e <;> cases e'
    · exact absurd rfl he
    · simp only [ite_true] at vs os vr or ⊢
      rw [between_times hc (h0 _) (h0 _) hsI hrI vs os vr or]
      refine ⟨zoom_seg _ _ hcc hsI hrI, fun u hu => (seg_mem hcc hsI hrI hsr.le).2 ⟨u, hu, rfl⟩⟩
    · have hn : ¬ (End.top = End.bottom) := by decide
      simp only [hn, ite_false] at vs os vr or ⊢
      have e1 := between_times hc (h0 .bottom) (h0 .top) (flip_mem hrI) (flip_mem hsI) vr (fun u hu hh => ?_) vs (fun u hu hh => ?_)
      · rw [e1]
        refine ⟨?_, fun u hu => (seg_mem hcc (flip_mem hrI) (flip_mem hsI) (by linarith)).2 ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩⟩
        show (zoomEnd .top h' _).rev = _
        have hz : ContinuousOn (fun u => zm End.top h' (c.run u)) I := (zm_cont _ _).comp_continuousOn hcc
        rw [zoom_seg _ _ hcc (flip_mem hrI) (flip_mem hsI), seg_rev hz (flip_mem hrI) (flip_mem hsI), pth_top]
      · have := or (1 - u) (flip_mem hu) (by linarith)
        rwa [sub_sub_cancel] at this
      · have := os (1 - u) (flip_mem hu) (by linarith)
        rwa [sub_sub_cancel] at this
    · exact absurd rfl he
  refine ⟨?_, key.2⟩
  unfold Junction.nearArc
  rw [key.1]
  exact seg_level J (path_cont J D c) hs hsτ hτr hsr hr h h1

/-- **The part behind the cut.** -/
theorem cut_eq {Z : Region} (hZ : IsClosed Z) {s : ℝ} (hs : s ∈ I) (vs : c.run (dir J s) ∈ Z) (os : ∀ u ∈ I, s < u → c.run (dir J u) ∉ Z) :
    ∀ p ∈ (c.cutTo J.e Z).trace, ∃ u ∈ Icc 0 s, c.run (dir J u) = p := by
  have hX : ContinuousOn (fun u => c.run (dir J u)) I := (N11_3Fin.run_cont c).comp (by unfold dir; split_ifs <;> fun_prop) fun u hu => dir_mem J hu
  have e1 : J.e.outward c = seg (fun u => c.run (dir J u)) 0 1 := by
    unfold dir
    generalize J.e = e
    cases e
    · exact seg_run c
    · show c.part 1 0 = _
      refine N5_2.ofFun_congr fun x _ => ?_
      show c.run (1 + (0 - 1) * x) = c.run (1 - (0 + (1 - 0) * x))
      congr 1; ring
  have e2 : c.cutTo J.e Z = seg (fun u => c.run (dir J u)) 0 s := by
    unfold Curve.cutTo
    show ((J.e.outward c).rev.after ((J.e.outward c).rev.through Z)).rev = _
    rw [e1, seg_rev hX I0 I1, hit_down hX I0 I1 hs hZ (fun t ht h _ => os t ht h) vs, rest_down hX I0 I1 hs, seg_rev hX hs I0]
  intro p hp
  rw [e2] at hp
  exact (seg_mem hX I0 hs hs.1).1 hp

end IGBlueprint.Lib.N11_4Tfa
