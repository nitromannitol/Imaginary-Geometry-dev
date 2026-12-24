import IGBlueprint.Lib.N11_4TgjLev

/-! # Node 11.4, `ReadStep`: the parts of the path and of a flank

Of the path only the crossing is left (`path_parts`); a flank lies in the hull of the first end, on the trimmed flank, and behind the cut of the other end
(`flank_parts`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgj
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Tga

local notation "I" => unitInterval

variable {J J₀ J₁ : Junction} {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- **The path is its part before the last visit of `v`, and the crossing.** -/
theorem path_parts (hJ : J₀.OK) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) {p : Sph} (hp : p ∈ x.P.trace) :
    (∃ q ∈ ((J₀.box .redraw).F.box.toV (x.past J₀ .redraw)).trace, dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw)) q = p) ∨
      p ∈ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw)) '' (x.cross J₀ .redraw).trace := by
  have h1 : dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ .redraw))) p ∈ (x.past J₀ .redraw).trace := by
    show _ ∈ (x.P.map (dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ .redraw))))).trace
    rw [N30_2Trace.trace_map _ (dil_ct _)]
    exact ⟨p, hp, rfl⟩
  have hV := (box_data hJ (κ := .redraw) trivial).1.valid
  have zr := N11_3Fin.run_cont (x.past J₀ .redraw)
  obtain ⟨T, σ, C, -⟩ := N11_3Fin.exists_cut hV.1 (x.past J₀ .redraw)
  have hσ : σ ∈ I := ⟨C.σ_mem.1, C.σ_mem.2.trans C.T_mem.2⟩
  rw [ok.front.1, C.toW] at h1
  obtain ⟨u, hu, e⟩ := (N11_4Rdn.seg_mem zr N11_3Fin.I0 C.T_mem C.T_mem.1).1 h1
  rcases le_total u σ with h | h
  · refine Or.inl ⟨_, ?_, dil_neg _ p⟩
    rw [C.toV]
    exact (N11_4Rdn.seg_mem zr N11_3Fin.I0 hσ hσ.1).2 ⟨u, ⟨hu.1, h⟩, e⟩
  · refine Or.inr ((mem_dil _).2 ?_)
    show _ ∈ ((J₀.box .redraw).F.box.crossing (x.past J₀ .redraw)).trace
    rw [C.cross]
    exact (N11_4Rdn.seg_mem zr hσ C.T_mem C.σ_mem.2).2 ⟨u, ⟨h, hu.2⟩, e⟩

/-- **The part behind the cut**, from below. -/
theorem cut_sup {c : Curve} {Z : Region} (hZ : IsClosed Z) {s : ℝ} (hs : s ∈ I) (vs : c.run (dir J s) ∈ Z) (os : ∀ u ∈ I, s < u → c.run (dir J u) ∉ Z) :
    ∀ u ∈ Icc 0 s, c.run (dir J u) ∈ (c.cutTo J.e Z).trace := by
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
  intro u hu
  rw [e2]
  exact (N11_4Rdn.seg_mem hX I0 hs hs.1).2 ⟨u, hu, rfl⟩

/-- The clocks of the two ends run against each other. -/
theorem dir_flip (h : J₀.e ≠ J₁.e) (u : ℝ) : dir J₁ u = dir J₀ (1 - u) := by
  unfold dir
  cases h0 : J₀.e <;> cases h1 : J₁.e
  · exact absurd (h0.trans h1.symm) h
  · simp
  · simp
  · exact absurd (h0.trans h1.symm) h

/-- What the labels of the first end give. -/
theorem fixed₀ (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) : ∃ N ε, Fixed J₀ N ε :=
  exists_fixed E.ok₀ fun t h => have := use_go E.ok₀ h (hx t).1 (hx t).2 (ok.flanks₀ t); ⟨this.1, this.2.1⟩

/-- The first visit of the cut of the second end, on the clock of the first. -/
theorem other_cut' (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) (t : Side) {τ : ℝ}
    (hr : ∀ u ∈ Ico 0 τ, path J₀ x.D₀ (x.c t) u ∈ lev J₀ 20) :
    ∃ r, τ ≤ r ∧ r ≤ 1 ∧ (x.c t).run (dir J₀ r) ∈ cutOf J₁ .redraw t x.D₁ ∧ ∀ u ∈ I, u < r → (x.c t).run (dir J₀ u) ∉ cutOf J₁ .redraw t x.D₁ := by
  have hL := E.ok₀.pos
  set X : ℝ → Sph := fun u => (x.c t).run (dir J₀ u) with hX
  have hXc : ContinuousOn X I := (N11_3Fin.run_cont (x.c t)).comp (by unfold dir; split_ifs <;> fun_prop) fun u hu => dir_mem J₀ hu
  set A : Set ℝ := I ∩ X ⁻¹' cutOf J₁ .redraw t x.D₁ with hA
  have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset (hXc.preimage_isClosed_of_isClosed isClosed_Icc (cutOf_closed E.ok₁ t x.D₁)) inter_subset_left
  obtain ⟨v, hv, k⟩ := cut_met E.ok₁ t (hx t).1 (hx t).2 (ok.flanks₁ t)
  have hAn : A.Nonempty := ⟨dir J₀ (dir J₁ v), dir_mem J₀ (dir_mem J₁ hv), by
    show (x.c t).run (dir J₀ (dir J₀ (dir J₁ v))) ∈ cutOf J₁ .redraw t x.D₁
    rw [dir_dir]; exact k⟩
  have wA := hAc.sInf_mem hAn
  refine ⟨sInf A, ?_, wA.1.2, wA.2, fun u hu h k => absurd (csInf_le hAc.bddBelow ⟨hu, k⟩) (not_le.2 h)⟩
  by_contra h
  have h1 := (dn_near _ _ _ _).1 (hr _ ⟨wA.1.1, not_le.1 h⟩)
  refine N11_4Tff.ends_apart E.other.symm ?_ (cut_near E.ok₁ t x.D₁ wA.2) h1
  have a0 := height_le E.ok₀ x.D₀
  have a1 := height_le E.ok₁ x.D₁
  have a2 : 40 * J₀.L ≤ (x.D₀ + (J₀.box .redraw).off) + (x.D₁ + (J₁.box .redraw).off) := ok.apart
  have a3 := E.scale
  rw [← a3]
  linarith

/-- **A flank lies in the hull of the first end, on the trimmed flank, and behind the cut of the other end.** -/
theorem flank_parts (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) (t : Side) :
    (x.c t).trace ⊆ hull J₀ .redraw x.D₀ ∪ (((trim J₀ J₁ .redraw x).2.1 t).trace ∪ ((x.c t).cutTo J₁.e (cutOf J₁ .redraw t x.D₁)).trace) := by
  obtain ⟨N, ε, X⟩ := fixed₀ E ok hx
  obtain ⟨s, τ, T, S, hs, vs, os⟩ := chord_strand E.ok₀ X t (hx t).1 (hx t).2 (ok.flanks₀ t)
  obtain ⟨r, r1, r2, vr, or⟩ := other_cut' E ok hx t S.reach
  have he : J₁.e ≠ J₀.e := E.other.symm
  have hrec := (rec_eq (J := J₀) (D := x.D₀) (c := x.c t) (e' := J₁.e) E.other
      (g := fun e => if e = J₀.e then cutOf J₀ .redraw t x.D₀ else cutOf J₁ .redraw t x.D₁) (hx t).2 (fun e => by
        by_cases h : e = J₀.e
        · rw [ite_eq_left h]; exact cutOf_closed E.ok₀ t x.D₀
        · rw [ite_eq_right h]; exact cutOf_closed E.ok₁ t x.D₁) S.s0 S.sτ r1 (hs.trans_le r1) r2
      (by show _ ∈ ite _ _ _; rw [ite_eq_left rfl]; exact vs)
      (by show ∀ u ∈ I, s < u → _ ∉ ite _ _ _; rw [ite_eq_left rfl]; exact os)
      (by show _ ∈ ite _ _ _; rw [ite_eq_right he]; exact vr)
      (by show ∀ u ∈ I, u < r → _ ∉ ite _ _ _; rw [ite_eq_right he]; exact or) S.reach S.top).2
  have hrI : r ∈ I := ⟨S.τI.1.trans r1, r2⟩
  intro p hp
  obtain ⟨u, hu, rfl⟩ := (trace_path J₀ (x.c t)).1 hp
  rcases le_total u s with h | h
  · left
    rw [hull_eq, ← up_path]
    exact mem_image_of_mem _ (Or.inr (mem_iUnion.2 ⟨t, S.early u ⟨hu.1, h⟩⟩))
  · rcases le_total u r with h' | h'
    · exact Or.inr (Or.inl (hrec u ⟨h, h'⟩))
    · refine Or.inr (Or.inr ?_)
      have e : ∀ v, (x.c t).run (dir J₀ v) = (x.c t).run (dir J₁ (1 - v)) := fun v => by rw [dir_flip E.other, sub_sub_cancel]
      rw [e u]
      refine cut_sup (J := J₁) (cutOf_closed E.ok₁ t x.D₁) (N11_4Rdn.flip_mem hrI) (by rw [← e]; exact vr) (fun v hv hrv k => ?_) _
        ⟨by linarith [hu.2], by linarith⟩
      rw [dir_flip E.other] at k
      exact or _ (N11_4Rdn.flip_mem hv) (by linarith) k

end IGBlueprint.Lib.N11_4Tgj
