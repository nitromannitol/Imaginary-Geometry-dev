import IGBlueprint.Lib.N11_4RdpAft
import IGBlueprint.Lib.N11_4RflArc
import IGBlueprint.Lib.N11_4RrdTub
import IGBlueprint.Lib.N11_4RchBas
import IGBlueprint.Lib.N11_4RdgRev

/-!
# Node 11.4, `RearStep`: the reversed alternative chord after a rear segment has a cut

`bar_bad`: the flanks of the key are bad points. `cutd_rear`: the chord `a.reverse.after st t` satisfies `Cutd` with the cut of the key
and the rear segment.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal

namespace IGBlueprint.Lib.N11_4Rdp

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4FrW IGBlueprint.Lib.N11_4Rot IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg
open IGBlueprint.Lib.N11_4Rfl (fp shield_path shift_near lag lag_mem bar_eq bar_sub FlankPath)
open IGBlueprint.Lib.N11_3Fin (seg I0 I1)

variable {J : Junction} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : DepChord} {P : Set Sph} {r₀ : ℝ} {K₁ U₀ S U : Set Sph}

/-- **The path of a flank with a shield**, with the clause on its tube. -/
theorem flank_path (hJ : J.OK) (ok : x.OK J .redraw r N₀ B₀) {t : Side} (h : J.e.wallValue (J.p.wall t) ≠ 0) :
    ∃ s T, FlankPath (J.A.edge J.h t) J.e J.L (J.edgeK J.h t) (fp J x t) s T ∧ 0 < s ∧ s < 1 ∧
      (J.A.edge J.h t).broad.follows (seg (fp J x t) s 0) := by
  have h0 := ok.flanks t
  rw [show J.flank .redraw t = some (J.edgePiece t) by simp [Junction.flank, h]] at h0
  obtain ⟨⟨u1, u2, u3⟩, h2⟩ := h0
  have e1 := N11_4ProtectedStroke.zoom_cancel_neg J.e (x.D + (J.edgePiece t).off) (x.c t)
  have u1' : halfChord (x.c t) := e1 ▸ N6_5.halfChord_map_dilation u1 (Real.exp_pos _)
  have u2' : (x.c t).Simple := e1 ▸ N11_4ProtectedStroke.simple_zoom J.e _ u2
  have hB := hJ.models.edgeBox J.h t h
  exact R11w.Rrd.tube_path hJ.pos (hB.box ▸ hB.valid.1) (hJ.models.edgeThrough J.h t h)
    (fun y hy => ((hJ.central.edgeCompact J.h t h).2 y hy).2.2.2.1) u1' u2' u3 h2

theorem shiftH_dl (q : Sph) : shiftH J q = dl J.e (lag J) q := rfl

/-- **The points of a flank with a shield are bad.** -/
theorem fp_bad (hs : R11w.Rom.Site J .redraw) (ok : x.OK J .redraw r N₀ B₀) {t : Side} (h : J.e.wallValue (J.p.wall t) ≠ 0)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : Bad J .redraw (shiftH J (fp J x t v)) := by
  have hL := hs.ok.pos
  obtain ⟨l0, l1⟩ := lag_mem hs.ok
  obtain ⟨s, T, hF, s0, s1, hfol⟩ := flank_path hs.ok ok h
  by_cases hfar : shiftH J (fp J x t v) ∈ J.e.near (-(14 * J.L))
  swap
  · exact Or.inr (Or.inl hfar)
  have hlag : lag J = ((max J.a J.b : ℕ) : ℝ) * J.L - J.a * J.L := by unfold lag; ring
  have hsI : s ∈ Icc (0:ℝ) 1 := ⟨s0.le, s1.le⟩
  refine Or.inr (Or.inr fun k hk hpk => ?_)
  exfalso
  have up : dl J.e (((max J.a J.b : ℕ) : ℝ) * J.L) (fp J x t v) ∈ patchAt J.e (J.a * J.L) (J.A.mid J.i).broad k := by
    refine ⟨_, hpk, ?_⟩
    show dl J.e (J.a * J.L) (shiftH J _) = _
    rw [shiftH_dl, dl_dl, hlag]
    congr 1; ring
  rcases le_total v s with h1 | h1
  · refine disjoint_left.1 ((hs.guard.redraw J.i J.h J.j J.a J.b hs.ok.fits t h).off _ hfol ?_ k hk) (dl_moved ?_) (subset_closure up)
    · rw [N11_3Fin.seg_trace hF.cont hsI I0, uIcc_of_ge s0.le]
      rintro _ ⟨w, hw, rfl⟩
      exact hF.half w ⟨hw.1, hw.2.trans s1.le⟩
    · rw [N11_3Fin.seg_trace hF.cont hsI I0, uIcc_of_ge s0.le]
      exact mem_image_of_mem _ ⟨hv.1, h1⟩
  rcases le_total v T with h2 | h2
  · obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∈ J.midK J.i := by
      obtain ⟨c, hc⟩ := hs.mid
      obtain ⟨t₀, -, h1, -⟩ := hs.ok.central.midArc J.i c hc
      exact ⟨_, h1⟩
    have h3 := (hs.ok.central.mixed J.i J.h J.j J.a J.b hs.ok.fits t h x₀ hx₀ _ hF.arc).2.2.1 k (Nat.zero_le _) hk
    refine disjoint_left.1 h3 (subset_closure (?_ : fp J x t v ∈ _)) ?_
    · refine ⟨_, hpk, ?_⟩
      show dl J.e _ (shiftH J _) = _
      rw [shiftH_dl, dl_dl, hlag]
      rw [show (J.a : ℝ) * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L + (((max J.a J.b : ℕ) : ℝ) * J.L - J.a * J.L) = 0 by ring, dl_zero]
    · rw [N11_3Fin.seg_trace hF.cont hsI hF.t_mem, uIcc_of_le hF.s_mem.2]
      exact mem_image_of_mem _ ⟨h1, h2⟩
  · refine hF.far v ⟨h2, hv.2⟩ (N11_4Rot.near_sub J.e ?_ ((shift_near J _ _).1 hfar))
    linarith

theorem bar_bad (hs : R11w.Rom.Site J .redraw) (ok : x.OK J .redraw r N₀ B₀) (F : FlankFacts J P x) (t : Side) {p : Sph}
    (hp : p ∈ bar J (x.key J) t) : Bad J .redraw p := by
  by_cases h : J.e.wallValue (J.p.wall t) = 0
  · rcases (F.wall t h).2 hp with h1 | h1
    · exact Or.inl fun h2 => N11_4Rch.ray_off t h1 h2
    · exact Or.inr (Or.inl fun h2 => h1 (N11_4Rot.near_sub J.e (by linarith [hs.ok.pos]) h2))
  · obtain ⟨τ, hτ, e, -⟩ := bar_eq J x t
    rw [e] at hp
    obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hp
    exact fp_bad hs ok h ⟨hv.1, hv.2.trans hτ.2⟩

theorem rcut_bad (hs : R11w.Rom.Site J .redraw) (ok : x.OK J .redraw r N₀ B₀) (F : FlankFacts J P x) {p : Sph}
    (hp : p ∈ rcut J K₁ (x.key J)) : BadK J K₁ p := by
  rcases N11_4Rch.mem_rcut.1 hp with (h | h) | ⟨t, h⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inr h
  · exact Or.inl (bar_bad hs ok F t h)

/-- What a rear segment is made of: the crossing and points of the first patch. -/
theorem rear_facts (hJ : J.OK) {u : Curve} (hu : (J.box .redraw).F.rear u) :
    u.trace ⊆ ((J.box .redraw).F.segment u).trace ∪ zone (J.box .redraw).F.box ∧ ((J.box .redraw).F.segment u).trace ⊆ u.trace ∧
      ((J.box .redraw).F.segment u).start = u.finish ∧
      u.trace ⊆ (J.box .free).F.box.F '' {z : ℂ | z.re ∈ Ico (0:ℝ) (9 / 2) ∧ |z.im| ≤ 1} := by
  have hbox := hJ.models.midBox J.i
  have hv : N11_4R.boxValid (J.box .free).F J.N J.H := hbox.valid
  obtain ⟨η, hη, y₀, -, -, hn, hp, -⟩ := tips hv (hJ.models.midInner J.i)
  obtain ⟨t1, t2, t3⟩ := rear_split hv.1 hn hu
  refine ⟨t1.trans (union_subset_union_right _ ?_), t2, t3, fun p h => ?_⟩
  · rw [hp]
    refine image_mono fun z hz => ?_
    have h1 : |z.im| < 1 := by linarith [hz.2, hη.1]
    exact ⟨⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith⟩, by linarith [hz.1.1], by linarith⟩
  · rcases t1 h with h | h
    · obtain ⟨z, hz, e⟩ := cross_sub hv hu.2.2.1 h
      exact ⟨z, ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, hz.2⟩, e⟩
    · rw [hp] at h
      obtain ⟨z, hz, e⟩ := h
      exact ⟨z, ⟨⟨by linarith [hz.1.1], hz.1.2⟩, by linarith [hz.2, hη.1]⟩, e⟩

/-- A point of the line of the chart up to the marks is not on a rear segment. -/
theorem rear_wallK (hJ : J.OK) (D : FreeDomain J r₀ K₁ U₀ S) (hUU : U ⊆ U₀)
    (hin : (J.box .free).F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} ⊆ U) {a : ChordData} {b : Side → ℝ}
    (C : BoxChart J r r₀ U a b) {s : Side} {w : ℝ} (hw : w ∈ s.ray) (hwb : |w| ≤ b s) {u : Curve}
    (hu : (J.box .redraw).F.rear u) : a.f (realPt w) ∉ u.trace := by
  have hv : N11_4R.boxValid (J.box .free).F J.N J.H := (hJ.models.midBox J.i).valid
  have hr1 := D.range.1
  have hr2 := D.range.2
  intro hmem
  have hcl : realPt w ∈ closure half ∧ realPt w ∉ half := ⟨N2_9.realPt_mem_closure_half w, N11_4FrC.line_off _⟩
  have hoff : a.f (realPt w) ∉ U := C.region ▸ bd_off C.good hcl.1 hcl.2
  obtain ⟨z, ⟨hz1, hz2⟩, e⟩ := (rear_facts hJ hu).2.2.2 hmem
  rcases lt_trichotomy z.re r₀ with h | h | h
  · exact hoff (hin ⟨z, ⟨⟨by linarith [hz1.1], h⟩, by linarith⟩, e⟩)
  · rcases (C.wall _ hcl.1 hcl.2).1 ⟨z, ⟨h, by linarith⟩, e⟩ with h1 | ⟨s', x, hx, h1, h2⟩
    · exact OnePoint.coe_ne_infty _ h1
    · have h3 : w = x := Complex.ofReal_injective (OnePoint.coe_injective h1)
      subst h3
      have h4 : s' = s := by
        have q1 : 0 < s'.sign * w := hx
        have q2 : 0 < s.sign * w := hw
        cases s <;> cases s' <;> simp [Side.sign] at q1 q2 ⊢ <;> linarith
      rw [h4] at h2
      linarith
  · have ho : IsOpen ((J.box .free).F.box.F '' ro r₀ (9 / 2) (8 / 5)) :=
      im_open hv.1 (ro_open _ _ _) (ro_ins (by linarith) (by norm_num) (by norm_num))
    have hcU : a.f (realPt w) ∈ closure U := by
      rw [← C.region]
      exact ((C.good.2.1.2 _ hcl.1).mono subset_closure).mem_closure_image hcl.1
    obtain ⟨p, ⟨z', hz', rfl⟩, hp2⟩ := mem_closure_iff.1 hcU _ ho ⟨z, ⟨⟨h, hz1.2⟩, by linarith⟩, e⟩
    obtain ⟨q, hq, eU⟩ := D.comp
    have h5 : (J.box .free).F.box.F z' ∈ (halfᶜ ∪ K₁)ᶜ := connectedComponentIn_subset _ _ (eU ▸ hUU hp2)
    exact h5 (Or.inr (D.block ⟨z', ⟨⟨hz'.1.1.le, hz'.1.2.le⟩, hz'.2.le⟩, rfl⟩))

end IGBlueprint.Lib.N11_4Rdp
