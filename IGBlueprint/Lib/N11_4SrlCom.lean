import IGBlueprint.Lib.N11_4WlkFlkSet
import IGBlueprint.Lib.N11_4TfaFat
import IGBlueprint.Lib.N11_4AvtTop
import IGBlueprint.Lib.N11_4SdcMat
import IGBlueprint.Lib.N11_4SdcCar
import IGBlueprint.Lib.N11_4SqgDefs

/-! # Node 11.4, the middle of a walk: the sets `N`, `C`, lemmas for both ends

`cap e d`: the closed cap `closure (half ∩ e.near d)`; `cap_conn`, `cap_mem`, `far_cap`. `fat_pair`: two disjoint closed connected sets which reach the line lie in a `Pair`.
`lies_of`: levels off such a pair. `moved_compact`, `halfs_compact`: families of arcs. `moved_iff`: the middle moved to the coordinates of the shields.
`mtube_off`: the tube of the middle misses the arcs of a shield. `meet_far`: a middle and a shield meet only beyond `20L`. `front_mtube`, `front_near`: a chord up to its last `v`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N11_4Srl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rfl IGBlueprint.Lib.N11_4Rdg
open IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Wlk IGBlueprint.Lib.N11_4Sqg
open IGBlueprint.Lib.N11_4Sdj (oth)
open IGBlueprint.Lib.N12_2Fin (tip near_iff level_iff)

attribute [-instance] IGBlueprint.curveTopology

/-! ### Caps -/

/-- The closed cap of the levels beyond `d` towards `e`. -/
def cap (e : End) (d : ℝ) : Set Sph := closure (half ∩ e.near d)

variable {e : End} {d d' : ℝ} {p : Sph}

theorem cap_conn (e : End) (d : ℝ) : IsPreconnected (cap e d) := by
  have h := N11_4Avt.half_disc e (-d)
  rw [neg_neg] at h
  exact h.closure

theorem cap_half : cap e d ⊆ closure half := closure_mono inter_subset_left

theorem cap_mem (hp : p ∈ closure half) (h : p ∈ e.near d) : p ∈ cap e d := by
  refine mem_closure_iff.2 fun O hO hpO => ?_
  obtain ⟨q, ⟨h1, h2⟩, h3⟩ := mem_closure_iff.1 hp (O ∩ e.near d) (hO.inter (N10_9Fin.isOpen_near e d)) ⟨hpO, h⟩
  exact ⟨q, h1, h3, h2⟩

theorem cap_near (h : d' < d) : cap e d ⊆ e.near d' := (closure_mono inter_subset_right).trans (closure_near_sub h)

theorem tip_in (e : End) (d : ℝ) : tip e ∈ e.near d := near_iff.2 (Or.inl rfl)

theorem tip_cl (e : End) : tip e ∈ closure half := by
  cases e
  · have h := N7_3Fin.realPt_mem 0
    rw [N7_3Fin.realPt_zero] at h; exact h
  · exact N17_2Chart.pole_mem

theorem tip_off (e : End) : tip e ∉ half := by
  cases e
  · rintro ⟨z, hz, h⟩
    rw [OnePoint.coe_injective h] at hz
    exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)
  · exact N17_2Comp.pole_not_mem_half

/-- What is not near one end is near the other. -/
theorem far_near (h : d < d') (hp : p ∉ e.near (-d')) : p ∈ (oth e).near d := by
  rcases N11_4Sdc.near_cover e (-d) p with h1 | h1 | h1
  · exact absurd (near_sub e (by linarith) h1) hp
  · rwa [neg_neg] at h1
  · exact absurd (N12_2Fin.level_near (by linarith) h1) hp

theorem not_two {r r' : ℝ} (h : 0 ≤ r + r') (h0 : p ∈ e.near r) (h1 : p ∈ (oth e).near r') : False := N11_4Sdc.near_off (by linarith) p h0 h1

/-! ### The pair -/

/-- **Two disjoint closed connected sets which reach the line lie in a pair.** -/
theorem fat_pair {N C : Set Sph} (n1 : IsClosed N) (n2 : IsPreconnected N) (n3 : N ⊆ closure half) (n4 : ∃ p ∈ N, p ∉ half)
    (c1 : IsClosed C) (c2 : IsPreconnected C) (c3 : C ⊆ closure half) (c4 : ∃ p ∈ C, p ∉ half) (hd : Disjoint N C) :
    ∃ N' C', Pair N' C' ∧ N ⊆ N' ∧ C ⊆ C' := by
  obtain ⟨U, V, hU, hV, hNU, hCV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact n1.isCompact c1.isCompact hd
  obtain ⟨N', -, a1, a2, a3, a4, a5, a6, -⟩ := N11_4Tfa.exists_fat n1 n3 n2 (n4.imp fun _ h => h.1) hU hNU
  obtain ⟨C', -, b1, b2, b3, b4, b5, b6, -⟩ := N11_4Tfa.exists_fat c1 c3 c2 (c4.imp fun _ h => h.1) hV hCV
  exact ⟨N', C', ⟨a1, b1, a2, b2, a3, b3, a4, b4, hUV.mono a5 b5, n4.imp fun _ h => ⟨a6 h.1, h.2⟩, c4.imp fun _ h => ⟨b6 h.1, h.2⟩⟩, a6, b6⟩

/-- Off two sets which hold the levels beyond `a` and beyond `-b` the levels are bounded. -/
theorem lies_of {N C : Set Sph} {a b : ℝ} (h1 : ∀ p ∈ closure half, p ∈ e.near a → p ∈ N) (h2 : ∀ p ∈ closure half, p ∉ e.near (-b) → p ∈ C) :
    Lies N C (max a b) := by
  intro p hp hn
  have k1 : p ∉ e.near a := fun h => hn (Or.inl (h1 p hp h))
  have k2 : p ∈ e.near (-b) := by by_contra h; exact hn (Or.inr (h2 p hp h))
  rcases near_iff.1 k2 with h | ⟨h3, h4, h5⟩
  · exact absurd (h ▸ tip_in e a) k1
  · have h6 : e.sign * level p ≤ a := not_lt.1 fun h => k1 (near_iff.2 (Or.inr ⟨h3, h4, h⟩))
    have l1 := le_max_left a b
    have l2 := le_max_right a b
    rw [abs_le]
    revert h5 h6
    cases e <;> simp only [End.sign] <;> intro h5 h6 <;> constructor <;> linarith

/-! ### Families -/

theorem moved_compact {K : Set Curve} (hK : compactCurves K) (e : End) (t : ℝ) : compactCurves (movedTo e t '' K) :=
  N10_9Fin.compact_curves ((N11_4Ar.isCompact_of_compactCurves hK).image (N17_2Chart.continuous_mapCurve (N17_2Rev.continuous_dilation (Real.exp_pos _))))

theorem halfs_compact {K : Set Curve} (hK : compactCurves K) : compactCurves {c ∈ K | c.trace ⊆ closure half} :=
  N10_9Fin.compact_curves ((N11_4Ar.isCompact_of_compactCurves hK).inter_right (N17_2Chart.isClosed_traceIn isClosed_closure))

theorem one_compact (c : Curve) : compactCurves {c} := N10_9Fin.compact_curves isCompact_singleton

variable {J : Junction}

/-- The middle in the coordinates of the shields. -/
theorem moved_iff (x : Curve) {q : Sph} : q ∈ (movedTo J.e ((J.a : ℝ) * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L) x).trace ↔ shiftH J q ∈ x.trace := by
  refine ⟨fun h => ?_, moved_mem J x⟩
  unfold movedTo at h
  rw [N7_1C.trace_map _ (N17_2Rev.continuous_dilation (Real.exp_pos _))] at h
  obtain ⟨r, hr, rfl⟩ := h
  rw [lag_eq]
  have : shiftH J (dilation (Real.exp (J.e.sign * -lag J)) r) = r := by
    show dilation (Real.exp (J.e.sign * lag J)) (dilation _ r) = r
    rw [show J.e.sign * lag J = -(J.e.sign * -lag J) by ring]; exact N11_4GeoA.dil_cancel _ _
  rwa [this]

theorem moved_simple (e : End) (t : ℝ) {c : Curve} (hc : c.Simple) : (movedTo e t c).Simple :=
  N6_5.simple_map_dilation hc (Real.exp_pos _)

/-! ### The middle against a shield -/

/-- **The tube of the middle misses the arcs of a shield.** -/
theorem mtube_off (hJ : J.OK) {s : Side} (hs : J.e.wallValue (J.p.wall s) ≠ 0) {x y : Curve} (hx : x ∈ J.midK J.i) (hy : y ∈ J.edgeK J.h s) {q : Sph}
    (hq : q ∈ y.trace) (h : shiftH J q ∈ mtube J) : False := by
  have hL := hJ.pos
  obtain ⟨l0, l1⟩ := lag_mem hJ
  rcases h with h | h
  · obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 h
    refine disjoint_left.1 ((hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits s hs x hx y hy).2.2.1 k (Nat.zero_le _) hk) ?_ hq
    have h2 := image_closure_subset_closure_image (N17_2Rev.continuous_dilation (Real.exp_pos
      (J.e.sign * ((J.a : ℝ) * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L)))) (mem_image_of_mem _ h)
    rwa [back_shift] at h2
  · have h1 : q ∈ J.e.near (6 * J.L - lag J) := (shift_near J _ _).1 (closure_near_sub (by linarith) h)
    exact disjoint_left.1 ((hJ.central.edgeCompact J.h s hs).2 y hy).2.2.2.1.1 hq (subset_closure (near_mono (by linarith) h1))

/-- **A middle and a shield meet only beyond `20L`.** -/
theorem meet_far (hJ : J.OK) {s : Side} (hs : J.e.wallValue (J.p.wall s) ≠ 0) {x y : Curve} (hx : x ∈ J.midK J.i) (hy : y ∈ J.edgeK J.h s) {q : Sph}
    (h : shiftH J q ∈ x.trace) (hq : q ∈ y.trace) : q ∉ J.e.near (-(20 * J.L)) := fun hn => by
  have hL := hJ.pos
  have k5 := ((hJ.central.edgeCompact J.h s hs).2 y hy).2.2.2.1
  have hh := ((hJ.central.midCompact J.i).2 x hx).2.1
  obtain ⟨w, w0, w1, rfl⟩ := N14_1FinTrc.half_log.1 ((shift_half J q).1 (hh h))
  have hre : |w.re| ≤ 20 * J.L := re_bound (b := 5 * J.L) (by linarith) hn fun k => disjoint_left.1 k5.1 hq (subset_closure k)
  have := (hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits s hs x hx y hy).1 w ⟨⟨⟨w0.le, w1.le⟩, moved_mem J x h⟩, hre⟩ w ⟨⟨⟨w0.le, w1.le⟩, hq⟩, hre⟩
  rw [sub_self, norm_zero] at this
  exact absurd this (not_le.2 hJ.central.pos)

/-! ### A chord up to its last `v` -/

/-- The beginning of a chord which uses a label: near the end, in the closed half plane, it contains the end point. -/
theorem front_near {A : ArcLabel} {L n : ℝ} {m : Bool} (hv : A.valid e L n m) {c : Curve} (hc : Uses A e c) :
    (A.B.toV (e.outward c)).trace ⊆ closure half ∩ e.near (-L) ∧ (A.B.toV (e.outward c)).start = tip e := by
  have hzC := N11_3Fin.run_cont (e.outward c)
  obtain ⟨T, σ, k, -, -⟩ := N11_3Fin.exists_cut hv.1 (e.outward c)
  have hσ : σ ∈ unitInterval := ⟨k.σ_mem.1, k.σ_mem.2.trans k.T_mem.2⟩
  refine ⟨subset_inter ?_ (hv.2.2.2.2.2.1 c hc.1 hc.2.1 hc.2.2).1, ?_⟩
  · rw [k.toV, N11_3Fin.seg_trace hzC N11_3Fin.I0 hσ, uIcc_of_le hσ.1]
    refine (image_mono (Icc_subset_Icc_right hσ.2)).trans ?_
    show (e.outward c).trace ⊆ _
    rw [N12_2Fin.out_trace]; exact hc.1.2.2
  · rw [k.toV, (N11_3Fin.seg_ends hzC N11_3Fin.I0 hσ).1]
    exact N12_2Fin.out_start hc.1

/-- For the middle it lies in the tube. -/
theorem front_mtube (hJ : J.OK) {c : Curve} (hc : Uses (J.A.mid J.i) J.e c) : ((J.A.mid J.i).B.toV (J.e.outward c)).trace ⊆ mtube J := by
  intro q hq
  have hh := ((front_near (hJ.valid.1 J.i) hc).1 hq).1
  have hf := N11_4Md.follows_trace hc.2.2.2.2
  rw [N14_1.trace_rev_eq] at hf
  obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 (hf hq)
  have hk : k < (J.A.mid J.i).broad.n := hk
  by_cases h1 : k + 1 < (J.A.mid J.i).broad.n
  · exact Or.inl (mem_iUnion₂.2 ⟨k, h1, subset_closure h⟩)
  · refine Or.inr (subset_closure ?_)
    have e1 : k = (J.A.mid J.i).broad.n - 1 := by omega
    have h2 := (hJ.models.midThrough J.i).1.ends.2.2.1 ⟨e1 ▸ h, hh⟩
    rwa [show ((8 : ℝ) - 1) * J.L = 7 * J.L by ring] at h2

end IGBlueprint.Lib.N11_4Srl
