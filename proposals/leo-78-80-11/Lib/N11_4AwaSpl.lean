import IGBlueprint.Lib.N11_4AwaEar
import IGBlueprint.Lib.N11_4AwcDefs
import IGBlueprint.Lib.N11_4RchShr

/-!
# Node 11.4, the arrival: B1 and B2 in the new words, and the clause `SplitB` of `N11_4AwcDefs`

`seatStepRB`, `seatStepWB` are the texts of `N11_4ArbDefs`. `seatR_split`, `seatW_split` give in addition `SplitB`: in the window the central
part of a flank with a shield is off the shore of the other side. Against a line this is `WallShape`, against another shield it is
`Central.shields`; the arcs of the middle lie in the open half plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint
namespace Lib.N11_4Awa

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg IGBlueprint.Lib.N11_4Rfl
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Awt IGBlueprint.Lib.N11_4Arb
  IGBlueprint.Lib.N11_4Awc
open IGBlueprint.Lib.N11_4Wlk (Fit twin twin_fit fit_of_ok twin_value twin_shift twin_wall wF flk_wF wM wP wZ)

local notation "I" => unitInterval

variable {J : Junction} {s : Side} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- **B1 in the words of `N11_4ArbDefs`.** -/
theorem seatStepRB : SeatStepRB := fun _ hJ hU => seatR_early hJ hU

/-- **B2 in the words of `N11_4ArbDefs`.** -/
theorem seatStepWB : SeatStepWB := fun _ hJ _ hs hU => seatW_early hJ hs hU

/-- `SplitB` from the paths of the flanks. -/
theorem splitB_of (hJ : Fit J) {M Z : Set Sph} (path : ∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → ∃ (F : ℝ → Sph) (σ τ : ℝ), BoxPath J M Z F σ ∧
    flk J (dep x) t = F '' I ∧ τ ∈ I ∧ bar J (x.key J .redraw) t = F '' Icc 0 τ ∧ F τ ∉ J.e.near (-(19 * J.L)) ∧
    ∀ u ∈ Icc σ 1, F u ∈ Win J → F u ∉ shoreOf J (x.key J .redraw) t.opp) : SplitB J Z x := by
  have hL := hJ.pos
  intro t ht
  obtain ⟨F, σ, τ, B, hf, hτ, hb, hl, h⟩ := path t ht
  refine ⟨F, σ, τ, B.mem.1, ?_, hτ.2, B.cont, B.inj, hf.symm, hb.symm, B.start, B.near, fun u hu => ?_, h⟩
  · by_contra k
    exact hl (near_mono (by linarith) (B.near τ ⟨hτ.1, (not_le.1 k).le⟩))
  · by_cases k : F u ∈ J.e.near (-(14 * J.L))
    · exact Or.inl (B.core u hu k)
    · exact Or.inr k

/-- A point of the closed half plane which is neither near the end nor beyond the level `a`, in the strip. -/
theorem strip_point {e : End} {a b : ℝ} (hab : b ≤ a) {q : Sph} (hq : q ∈ closure half) (h1 : q ∈ e.near (-a)) (h2 : q ∉ e.near b) :
    ∃ z ∈ Sclosed, |z.re| ≤ a ∧ q = logPoint z := by
  have n1 : q ≠ e.turn (pt 0) := fun h => h2 (h ▸ end_near e b)
  have n2 : q ≠ e.turn pole := fun h => other_not_near e (-a) (h ▸ h1)
  have n3 : q ≠ pt 0 ∧ q ≠ pole := by
    cases e
    · exact ⟨n1, n2⟩
    · rw [show End.top.turn (pt 0) = pole from N17_2Ends.exchange_pt_zero] at n1
      rw [show End.top.turn pole = pt 0 from N33_1Fin.exchange_pole] at n2
      exact ⟨n2, n1⟩
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ Sclosed, q = logPoint z := by
    by_cases hh : q ∈ half
    · obtain ⟨z, z0, z1, h⟩ := N14_1FinTrc.half_log.1 hh
      exact ⟨z, ⟨z0.le, z1.le⟩, h⟩
    · rcases N11_4FrC.on_line hq hh with h | ⟨y, rfl⟩
      · exact absurd h n3.2
      · have hy : (y : ℂ) ≠ 0 := fun h => n3.1 (by show pt (y : ℂ) = _; rw [h])
        refine ⟨Complex.log y, ?_, by show pt _ = pt _; rw [Complex.exp_log hy]⟩
        have him : (Complex.log y).im = Complex.arg y := Complex.log_im _
        exact ⟨him ▸ Complex.arg_nonneg_iff.2 (by simp), him ▸ Complex.arg_le_pi _⟩
  exact ⟨z, hz, re_bound hab h1 h2, rfl⟩

/-! ### The shape `redraw` -/

/-- A central arc of a shield misses the open ray on the other side. -/
theorem arc_ray (hJ : J.OK) {t : Side} (ht : J.e.wallValue (J.p.wall t) ≠ 0) {y : Curve} (hy : y ∈ J.edgeK J.h t) :
    Disjoint y.trace t.opp.physicalRay := by
  have hw := ((hJ.central.edgeCompact J.h t ht).2 y hy).2.1
  unfold WallShape at hw
  split_ifs at hw with h
  · exact disjoint_left.2 fun p hp hr => N11_4Fre.ray_off t (hw hp) (subset_closure hr)
  · exact hw.1

/-- The shift keeps the open rays. -/
theorem shift_ray {t : Side} {q : Sph} (h : shiftH J q ∈ t.physicalRay) : q ∈ t.physicalRay := by
  obtain ⟨u, hu, e⟩ := h
  have ha : (0 : ℝ) < Real.exp (J.e.sign * lag J) := Real.exp_pos _
  refine ⟨u / Real.exp (J.e.sign * lag J), ?_, (shiftH J).injective ?_⟩
  · show 0 < t.sign * (u / _)
    rw [← mul_div_assoc]
    exact div_pos hu ha
  · rw [← e]
    show dilation _ (realPt _) = _
    rw [N61_1.dilation_realPt]
    exact congrArg realPt (mul_div_cancel₀ u ha.ne')

theorem redraw_split (hJ : J.OK) (ok : x.OK J .redraw r N₀ B₀) : SplitB J (cores J) x := by
  have hL := hJ.pos
  obtain ⟨l0, l1⟩ := lag_mem hJ
  refine splitB_of (M := N11_4Rfl.hold J) (fit_of_ok hJ) fun t ht => ?_
  obtain ⟨-, σ, T, P, -⟩ := redraw_own hJ ok ht
  have hsI : σ ∈ I := ⟨P.s_mem.1, P.s_mem.2.trans P.t_mem.2⟩
  obtain ⟨τ, hτ, hb, hl⟩ := bar_eq J (dep x) t
  have hτn : fp J (dep x) t τ ∉ J.e.near (-(20 * J.L)) := by
    rcases hτ.2.eq_or_lt with k | k
    · rw [k, P.fin]; exact other_not_near _ _
    · exact hl k
  refine ⟨fun u => shiftH J (fp J (dep x) t u), σ, τ, redraw_box hJ ht P, by rw [flk_eq, image_image], hτ,
    hb.trans (image_image _ _ _), fun k => hτn (near_mono (by linarith) ((shift_near J _ _).1 k)), fun u hu hw hsh => ?_⟩
  have huI : u ∈ I := ⟨hsI.1.trans hu.1, hu.2⟩
  set q := fp J (dep x) t u with hq
  have hw' : shiftH J q ∈ J.e.near (-(12 * J.L)) := hw
  have hsh : shiftH J q ∈ shoreOf J (x.key J .redraw) t.opp := hsh
  have hn : q ∈ J.e.near (-(15 * J.L)) := near_mono (by linarith) ((shift_near J _ _).1 hw')
  have huT : u ≤ T := by
    by_contra k
    exact P.far u ⟨(not_le.1 k).le, hu.2⟩ hn
  have hqy : q ∈ (seg (fp J (dep x) t) σ T).trace := (seg_mem P.cont hsI P.t_mem P.s_mem.2).2 ⟨u, ⟨hu.1, huT⟩, rfl⟩
  have hy := P.arc
  have hst := ((hJ.central.edgeCompact J.h t ht).2 _ hy).2.2.2.1
  by_cases ho : J.e.wallValue (J.p.wall t.opp) = 0
  · rw [N11_4Rch.shore_wall ho] at hsh
    rcases N14_1.closure_physicalRay t.opp hsh with h | ⟨v, hv, h⟩
    · refine absurd hw' ?_
      rw [h]
      cases he : J.e
      · exact other_not_near .bottom _
      · intro _
        have h1 : shiftH J q ∈ J.e.near (6 * J.L) := by
          rw [h, he, show pole = End.top.turn (pt 0) from N17_2Ends.exchange_pt_zero.symm]; exact end_near _ _
        exact disjoint_left.1 hst.1 hqy (subset_closure (near_mono (by linarith) ((shift_near J _ _).1 h1)))
    · have h : shiftH J q = realPt v := h.symm
      rcases (show (0 : ℝ) ≤ t.opp.sign * v from hv).eq_or_lt with h0 | h0
      · have hv0 : v = 0 := by cases t <;> simp [Side.sign, Side.opp] at h0 <;> linarith
        rw [hv0, show realPt 0 = pt 0 by simp [realPt]] at h
        cases he : J.e
        · have h1 : shiftH J q ∈ J.e.near (6 * J.L) := by
            rw [h, he]; exact end_near .bottom _
          exact disjoint_left.1 hst.1 hqy (subset_closure (near_mono (by linarith) ((shift_near J _ _).1 h1)))
        · rw [h, he, show pt 0 = End.top.turn pole from N33_1Fin.exchange_pole.symm] at hw'
          exact other_not_near _ _ hw'
      · refine disjoint_left.1 (arc_ray hJ ht hy) hqy (shift_ray (J := J) ?_)
        rw [h]; exact ⟨v, h0, rfl⟩
  · rw [N11_4Rch.shore_bar ho] at hsh
    obtain ⟨-, σ', T', P', -⟩ := redraw_own hJ ok ho
    have h1 := bar_sub J (dep x) t.opp hsh
    rw [flk_eq] at h1
    obtain ⟨_, ⟨v, hv, rfl⟩, e⟩ := h1
    have e' : fp J (dep x) t.opp v = q := (shiftH J).injective e
    have sh := hJ.central.shields J.i J.h J.j J.a J.b hJ.fits t t.opp (by cases t <;> simp [Side.opp]) ht ho _ hy
    have hr := path_reach (hJ.models.edgeThrough J.h t.opp ho) P' hv (e'.symm ▸ hn)
    rw [e'] at hr
    rcases hr with (hr | hr) | ⟨⟨y', hy', hr⟩, -⟩
    · obtain ⟨k, hk, hr⟩ := mem_iUnion₂.1 hr
      refine disjoint_left.1 ((sh _ P'.arc).2.1 k (Nat.zero_le _) hk) ?_ hqy
      rwa [N11_4Wlk.patch_zero]
    · exact disjoint_left.1 hst.1 hqy (closure_mono (near_mono (by linarith)) hr)
    · obtain ⟨z, hz, hre, hqz⟩ := strip_point (a := 20 * J.L) (b := 5 * J.L) (by linarith) (P.half u huI)
        (near_mono (by linarith) hn) fun k => disjoint_left.1 hst.1 hqy (subset_closure k)
      have := (sh y' hy').1 z ⟨⟨hz, hqz ▸ hqy⟩, hre⟩ z ⟨⟨hz, hqz ▸ hr⟩, hre⟩
      rw [sub_self, norm_zero] at this
      exact absurd this (not_le.2 hJ.central.pos)

theorem SplitB.mono {Z Z' : Set Sph} (h : Z ⊆ Z') (S : SplitB J Z x) : SplitB J Z' x := by
  intro t ht
  obtain ⟨g, s, τ, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := S t ht
  exact ⟨g, s, τ, a1, a2, a3, a4, a5, a6, a7, a8, a9, fun u hu => (a10 u hu).imp_left fun k => h k, a11⟩

/-- **B1 with all clauses asked for so far.** -/
theorem seatR_split (hJ : J.OK) (hU : ∃ c, Uses (J.box .redraw).X J.e c) : ∃ P Z V : Set Sph, SeatA J P Z ∧ IsClosed V ∧ Disjoint V Z ∧
    ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), x.OK J .redraw r N₀ B₀ → FlanksA J P Z x ∧ EarlyA J V x ∧ SplitB J Z x := by
  obtain ⟨P, Z, hZ, hV, S, h⟩ := seatR hJ hU (vR_closed J) (vR_cores hJ) (vR_contact hJ)
  exact ⟨P, Z, vR J, S, vR_closed J, hV, fun r N₀ B₀ x ok =>
    ⟨h r N₀ B₀ x ok, redraw_early hJ hU ok, SplitB.mono hZ (redraw_split hJ ok)⟩⟩

/-! ### The shape `walk s` -/

theorem walk_split (hJ : J.OK) (hs : J.allows (.walk s)) (ok : x.OK J (.walk s) r N₀ B₀) : SplitB (twin J s) (wZ J) (twinArr J x) := by
  have hL := hJ.pos
  refine splitB_of (M := wM J) (twin_fit hJ hs) fun t ht => ?_
  rw [twin_value ht]
  obtain ⟨-, F, σ, τ, B, hf, hτ, hb, hl⟩ := walk_path hJ ok
  refine ⟨F, σ, τ, B, hf, hτ, hb, hl, fun u hu hw hsh => ?_⟩
  rw [show s.opp.opp = s by cases s <;> rfl, N11_4Rch.shore_wall (twin_wall J s)] at hsh
  have hw' : F u ∈ J.e.near (-(12 * J.L)) := hw
  obtain ⟨⟨y, hy, hq⟩, -⟩ := B.core u hu (near_mono (show -(14 * J.L) ≤ -(12 * J.L) by linarith) hw')
  exact physicalRay_compl_half s hsh ((shift_half J _).1 (((hJ.central.midCompact J.i).2 y hy).2.1 hq))

/-- **B2 with all clauses asked for so far.** -/
theorem seatW_split (hJ : J.OK) (hs : J.allows (.walk s)) (hU : ∃ c, Uses (J.box (.walk s)).X J.e c) : ∃ P Z V : Set Sph,
    SeatA (twin J s) P Z ∧ IsClosed V ∧ Disjoint V Z ∧ ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), x.OK J (.walk s) r N₀ B₀ →
      FlanksA (twin J s) P Z ⟨J.deep x.D, x.d, x.c, x.P⟩ ∧ EarlyA (twin J s) V ⟨J.deep x.D, x.d, x.c, x.P⟩ ∧
        SplitB (twin J s) Z ⟨J.deep x.D, x.d, x.c, x.P⟩ := by
  obtain ⟨P, Z, hZ, hV, S, h⟩ := seatW hJ hs hU (vW_closed hJ) (vW_wZ hJ) (vW_contact hJ hs)
  exact ⟨P, Z, vW J, S, vW_closed hJ, hV, fun r N₀ B₀ x ok =>
    ⟨h r N₀ B₀ x ok, walk_early hJ hs (edgeK_some hJ hs hU) ok, SplitB.mono hZ (walk_split hJ hs ok)⟩⟩

end Lib.N11_4Awa
end IGBlueprint
