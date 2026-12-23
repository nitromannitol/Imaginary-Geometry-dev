import IGBlueprint.Lib.N66_3FinUsdFil
import IGBlueprint.Lib.N66_3FinUsdBas
import IGBlueprint.Lib.N57_2FinOcc

/-!
# Node 66.3, used part: the cover is injective on the joined band if the intrinsic path has no double region

`Dbl s Y`: some point and a translate of it by whole turns are both inside the filled union of the path `Y` and the lap of the side `s`. This reads only the
intrinsic path and the side.
* `Dbl.not_inj`: a double region gives two points of the joined band with one image.
* `inj_of`: without a double region, the cover is injective on the joined band, if it is injective on the old band off its end.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N66_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem disk_closed trace_closed pre_of_ordered)
open IGBlueprint.Lib.N57_2Fin (wp wp_inj wp_wc wc_wp wp_ne wp_closure wp_cont ph Ph Ph_mem half_wc wp_half half_ne real_of wc_im disk_open band_closed south_out jan_all)
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Fusion (oldBanks rPlus)
open IGBlueprint.Lib.N64_5Fin (strip_compl)
open IGBlueprint.Lib.N64_6Fin

local notation "I" => unitInterval

/-- The lap of the side `s` in the cover before the reflection. -/
def lapS (s : Side) : Set Sph := s.toRight '' (lapAt '' Icc (-1) 0)

/-- The filled union of the path and the lap. -/
def Gs (s : Side) (Y : Curve) : Set Sph := coverFill (Y.trace ∪ lapS s)

/-- The translate by `n` whole turns. -/
def dk (n : ℤ) (x : Sph) : Sph := wp (wc x + 2 * π * n)

/-- A double region of the filled union. -/
def Dbl (s : Side) (Y : Curve) : Prop :=
  ∃ x ∈ half, ∃ n : ℤ, n ≠ 0 ∧ x ∈ interior (Gs s Y) ∧ dk n x ∈ interior (Gs s Y)

theorem lapS_eq (s : Side) : lapS s = (fun t : ℝ => wp ((s.sign * (2 * π * t) : ℝ) : ℂ)) '' Icc (-1) 0 := by
  unfold lapS; rw [image_image]; exact image_congr fun t _ => N65_2Fin.right_lap s t

theorem lapS_cont (s : Side) : Continuous fun t : ℝ => wp ((s.sign * (2 * π * t) : ℝ) : ℂ) :=
  wp_cont.comp (Complex.continuous_ofReal.comp (by fun_prop))

theorem lapS_closed (s : Side) : IsClosed (lapS s) := by
  rw [lapS_eq]; exact (isCompact_Icc.image (lapS_cont s)).isClosed

theorem lapS_conn (s : Side) : IsPreconnected (lapS s) := by
  rw [lapS_eq]; exact isPreconnected_Icc.image _ (lapS_cont s).continuousOn

theorem lapS_front (s : Side) : lapS s ⊆ frontier half := by
  rw [lapS_eq]
  rintro _ ⟨t, -, rfl⟩
  rw [N1_1.isOpen_half.frontier_eq]
  refine ⟨wp_closure (by simp), fun h => ?_⟩
  have := half_wc h
  rw [wc_wp] at this; simp at this

theorem lapS_pole (s : Side) : pole ∈ lapS s := by
  rw [lapS_eq]; exact ⟨0, ⟨by norm_num, le_rfl⟩, by simp [N57_2Fin.wp_zero]⟩

theorem dk_half {x : Sph} (hx : x ∈ half) (n : ℤ) : dk n x ∈ half := by
  refine wp_half ?_
  have := half_wc hx
  simpa using this

theorem dk_ne {x : Sph} (n : ℤ) (hn : n ≠ 0) (hx : x ≠ pt 0) : dk n x ≠ x := fun e => by
  have h1 : wc x + 2 * π * n = wc x := wp_inj (e.trans (wp_wc hx).symm)
  have h2 : (2 * π * n : ℂ) = 0 := by linear_combination h1
  have h3 : (2 * π * n : ℝ) = 0 := by exact_mod_cast h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact Real.two_pi_pos.ne' h4
  · exact hn (by exact_mod_cast h4)

theorem dk_out {x : Sph} (hx : x ≠ pt 0) (n : ℤ) : coverOut Complex.I (dk n x) = coverOut Complex.I x := by
  refine (N59_2Fin.coverOut_eq_iff N65_2Fin.I_mem (wp_ne _) hx).2 ?_
  show Complex.exp (Complex.I * wc (wp (wc x + 2 * π * n))) = Complex.exp (Complex.I * wc x)
  rw [wc_wp, mul_add, Complex.exp_add]
  have : Complex.exp (Complex.I * (2 * π * n)) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨n, by ring⟩
  rw [this, mul_one]

section
variable {d : Fusion} (h : Base d) (g : N65_2Fin.Good d)
include h

theorem X_trace : (X d).trace = (old d).trace ∪ inclusion d '' (Y d).trace := by
  obtain ⟨σ, hσ⟩ := h.seen
  rw [h.X_eq, N7_3Fin.trace_join (by rw [h.Y_ends.1]; exact ((h.oldShape.2.1.1.1 .left).2.1.symm.trans (h.oldWalk .left).2.1)), hσ.trace]

theorem lap_trace : (lap d).trace = inclusion d '' lapS (Fusion.side d) := by
  have h1 := lapArc_trace 0 (-1)
  have hcl : (N64_6Fin.lapArc 0 (-1)).trace ⊆ closure half := by
    rw [h1.1]; rintro _ ⟨x, -, rfl⟩; exact front_cl (lapAt_front x)
  show ((N64_6Fin.lapArc 0 (-1)).map (up d)).trace = _
  rw [N54_1Fin.trace_map_on (h.up_cont.mono hcl), h1.1, uIcc_of_ge (by norm_num : (-1:ℝ) ≤ 0)]
  show up d '' (N64_6Fin.lapAt '' _) = inclusion d '' ((Fusion.side d).toRight '' (N64_6Fin.lapAt '' _))
  unfold up
  rw [image_comp]

theorem joined_fill : (joined d).closed = coverFill (X d).trace := (joined_encloses h).2.1

theorem old_fill : (oldBanks d).closed = coverFill (old d).trace := h.oldShape.2.1.2.1

theorem in_occ {x : Sph} (hx : x ∈ interior (joined d).closed) : x ∈ (joined d).occupied := by
  refine (interior_subset hx).resolve_right fun h1 => ?_
  rw [← N57_2Fin.rim_eq (joined_encloses h).1, (band_closed _).frontier_eq] at h1
  exact h1.2 hx

theorem occ_open : IsOpen (joined d).occupied := isOpen_biUnion fun _ hC => disk_open hC

theorem occ_half : (joined d).occupied ⊆ half := iUnion₂_subset fun _ hC => (joined_encloses h).2.2.2 _ hC

include g

theorem old_lap : (oldBanks d).closed ∩ inclusion d '' closure half = inclusion d '' lapS (Fusion.side d) := by
  rw [← lap_trace h]; exact N64_5Fin.old_inter g h.glue.2.2.1

theorem chart_inc : StripChart (inclusion d) (inclusion d '' half) (inclusion d (pt 0)) (inclusion d pole) := N64_5Fin.chart_inc g

theorem img_half : inclusion d '' half ⊆ half := by rintro _ ⟨x, hx, rfl⟩; exact h.emb.2.2.2.2.2.1 hx

/-- **The joined band in the coordinates of the intrinsic cover.** -/
theorem fill_base {x : Sph} (hx : x ∈ half) : inclusion d x ∈ (joined d).closed ↔ x ∈ Gs (Fusion.side d) (Y d) := by
  rw [joined_fill h, X_trace h]
  have hc := old_lap h g
  refine fill_iff (chart_inc h g) (img_half h g) (trace_cl _) (h.old_closed.trans h.oldShape.2.1.2.2.1) (trace_cl _) h.Y_cl (lapS_closed _) (lapS_front _)
    (lapS_conn _) (lapS_pole _) ?_ ?_ hx
  · rw [← lap_trace h, ← h.glue.2.2.1.2.2.2.2.2.2.2.2.2]; exact inter_subset_left
  · rw [← old_fill h, hc]

theorem inc_open {V : Set Sph} (hV : IsOpen V) (hs : V ⊆ half) : IsOpen (inclusion d '' V) := by
  obtain ⟨-, -, -, h1, h2, h3, -, h4, -⟩ := h.emb
  exact N47_2Fin.open_image hV (fun hp => N17_2Comp.pole_not_mem_half (hs hp)) (h2.mono (hs.trans subset_closure)) fun z hz =>
    ⟨fun e => N17_2Comp.pole_not_mem_half (e ▸ h3 (hs hz)), h4.differentiableAt (isOpen_lt continuous_const Complex.continuous_im |>.mem_nhds (N57_2Fin.pt_half.1 (hs hz)))⟩

theorem cov_dk {x : Sph} (hx : x ∈ half) (n : ℤ) : coverDisk d.u (inclusion d (dk n x)) = coverDisk d.u (inclusion d x) := by
  have h1 := h.emb.2.2.2.2.2.2.2.2
  have h2 : coverIn d.u (inclusion d (dk n x)) = coverIn d.u (inclusion d x) :=
    (h1 (subset_closure (dk_half hx n))).trans (((congrArg _ (dk_out (half_ne hx) n))).trans (h1 (subset_closure hx)).symm)
  have hc : ∀ y ∈ half, coverDisk d.u y ∈ disc := fun y hy => N57_2Fin.cov_disc _ hy
  have h3 := h.emb.2.2.2.2.2.1
  exact N47_2Fin.injOn_dth g.pos (subset_closure (hc _ (h3 (dk_half hx n)))) (subset_closure (hc _ (h3 hx))) h2

/-- **A double region gives two points with one image.** -/
theorem Dbl.not_inj (hD : Dbl (Fusion.side d) (Y d)) : ¬ InjOn (coverDisk d.u) (joined d).occupied := by
  obtain ⟨x, hx, n, hn, h1, h2⟩ := hD
  intro hi
  have key : ∀ y ∈ half, y ∈ interior (Gs (Fusion.side d) (Y d)) → inclusion d y ∈ (joined d).occupied := fun y hy h3 => by
    refine in_occ h (interior_maximal ?_ (inc_open h g (isOpen_interior.inter N1_1.isOpen_half) inter_subset_right) ⟨y, ⟨h3, hy⟩, rfl⟩)
    rintro _ ⟨z, hz, rfl⟩
    exact (fill_base h g hz.2).2 (interior_subset hz.1)
  have h3 := hi (key _ (dk_half hx n) h2) (key _ hx h1) (cov_dk h g hx n)
  exact dk_ne n hn (half_ne hx) (h.incl_inj (subset_closure (dk_half hx n)) (subset_closure hx) h3)

/-- A point inside the joined band is in the old band or in the image of the half-plane. -/
theorem occ_cases {a : Sph} (ha : a ∈ (joined d).occupied) : a ∈ (oldBanks d).closed ∨ a ∈ inclusion d '' half := by
  have hF := chart_inc h g
  have hs : north (-1) ∉ closure half := south_out
  have hUh := img_half h g
  have hcl : closure (inclusion d '' half) = inclusion d '' closure half := by
    refine Subset.antisymm (closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn h.incl_cont).isClosed)
      h.incl_cont.image_closure
  have hDh : inclusion d '' closure half ⊆ closure half := hcl ▸ closure_mono hUh
  have hD : IsClosed (inclusion d '' closure half) := hcl ▸ isClosed_closure
  have hTh : (old d).trace ⊆ closure half := h.old_closed.trans h.oldShape.2.1.2.2.1
  have hL := old_lap h g
  have hsU : north (-1) ∉ closure (inclusion d '' half) := hcl ▸ fun h3 => hs (hDh h3)
  -- the first case split, with the closed half-plane
  have key : ∀ p ∈ (joined d).occupied, p ∉ (oldBanks d).closed → p ∈ inclusion d '' closure half := by
    intro p hp h1
    by_contra h2
    have h3 : p ∈ connectedComponentIn (old d).traceᶜ (north (-1)) := mem_fill.1 (by rw [← old_fill h]; exact h1)
    have h4 : p ∈ connectedComponentIn (inclusion d '' closure half)ᶜ (north (-1)) := by
      rw [← hcl]
      exact (strip_compl hF hsU).subset_connectedComponentIn hsU Subset.rfl (by rw [hcl]; exact h2)
    have hTD : (old d).trace ∩ inclusion d '' closure half = inclusion d '' lapS (Fusion.side d) := by
      refine Subset.antisymm (fun z hz => hL ▸ ⟨h.old_closed hz.1, hz.2⟩) fun z hz => ⟨?_, image_mono ((lapS_front _).trans frontier_subset_closure) hz⟩
      rw [← lap_trace h, ← h.glue.2.2.1.2.2.2.2.2.2.2.2.2] at hz; exact hz.1
    have h5 := jan_all (trace_cl (old d)) hD
      (by rw [hTD]; exact (lapS_conn _).image _ (h.incl_cont.mono ((lapS_front _).trans frontier_subset_closure))) (x := north (-1)) (y := p)
      (fun h3 => h3.elim (fun h4 => hs (hTh h4)) fun h4 => hs (hDh h4)) (fun h3 => h3.elim (fun h4 => hs (hTh h4)) fun h4 => hs (hDh h4))
      (fun h3 => h3.elim (fun h4 => h1 (h.old_closed h4)) h2) h3 h4
    have h6 : p ∈ connectedComponentIn (X d).traceᶜ (north (-1)) :=
      connectedComponentIn_mono _ (compl_subset_compl.2 (by rw [X_trace h]; exact union_subset_union_right _ (image_mono h.Y_cl))) h5
    exact mem_fill.2 h6 (joined_fill h ▸ Or.inl hp)
  by_cases h1 : a ∈ (oldBanks d).closed
  · exact Or.inl h1
  refine Or.inr ?_
  obtain ⟨x, hx, rfl⟩ := key a ha h1
  by_contra h2
  have hx' : x ∉ half := fun h3 => h2 ⟨x, h3, rfl⟩
  have hxf : x ∈ frontier half := by rw [N1_1.isOpen_half.frontier_eq]; exact ⟨hx, hx'⟩
  have hO : IsOpen ((joined d).occupied ∩ (oldBanks d).closedᶜ) := (occ_open h).inter (band_closed _).isOpen_compl
  have hxp : x ≠ pole := fun e => h1 (by
    rw [e, h.incl_pole, ← (h.oldWalk .left).2.1]; exact Or.inr (Or.inl (run_mem _ mem0)))
  rcases N17_2Far.frontier_half_cases hxf with h3 | ⟨t, rfl⟩
  · exact hxp h3
  · have hUu : closure (inclusion d '' half) ≠ univ := fun e => hsU (e ▸ mem_univ _)
    obtain ⟨p, h3, h4⟩ := _root_.mem_closure_iff.1 (N47_2Fin.outside_near hF hUu t) _ hO ⟨ha, h1⟩
    exact h4 (hcl ▸ key p h3.1 h3.2)

/-- **Without a double region the cover is injective on the joined band.** -/
theorem inj_of (hD : ¬ Dbl (Fusion.side d) (Y d)) (ho : ∀ a ∈ (oldBanks d).closed, ∀ b ∈ (oldBanks d).closed, a ≠ rPlus d → b ≠ rPlus d →
    coverDisk d.u a = coverDisk d.u b → a = b) : InjOn (coverDisk d.u) (joined d).occupied := by
  have hL := old_lap h g
  obtain ⟨m, r, hp⟩ := exists_pts h
  have hr : ∀ a ∈ (joined d).occupied, a ≠ rPlus d := fun a ha e => by
    obtain ⟨C, hC, h1⟩ := mem_iUnion₂.1 ha
    refine disjoint_left.1 (N57_2Fin.disk_rim (joined_encloses h).1 hC) h1 (N57_2Fin.rim_of (s := (Fusion.side d).opp) ?_)
    rw [Pts.oppo_trace h hp, e, ← (Pts.opp_ends h hp).2]
    exact Or.inl (run_mem _ mem1)
  -- a point over an image point is an image point
  have hlift : ∀ x ∈ half, ∀ b ∈ (joined d).occupied, coverDisk d.u (inclusion d x) = coverDisk d.u b → ∃ n : ℤ, b = inclusion d (dk n x) := by
    intro x hx b hb e
    have hb' := occ_half h hb
    have e1 : inclusion d x = wp (ph (Fusion.r d).W (Fusion.time d) (wc x)) := by
      rw [show inclusion d x = _ from g.incl (subset_closure hx)]
      unfold Ph; rw [ite_eq_right (half_ne hx)]
    obtain ⟨n, hn⟩ := N65_2Fin.fibre_in g.pos (half_ne hb') (half_ne (h.emb.2.2.2.2.2.1 hx)) (congrArg (diskToHalf d.u) e.symm)
    refine ⟨n, ?_⟩
    rw [show inclusion d (dk n x) = _ from g.incl (subset_closure (dk_half hx n))]
    unfold Ph
    rw [ite_eq_right (half_ne (dk_half hx n)), dk, wc_wp, g.ph_shift, ← wp_wc (half_ne hb'), hn, e1, wc_wp]
  have hmix : ∀ x ∈ half, ∀ b ∈ (joined d).occupied, b ∈ (oldBanks d).closed → coverDisk d.u (inclusion d x) ≠ coverDisk d.u b := by
    intro x hx b hb hbo e
    obtain ⟨n, rfl⟩ := hlift x hx b hb e
    have h1 : inclusion d (dk n x) ∈ inclusion d '' lapS (Fusion.side d) := hL ▸ ⟨hbo, _, subset_closure (dk_half hx n), rfl⟩
    obtain ⟨y, hy, e'⟩ := h1
    have h2 := h.incl_inj (frontier_subset_closure (lapS_front _ hy)) (subset_closure (dk_half hx n)) e'
    have h3 := lapS_front _ hy
    rw [h2, N1_1.isOpen_half.frontier_eq] at h3
    exact h3.2 (dk_half hx n)
  intro a ha b hb e
  rcases occ_cases h g ha with h1 | ⟨x, hx, rfl⟩
  · rcases occ_cases h g hb with h2 | ⟨y, hy, rfl⟩
    · exact ho a h1 b h2 (hr a ha) (hr b hb) e
    · exact absurd e.symm (hmix y hy a ha h1)
  · rcases occ_cases h g hb with h2 | ⟨y, hy, rfl⟩
    · exact absurd e (hmix x hx b hb h2)
    · obtain ⟨n, hn⟩ := hlift x hx _ hb e
      have h3 : y = dk n x := h.incl_inj (subset_closure hy) (subset_closure (dk_half hx n)) hn
      subst h3
      by_cases hn0 : n = 0
      · subst hn0
        congr 1
        unfold dk
        rw [Int.cast_zero, mul_zero, add_zero, wp_wc (half_ne hx)]
      · exfalso
        refine hD ⟨x, hx, n, hn0, ?_⟩
        have hcont : ContinuousOn (inclusion d) half := h.incl_cont.mono subset_closure
        have hV : IsOpen (half ∩ inclusion d ⁻¹' (joined d).occupied) := hcont.isOpen_inter_preimage N1_1.isOpen_half (occ_open h)
        have hVs : half ∩ inclusion d ⁻¹' (joined d).occupied ⊆ Gs (Fusion.side d) (Y d) := fun z hz => (fill_base h g hz.1).1 (Or.inl hz.2)
        exact ⟨interior_maximal hVs hV ⟨hx, ha⟩, interior_maximal hVs hV ⟨dk_half hx n, hb⟩⟩

end

end IGBlueprint.Lib.N66_3Fin
