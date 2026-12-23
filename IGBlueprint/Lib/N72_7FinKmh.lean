import IGBlueprint.Lib.N72_7FinKmhCut
import IGBlueprint.Lib.N72_7FinFloLab
import IGBlueprint.Lib.N72_7FinKfa

/-!
# Node 72.7, `MisHi`: for `8 ≤ K` there is no return inside an excursion of the gap

The excursion begins at the point `y` of the line. Just after this a point to the right of `y` is still free, so `y` does not cut the past in two (`CutR`) and the mark is its only
access (`Flo.uniq`). A return to `y` at `σ` gives, by the backward flow, an access of `y`; so this flow is at the mark. Two flows which are together at one time stay together
as long as the gap is inside `(0, 2π)` (`stick`): so the driver is at the mark at the time `σ`, against the hypothesis on the gap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kmh

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv)
open IGBlueprint.Lib.N23_1Fin (AllGen coverStep continuousOn_backre gap_mono_left gap_mono_right)
open IGBlueprint.Lib.N47_2Fin (cont_real)
open IGBlueprint.Lib.N72_3Fin.Roo (cv back_real)
open IGBlueprint.Lib.N64_7Fin (step_self)
open IGBlueprint.Lib.N72_7Fin.Flk (Free)
open IGBlueprint.Lib.N72_7Fin.Kfa (Bas Mis MisHi force mark_val inv_tip of_tip)

variable {r : Radial}

/-- **A backward flow which is at the mark at the time `m` is at the mark at the end `σ`**, if the gap is inside `(0, 2π)` in between and the flow is real. -/
theorem stick (h : Bas r) {m σ : ℝ≥0} (hms : m ≤ σ) {z : ℝ} (hre : ∀ u ≤ σ, (coverStep r.W u σ (z : ℂ)).im = 0)
    (hin : ∀ s ∈ Icc m σ, r.oneGap s ∈ Ioo 0 (2 * π)) (hm : (coverStep r.W m σ (z : ℂ)).re = r.W m + r.oneGap m) : z = r.W σ + r.oneGap σ := by
  have hA := h.gen
  have hF := force h
  have hmσ : (m : ℝ) ≤ σ := NNReal.coe_le_coe.2 hms
  let P : ℝ → ℝ := fun u => (coverStep r.W u.toNNReal σ (z : ℂ)).re - r.W u.toNNReal
  let D : ℝ → ℝ := fun u => P u - r.oneGap u.toNNReal
  have hPc : ContinuousOn P (Icc (m : ℝ) σ) := (continuousOn_backre hA σ z le_rfl).sub (cont_real hA.cont).continuousOn
  have hDc : ContinuousOn D (Icc (m : ℝ) σ) := hPc.sub (cont_real hF.cont).continuousOn
  have hin' : ∀ u ∈ Icc (m : ℝ) σ, r.oneGap u.toNNReal ∈ Ioo 0 (2 * π) := fun u hu =>
    hin _ ⟨NNReal.le_toNNReal_of_coe_le hu.1, Real.toNNReal_le_iff_le_coe.2 hu.2⟩
  have hDm : D m = 0 := by simp only [D, P]; rw [Real.toNNReal_coe, hm]; ring
  have hDσ : D σ = z - r.W σ - r.oneGap σ := by simp only [D, P]; rw [Real.toNNReal_coe, step_self hA, Complex.ofReal_re]
  have key : ∀ u ∈ Icc (m : ℝ) σ, D u = 0 := by
    have hcl : IsClosed ({u | D u = 0} ∩ Icc (m : ℝ) σ) := by
      have := hDc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
      rwa [inter_comm] at this
    refine hcl.Icc_subset_of_forall_mem_nhdsWithin hDm fun x hx => ?_
    obtain ⟨hx0, hx1⟩ := hx
    have hx0 : D x = 0 := hx0
    have hxI : x ∈ Icc (m : ℝ) σ := ⟨hx1.1, hx1.2.le⟩
    have hPx : P x = r.oneGap x.toNNReal := sub_eq_zero.1 hx0
    have h1 : ∀ᶠ u in 𝓝[≥] x, u ∈ Icc (m : ℝ) σ ∧ P u ∈ Ioo 0 (2 * π) := by
      have h2 : Icc (m : ℝ) σ ∈ 𝓝[≥] x := mem_of_superset (Icc_mem_nhdsGE hx1.2) (Icc_subset_Icc_left hx1.1)
      have h3 := ((hPc x hxI).mono_of_mem_nhdsWithin h2).eventually (isOpen_Ioo.mem_nhds (by rw [hPx]; exact hin' x hxI))
      filter_upwards [h2, h3] with u a1 a2 using ⟨a1, a2⟩
    obtain ⟨w, hxw, hw⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 h1
    change x < w at hxw
    refine mem_of_superset (Ioo_mem_nhdsGT hxw) fun b hb => ?_
    show D b = 0
    have hm0 : (0 : ℝ) ≤ m := m.2
    have hbI := (hw ⟨hb.1.le, hb.2.le⟩).1
    -- the last common time before `b`
    set Z : Set ℝ := {u | D u = 0} ∩ Icc x b with hZ
    have hDc' : ContinuousOn D (Icc x b) := hDc.mono (Icc_subset_Icc hx1.1 hbI.2)
    have hZc : IsClosed Z := by
      have := hDc'.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
      rwa [inter_comm] at this
    have hZn : Z.Nonempty := ⟨x, hx0, le_rfl, hb.1.le⟩
    have hZb : BddAbove Z := ⟨b, fun u hu => hu.2.2⟩
    set q := sSup Z with hq
    obtain ⟨hq0, hqI⟩ : q ∈ Z := hZc.csSup_mem hZn hZb
    have hq0 : D q = 0 := hq0
    rcases hqI.2.eq_or_lt with e | hqb
    · rw [← e]; exact hq0
    have hne : ∀ u ∈ Ioc q b, D u ≠ 0 := fun u hu e => absurd (le_csSup hZb ⟨e, hqI.1.trans hu.1.le, hu.2⟩) (not_le.2 hu.1)
    by_contra hb0
    have hsub : ∀ a ∈ Ioc q b, Icc a b ⊆ Ioc q b := fun a ha u hu => ⟨ha.1.trans_le hu.1, hu.2⟩
    have hgood : ∀ u ∈ Ioc q b, u ∈ Icc (m : ℝ) σ ∧ P u ∈ Ioo 0 (2 * π) := fun u hu => hw ⟨hqI.1.trans hu.1.le, hu.2.trans hb.2.le⟩
    have hneb : (𝓝[Ioc q b] q).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hqb]; exact nhdsGT_neBot_of_exists_gt ⟨b, hqb⟩
    have hlim : Tendsto D (𝓝[Ioc q b] q) (𝓝 0) := by
      rw [← hq0]; exact (hDc' q hqI).mono_left (nhdsWithin_mono q fun u hu => ⟨hqI.1.trans hu.1.le, hu.2⟩)
    have hpre := (isPreconnected_Ioc (a := q) (b := b)).image D (hDc'.mono fun u hu => ⟨hqI.1.trans hu.1.le, hu.2⟩)
    have hbm : b ∈ Ioc q b := ⟨hqb, le_rfl⟩
    rcases lt_or_gt_of_ne hb0 with hs | hs
    · -- left of the mark
      have hneg : ∀ u ∈ Ioc q b, D u < 0 := fun u hu => by
        by_contra! hc
        obtain ⟨u', hu', e⟩ := hpre.ordConnected.out ⟨b, hbm, rfl⟩ ⟨u, hu, rfl⟩ ⟨hs.le, hc⟩
        exact hne u' hu' e
      have h5 : ∀ a ∈ Ioc q b, D a ≤ D b := fun a ha => by
        have := gap_mono_left hA hF σ z (a := a) (b := b) (hm0.trans (hgood a ha).1.1) ha.2 hbI.2
          (fun u hu => hre _ (Real.toNNReal_le_iff_le_coe.2 (hgood u (hsub a ha hu)).1.2))
          fun u hu => ⟨(hgood u (hsub a ha hu)).2.1, sub_neg.1 (hneg u (hsub a ha hu))⟩
        simp only [D, P]; linarith
      exact absurd (le_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with a ha using h5 a ha)) (not_le.2 hs)
    · -- right of the mark
      have hpos : ∀ u ∈ Ioc q b, 0 < D u := fun u hu => by
        by_contra! hc
        obtain ⟨u', hu', e⟩ := hpre.ordConnected.out ⟨u, hu, rfl⟩ ⟨b, hbm, rfl⟩ ⟨hc, hs.le⟩
        exact hne u' hu' e
      have h5 : ∀ a ∈ Ioc q b, D b ≤ D a := fun a ha =>
        gap_mono_right hA hF σ z (a := a) (b := b) (hm0.trans (hgood a ha).1.1) ha.2 hbI.2
          (fun u hu => hre _ (Real.toNNReal_le_iff_le_coe.2 (hgood u (hsub a ha hu)).1.2))
          fun u hu => ⟨sub_pos.1 (hpos u (hsub a ha hu)), (hgood u (hsub a ha hu)).2.2⟩
      exact absurd (ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with a ha using h5 a ha)) (not_le.2 hs)
  have := key σ ⟨hmσ, le_rfl⟩
  rw [hDσ] at this; linarith

/-- **No return inside an excursion** (deterministic). -/
theorem mis_of (h : Bas r) (hC : CutR r) : Mis r := by
  intro t σ y hts hy ht hg ⟨ε, hε, hf⟩ hin hret
  have hp := Real.pi_pos
  have hA := h.gen
  -- a time just after the start, with a free point
  obtain ⟨φ, hφ1, hφ2⟩ := exists_between (lt_min (show y < y + ε by linarith) hy.2)
  obtain ⟨t', ht', hf'⟩ := Flo.free_later hA (hf φ ⟨hφ1, hφ2.trans_le (min_le_left _ _)⟩)
  set m := min t' σ with hmdef
  have htm : t < m := lt_min ht' hts
  have hmσ : m ≤ σ := min_le_right _ _
  have hc := hC m y φ hy.1 hφ1 (hφ2.trans_le (min_le_right _ _)) (Fld.free_anti (min_le_left _ _) hf')
  have hmk := mark_val h ht hg htm fun s hs => hin s ⟨hs.1, hs.2.trans hmσ⟩
  -- the return
  have e1 : r.tip σ = cis (r.W 0 + 2 * π * y) := by rw [hret]; exact Kfa.tip_of (n := 0) hA (by rw [ht]; simp)
  obtain ⟨n, hn⟩ := of_tip hA e1
  have hv : radialCoverInv r.W σ ((r.W σ + 2 * π * ((-n : ℤ) : ℝ) : ℝ) : ℂ) = ((r.W 0 + 2 * π * y : ℝ) : ℂ) := by
    rw [Flo.deck hA, inv_tip hA, hn]; push_cast; ring
  have hb := (back_real hA hv hmσ).2
  have hroot : cis (r.W 0 + 2 * π * y) ≠ cis (r.W 0) := (root_ne hy).symm
  have e2 := Flo.uniq hA hroot hc hb hmk
  have e3 := stick h hmσ (fun u hu => by rw [(back_real hA hv hu).1, Complex.ofReal_im]) (fun s hs => hin s ⟨htm.trans_le hs.1, hs.2⟩) e2
  -- the gap would be a multiple of `2π`
  obtain ⟨g1, g2⟩ := hin σ ⟨hts, le_rfl⟩
  have e4 : r.oneGap σ = 2 * π * ((-n : ℤ) : ℝ) := by linarith
  rw [e4] at g1 g2
  have h1 : (0 : ℝ) < ((-n : ℤ) : ℝ) := by by_contra! hc; nlinarith
  have h2 : ((-n : ℤ) : ℝ) < 1 := by by_contra! hc; nlinarith
  have h3 : 0 < -n := by exact_mod_cast h1
  have h4 : -n < 1 := by exact_mod_cast h2
  omega

/-- **`MisHi`.** -/
theorem misHi : MisHi := fun h42 K μ h8 => by
  filter_upwards [cutR_ae (μ := μ) h42 h8, Kfa.bas_ae (μ := μ) (show 0 < K by linarith) (show -2 < crit K by unfold crit; linarith)] with r h1 h2
  exact mis_of h2 h1

end IGBlueprint.Lib.N72_7Fin.Kmh
