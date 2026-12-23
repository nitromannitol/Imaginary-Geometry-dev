import IGBlueprint.Lib.N34_5FinLifCrv
import IGBlueprint.Lib.N34_5FinLifArm
import IGBlueprint.Lib.N34_5FinLifFrm

/-!
# Node 34.5, step `LiftStep`: the path in the disk at a mark

The right side of the contour at the mark `q i` visits the disk of the target during a block, and the block is the image of a curve in the
closed half-plane (34.3, 34.4). Its lift on the clock of the contour (`lift_part`), read in the unit disk, is the path `β`. It starts at
`cis w`, the point of the entry. It enters the open disk in each time interval, since the contour fills an open set there and no point of
the circle has a value inside (`Frame.inner`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N25_1Fin (norm_cis)

/-- **The path in the disk at a mark.** -/
theorem liftStep : LiftStep := by
  intro k u q L R c _ hS hG i hi f G w v T hF hf
  obtain ⟨e, e', W, F, -, -⟩ := id hG.world
  obtain ⟨hl, hu⟩ := mark_lens hS hG hi
  obtain ⟨hok, hex, hor⟩ := mark_block hG hl
  set l := lns k (L i) (R i) (q i) u
  set z := q i
  obtain ⟨hin, huniq⟩ := hF.inner hex.1
  set V := points (l.window z) with hV
  have hVo : IsOpen V := (l.window z).isOpen
  obtain ⟨-, -, -, b, ⟨hb0, hb1, hbt, hbm⟩, -⟩ := hor
  obtain ⟨θ, hθc, hθm, -, hθv, hθs, hA⟩ := arm_clock F.area z
  set A := c.side z .right with hAd
  have hcu : c.η (c.through u) = u := F.thru.val u hS.mem
  have hit : ∀ t ∈ Ici (c.through z), c.η t ∈ V → θ t ∈ l.hits z A := fun t ht h =>
    ⟨Ico_subset_Icc_self (hθv t ht).1, by rw [(hθv t ht).2]; exact mem_image_of_mem pt h⟩
  set x := sInf (l.hits z A) with hx
  set y := sSup (l.hits z A) with hy
  have hbb : BddBelow (l.hits z A) := ⟨0, fun s hs => hs.1.1⟩
  have hba : BddAbove (l.hits z A) := ⟨1, fun s hs => hs.1.2⟩
  have mb : c.through u ∈ Ici (c.through z) := hi.le
  have hub := hit _ mb (by rw [hcu]; exact hu)
  -- the block is not trivial
  obtain ⟨t₁, ht₁, htV⟩ : ∃ t₁ > c.through u, c.η t₁ ∈ V := by
    have h1 : ∀ᶠ t in 𝓝[>] c.through u, c.η t ∈ V :=
      nhdsWithin_le_nhds ((F.thru.cont.continuousAt).preimage_mem_nhds (hVo.mem_nhds (by rw [hcu]; exact hu)))
    have h2 : ∀ᶠ t in 𝓝[>] c.through u, t > c.through u := self_mem_nhdsWithin
    exact (h2.and h1).exists
  have m₁ : t₁ ∈ Ici (c.through z) := hi.le.trans (le_of_lt ht₁)
  have hxb : x ≤ θ (c.through u) := csInf_le hbb hub
  have hby : θ (c.through u) < y := (hθm mb m₁ ht₁).trans_le (le_csSup hba (hit _ m₁ htV))
  have hx0 : 0 ≤ x := le_csInf ⟨_, hub⟩ fun s hs => hs.1.1
  have hy1 : y ≤ 1 := csSup_le ⟨_, hub⟩ fun s hs => hs.1.2
  obtain ⟨σ, hσ, hσx⟩ := hθs x ⟨hx0, hxb.trans_lt (hθv _ mb).1.2⟩
  obtain ⟨ρ, hρc, hρ0, -, hρ⟩ := lift_part hx0 (hxb.trans_lt hby) hy1 hA hex.2 hbt.subset (fibre hok z) hbm
  have hσb : σ ≤ c.through u := (hθm.le_iff_le hσ mb).1 (hσx ▸ hxb)
  have mI : ∀ t ∈ Icc σ (c.through u), t ∈ Ici (c.through z) := fun t ht => le_trans hσ ht.1
  have hθI : MapsTo θ (Icc σ (c.through u)) (Icc x y) := fun t ht =>
    ⟨hσx ▸ hθm.monotoneOn hσ (mI t ht) ht.1, (hθm.monotoneOn (mI t ht) mb ht.2).trans hby.le⟩
  -- the lift in the unit disk
  have hT : ∀ t ∈ Icc σ (c.through u), ∃ ω ∈ closure D, T (ρ (θ t)) = pt ω ∧ G ω = pt (cen c u t) := fun t ht => by
    obtain ⟨h1, h2⟩ := hρ _ (hθI ht)
    obtain ⟨ω, hω, h3, h4⟩ := hF.bdry _ h1
    refine ⟨ω, hω, h3, ?_⟩
    rw [h4, h2, (hθv t (mI t ht)).2]
    show pt (c.η t + -u) = pt (c.η t - u)
    rw [sub_eq_add_neg]
  set β : ℝ → ℂ := fun t => value (T (ρ (θ t))) with hβ
  have hβT : ∀ t ∈ Icc σ (c.through u), T (ρ (θ t)) = pt (β t) ∧ β t ∈ closure D ∧ G (β t) = pt (cen c u t) := fun t ht => by
    obtain ⟨ω, hω, h1, h2⟩ := hT t ht
    have h3 : β t = ω := by show value (T (ρ (θ t))) = ω; rw [h1]; rfl
    rw [h3]; exact ⟨h1, hω, h2⟩
  have hst : β σ = cis w := by
    show value (T (ρ (θ σ))) = _
    rw [hσx, hρ0, hb0, hF.strip.1.2.1]; rfl
  have h0 : (0 : ℂ) ∈ f '' D := (hin 0).2 (by rw [zero_add]; exact hu)
  refine ⟨σ, β, hσ, lt_of_le_of_ne hσb fun h => ?_, fun t ht hts => ?_, ?_, fun t ht => (hβT t ht).2, hst, fun t ht t' ht' htt => ?_⟩
  · -- the target is inside
    obtain ⟨ω, hω, h1⟩ := h0
    have m : c.through u ∈ Icc σ (c.through u) := ⟨hσb, le_rfl⟩
    have h2 := huniq _ (hβT _ m).2.1 ω hω (by
      rw [(hβT _ m).2.2, h1]
      show pt (c.η _ - u) = _
      rw [hcu, sub_self])
    rw [← h, hst] at h2
    have h3 := mem_ball_zero_iff.1 (h2 ▸ hω : cis w ∈ D)
    rw [norm_cis] at h3
    exact lt_irrefl _ h3
  · rcases le_total t (c.through z) with h | h
    · exact srv_miss ⟨t, h, rfl⟩ hts
    · rw [← hf] at hts
      have h1 := (hin _).1 hts
      rw [show cen c u t + u = c.η t from sub_add_cancel _ _] at h1
      have h2 := hθm h hσ ht
      rw [hσx] at h2
      exact h2.not_ge (csInf_le hbb (hit t h h1))
  · have h1 : ContinuousOn (fun t => T (ρ (θ t))) (Icc σ (c.through u)) :=
      hF.strip.1.1.2.comp (hρc.comp (hθc.mono mI) hθI) fun t ht => (hρ _ (hθI ht)).1
    intro t ht
    have h2 : ContinuousAt value (T (ρ (θ t))) := by rw [(hβT t ht).1]; exact N1_1.continuousAt_value _
    exact ContinuousAt.comp_continuousWithinAt (f := fun t => T (ρ (θ t))) h2 (h1 t ht)
  · -- the contour fills an open set
    obtain ⟨p, hp⟩ := solid F htt
    obtain ⟨r, hr, hrp⟩ := interior_subset hp
    have hsub : Icc t t' ⊆ Icc σ (c.through u) := Icc_subset_Icc ht.1 ht'.2
    obtain ⟨-, h1, h2⟩ := hβT r (hsub hr)
    have : (𝓝[D] β r).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h1
    have hO : IsOpen {p' : ℂ | p' + u ∈ interior (c.η '' Icc t t')} := isOpen_interior.preimage (by fun_prop)
    have h3 : Tendsto G (𝓝[D] β r) (𝓝 (pt (cen c u r))) := h2 ▸ ((hF.cont _ h1).mono subset_closure)
    have h4 : pt '' {p' : ℂ | p' + u ∈ interior (c.η '' Icc t t')} ∈ 𝓝 (pt (cen c u r)) :=
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ hO).mem_nhds (mem_image_of_mem pt (by
        show c.η r - u + u ∈ interior (c.η '' Icc t t')
        rw [sub_add_cancel, hrp]; exact hp))
    have h8 : ∀ᶠ ω in 𝓝[D] β r, ω ∈ D := self_mem_nhdsWithin
    obtain ⟨ω, hω, p', hp', h5⟩ := (h8.and (h3.eventually h4)).exists
    obtain ⟨r', hr', h6⟩ := interior_subset (show p' + u ∈ interior _ from hp')
    refine ⟨r', hr', ?_⟩
    have h7 := huniq _ (hβT r' (hsub hr')).2.1 ω hω (by
      rw [(hβT r' (hsub hr')).2.2, ← hF.val ω hω, ← h5]
      show pt (c.η r' - u) = _
      rw [h6, add_sub_cancel_right])
    rw [h7]; exact hω

end IGBlueprint.Lib.N34_5Fin
