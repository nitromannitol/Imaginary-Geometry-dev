import IGBlueprint.Lib.N63_2FinSid

/-!
# Node 63.2: the signed height of a record at a shore

`arrive_arg`: the argument of the arriving arm in the chart. `sideStep`: the record is a signed contact with the native gap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_2Fin
open IGBlueprint IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N28_2Fin (IsPath)
open IGBlueprint.Lib.N27_3Fin (pairLift_add)

variable {a b Y : Passage} {e s : Side} {f : SphereMap} {L : ℂ → ℂ → ℝ} {x c r r₀ t v k : ℝ} {ω : ℝ → ℝ} {fl : Flattening}

/-- **The argument of the arriving arm at a grounded record.** -/
theorem arrive_arg (hχ : chi k ≠ 0) (hL : PairLift (closure H) (localCoord f) L) (hYo : Y.offset = -s.opp.θ * chi k)
    (hrec : b.directedRecord r₀ t x e) (hg : b.groundedAt k r₀ t e 0) {u p : ℝ} (hu : u ∈ Ico r₀ t)
    (hr : b.offset + chi k * (b.arg u t + L (b.pos u) (b.pos t)) = Y.offset + s.opp.θ * chi k + chi k * Y.arg p v) :
    b.pos u - x ≠ 0 ∧ Y.arg p v = L x (b.pos u) + (b.pos u - x).arg - π + e.select (2 * π) 0 := by
  have h1 := ground_at hrec hg hu
  obtain ⟨hrt, -, hi, -, hbt, hm, -, -⟩ := hrec
  have h0 : b.pos u - x ≠ 0 := fun h => hu.2.ne (hi ⟨hu.1, hu.2.le⟩ ⟨hrt.le, le_rfl⟩ (by rw [hbt]; exact sub_eq_zero.1 h))
  refine ⟨h0, ?_⟩
  have h2 : 0 ≤ (b.pos u - x).im := by have := im_nonneg (hm ⟨hu.1, hu.2.le⟩); simpa using this
  have h3 : Flattening.halfArg .left (b.pos t - b.pos u) = (b.pos u - x).arg - π := by
    show -(star (b.pos t - b.pos u)).arg = _
    rw [hbt, show (x : ℂ) - b.pos u = -(b.pos u - x) by ring, arg_star_neg h0 h2]; ring
  unfold Passage.approach at h1
  rw [h3] at h1
  rw [hYo, hbt, (hL.2 _ (hm ⟨hu.1, hu.2.le⟩) _ (N29_7Fin.ofReal_clH x) (sub_ne_zero.1 h0)).2] at hr
  have h4 : chi k * Y.arg p v = chi k * (L x (b.pos u) + (b.pos u - x).arg - π + e.select (2 * π) 0) := by
    unfold period at h1
    cases e <;> simp only [Side.select, reduceCtorEq, ite_true, ite_false] at h1 ⊢ <;> push_cast at h1 <;> linear_combination h1 - hr
  exact mul_left_cancel₀ hχ h4

/-- The half argument of a flattened point. -/
theorem half_flat {z : ℂ} (h : 0 ≤ (flatAt fl f e x z).im) (h0 : flatAt fl f e x z ≠ 0) :
    Flattening.halfArg e (-fl.F (localCoord f (x + z))) = (flatAt fl f e x z).arg - e.select π 0 := by
  cases e
  · have e1 : flatAt fl f .left x z = fl.F (localCoord f (x + z)) := by simp [flatAt, Side.opp, Side.sign]
    rw [e1] at h h0 ⊢
    show -(star (-fl.F (localCoord f (x + z)))).arg = _
    rw [arg_star_neg h0 h]; simp only [Side.select, ite_true]; ring
  · have e1 : flatAt fl f .right x z = -fl.F (localCoord f (x + z)) := by simp [flatAt, Side.opp, Side.sign]
    rw [e1]
    show (-fl.F (localCoord f (x + z))).arg = _
    simp only [Side.select, reduceCtorEq, ite_false]; ring

/-- **A grounded record at a shore is a signed contact, and its height is the native gap.** -/
theorem sideStep : SideStep := by
  intro k hk a Y b s e f L x r₀ t v r ω hL hS hY hao hYo hrec hg hv hpt hev
  have hχ := chi_pos hk
  obtain ⟨fl, hf⟩ := N27_3Fin.exists_straight hS.arc
  obtain ⟨r', hr', m, hm1, hm2⟩ := shore_flat hS hL hf
  have hout := shore_out hS hL hr' hm1
  have hbt : b.pos t = x := hrec.2.2.2.2.1
  have hpos : a.pos (ω 0) = Y.pos v := by
    rw [← hS.at_zero, ← hbt]; exact (congrArg value hpt).symm
  have hf0 : fl.F (Y.pos v) = 0 := by rw [← hpos]; exact hf.2.1
  have hht : ∀ {q : ℝ} {z : ℂ}, Y.pos q = localCoord f (x + z) → fl.height e Y q = (flatAt fl f e x z).im := fun {q z} h => by
    rw [flatAt_im]; unfold Flattening.height; rw [h]; cases e <;> simp [Side.opp, Side.sign]
  obtain ⟨d, hd, hdI, hdc, hdi, hds⟩ := id hv
  have hA := fun {δ : ℝ} (hδ : 0 < δ) => arrivals (R := fun u p => b.offset + chi k * (b.arg u t + L (b.pos u) (b.pos t)) =
    Y.offset + s.opp.θ * chi k + chi k * Y.arg p v) hS hY hrec hv hpt hev hδ hr'
  -- one good time
  obtain ⟨u₀, hu₀, p₀, hp1, hp2, hrel, hY0, hz0, hq⟩ := (hA hd).exists
  have hsub : ∀ q ∈ Ico p₀ v, q ∈ Icc (v - d) (v + d) := fun q h => ⟨by linarith [h.1], by linarith [h.2]⟩
  have hvd : v ∈ Icc (v - d) (v + d) := ⟨by linarith, by linarith⟩
  have hne : ∀ q ∈ Ico p₀ v, Y.pos q ≠ Y.pos v := fun q h he => h.2.ne (hdi (hsub q h) hvd he)
  have hzim : ∀ q ∈ Ico p₀ v, 0 ≤ fl.height e Y q := fun q h => by
    obtain ⟨z, hz, he⟩ := hq q ⟨h.1, h.2.le⟩
    rw [hht he]; exact (hm2 z hz).2.1
  have hsec : ∀ q ∈ Ico p₀ v, (q, v) ∈ secantDomain (Icc (v - d) (v + d)) := fun q h => ⟨hsub q h, hvd, h.2⟩
  have hconst : ∀ q ∈ Ico p₀ v, Y.arg q v + fl.L (Y.pos q) (Y.pos v) - Flattening.halfArg e (-fl.F (Y.pos q)) =
      Y.arg p₀ v + fl.L (Y.pos p₀) (Y.pos v) - Flattening.halfArg e (-fl.F (Y.pos p₀)) := fun q h => by
    refine N27_4Fin.half_const (A := fun q => Y.arg q v + fl.L (Y.pos q) (Y.pos v)) (G := fun q => -fl.F (Y.pos q))
      isPreconnected_Ico ?_ (fun w hw => ?_) (fun w hw => ?_) h ⟨le_rfl, hp2⟩
    · refine (hds.1.comp (f := fun q : ℝ => (q, v)) (by fun_prop) hsec).add
        (hf.1.1.comp (f := fun q : ℝ => (Y.pos q, Y.pos v)) ?_ fun w hw => ⟨mem_univ _, mem_univ _, hne w hw⟩)
      exact (hdc.mono fun q h => hsub q h).prodMk continuousOn_const
    · have := pairLift_add hf.1 (mem_univ (Y.pos w)) (mem_univ (Y.pos v)) (hds.2 _ (hsec w hw))
      rwa [hf0, zero_sub] at this
    · have := hzim w hw
      unfold Flattening.height at this
      rw [Complex.neg_im]; linarith
  -- the branch of the arriving arm
  obtain ⟨hz1, harg⟩ := arrive_arg hχ.ne' hL hYo hrec hg hu₀ hrel
  set z₀ := b.pos u₀ - x with hz₀
  have hadd : (x : ℂ) + z₀ = b.pos u₀ := by rw [hz₀]; ring
  obtain ⟨-, w1, w2⟩ := hm2 z₀ hz0
  have w2 := w2 hz1
  have hY0' : Y.pos p₀ = localCoord f (x + z₀) := by rw [hadd]; exact hY0
  have hW0 : flatAt fl f e x z₀ ≠ 0 := by
    unfold flatAt
    refine mul_ne_zero (N62_8Fin.sign_ne _) fun h => hne p₀ ⟨le_rfl, hp2⟩ (fl.F.injective ?_)
    rw [hf0, hY0', h]
  have hbr : Y.arg p₀ v + fl.L (Y.pos p₀) (Y.pos v) - Flattening.halfArg e (-fl.F (Y.pos p₀)) =
      fullTurn * ((m + e.select 1 (-1) : ℤ) : ℝ) := by
    have h1 := (hf.1.2 (Y.pos p₀) (mem_univ _) (Y.pos v) (mem_univ _) (hne p₀ ⟨le_rfl, hp2⟩)).2
    rw [h1, harg, ← hpos, hY0', half_flat w1 hW0, ← hadd]
    unfold fullTurn at w2 ⊢
    cases e <;> simp only [Side.opp, Side.select, reduceCtorEq, ite_true, ite_false] at w2 ⊢ <;> push_cast <;> linear_combination w2
  have hfrom : fl.fromSide e Y v := by
    refine ⟨by filter_upwards [Ico_mem_nhdsLT hp2] with q h using hzim q h, ?_⟩
    rw [frequently_iff]
    intro U hU
    obtain ⟨l, hl, hlU⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hU
    obtain ⟨u, ⟨-, p, h1, h2, -, h4, h5, -⟩, h6⟩ := (((hA (sub_pos.2 hl)).and_frequently hrec.2.2.2.2.2.2.1)).exists
    refine ⟨p, hlU ⟨by linarith, h2⟩, ?_⟩
    have h7 : Y.pos p = localCoord f (x + (b.pos u - x)) := by rw [h4]; congr 1; ring
    rw [hht h7]
    refine (hm2 _ h5).1 ?_
    have : 0 < (b.pos u).im := h6
    simpa using this
  refine ⟨⟨hS.arc, hv, hpos⟩, fl, hf, hfrom, m + e.select 1 0 - s.select 0 1, m + e.select 1 (-1), ⟨?_, ?_⟩, ?_⟩
  · filter_upwards [hout] with u hu
    rw [hu]
    unfold wallTurn fullTurn
    cases e <;> cases s <;> simp only [Side.opp, Side.select, reduceCtorEq, ite_true, ite_false] <;> push_cast <;> ring
  · filter_upwards [Ico_mem_nhdsLT hp2] with q h
    show Y.arg q v + fl.L (Y.pos q) (Y.pos v) = _
    linear_combination hconst q h + hbr
  · rw [hao, hYo]
    unfold recordGap period
    cases e <;> cases s <;> simp only [Side.opp, Side.select, Side.sign, Side.θ, reduceCtorEq, ite_true, ite_false] <;> push_cast <;> ring

end IGBlueprint.Lib.N63_2Fin
