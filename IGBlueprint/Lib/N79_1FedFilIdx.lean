import IGBlueprint.Lib.N79_1FedWgtLnd
import IGBlueprint.Lib.N79_1FedRepCrn

/-!
# `FieldStep` of node 79.1: the terminal index at the landing

`Good.index`: at a landing `Lands` with absolute heights the terminal index of the ray is `0` for `e = left` and `1` for `e = right`. The proof is the
middle part of `N79_1FedWgt.Good.rule`, which does not state it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedFil

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1FedWgt
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N43_2Fin (Lands ae_fine_half version isProb_law)
open IGBlueprint.Lib.N62_8Fin (Banked Carries)
open IGBlueprint.Lib.N66_1Fin (reoff Sided Seat)

variable {k : ℝ} {b : Steps} {z : ℂ} {G : HField}

/-- What the passage knows of the ray at the landing. -/
structure Land (k : ℝ) (b : Steps) (z : ℂ) (G : HField) (v : Passage) (u t x₀ w : ℝ) (e : Side) : Prop where
  ordinary : x₀ ∉ (b.changes : Set ℝ)
  value : b.value x₀ = w
  lands : Lands k 0 b z G (realPt x₀)
  clock : ∃ f : ℝ → ℝ, f u ∈ Alive (around hWin z) (halfRay k 0 b z G) ∧
    (∀ r ∈ Ico u t, v.pos r = posAt (around hWin z) (halfRay k 0 b z G) (f r) + z) ∧
    ∀ a ∈ Alive (around hWin z) (halfRay k 0 b z G), f u < a → ∃ r ∈ Ioo u t, f r = a
  index : ∀ J : ℤ, (Passage.ray hWin z (halfRay k 0 b z G) k 0).terminalIndex x₀ J → J = e.select 0 1

/-- **The landing**, for a good field. -/
theorem _root_.IGBlueprint.Lib.N79_1FedWgt.Good.land (g : Good k b z G) (hk : flowing k) (hz : z ∈ H) {v : Passage} {u t x₀ w : ℝ} {e : Side}
    (hLa : N79_1Fed.Lands k b G z v u t x₀ w e) : Land k b z G v u t x₀ w e := by
  obtain ⟨hut, hI, hcont, hx0, hsec, hoff, hal, hturn, hw, -⟩ := hLa
  obtain ⟨⟨f, f1, f2, f3⟩, hbk⟩ := hal
  have hF := g.fine
  set γ := halfRay k 0 b z G with hγ
  set L := Passage.ray hWin z γ k 0 with hL
  have hLI : L.I = Alive (around hWin z) γ := rfl
  have hχ : 0 < chi k := N43_1Fin.chi_pos hk
  have hyc : ContinuousOn L.pos L.I := (N28_2Fin.Fine.isPath (p := .flow k 0 0) (θ := 0) (j := 0) hF).cont
  have hyO : MapsTo L.pos L.I H := fun s hs => by
    have e : L.pos s = posAt (around hWin z) γ s + z := hF.pos_eq hs
    rw [e]; exact N25_6Fin.mem_around_hWin.1 (hF.walks.pos_mem hs)
  have hx0H : (x₀ : ℂ) ∉ H := fun h => lt_irrefl (0:ℝ) (by have h' : 0 < (x₀ : ℂ).im := h; rwa [Complex.ofReal_im] at h')
  have hvl : Tendsto v.pos (𝓝[<] t) (𝓝 (x₀ : ℂ)) := by
    rw [← hx0]
    exact (hcont t ⟨hut.le, le_rfl⟩).mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hut) Ioo_subset_Icc_self))
  have hfp : ∀ r ∈ Ico u t, f r ∈ L.I ∧ v.pos r = L.pos (f r) := fun r hr => by
    obtain ⟨h1, h2⟩ := f3 r hr
    exact ⟨h1, h2.trans (hF.atPoint_eq (p := .flow k 0 0) (θ := 0) (j := 0) h1)⟩
  obtain ⟨k1, k2, k3, k4⟩ := late_clock N25_6Fin.ordConnected_alive hyc hyO hx0H hut hvl f1 f2 hfp
  -- the landing
  have hland : Lands k 0 b z G (realPt x₀) := by
    refine N25_6Fin.lands_of_tendsto ?_
    refine ((OnePoint.continuous_coe.tendsto _).comp k3).congr' ?_
    filter_upwards [N25_6Fin.late_mem (hfp u ⟨le_rfl, hut⟩).1] with s hs
    exact congrArg pt (hF.pos_eq hs.1)
  -- the landing point is no change, and its value is `w`
  have hN : ∀ᶠ y in 𝓝[≠] x₀, b.value y = w := by
    have h1 : ∀ᶠ y in 𝓝[≠] x₀, y ∉ b.changes := by
      have h2 : (((b.changes : Set ℝ) \ {x₀})ᶜ) ∈ 𝓝 x₀ :=
        (b.changes.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with y h3 h4 h5 using h3 ⟨h5, h4⟩
    filter_upwards [nhdsWithin_le_nhds hw, h1] with y h2 h3 using h2 h3
  have hch : x₀ ∉ (b.changes : Set ℝ) := fun h => by
    have h1 := g.jump x₀ h hland
    have hR : ∀ᶠ y in 𝓝[>] x₀, b.value y = w := nhdsWithin_mono x₀ (fun y (hy : x₀ < y) => hy.ne') hN
    have hL' : ∀ᶠ y in 𝓝[<] x₀, b.value y = w := nhdsWithin_mono x₀ (fun y (hy : y < x₀) => hy.ne) hN
    have h2 : limUnder (𝓝[>] x₀) b.value = w := (tendsto_const_nhds.congr' (hR.mono fun y hy => hy.symm)).limUnder_eq
    have h3 : limUnder (𝓝[<] x₀) b.value = w := (tendsto_const_nhds.congr' (hL'.mono fun y hy => hy.symm)).limUnder_eq
    rw [h2, h3, sub_self, zero_div] at h1
    linarith
  have hval : b.value x₀ = w := hw.self_of_nhds hch
  -- the turns agree near the landing
  have hxz : (x₀ : ℂ) ≠ z := fun e => hx0H (e ▸ hz)
  obtain ⟨a, ha, hLsec⟩ := N79_1FedWgt.late_secants (p := .flow k 0 0) (θ := 0) (j := 0) hF hxz k3
  obtain ⟨r₁, hr₁, har⟩ := k1 a ha
  have hsub : ∀ r ∈ Ioo r₁ t, r ∈ Ico u t ∧ f r ∈ Alive (around hWin z) γ ∩ Ioi a := fun r hr => by
    have h1 : r ∈ Ico u t := ⟨hr₁.1.trans hr.1.le, hr.2⟩
    exact ⟨h1, (hfp r h1).1, har.trans (f1 hr₁ h1 hr.1)⟩
  have s1 : liftedSecants (Ioo r₁ t) v.pos v.arg := N27_5.liftedSecants_mono (fun r hr => Ico_subset_Icc_self (hsub r hr).1) hsec
  have s2 : liftedSecants (Ioo r₁ t) v.pos fun x y => L.arg (f x) (f y) := by
    have hm : ∀ q ∈ secantDomain (Ioo r₁ t), (f q.1, f q.2) ∈ secantDomain (Alive (around hWin z) γ ∩ Ioi a) := fun q hq =>
      ⟨(hsub _ hq.1).2, (hsub _ hq.2.1).2, f1 (hsub _ hq.1).1 (hsub _ hq.2.1).1 hq.2.2⟩
    have hf : ContinuousOn f (Ioo r₁ t) := f2.mono fun r hr => (hsub r hr).1
    refine ⟨hLsec.1.comp (f := fun q : ℝ × ℝ => (f q.1, f q.2)) ((hf.comp continuousOn_fst fun q hq => hq.1).prodMk
      (hf.comp continuousOn_snd fun q hq => hq.2.1)) hm, fun q hq => ?_⟩
    have := hLsec.2 _ (hm q hq)
    rw [(hfp _ (hsub _ hq.1).1).2, (hfp _ (hsub _ hq.2.1).1).2]
    exact this
  obtain ⟨m, hm⟩ := lifts_int hr₁.2 s2 s1
  -- the heights fix the number of turns
  have hm0 : m = 0 := by
    set r := (r₁ + t) / 2 with hr
    have hrI : r ∈ Ioo r₁ t := ⟨by linarith [hr₁.2], by linarith [hr₁.2]⟩
    have hN' : Ioo r₁ t ∈ 𝓝 r := Ioo_mem_nhds hrI.1 hrI.2
    have hs := (g.seat (f r) (hfp r (hsub r hrI).1).1).self_of_nhds
    have C : Carries k 0 (points (⊤ : Window)) id (fun _ _ => 0) (reoff v (-(chi k * (m * fullTurn)))) L (Ioo r₁ t) f := by
      refine ⟨fun y hy => hI (Ico_subset_Icc_self (hsub y hy).1), fun y hy => (hfp y (hsub y hy).1).1, fun y hy y' hy' h => f1 (hsub y hy).1 (hsub y' hy').1 h,
        f2.mono fun y hy => (hsub y hy).1, fun y hy => ⟨trivial, (hfp y (hsub y hy).1).2.symm⟩, fun y hy y' hy' h => ?_⟩
      show -(chi k * (m * fullTurn)) + 0 + chi k * v.arg y y' = (-0 * (Seed.flow k 0 0).σ - ((0 : ℤ) : ℝ) * (Seed.flow k 0 0).r) + chi k * (L.arg (f y) (f y') + 0)
      rw [hm y hy y' hy' h]; push_cast; ring
    have C' : Carries k 0 (points hWin) id (fun _ _ => 0) (reoff v (-(chi k * (m * fullTurn)))) L (Ioo r₁ t) f :=
      ⟨C.sub, C.maps, C.mono, C.cont, fun y hy => ⟨hyO (C.maps hy), (C.pos y hy).2⟩, C.arg⟩
    have b1 := N79_1RulCal.banked_ride (O := hWin) (W := hWin) (U := hWin) (g := G) (h := G) le_rfl le_rfl (by rw [N25_2Pin.shift_zero]) C' hN' hs.1
    have b2 : Banked k G (reoff v 0) r := by
      have := hbk r ⟨hr₁.1.trans_lt hrI.1, hrI.2⟩
      rwa [show reoff v 0 = v by rw [← hoff]; rfl]
    have hs' := N79_1RulCal.sided_ride C' hN' (hs.2.up (subset_univ _))
    have hp : v.pos r ∈ points hWin := by rw [(hfp r (hsub r hrI).1).2]; exact hyO (hfp r (hsub r hrI).1).1
    have e := N79_1RulCal.off_eq (W := hWin) le_rfl le_rfl rfl (c := reoff v (-(chi k * (m * fullTurn)))) hp b2 b1 hs'
    have hT : fullTurn ≠ 0 := Real.two_pi_pos.ne'
    have h2 : chi k * (m * fullTurn) = 0 := by linarith
    have h3 : (m : ℝ) = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h hχ.ne'
      · exact (mul_eq_zero.1 h).resolve_right hT
    exact_mod_cast h3
  -- the index at the landing
  have hindex : ∀ j : ℤ, (∀ᶠ s in late L.I, L.pos s ∈ H ∧ Tendsto (L.arg s) (late L.I) (𝓝 (((x₀ : ℂ) - L.pos s).arg + j * fullTurn))) →
      ∃ r ∈ Ico u t, v.arg r t - j * fullTurn ∈ Ioo (-π) 0 := by
    intro j hj
    have hne : (𝓝[<] t).NeBot := inferInstance
    obtain ⟨r, ⟨h1, h2⟩, hr⟩ := ((k4.eventually hj).and (Ioo_mem_nhdsLT hr₁.2)).exists
    have hr' := (hsub r hr).1
    refine ⟨r, hr', ?_⟩
    have l1 : Tendsto (fun y => L.arg (f r) (f y)) (𝓝[<] t) (𝓝 (((x₀ : ℂ) - L.pos (f r)).arg + j * fullTurn)) := h2.comp k4
    have l2 : Tendsto (fun y => v.arg r y) (𝓝[<] t) (𝓝 (v.arg r t)) := by
      have h3 : ContinuousWithinAt (Function.uncurry v.arg) (secantDomain (Icc u t)) (r, t) :=
        hsec.1 (r, t) ⟨Ico_subset_Icc_self hr', ⟨hut.le, le_rfl⟩, hr'.2⟩
      refine h3.tendsto.comp (f := fun y : ℝ => (r, y)) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact (tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds))
      · filter_upwards [Ioo_mem_nhdsLT hr'.2] with y hy
        exact ⟨Ico_subset_Icc_self hr', ⟨hr'.1.trans hy.1.le, hy.2.le⟩, hy.1⟩
    have l3 := tendsto_nhds_unique (l2.congr' (by
      filter_upwards [Ioo_mem_nhdsLT hr.2] with y hy
      have := hm r hr y ⟨hr.1.trans hy.1, hy.2⟩ hy.1
      rwa [hm0, Int.cast_zero, zero_mul, add_zero] at this)) l1
    rw [l3, add_sub_cancel_right]
    have h4 : ((x₀ : ℂ) - L.pos (f r)).im < 0 := by
      have h5 : 0 < (L.pos (f r)).im := h1
      rw [Complex.sub_im, Complex.ofReal_im]; linarith
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.2 h4⟩
  have hft : fullTurn = 2 * π := rfl
  have hpi := Real.pi_pos
  have hJv : ∀ j : ℤ, (∃ r ∈ Ico u t, v.arg r t - j * fullTurn ∈ Ioo (-π) 0) →
      ((∀ r ∈ Ico u t, v.arg r t ∈ Ioo (-π) 0) → j = 0) ∧ ((∀ r ∈ Ico u t, v.arg r t ∈ Ioo π (2 * π)) → j = 1) := by
    rintro j ⟨r, hr, h1, h2⟩
    rw [hft] at h1 h2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h3, h4⟩ := h r hr
      have a1 : (-1 : ℝ) < j := by nlinarith
      have a2 : (j : ℝ) < 1 := by nlinarith
      have a1' : -1 < j := by exact_mod_cast a1
      have a2' : j < 1 := by exact_mod_cast a2
      omega
    · obtain ⟨h3, h4⟩ := h r hr
      have a1 : (0 : ℝ) < j := by nlinarith
      have a2 : (j : ℝ) < 2 := by nlinarith
      have a1' : 0 < j := by exact_mod_cast a1
      have a2' : j < 2 := by exact_mod_cast a2
      omega
  refine ⟨hch, hval, hland, ⟨f, (hfp u ⟨le_rfl, hut⟩).1, fun r hr => (hfp r hr).2.trans (hF.pos_eq (hfp r hr).1), fun a ha hlt => ?_⟩, fun J hJ => ?_⟩
  · obtain ⟨r, hr, he⟩ := k2 u ⟨le_rfl, hut⟩ a ha hlt.le
    refine ⟨r, ⟨lt_of_le_of_ne hr.1 fun h => ?_, hr.2⟩, he⟩
    rw [← he, h] at hlt; exact lt_irrefl _ hlt
  · have h1 := hJv J (hindex J hJ.2)
    cases e
    · exact h1.1 hturn
    · exact h1.2 hturn

end IGBlueprint.Lib.N79_1FedFil
