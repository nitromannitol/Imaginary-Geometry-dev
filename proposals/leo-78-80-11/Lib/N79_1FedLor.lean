import IGBlueprint.Lib.N79_1FedLorGrf
import IGBlueprint.Lib.N79_1FedLorMap
import IGBlueprint.Lib.N79_1FedMis
import IGBlueprint.Lib.N79_1FedRtdPts

/-!
# `LiftOrder` of node 79.1

`touch`: the reference line of a good radial path has the properties `Touch`. **`liftOrder : LiftOrder`**: the path does not cross its copies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedLor

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip radialCoverInv_spec)
open IGBlueprint.Lib.N79_1RulOrd (Graph deck_eq)
open IGBlueprint.Lib.N79_1Cross (ext)

variable {p : PairParameters} {I : AnnularCut} {x : ℝ} {r : Radial} {A : Curve}

/-- A point of the closed half-plane is a limit of the open half disc about a point near it. -/
theorem mem_closure_half {z c : ℂ} {δ : ℝ} (hz : 0 ≤ z.im) (hb : z ∈ ball c δ) : z ∈ closure (ball c δ ∩ {w | 0 < w.im}) := by
  refine isOpen_ball.inter_closure ⟨hb, ?_⟩
  have h : {w : ℂ | 0 < w.im} = Complex.im ⁻¹' Ioi 0 := rfl
  rw [h, Complex.closure_preimage_im, closure_Ioi]; exact hz

theorem touch (hI : I.marked) (ht : TipRead I) (hr : Rn p I r) (hl : ∀ t > 0, radialTip r.W t ≠ cis (r.W 0)) (hx : x ∈ Ioo 0 I.modulus)
    (hA : RefLine I x r A) : Touch (ext A) := by
  have g := line_graph hx.1 hA
  have hgen := hr.run.gen
  obtain ⟨τ, Pt, hP⟩ := RefLine.path hA
  obtain ⟨θ, t1, t2, t3, -, t5⟩ := Taf.line_time hP
  obtain ⟨J, N, hR⟩ := exists_rdr hI ht hgen hr.cont hr.exp hx.2 hx.1 hP
  have hF : ∀ t ∈ Icc (0:ℝ) 1, ext A t = Pt (θ t) := fun t h => by rw [Graph.ext_mid h, t5 t h]; rfl
  have hsh : ∀ s, N23_1Fin.AllGen (r.rest s).W := fun s => N28_1Fin.allGen_shift hgen s
  have hζc : ∀ s, Continuous (radialCoverTip (r.rest s).W) := fun s => N23_1Fin.continuous_coverTip (hsh s)
  have hζi : ∀ s v, 0 ≤ (radialCoverTip (r.rest s).W v).im := fun s v => N23_1Fin.radialCoverTip_im_nonneg' hgen s v
  -- the point of the path from the time `s`
  have hstep : ∀ s : ℝ≥0, ∀ t ∈ Icc (0:ℝ) 1, s ≤ θ t →
      radialCoverInv r.W s (radialCoverTip (r.rest s).W (θ t - s)) ∈ N ∧ J (radialCoverInv r.W s (radialCoverTip (r.rest s).W (θ t - s))) = ext A t :=
    fun s t h hs => by
      rw [← tip_step hgen, add_tsub_cancel_of_le hs, hF t h]; exact hR.read _ (t3 t)
  constructor
  · intro m v t hv hvt ht1 e
    have hf := (N79_1RulBas.lift_line g m).1
    obtain ⟨c, hvc, hct⟩ := exists_between hvt
    have hcI : c ∈ Icc (0:ℝ) 1 := ⟨(hv.trans hvc).le, (hct.trans ht1).le⟩
    have htI : t ∈ Icc (0:ℝ) 1 := ⟨(hv.trans hvt).le, ht1.le⟩
    set s := θ c with hs
    have hst : s < θ t := t2 hcI htI hct
    set ζ : ℝ → ℂ := fun u => radialCoverTip (r.rest s).W (θ u - s) with hζ
    have hζc' : Continuous ζ := (hζc s).comp (t1.sub continuous_const)
    have h1 := away hf (Ioo_mem_nhds hv hvc)
    rw [show (deck m ∘ ext A) v = ext A t from e.symm, isOpen_Ioo.interior_eq] at h1
    obtain ⟨hN, hJ⟩ := hstep s t htI hst.le
    have hspec := radialCoverInv_spec hgen.cont (hgen.gen0 s)
    have hmaps : MapsTo (radialCoverInv r.W s) {z | 0 ≤ z.im} {z | 0 ≤ z.im} := hspec.2.2.1
    have hφ : ContinuousOn (radialCoverInv r.W s) {z | 0 ≤ z.im} := hspec.1
    -- a neighbourhood of the point where everything is near the contact
    have h2 : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] ζ t, radialCoverInv r.W s z ∈ N := by
      have k1 : Tendsto (radialCoverInv r.W s) (𝓝[{z : ℂ | 0 ≤ z.im}] ζ t) (𝓝[{z : ℂ | 0 ≤ z.im}] (radialCoverInv r.W s (ζ t))) :=
        tendsto_nhdsWithin_iff.2 ⟨hφ _ (hζi s _), eventually_nhdsWithin_of_forall fun z hz => hmaps hz⟩
      refine k1.eventually ?_
      have k2 := hR.near _ (t3 t)
      have k3 : radialCoverTip r.W (θ t) = radialCoverInv r.W s (ζ t) := by
        rw [hζ, ← tip_step hgen, add_tsub_cancel_of_le hst.le]
      rwa [k3] at k2
    have h3 : ContinuousWithinAt (fun z => J (radialCoverInv r.W s z)) {z : ℂ | 0 ≤ z.im} (ζ t) :=
      (hR.cont _ hN).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hφ _ (hζi s _), h2⟩)
    have h4 : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] ζ t, J (radialCoverInv r.W s z) ∈ ((deck m ∘ ext A) '' (Ioo 0 c)ᶜ)ᶜ := by
      refine h3.eventually_mem ?_
      show _ ∈ 𝓝 (J (radialCoverInv r.W s (ζ t)))
      rw [hJ]; exact h1
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (h2.and h4)
    set B : Set ℂ := ball (ζ t) δ ∩ {z | 0 < z.im} with hB
    have hBs : B ⊆ ball (ζ t) δ ∩ {z | 0 ≤ z.im} := inter_subset_inter_right _ fun z hz => (show 0 < z.im from hz).le
    have hcon : ContinuousOn (fun z => J (radialCoverInv r.W s z)) (ball (ζ t) δ ∩ {z | 0 ≤ z.im}) :=
      hR.cont.comp (hφ.mono inter_subset_right) fun z hz => (hsub hz).1
    have hBc : Convex ℝ B := (convex_ball _ _).inter ((convex_Ioi (0:ℝ)).linear_preimage Complex.imLm)
    refine ⟨(fun z => J (radialCoverInv r.W s z)) '' B, hBc.isPreconnected.image _ (hcon.mono hBs), ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ ⟨w, hw⟩
      by_cases hwc : w ∈ Ioo 0 c
      · have hwI : w ∈ Icc (0:ℝ) 1 := ⟨hwc.1.le, hwc.2.le.trans hcI.2⟩
        refine no_past hI ht hgen hR hz.2 (hsub (hBs hz)).1 (t2 hwI hcI hwc.2).le (t3 w) m ?_
        rw [← hF w hwI]; exact hw.symm
      · exact (hsub (hBs hz)).2 ⟨w, hwc, hw⟩
    · have h5 : ∀ᶠ u in 𝓝 t, ζ u ∈ ball (ζ t) δ := hζc'.continuousAt.eventually_mem (ball_mem_nhds _ hδ)
      filter_upwards [h5, Ioo_mem_nhds hct ht1] with u hu hu1
      have huI : u ∈ Icc (0:ℝ) 1 := ⟨hcI.1.trans hu1.1.le, hu1.2.le⟩
      have h6 : ζ u ∈ closure B := mem_closure_half (hζi s _) hu
      rw [← (hstep s u huI (t2 hcI huI hu1.1).le).2]
      exact ((hcon (ζ u) ⟨hu, hζi s _⟩).mono hBs).mem_closure_image h6
  · intro m hm a b ha hab hb
    have haI : a ∈ Icc (0:ℝ) 1 := ⟨ha.le, (hab.trans hb).le⟩
    have hbI : b ∈ Icc (0:ℝ) 1 := ⟨(ha.trans hab).le, hb.le⟩
    set s := θ a with hs
    have hsb : s < θ b := t2 haI hbI hab
    obtain ⟨u, ⟨hu0, hu1⟩, hu⟩ := N80_3Fin.Fol.tip_inside (hsh s) (tsub_pos_of_lt hsb)
    obtain ⟨t, htab, hθ⟩ : s + u ∈ θ '' Ioo a b :=
      intermediate_value_Ioo hab.le t1.continuousOn ⟨lt_add_of_pos_right _ hu0, by rw [add_comm]; exact lt_tsub_iff_right.1 hu1⟩
    have htI : t ∈ Icc (0:ℝ) 1 := ⟨haI.1.trans htab.1.le, htab.2.le.trans hbI.2⟩
    have hst : s ≤ θ t := by rw [hθ]; exact le_self_add
    obtain ⟨hN, hJ⟩ := hstep s t htI hst
    have e1 : θ t - s = u := by rw [hθ, add_tsub_cancel_left]
    rw [e1] at hN hJ
    have hpos : 0 < (radialCoverTip (r.rest s).W u).im := by
      refine (hζi s u).lt_of_ne fun h => ?_
      have k1 := N23_1.radialCoverTip_exp (hsh s).cont ((hsh s).gen0 u)
      rw [← k1, Complex.norm_exp] at hu
      have : (Complex.I * radialCoverTip (r.rest s).W u).re = 0 := by simp [← h]
      rw [this, Real.exp_zero] at hu
      exact lt_irrefl _ hu
    refine ⟨t, htab, fun v hv e => ?_⟩
    have hvI : v ∈ Icc (0:ℝ) 1 := ⟨hv.1, hv.2.trans haI.2⟩
    refine no_past hI ht hgen hR hpos hN (t2.monotoneOn hvI haI hv.2) (t3 v) m ?_
    rw [hJ, ← hF v hvI]; exact e
  · intro m hm t htt e
    have htI : t ∈ Icc (0:ℝ) 1 := ⟨htt.1.le, htt.2.le⟩
    rw [g.ext_zero, deck_eq] at e
    have e2 := e
    rw [Graph.ext_mid htI] at e2
    refine N79_1FedMis.no_return (k := m) hI ht hr hl hA htt ⟨value (A.run t), ?_, ?_⟩ ?_
    · show (value (A.run t)).re = 0
      rw [e2]; simp
    · have := g.pt_ext htI
      rwa [Graph.ext_mid htI] at this
    · unfold hgtA; rw [e2]; simp [fullTurn]; ring

/-- **`LiftOrder`.** -/
theorem liftOrder : N79_1FedRtd.LiftOrder := by
  intro p I hp hI hs ht x hx L hL
  filter_upwards [N79_1FedMis.launch_ae hp hI hs ht hL, ae_rn hp hI hs ht hL] with y hy hR A hA h _ t t' k h0 h1 h2 _ _
  have T := touch hI ht hR hy hx hA
  have g := line_graph hx.1 hA
  have ev : ∀ᶠ u in 𝓝[>] t, u ∈ Ioo t 1 := Ioo_mem_nhdsGT h2
  have hv : ∀ u ∈ Ioo t 1, value (A.run u) = ext A u := fun u hu => (Graph.ext_mid ⟨((h0.trans h1).trans hu.1).le, hu.2.le⟩).symm
  refine ⟨fun hk => ev.mono fun u hu => ?_, fun hk => ev.mono fun u hu => ?_⟩
  · rw [hv u hu]; exact (copy_order g T (m := -k) (by omega)).1 (by omega) u hu.2
  · rw [hv u hu]; exact (copy_order g T (m := -k) (by omega)).2 (by omega) u hu.2

end IGBlueprint.Lib.N79_1FedLor
