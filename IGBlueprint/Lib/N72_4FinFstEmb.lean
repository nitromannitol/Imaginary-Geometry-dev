import IGBlueprint.Lib.N72_4FinViePul
import IGBlueprint.Lib.N72_4FinVieLoc

/-!
# Node 72.4, part 5: the coordinate of an embedded chart

`crd_emb`: like `crd_pl`, but for a chart `W` of the closed half-plane which is only an embedding (`Emb`), as the chart of a bounded pocket is; the flat side goes to the left of a point `c₀`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N53_3Fin.Rd (RdAt HB HB_pts HB_le hb_mono)
open QuantumZipper (Hbar)
open QuantumZipper.CA (schwarzReflect)

/-- An embedding of the closed half-plane, conformal inside, with a lift of the argument. -/
structure Emb (W : ℂ → ℂ) (αW : ℂ → ℝ) : Prop where
  hol : DifferentiableOn ℂ W QuantumZipper.H
  up : MapsTo W QuantumZipper.H QuantumZipper.H
  lift : Lift QuantumZipper.H W αW
  inv : ∃ I : ℂ → ℂ, ContinuousOn I (W '' Hbar) ∧ ∀ z ∈ Hbar, I (W z) = z

variable {W φ : ℂ → ℂ} {αW α : ℂ → ℝ} {z : ℂ} {S : Set ℂ}

theorem Emb.injb (hB : Emb W αW) : InjOn W Hbar := by
  obtain ⟨I, -, h⟩ := hB.inv
  intro z hz w hw e
  rw [← h z hz, ← h w hw, e]

theorem Emb.inj (hB : Emb W αW) : InjOn W QuantumZipper.H := hB.injb.mono fun _ hz => up_bar hz

theorem pm_of (hB : Emb W αW) {w : ℂ} (hw : w ∈ Hbar) (e : W w = φ z) : pl W φ z = w :=
  hB.injb (pl_mem ⟨w, hw, e⟩) hw ((pl_eq ⟨w, hw, e⟩).trans e.symm)

theorem pm_up (hB : Emb W αW) (h : φ z ∈ W '' H) : pl W φ z ∈ H := by
  obtain ⟨w, hw, e⟩ := h
  rw [pm_of hB (up_bar hw) e]; exact hw

theorem pm_cont (hB : Emb W αW) (hc : ContinuousOn φ S) (hS : ∀ z ∈ S, φ z ∈ W '' Hbar) : ContinuousOn (pl W φ) S := by
  obtain ⟨I, hI, h⟩ := hB.inv
  refine (hI.comp hc hS).congr fun z hz => ?_
  obtain ⟨w, hw, e⟩ := hS z hz
  show pl W φ z = I (φ z)
  rw [pm_of hB hw e, ← e, h w hw]

theorem pm_inj (hi : InjOn φ S) (hS : ∀ z ∈ S, φ z ∈ W '' Hbar) : InjOn (pl W φ) S := pl_inj hi hS

theorem pm_diff (hB : Emb W αW) (hd : DifferentiableOn ℂ φ S) (hS : ∀ z ∈ S, φ z ∈ W '' H) : DifferentiableOn ℂ (pl W φ) S := by
  have h5 := (QuantumZipper.CA.differentiableOn_univalentOPH_symm QuantumZipper.isOpen_H hB.hol hB.inj).comp hd hS
  refine h5.congr fun z hz => ?_
  obtain ⟨w, hw, e⟩ := hS z hz
  show pl W φ z = (QuantumZipper.CA.univalentOPH QuantumZipper.isOpen_H hB.hol hB.inj).symm (φ z)
  rw [pm_of hB (up_bar hw) e, ← e]
  exact (QuantumZipper.CA.univalentOPH_symm_apply_apply QuantumZipper.isOpen_H hB.hol hB.inj hw).symm

theorem pm_lift (hB : Emb W αW) (ho : IsOpen S) (hd : DifferentiableOn ℂ φ S) (hS : ∀ z ∈ S, φ z ∈ W '' H) (hl : Lift S φ α) :
    Lift S (pl W φ) fun z => α z - αW (pl W φ z) := by
  have hpd := pm_diff hB hd hS
  have hup : MapsTo (pl W φ) S H := fun z hz => pm_up hB (hS z hz)
  refine ⟨hl.1.sub (hB.lift.1.comp hpd.continuousOn hup), fun z hz => ?_⟩
  refine N53_3Fin.Ba.argOf_div (hl.2 z hz) (hB.lift.2 _ (hup hz)) ?_
  have h1 : HasDerivAt (pl W φ) (deriv (pl W φ) z) z := (hpd.differentiableAt (ho.mem_nhds hz)).hasDerivAt
  have h2 : HasDerivAt W (deriv W (pl W φ z)) (pl W φ z) := (hB.hol.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hup hz))).hasDerivAt
  refine ((h2.comp z h1).congr_of_eventuallyEq ?_).deriv
  filter_upwards [ho.mem_nhds hz] with w hw
  obtain ⟨v, hv, e⟩ := hS w hw
  exact (pl_eq ⟨v, up_bar hv, e⟩).symm

/-- **A conformal map of a half disc which is real on the diameter increases there.** -/
theorem mono_flat {Θ : ℂ → ℂ} {x δ : ℝ} (hc : ContinuousOn Θ (hbc x δ)) (hd : DifferentiableOn ℂ Θ (points (hb x δ))) (hi : InjOn Θ (points (hb x δ)))
    (hm : MapsTo Θ (points (hb x δ)) H) (hre : ∀ t ∈ Ioo (x-δ) (x+δ), (Θ t).im = 0) : StrictMonoOn (fun y : ℝ => (Θ y).re) (Ioo (x-δ) (x+δ)) := by
  have hset : points (hb x δ) = QuantumZipper.H ∩ ball (x : ℂ) δ := by
    ext z; rw [mem_hb, mem_inter_iff, mem_ball, dist_eq_norm]; exact Iff.rfl
  have hcl : hbc x δ = Hbar ∩ ball (x : ℂ) δ := by
    ext z; rw [mem_inter_iff, mem_ball, dist_eq_norm]; exact Iff.rfl
  have hbl : ∀ t ∈ Ioo (x-δ) (x+δ), (t : ℂ) ∈ ball (x : ℂ) δ := fun t ht => by
    rw [mem_ball, dist_eq_norm]; exact (real_hbc.2 (abs_Ioo.2 ht)).2
  have hR : InteractingSLE.R16.IsRealBoundaryConformal Θ x δ := by
    refine ⟨hset ▸ hd, hcl ▸ hc, fun z hz h0 => ?_, hset ▸ hm, hset ▸ hi⟩
    have e : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h0)
    rw [e]
    refine hre _ (abs_Ioo.1 (real_hbc.1 ?_))
    rw [← e]; exact ⟨h0.ge, by rwa [mem_ball, dist_eq_norm] at hz⟩
  have hK : ∀ t : ℝ, schwarzReflect Θ t = Θ t := fun t => reflect_up (Complex.ofReal_im t).ge
  have hder : ∀ t ∈ Ioo (x-δ) (x+δ), HasDerivAt (fun y : ℝ => (Θ y).re) (deriv (schwarzReflect Θ) t).re t := fun t ht => by
    have h1 := ((hR.differentiableOn_schwarzReflect.differentiableAt (isOpen_ball.mem_nhds (hbl t ht))).hasDerivAt).real_of_complex
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    show (Θ y).re = (schwarzReflect Θ y).re
    rw [hK]
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun t ht => (hder t ht).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Ioo] at ht
  rw [(hder t ht).deriv]
  exact (hR.deriv_schwarzReflect_pos (hbl t ht)).2

theorem crd_emb {k b x r δ e c₀ : ℝ} (hk : 0 < chi k) {O : Set ℂ} {G T : HField} {c : ℝ} {f : Fld (hb x r)} (hδ : 0 < δ) (hδe : δ ≤ e) (her : e ≤ r)
    (hc : ContinuousOn φ (hbc x r)) (hi : InjOn φ (hbc x r)) (hd : DifferentiableOn ℂ φ (points (hb x r))) (hm : MapsTo φ (hbc x r) H)
    (hl : Lift (points (hb x r)) φ α) (hf : f = coordField (hb x r) φ α (chi k) (shift G c)) (hB : Emb W αW)
    (hT : ∀ φ : HTest, tsupport φ ⊆ O → T φ = 0) (hO : MapsTo φ (points (hb x δ)) O) (hin : ∀ z ∈ points (hb x δ), φ z ∈ W '' H)
    (hre : ∀ y ∈ Ioo (x-δ) (x+δ), ∃ ξ : ℝ, ξ < c₀ ∧ W ξ = φ y)
    (hF : boundaryValue (coordField hWin W αW (chi k) (shift (G + T) c)) (Iio c₀) b) (hbv : boundaryValue (restrictField (HB x e) f) (Ioo (x-e) (x+e)) b) :
    Crd k (Ioo (x-δ) (x+δ)) (restrictField (hb x δ) f) (pl W φ) (fun z => α z - αW (pl W φ z)) (coordField hWin W αW (chi k) (shift (G + T) c)) := by
  have hV : points (hb x δ) ⊆ points (hb x r) := hb_pts_mono (hδe.trans her)
  have hdJ : dJ (hb x δ) (Ioo (x-δ) (x+δ)) ⊆ hbc x δ := union_subset hb_sub (by rintro _ ⟨y, hy, rfl⟩; exact real_hbc.2 (abs_Ioo.2 hy))
  have hdJ' : hbc x δ ⊆ dJ (hb x δ) (Ioo (x-δ) (x+δ)) := fun z hz => by
    rcases hbc_cases hz with h | ⟨y, hy, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨y, hy, h⟩
  have hbr : hbc x δ ⊆ hbc x r := hb_hbc_mono (hδe.trans her)
  have hbar : ∀ ξ : ℝ, (ξ : ℂ) ∈ Hbar := fun ξ => (Complex.ofReal_im ξ).ge
  have hin' : ∀ z ∈ hbc x δ, φ z ∈ W '' Hbar := fun z hz => by
    rcases hbc_cases hz with h | ⟨y, hy, rfl⟩
    · obtain ⟨w, hw, e⟩ := hin z h; exact ⟨w, up_bar hw, e⟩
    · obtain ⟨ξ, -, e⟩ := hre y hy; exact ⟨ξ, hbar ξ, e⟩
  have hval : ∀ y ∈ Ioo (x-δ) (x+δ), ∃ ξ : ℝ, ξ < c₀ ∧ pl W φ y = ξ := fun y hy => by
    obtain ⟨ξ, h0, e⟩ := hre y hy; exact ⟨ξ, h0, pm_of hB (hbar ξ) e⟩
  have hreal : ∀ y ∈ Ioo (x-δ) (x+δ), (pl W φ y).im = 0 := fun y hy => by
    obtain ⟨ξ, -, e⟩ := hval y hy; rw [e]; exact Complex.ofReal_im ξ
  have hdV := hd.mono hV
  have hiV := hi.mono (hV.trans hb_sub)
  have hmV : MapsTo φ (points (hb x δ)) (points hWin) := fun z hz => hm (hb_sub (hV hz))
  have hpc := pm_cont hB (hc.mono hbr) hin'
  have hpi := pl_inj (hi.mono hbr) hin'
  have hpd := pm_diff hB hdV hin
  have hpm : MapsTo (pl W φ) (points (hb x δ)) H := fun z hz => pm_up hB (hin z hz)
  have hpl := pm_lift hB (hb x δ).isOpen hdV hin (hl.1.mono hV |> fun h => ⟨h, fun z hz => hl.2 z (hV hz)⟩)
  have c4 : ContinuousOn (fun z => -chi k * (α z - αW (pl W φ z))) (points (hb x δ)) := continuousOn_const.mul hpl.1
  have hfield : restrictField (hb x δ) f = coordField (hb x δ) (pl W φ) (fun z => α z - αW (pl W φ z)) (chi k) (coordField hWin W αW (chi k) (shift (G + T) c)) := by
    have c1 : ContinuousOn (fun z => -chi k * αW z) (points hWin) := continuousOn_const.mul hB.lift.1
    have e1 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hb x δ) hB.hol hB.inj hB.up c1 hpd (hpi.mono hb_sub) hpm c4 (shift (G + T) c)
    refine Eq.trans ?_ e1.symm
    have c3 : ContinuousOn (fun z => -chi k * α z) (points (hb x r)) := continuousOn_const.mul hl.1
    rw [hf]
    refine (N21_2.restrictField_pullAdd (U := hWin) hV hd (hi.mono hb_sub) (fun z hz => hm (hb_sub hz)) c3 (shift G c)).trans ?_
    rw [← pull_drop hdV hiV hmV (c3.mono hV) hO hT c]
    refine N4_6FieldRead.pullAdd_congr_on _ (fun z hz => ?_) fun z hz => ?_
    · exact (pl_eq (hin' z (hb_sub hz))).symm
    · show _ = -chi k * _ + -chi k * _; ring
  refine ⟨flt_hb hδ, hpc.mono hdJ, hpi.mono hdJ, hpd, hpm, hreal, mono_flat hpc hpd (hpi.mono hb_sub) hpm hreal, hpl, fun y hy => ?_, hfield⟩
  -- a half disc at `y`
  set d := min (y - (x-δ)) (x+δ-y) with hdd
  have hd0 : 0 < d := lt_min (by linarith [hy.1]) (by linarith [hy.2])
  have a1 : d ≤ y - (x-δ) := min_le_left _ _
  have a2 : d ≤ x+δ-y := min_le_right _ _
  have hyx : ‖(y : ℂ) - x‖ + d ≤ δ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rcases abs_cases (y - x) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  have hds : ∀ z : ℂ, ‖z - y‖ < d → ‖z - x‖ < δ := fun z hz => by
    calc ‖z - x‖ ≤ ‖z - y‖ + ‖(y : ℂ) - x‖ := by simpa using norm_add_le (z - y) ((y : ℂ) - x)
      _ < δ := by linarith
  have h3 : hbc y d ⊆ hbc x δ := fun z hz => ⟨hz.1, hds z hz.2⟩
  have h4 : points (hb y d) ⊆ points (hb x δ) := fun z hz => mem_hb.2 ⟨(mem_hb.1 hz).1, hds z (mem_hb.1 hz).2⟩
  have h5 : ∀ t ∈ Ioo (y-d) (y+d), t ∈ Ioo (x-δ) (x+δ) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨ξ, hξ, e2⟩ := hval y hy
  have h7 : HB y d ≤ hb x δ := fun z hz => h4 (by rw [hb_eq]; exact hz)
  have h8 : HB y d ≤ HB x e := HB_le fun z hz => ⟨by
    have h9 := hz.1
    rw [mem_ball, dist_eq_norm] at h9 ⊢
    exact (hds z h9).trans_le hδe, hz.2⟩
  have hz := zero_of hk hd0 (hpc.mono h3) (hpd.mono h4) (hpi.mono (h4.trans hb_sub)) (fun z hz => hpm (h4 hz))
    (fun t ht => hreal t (h5 t ht)) ⟨hpl.1.mono h4, fun z hz => hpl.2 z (h4 hz)⟩ isOpen_Iio hF
    (by rw [e2]; simpa using hξ) hd0 le_rfl (by
      have h9 : coordField (HB y d) (pl W φ) (fun z => α z - αW (pl W φ z)) (chi k) (coordField hWin W αW (chi k) (shift (G + T) c)) =
          restrictField (HB y d) (restrictField (HB x e) f) := by
        have h10 : HB x e ≤ hb x r := by rw [hb_eq]; exact HB_le (hb_mono her)
        rw [N30_4FinOwL.restrict_restrict h8 h10, ← N30_4FinOwL.restrict_restrict h7 hV, hfield]
        exact (N21_2.restrictField_pullAdd (U := hWin) h7 hpd (hpi.mono hb_sub) hpm c4 _).symm
      rw [h9]
      exact N62_8Fin.bv_restrict h8 (HB_pts y d) hbv (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) fun t ht => ht)
  refine hz.mono_left ?_
  refine nhdsWithin_le_iff.2 ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (y : ℂ) hd0)] with z h1 h2
  exact mem_hb.2 ⟨(mem_hb.1 h1).1, by rwa [mem_ball, dist_eq_norm] at h2⟩

end IGBlueprint.Lib.N72_4Fin.Mg
