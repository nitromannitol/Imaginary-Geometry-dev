import IGBlueprint.Lib.N72_4FinVieZer
import IGBlueprint.Lib.N56_3FinBank
import IGBlueprint.Lib.N27_4FinPiece
import IGBlueprint.Lib.N53_3FinRlC

/-!
# Node 72.4, the wall seen as a chord: the coordinate of the pocket

`pl W φ = W⁻¹ ∘ φ` for the coordinate `W` of a pocket. `crd_pl`: on a window with a flat side which `φ` maps into the pocket, a field read by `φ` is the field of
the pocket in the coordinate `pl W φ` (`Crd`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N53_3Fin.Rd (RdAt HB HB_pts HB_le hb_mono)
open IGBlueprint.Lib.N27_4Fin (Banked Plate bank_inj)
open IGBlueprint.Lib.N52_1Fin (bank_pull bank_closed ball_inter_half)
open QuantumZipper (Hbar)

/-- The point of the closed half-plane which `W` maps to `φ z`. -/
def pl (W φ : ℂ → ℂ) (z : ℂ) : ℂ := Function.invFunOn W Hbar (φ z)

variable {W φ : ℂ → ℂ} {σ : ℝ → ℂ} {αW α : ℂ → ℝ} {z : ℂ} {S : Set ℂ}

theorem pl_mem (h : φ z ∈ W '' Hbar) : pl W φ z ∈ Hbar := Function.invFunOn_mem h
theorem pl_eq (h : φ z ∈ W '' Hbar) : W (pl W φ z) = φ z := Function.invFunOn_eq h
theorem pl_of (hB : Banked W σ) {w : ℂ} (hw : w ∈ Hbar) (e : W w = φ z) : pl W φ z = w :=
  bank_inj hB (pl_mem ⟨w, hw, e⟩) hw ((pl_eq ⟨w, hw, e⟩).trans e.symm)

theorem up_bar {w : ℂ} (h : w ∈ H) : w ∈ Hbar := le_of_lt (show 0 < w.im from h)

theorem pl_up (hB : Banked W σ) (h : φ z ∈ W '' H) : pl W φ z ∈ H := by
  obtain ⟨w, hw, e⟩ := h
  rw [pl_of hB (up_bar hw) e]; exact hw

theorem pl_cont (hB : Banked W σ) (hc : ContinuousOn φ S) (hS : ∀ z ∈ S, φ z ∈ W '' Hbar) : ContinuousOn (pl W φ) S := fun z hz => by
  refine Tendsto.mono_right ?_ (bank_pull hB (pl_mem (hS z hz)))
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
  · rw [pl_eq (hS z hz)]
    refine Tendsto.congr' ?_ (hc z hz)
    filter_upwards [self_mem_nhdsWithin] with w hw using (pl_eq (hS w hw)).symm
  · filter_upwards [self_mem_nhdsWithin] with w hw using pl_mem (hS w hw)

theorem pl_inj (hi : InjOn φ S) (hS : ∀ z ∈ S, φ z ∈ W '' Hbar) : InjOn (pl W φ) S := fun z hz w hw e =>
  hi hz hw (by rw [← pl_eq (hS z hz), ← pl_eq (hS w hw), e])

theorem pl_diff (hB : Banked W σ) (hd : DifferentiableOn ℂ φ S) (hS : ∀ z ∈ S, φ z ∈ W '' H) : DifferentiableOn ℂ (pl W φ) S := by
  have h5 := (QuantumZipper.CA.differentiableOn_univalentOPH_symm QuantumZipper.isOpen_H hB.hol hB.inj).comp hd hS
  refine h5.congr fun z hz => ?_
  obtain ⟨w, hw, e⟩ := hS z hz
  show pl W φ z = (QuantumZipper.CA.univalentOPH QuantumZipper.isOpen_H hB.hol hB.inj).symm (φ z)
  rw [pl_of hB (up_bar hw) e, ← e]
  exact (QuantumZipper.CA.univalentOPH_symm_apply_apply QuantumZipper.isOpen_H hB.hol hB.inj hw).symm

theorem pl_lift (hB : Banked W σ) (hP : Plate W αW) (ho : IsOpen S) (hd : DifferentiableOn ℂ φ S) (hS : ∀ z ∈ S, φ z ∈ W '' H) (hl : Lift S φ α) :
    Lift S (pl W φ) fun z => α z - αW (pl W φ z) := by
  have hpd := pl_diff hB hd hS
  have hup : MapsTo (pl W φ) S H := fun z hz => pl_up hB (hS z hz)
  refine ⟨hl.1.sub (hP.lift.1.comp hpd.continuousOn hup), fun z hz => ?_⟩
  refine N53_3Fin.Ba.argOf_div (hl.2 z hz) (hP.lift.2 _ (hup hz)) ?_
  have h1 : HasDerivAt (pl W φ) (deriv (pl W φ) z) z := (hpd.differentiableAt (ho.mem_nhds hz)).hasDerivAt
  have h2 : HasDerivAt W (deriv W (pl W φ z)) (pl W φ z) := (hB.hol.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hup hz))).hasDerivAt
  refine ((h2.comp z h1).congr_of_eventuallyEq ?_).deriv
  filter_upwards [ho.mem_nhds hz] with w hw
  obtain ⟨v, hv, e⟩ := hS w hw
  exact (pl_eq ⟨v, up_bar hv, e⟩).symm

/-- **A connected set which avoids the rim stays in the pocket.** -/
theorem in_pocket (hB : Banked W σ) {M : Set ℂ} (hM : IsPreconnected M) (ha : ∀ w ∈ M, w ∉ range σ) (hn : (M ∩ W '' Hbar).Nonempty) : M ⊆ W '' H := by
  have hbd : ∀ w ∈ M, w ∈ W '' Hbar → w ∈ W '' H := by
    rintro _ hw ⟨z, hz, rfl⟩
    by_cases hz' : z ∈ H
    · exact ⟨z, hz', rfl⟩
    · rw [ball_inter_half hz hz'] at hw
      exact absurd (hB.bd z.re) (ha _ hw)
  obtain ⟨w, hw, hw'⟩ := hn
  refine hM.subset_left_of_subset_union (N3_2.open_upper_image hB.hol hB.inj) (bank_closed hB).isOpen_compl ?_ (fun w hw => ?_) ⟨w, hw, hbd _ hw hw'⟩
  · exact disjoint_compl_right.mono_left (image_mono fun z hz => up_bar hz)
  · by_cases h : w ∈ W '' Hbar
    · exact Or.inl (hbd w hw h)
    · exact Or.inr h

/-- Dropping a distribution which is zero where the window goes. -/
theorem pull_drop {V : Window} {F : ℂ → ℂ} {g : ℂ → ℝ} (hd : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hm : MapsTo F (points V) (points hWin)) (hg : ContinuousOn g (points V)) {O : Set ℂ} (hO : MapsTo F (points V) O) {G T : HField}
    (hT : ∀ φ : HTest, tsupport φ ⊆ O → T φ = 0) (c : ℝ) :
    pullAdd V F g (shift (G + T) c) = pullAdd V F g (shift G c) := by
  refine N25_2Pin.fld_ext fun φ => ?_
  obtain ⟨ψ, hψ, hsup⟩ := N21_2Fin.exists_push hd hi hm φ
  have h0 : T ψ = 0 := hT ψ fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hsup hy
    exact hO (φ.tsupport_subset hz)
  rw [hψ.apply hd hi hm hg, hψ.apply hd hi hm hg, N25_2Pin.shift_apply, N25_2Pin.shift_apply]
  show G ψ + T ψ + _ + _ = _
  rw [h0, add_zero]

theorem crd_pl {k b x r ε : ℝ} (hk : 0 < chi k) {V : Window} {J : Set ℝ} {O : Set ℂ} {G T : HField} {c : ℝ} {f : Fld (hb x r)}
    (hfl : Flt V J) (hV : points V ⊆ points (hb x r)) (hJ : J ⊆ Ioo (x-ε) (x+ε)) (hεr : ε ≤ r)
    (hc : ContinuousOn φ (hbc x r)) (hi : InjOn φ (hbc x r)) (hd : DifferentiableOn ℂ φ (points (hb x r))) (hm : MapsTo φ (hbc x r) H)
    (hl : Lift (points (hb x r)) φ α) (hf : f = coordField (hb x r) φ α (chi k) (shift G c)) (hB : Banked W σ) (hP : Plate W αW)
    (hT : ∀ φ : HTest, tsupport φ ⊆ O → T φ = 0) (hO : MapsTo φ (points V) O) (hin : ∀ z ∈ points V, φ z ∈ W '' H)
    (hre : ∀ y ∈ J, ∃ ξ : ℝ, ξ < 0 ∧ W ξ = φ y) (hmo : ∀ y ∈ J, ∀ y' ∈ J, y < y' → ∀ ξ ξ' : ℝ, W ξ = φ y → W ξ' = φ y' → ξ < ξ')
    (hF : boundaryValue (coordField hWin W αW (chi k) (shift (G + T) c)) (Iio 0) b) (hbv : boundaryValue (restrictField (HB x ε) f) (Ioo (x-ε) (x+ε)) b) :
    Crd k J (restrictField V f) (pl W φ) (fun z => α z - αW (pl W φ z)) (coordField hWin W αW (chi k) (shift (G + T) c)) := by
  have hJb : ∀ y ∈ J, (y : ℂ) ∈ hbc x r := fun y hy => by
    have h1 := hJ hy
    refine ⟨(Complex.ofReal_im y).ge, ?_⟩
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [h1.1, h1.2]
  have hdJ : dJ V J ⊆ hbc x r := union_subset (hV.trans hb_sub) (by rintro _ ⟨y, hy, rfl⟩; exact hJb y hy)
  have hbar : ∀ ξ : ℝ, (ξ : ℂ) ∈ Hbar := fun ξ => (Complex.ofReal_im ξ).ge
  have hin' : ∀ z ∈ dJ V J, φ z ∈ W '' Hbar := by
    rintro z (hz | ⟨y, hy, rfl⟩)
    · obtain ⟨w, hw, e⟩ := hin z hz; exact ⟨w, up_bar hw, e⟩
    · obtain ⟨ξ, -, e⟩ := hre y hy; exact ⟨ξ, hbar ξ, e⟩
  have hval : ∀ y ∈ J, ∃ ξ : ℝ, ξ < 0 ∧ W ξ = φ y ∧ pl W φ y = ξ := fun y hy => by
    obtain ⟨ξ, h0, e⟩ := hre y hy; exact ⟨ξ, h0, e, pl_of hB (hbar ξ) e⟩
  have hdV := hd.mono hV
  have hiV := hi.mono (hV.trans hb_sub)
  have hmV : MapsTo φ (points V) (points hWin) := fun z hz => hm (hb_sub (hV hz))
  have hpc := pl_cont hB (hc.mono hdJ) hin'
  have hpi := pl_inj (hi.mono hdJ) hin'
  have hpd := pl_diff hB hdV hin
  have hpm : MapsTo (pl W φ) (points V) H := fun z hz => pl_up hB (hin z hz)
  have hpl := pl_lift hB hP V.isOpen hdV hin (hl.1.mono hV |> fun h => ⟨h, fun z hz => hl.2 z (hV hz)⟩)
  have hfield : restrictField V f = coordField V (pl W φ) (fun z => α z - αW (pl W φ z)) (chi k) (coordField hWin W αW (chi k) (shift (G + T) c)) := by
    have c1 : ContinuousOn (fun z => -chi k * αW z) (points hWin) := continuousOn_const.mul hP.lift.1
    have c2 : ContinuousOn (fun z => -chi k * (α z - αW (pl W φ z))) (points V) := continuousOn_const.mul hpl.1
    have e1 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := V) hP.hol hP.inj hP.up c1 hpd (hpi.mono subset_union_left) hpm c2 (shift (G + T) c)
    refine Eq.trans ?_ e1.symm
    have c3 : ContinuousOn (fun z => -chi k * α z) (points (hb x r)) := continuousOn_const.mul hl.1
    rw [hf]
    refine (N21_2.restrictField_pullAdd (U := hWin) hV hd (hi.mono hb_sub) (fun z hz => hm (hb_sub hz)) c3 (shift G c)).trans ?_
    rw [← pull_drop hdV hiV hmV (c3.mono hV) hO hT c]
    refine N4_6FieldRead.pullAdd_congr_on _ (fun z hz => ?_) fun z hz => ?_
    · exact (pl_eq (hin' z (Or.inl hz))).symm
    · show _ = -chi k * _ + -chi k * _; ring
  refine ⟨hfl, hpc, hpi, hpd, hpm, fun y hy => ?_, fun y hy y' hy' hyy => ?_, hpl, fun y hy => ?_, hfield⟩
  · obtain ⟨ξ, -, -, e⟩ := hval y hy; rw [e]; exact Complex.ofReal_im ξ
  · obtain ⟨ξ, -, e1, e⟩ := hval y hy
    obtain ⟨ξ', -, e1', e'⟩ := hval y' hy'
    show (pl W φ y).re < (pl W φ y').re
    rw [e, e']; exact hmo y hy y' hy' hyy ξ ξ' e1 e1'
  · -- a half disc at `y`
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.mem_nhdsWithin_iff.1 (hfl.nbd y hy)
    have h2 := hJ hy
    set δ := min δ₁ (min (y - (x-ε)) (x+ε-y)) with hδd
    have hδ : 0 < δ := lt_min hδ₁ (lt_min (by linarith [h2.1]) (by linarith [h2.2]))
    have a1 : δ ≤ y - (x-ε) := (min_le_right _ _).trans (min_le_left _ _)
    have a2 : δ ≤ x+ε-y := (min_le_right _ _).trans (min_le_right _ _)
    have h3 : hbc y δ ⊆ dJ V J := fun z hz => h1 ⟨by rw [mem_ball, dist_eq_norm]; exact hz.2.trans_le (min_le_left _ _), hz.1⟩
    have h4 : points (hb y δ) ⊆ points V := fun z hz => by
      rcases h3 (hb_sub hz) with h | ⟨t, -, rfl⟩
      · exact h
      · exact absurd (mem_hb.1 hz).1 (by simp)
    have h5 : ∀ t ∈ Ioo (y-δ) (y+δ), t ∈ J := fun t ht => by
      have h6 : (t : ℂ) ∈ hbc y δ := ⟨(Complex.ofReal_im t).ge, by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [ht.1, ht.2]⟩
      rcases h3 h6 with h | ⟨t', ht', e⟩
      · exact absurd (hfl.up h) (by show ¬ 0 < (t : ℂ).im; simp)
      · rwa [← Complex.ofReal_injective e]
    obtain ⟨ξ, hξ, -, e⟩ := hval y hy
    have h7 : HB y δ ≤ V := fun z hz => h4 (by rw [hb_eq]; exact hz)
    have h8 : HB y δ ≤ HB x ε := HB_le fun z hz => by
      refine ⟨?_, hz.2⟩
      have h9 := hz.1
      rw [mem_ball, dist_eq_norm] at h9 ⊢
      calc ‖z - x‖ ≤ ‖z - y‖ + ‖(y : ℂ) - x‖ := by simpa using norm_add_le (z - y) ((y : ℂ) - x)
        _ < δ + |y - x| := by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; linarith
        _ ≤ ε := by rcases abs_cases (y - x) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
    have hz := zero_of hk hδ (hpc.mono h3) (hpd.mono h4) (hpi.mono (h4.trans subset_union_left)) (fun z hz => hpm (h4 hz))
      (fun t ht => by obtain ⟨ξ, -, -, e⟩ := hval t (h5 t ht); rw [e]; exact Complex.ofReal_im ξ) ⟨hpl.1.mono h4, fun z hz => hpl.2 z (h4 hz)⟩ isOpen_Iio hF
      (by rw [e]; simpa using hξ) hδ le_rfl (by
        have h9 : coordField (HB y δ) (pl W φ) (fun z => α z - αW (pl W φ z)) (chi k) (coordField hWin W αW (chi k) (shift (G + T) c)) =
            restrictField (HB y δ) (restrictField (HB x ε) f) := by
          have h10 : HB x ε ≤ hb x r := by rw [hb_eq]; exact HB_le (hb_mono hεr)
          rw [N30_4FinOwL.restrict_restrict h8 h10, ← N30_4FinOwL.restrict_restrict h7 hV, hfield]
          exact (N21_2.restrictField_pullAdd (U := hWin) h7 hpd (hpi.mono subset_union_left) hpm (show ContinuousOn (fun z => -chi k * (α z - αW (pl W φ z))) (points V) from continuousOn_const.mul hpl.1) _).symm
        rw [h9]
        exact N62_8Fin.bv_restrict h8 (HB_pts y δ) hbv (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) fun t ht => ht)
    refine hz.mono_left ?_
    refine nhdsWithin_le_iff.2 ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (y : ℂ) hδ)] with z h1 h2
    exact mem_hb.2 ⟨hfl.up h1, by rwa [mem_ball, dist_eq_norm] at h2⟩

end IGBlueprint.Lib.N72_4Fin.Mg
