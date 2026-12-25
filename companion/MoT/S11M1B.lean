import MoT.S11M1A
import MoT.S10Sh
import MoT.S03A2F
import MoT.S10Sg

/-!
# 11.M1, part B: one path and one field

`SlitGood γ W s h`: the reverse hull of `W` at time `s` is simple (also for `-W`), and the lengths of `h` on the two sides are equal up
to time `s`. `add_landing`: a function of the landing point `F_{0,s}(z)` which is continuous on `ℍ` may be added to `h`.
`force_left`: the force point which is not swallowed lies to the left of `a_t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open QuantumZipper (revMap revHull revMapBdry zeroMinus zeroPlus IsSimpleCurveHull Hbar)
open QuantumZipper.Blueprint (IsCaratheodoryRevExt)
open MoT.Anc (FlatEdge onLine edgeSeq edgeSeq_half)
open scoped NNReal ENNReal

local notation "ℍu" => QuantumZipper.H

namespace MoT.S11M1

/-- What Lemma 10.1 gives for one driver `W` and one field `h`, up to the time `s`. -/
structure SlitGood (γ : ℝ) (W : ℝ → ℝ) (s : ℝ) (h : HField) : Prop where
  hull : IsSimpleCurveHull (revHull W s)
  hullN : IsSimpleCurveHull (revHull (-W) s)
  len : ∀ t ∈ Icc 0 s, qLen γ h (Icc (zeroMinus W t) 0) = qLen γ h (Icc 0 (zeroPlus W t)) ∧
    qLen γ h (Icc (zeroMinus W t) 0) < ⊤ ∧ (0 < t → 0 < qLen γ h (Icc (zeroMinus W t) 0))

variable {γ s : ℝ} {W : ℝ → ℝ} {h : HField}

theorem plus_mono (hW : Continuous W) (hW0 : W 0 = 0) (hs : 0 < s) (hK : IsSimpleCurveHull (revHull (-W) s)) :
    StrictMonoOn (zeroPlus W) (Icc 0 s) ∧ ContinuousOn (zeroPlus W) (Icc 0 s) := by
  have hN : Continuous (-W) := hW.neg
  have hN0 : (-W) 0 = 0 := by simp [hW0]
  have e : ∀ t ∈ Icc 0 s, zeroPlus W t = -zeroMinus (-W) t := fun t ht =>
    QuantumZipper.Thm18Asm.G4Core.zeroPlus_eq_neg_zeroMinus_neg hW ht.1
  have h1 := QuantumZipper.B5.strictAntiOn_zeroMinus hN hN0 hs hK
  have h2 := QuantumZipper.B5.continuousOn_zeroMinus_Icc hN hN0 hs hK
  exact ⟨fun x hx y hy hxy => by rw [e x hx, e y hy]; exact neg_lt_neg (h1 hx hy hxy), h2.neg.congr e⟩

/-- The existence of the limit follows from the positive length. -/
theorem SlitGood.lim (hg : SlitGood γ W s h) (hs : 0 < s) :
    QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ h) (qLen γ h) := by
  have hp := (hg.len s ⟨hs.le, le_rfl⟩).2.2 hs
  by_cases he : ∃ ν, QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ h) ν
  · obtain ⟨ν, hν⟩ := he
    rw [S10.qLen_eq hν]; exact hν
  · have : qLen γ h = 0 := dite_eq_right he
    rw [this] at hp; simp at hp

/-- **Adding a function of the landing point.** -/
theorem add_landing (hW : Continuous W) (hW0 : W 0 = 0) (hs : 0 < s) (hg : SlitGood γ W s h) {w : ℂ → ℝ}
    (hw : ContinuousOn w ℍu) (hx : -1 < zeroMinus W s) {t : ℝ} (ht : 0 < t) (hts : t < s) :
    qLenOn γ {-1, 0}ᶜ (h + regular hWin fun z => w (revMap W s z)) (Icc (zeroMinus W t) 0) =
      qLenOn γ {-1, 0}ᶜ (h + regular hWin fun z => w (revMap W s z)) (Icc 0 (zeroPlus W t)) := by
  have hsm : s ∈ Icc 0 s := ⟨hs.le, le_rfl⟩
  have htm : t ∈ Icc 0 s := ⟨ht.le, hts.le⟩
  have am := QuantumZipper.B5.strictAntiOn_zeroMinus hW hW0 hs hg.hull
  have ac := QuantumZipper.B5.continuousOn_zeroMinus_Icc hW hW0 hs hg.hull
  have a0 := QuantumZipper.B5.zeroMinus_zero_time hW hW0
  have b0 := QuantumZipper.F2.zeroPlus_zero_time hW hW0
  obtain ⟨bm, bc⟩ := plus_mono hW hW0 hs hg.hullN
  obtain ⟨F, hF⟩ := QuantumZipper.CaraR.revMapCaratheodory W hW hW0 s hs hg.hull
  have hmem : ∀ x : ℝ, zeroMinus W s < x → x < zeroPlus W s → F x ∈ ℍu := fun x h1 h2 => by
    have hb : F x ∈ Hbar := by
      have hd : (x : ℂ) ∈ closure ℍu := by
        rw [show (ℍu : Set ℂ) = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im]; simp
      have hsub : F '' closure ℍu ⊆ closure (F '' ℍu) := by
        have hc : closure ℍu ⊆ Hbar := by
          rw [show (ℍu : Set ℂ) = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im]; exact fun z hz => hz
        exact (hF.2.1.mono hc).image_closure
      have h3 := hsub ⟨x, hd, rfl⟩
      have h4 : F '' ℍu ⊆ ℍu := by
        rintro _ ⟨z, hz, rfl⟩
        rw [hF.1 hz]; exact (S10.slit_conf hW hs.le).2.2 hz
      have h5 := closure_mono h4 h3
      rw [show (ℍu : Set ℂ) = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im] at h5
      exact h5
    have h6 : (F x).im ≠ 0 := fun h => by
      rcases (hF.2.2.2.2.2.1 x).1 h with h | h
      · exact absurd h (not_le.2 h1)
      · exact absurd h (not_le.2 h2)
    exact lt_of_le_of_ne hb (Ne.symm h6)
  -- the open set off the launch
  set O : Set ℝ := Ioo (zeroMinus W s) (zeroPlus W s) ∩ {0}ᶜ with hO
  have hOo : IsOpen O := isOpen_Ioo.inter isOpen_compl_singleton
  have hflat : FlatEdge hWin O := ⟨hOo, fun x _ => ⟨1, one_pos, inter_comm _ _⟩⟩
  have hu : ContinuousOn (fun z => w (F z)) (points hWin ∪ (S03A2.edgeS γ).e '' O) := by
    have hsub : points hWin ∪ (S03A2.edgeS γ).e '' O ⊆ Hbar := by
      rintro z (hz | ⟨x, -, rfl⟩)
      · exact le_of_lt (show 0 < z.im from hz)
      · exact QuantumZipper.Thm14WeldingData.hbar_ofReal _
    refine hw.comp (hF.2.1.mono hsub) ?_
    rintro z (hz | ⟨x, hx, rfl⟩)
    · rw [hF.1 hz]; exact (S10.slit_conf hW hs.le).2.2 hz
    · exact hmem x hx.1.1 hx.1.2
  have he : regular hWin (fun z => w (revMap W s z)) = regular hWin fun z => w (F z) := by
    refine Lib.N25_2.fld_ext fun φ => ?_
    have c1 : ContinuousOn (fun z => w (F z)) (points hWin) := hu.mono subset_union_left
    have c2 : ContinuousOn (fun z => w (revMap W s z)) (points hWin) := c1.congr fun z hz => by simp only [hF.1 hz]
    rw [S03A2.reg_apply c1, S03A2.reg_apply c2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show w (revMap W s z) * φ z = w (F z) * φ z
    by_cases hz : z ∈ ℍu
    · rw [hF.1 hz]
    · have h0 : φ z = 0 := φ.zero_on_compl hz
      rw [h0, mul_zero, mul_zero]
  rw [he]
  set u : ℂ → ℝ := fun z => w (F z) with hudef
  set ν := qLen γ h with hν
  have hν0 : ν {0} = 0 := by simpa using (hg.lim hs).1
  -- the limit on `O`
  have l1 : S03A2.Vg O (lenSeq γ h) (ν.restrict O) := S03A2.Vg.restrict (hg.lim hs) hOo inter_subset_right
  have l2 : S03A2.Vg O (lenSeq γ (h + regular hWin u))
      ((ν.restrict O).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x))) := by
    have r1 := S03A2.edge_rep γ h O
    have r2 := S03A2.edge_rep γ (h + regular hWin u) O
    rw [edgeSeq_half] at r1 r2
    exact S03A2.Rep.weyl (S03A2.edgeS_fits γ hflat) hu r1 r2 l1
  by_cases hex : ∃ ν', QuantumZipper.IsVagueLimitOnR {-1, 0}ᶜ (lenSeq γ (h + regular hWin u)) ν'
  swap
  · have : qLenOn γ {-1, 0}ᶜ (h + regular hWin u) = 0 := dite_eq_right hex
    rw [this]; simp
  have hlim : QuantumZipper.IsVagueLimitOnR {-1, 0}ᶜ (lenSeq γ (h + regular hWin u))
      (qLenOn γ {-1, 0}ᶜ (h + regular hWin u)) := by
    have : qLenOn γ {-1, 0}ᶜ (h + regular hWin u) = hex.choose := dite_eq_left hex
    rw [this]; exact hex.choose_spec
  set ν' := qLenOn γ {-1, 0}ᶜ (h + regular hWin u) with hν'
  have hO1 : O ⊆ ({-1, 0} : Set ℝ)ᶜ := fun x hx' => by
    have h1 := hx'.1.1
    have h2 : x ≠ 0 := hx'.2
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun h => by rw [h] at h1; linarith, h2⟩
  have l3 : ν'.restrict O = (ν.restrict O).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x)) :=
    (S03A2.Vg.restrict hlim hOo hO1).unique hOo l2
  have hν'0 : ν' {0} = 0 := measure_mono_null (by simp) hlim.1
  have bs : zeroPlus W t < zeroPlus W s := bm htm hsm hts
  have as : zeroMinus W s < zeroMinus W t := am htm hsm hts
  have at0 : zeroMinus W t < 0 := by simpa [a0] using am ⟨le_rfl, hs.le⟩ htm ht
  have bt0 : 0 < zeroPlus W t := by simpa [b0] using bm ⟨le_rfl, hs.le⟩ htm ht
  have key : ∀ I : Set ℝ, MeasurableSet I → I ⊆ Ioo (zeroMinus W s) (zeroPlus W s) →
      ν' I = ∫⁻ x in I, ENNReal.ofReal (Real.exp (γ / 2 * u x)) ∂ν := fun I hI hIs => by
    have hm : MeasurableSet (I ∩ {0}ᶜ) := hI.inter (measurableSet_singleton 0).compl
    have hs' : I ∩ {0}ᶜ ⊆ O := inter_subset_inter_left _ hIs
    have e0 : ∀ μ : Measure ℝ, μ {0} = 0 → (I ∩ {0}ᶜ : Set ℝ) =ᵐ[μ] I := fun μ hμ => by
      have : ∀ᵐ x ∂μ, x ≠ 0 := by rw [ae_iff]; simpa using hμ
      filter_upwards [this] with x hx'
      exact propext ⟨fun h => h.1, fun h => ⟨h, hx'⟩⟩
    rw [← measure_congr (e0 ν' hν'0), ← setLIntegral_congr (e0 ν hν0), ← Measure.restrict_eq_self ν' hs', l3,
      withDensity_apply _ hm, Measure.restrict_restrict hm, inter_eq_left.2 hs']
  rw [key _ measurableSet_Icc (Icc_subset_Ioo as (bt0.trans bs)), key _ measurableSet_Icc (Icc_subset_Ioo (as.trans at0) bs)]
  -- the common value at the two accesses
  have hv : ContinuousOn (fun r => ENNReal.ofReal (Real.exp (γ / 2 * u (zeroPlus W r)))) (Ioo 0 s) := by
    refine ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_))
    refine hu.comp (Complex.continuous_ofReal.comp_continuousOn (bc.mono Ioo_subset_Icc_self)) fun r hr => Or.inr ?_
    have hrm : r ∈ Icc 0 s := ⟨hr.1.le, hr.2.le⟩
    have h1 : 0 < zeroPlus W r := by simpa [b0] using bm ⟨le_rfl, hs.le⟩ hrm hr.1
    exact mem_image_of_mem _ ⟨⟨(as.trans at0).trans h1, bm hrm hsm hr.2⟩, h1.ne'⟩
  have hG : Measurable ((Ioo 0 s).indicator fun r => ENNReal.ofReal (Real.exp (γ / 2 * u (zeroPlus W r)))) := by
    classical
    have h1 := hv.measurable_piecewise (g := fun _ => (0 : ℝ≥0∞)) continuousOn_const measurableSet_Ioo
    convert h1 using 1
    funext r
    by_cases hr : r ∈ Ioo 0 s
    · rw [piecewise_eq_of_mem _ _ _ hr, indicator_of_mem hr]
    · rw [piecewise_eq_of_notMem _ _ _ hr, indicator_of_notMem hr]
  have hsub : Icc 0 t ⊆ Icc 0 s := Icc_subset_Icc le_rfl hts.le
  have hin : ∀ r ∈ Ioc 0 t, r ∈ Ioo 0 s := fun r hr => ⟨hr.1, hr.2.trans_lt hts⟩
  refine weigh ht.le (am.mono hsub) (ac.mono hsub) a0 (bm.mono hsub) (bc.mono hsub) b0 hν0
    (fun r hr => (hg.len r (hsub hr)).1) ?_ hG (fun r hr => ?_) fun r hr => ?_
  · rw [← (hg.len t htm).1]; exact (hg.len t htm).2.1
  · rw [indicator_of_mem (hin r hr)]
    have hp := (S10.slit_points hW hW0 hs hg.hull (t := r) ⟨hr.1, hr.2.trans hts.le⟩).2.2.2.1
    rw [QuantumZipper.Thm14WeldingData.revMapBdry_eq_of_car hF, QuantumZipper.Thm14WeldingData.revMapBdry_eq_of_car hF] at hp
    simp only [hudef, hp]
  · rw [indicator_of_mem (hin r hr)]

/-- **The force point is not swallowed**, so it lies to the left of the slit. -/
theorem force_left (hW : Continuous W) (hW0 : W 0 = 0) (hs : 0 < s) (hK : IsSimpleCurveHull (revHull W s)) {Z : ℝ → ℝ}
    (hZc : ContinuousOn Z (Icc 0 s)) {x : ℝ} (hx : x ≤ 0) (hZ : ∀ t ∈ Icc 0 s, Z t ≠ 0 ∧ Z t = x - W t - ∫ r in (0 : ℝ)..t, 2 / Z r) :
    x < zeroMinus W s := by
  obtain ⟨-, b, hb, hS⟩ := QuantumZipper.B5.swallowedSet_eq_Icc_zeroMinus hW hW0 hs hK
  have h1 : x ∉ QuantumZipper.CaraR.swallowedSet W s := QuantumZipper.CaraR.not_mem_swallowedSet_iff.2 ⟨Z, hZc, hZ⟩
  rw [hS] at h1
  by_contra h2
  exact h1 ⟨not_lt.1 h2, hx.trans hb⟩

end MoT.S11M1
