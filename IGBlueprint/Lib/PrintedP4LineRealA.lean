import IGBlueprint.Boundary
import IGBlueprint.GateLines
import IGBlueprint.Lib.N62_8FinDefs
import IGBlueprint.Lib.N62_8FinStDet
import IGBlueprint.Lib.N62_8FinStBnk
import IGBlueprint.Lib.N62_8FinBkGerm
import IGBlueprint.Lib.N62_8FinBkRead
import IGBlueprint.Lib.N25_6FinRed
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N62_8FinBkMove
import IGBlueprint.Lib.N62_8FinBkEx
import IGBlueprint.Lib.N62_8FinDetRdg
import IGBlueprint.Lib.N59_1FinTrkLat
import IGBlueprint.Lib.N29_7FinArg

/-!
# Heights of the path of a stage in every side chart, at all interior times

At a time `T` after the time of the chart and shortly before the path has left a neighbourhood of the chart point,
the unbounded complementary component of the path up to `T` contains the chart. The zipper map at `T` sends the real
line near one point onto the curve seen by the chart, which gives the value of the field on the chart. The constant is
read at a nearby point of the path in the half-plane, where the heights are known from a later stage.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.P4LineReal

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N62_8Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_4Fin
  IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N59_2Fin
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)

/-- A limit of numbers with given arguments has the limit argument. -/
theorem argOf_lim {X : Type*} {l : Filter X} [l.NeBot] {a : X → ℝ} {f : X → ℂ} {a0 : ℝ} {z : ℂ} (hz : z ≠ 0)
    (ha : Tendsto a l (𝓝 a0)) (hf : Tendsto f l (𝓝 z)) (h : ∀ᶠ x in l, ArgOf (a x) (f x)) : ArgOf a0 z := by
  refine ⟨hz, ?_⟩
  have hc : Continuous cis := by unfold cis; fun_prop
  have h1 : Tendsto (fun x => ((‖f x‖ : ℝ) : ℂ) * cis (a x)) l (𝓝 ((‖z‖ : ℂ) * cis a0)) :=
    ((Complex.continuous_ofReal.tendsto _).comp hf.norm).mul ((hc.tendsto _).comp ha)
  exact tendsto_nhds_unique (hf.congr' (h.mono fun x hx => hx.2)) h1

/-- The limits of a divided difference lift are a lift of the derivative. -/
theorem argOf_diag {D : Set ℂ} (ho : IsOpen D) {Φ : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {α : ℂ → ℝ}
    (hd : DifferentiableOn ℂ Φ D) (hi : InjOn Φ D) (hL : PairLift D Φ L)
    (hα : ∀ z ∈ D, Tendsto (L z) (𝓝[≠] z) (𝓝 (α z))) {z : ℂ} (hz : z ∈ D) : ArgOf (α z) (deriv Φ z) := by
  have h0 : deriv Φ z ≠ 0 := by
    have := N29_5Fin.dslope_ne_zero ho hd hi hz hz
    rwa [dslope_same] at this
  have h1 : Tendsto (slope Φ z) (𝓝[≠] z) (𝓝 (deriv Φ z)) :=
    (hd.differentiableAt (ho.mem_nhds hz)).hasDerivAt.tendsto_slope
  refine argOf_lim h0 (hα z hz) h1 ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ho.mem_nhds hz)] with w hw hwD
  have h2 := (hL.2 z hz w hwD (Ne.symm hw)).1
  rwa [slope_def_field]

/-- **A reading through a conformal germ.** -/
theorem germ_value {F β G Φ α} (hp : Plate F β) {χ v δ : ℝ} {h : HField} {J : Set ℝ} (hJ : IsOpen J)
    (hb : boundaryValue (coordField hWin F β χ h) J v) (hδ : 0 < δ) (hG : RH G 0 δ)
    (hGl : ∀ z ∈ ball (((0 : ℝ)) : ℂ) δ, z.im < 0 → (G z).im < 0)
    (hGd : ∀ z ∈ ball (((0 : ℝ)) : ℂ) δ, 0 < (deriv G z).re) (hq : (G 0).re ∈ J)
    (hF : ∀ z ∈ halfDisk δ, Φ z = F (G z)) (n : ℤ)
    (hn : ∀ z ∈ halfDisk δ, α z = β (G z) + (Complex.arg (deriv G z) + n * (2 * π))) :
    ∃ r' ∈ Ioc 0 δ, boundaryValue (coordField (hCap r') Φ α χ h) (Ioo (-r') r') (v - χ * (n * (2 * π))) := by
  obtain ⟨Ψ, r, ρ, hr, hrδ, g⟩ := exists_germ hδ hG hGl hGd
  rw [Complex.ofReal_zero] at g
  obtain ⟨ε₀, hε₀, hε⟩ := Metric.isOpen_iff.1 hJ _ hq
  rw [Real.ball_eq_Ioo] at hε
  exact germ_read hp hb hr g hε₀ hε hδ n hF hn

/-- The path of a stage at a time shortly after `T` is in the closure of the unbounded component at `T`. -/
theorem eta_mem_compl {w : Word} {X : Stage} (hX : Reg w X) {T u : ℝ≥0} (hTu : T < u) (hu : (u : ℝ≥0∞) ≤ X.life) :
    X.η u ∈ closure (H \ fwdHull X.toDrive.realDriver T) := by
  have hu0 : 0 < u := (bot_le : (0 : ℝ≥0) ≤ T).trans_lt hTu
  have hW := drv_cont hX
  have hW0 := drv_zero hX
  have hp := zip_plate hX hu0 hu
  have h1 : Tendsto (fun e : ℝ => zipMap X u ((e : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝 (zipMap X u 0)) := by
    have h2 : ContinuousWithinAt (zipMap X u) Hbar 0 := hp.cont 0 (show (0 : ℝ) ≤ (0 : ℂ).im by simp)
    refine h2.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h3 : Continuous (fun e : ℝ => (e : ℂ) * Complex.I) := by fun_prop
      have h4 := h3.tendsto 0
      rw [Complex.ofReal_zero, zero_mul] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with e he
      show 0 ≤ ((e : ℂ) * Complex.I).im
      have : (0 : ℝ) < e := he
      simpa using this.le
  rw [← IGBlueprint.Lib.N59_1Fin.zip_zero hX hu0 hu]
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have he' : (e : ℂ) * Complex.I ∈ QuantumZipper.H := by
    show 0 < ((e : ℂ) * Complex.I).im
    have : (0 : ℝ) < e := he
    simpa using this
  rw [zip_eq hX hu he']
  have h3 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 u.coe_nonneg he'
  refine ⟨h3.1, fun h4 => h3.2 ?_⟩
  exact QuantumZipper.fwdHull_mono.1 (NNReal.coe_le_coe.2 hTu.le) h4

/-- The zipper map at `T` is a flap onto the unbounded component. -/
theorem zip_flap {w : Word} {X : Stage} (hX : Reg w X) {T : ℝ≥0} (hT0 : 0 < T) (hT : (T : ℝ≥0∞) ≤ X.life) :
    Flap (H \ fwdHull X.toDrive.realDriver T) (zipMap X T) (fwdMap X.toDrive.realDriver T) := by
  have hW := drv_cont hX
  have hW0 := drv_zero hX
  have h0 : (0 : ℝ) ≤ T := T.coe_nonneg
  have hp := zip_plate hX hT0 hT
  have he : ∀ z ∈ H, zipMap X T z = fwdMapInv X.toDrive.realDriver T z := fun z hz => zip_eq hX hT hz
  refine ⟨hp.cont, hp.hol, fun z hz => ?_, QuantumZipper.FwdHolo.differentiableOn_fwdMap hW h0,
    fun z hz => QuantumZipper.FwdHolo.mapsTo_fwdMap hW h0 hz, fun z hz => ?_, fun z hz => ?_, fun C => ?_⟩
  · rw [he z hz]; exact QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 h0 hz
  · rw [he z hz]; exact QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 h0 hz
  · rw [he _ (QuantumZipper.FwdHolo.mapsTo_fwdMap hW h0 hz)]
    exact QuantumZipper.RS.fwdMapInv_fwdMap hW hW0 h0 hz
  · have h1 := hp.far.eventually (eventually_gt_atTop C)
    rw [eventually_inf_principal] at h1
    obtain ⟨M, -, hM⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h1
    refine ⟨M, fun z hz hC => ?_⟩
    by_contra hlt
    have h2 := hM (x := z) (not_le.1 hlt).le (show (0 : ℝ) ≤ z.im from (le_of_lt hz))
    exact not_lt.2 hC h2

/-- Real points which are not swallowed at the sites of the restarted word leave no weight. -/
theorem cum_free {w : Word} {X : Stage} (hw : w.ordered) (hX : Reg w X) {T : ℝ≥0} (hT0 : 0 < T)
    (hT : (T : ℝ≥0∞) ≤ X.life) (e : Side) {x x' : ℝ} (hx : 0 < e.sign * x) (hxx : e.sign * x < e.sign * x')
    (hfree : zipMap X T (x' : ℂ) ∈ H) : (X.reword w T).cum e |x| = 0 := by
  obtain ⟨W, -, hd, h1, h2, h3, h4, h5⟩ := hX.alive hT0 hT
  unfold Word.cum
  refine Finset.sum_eq_zero fun i _ => ite_eq_right fun hle => ?_
  have hi := List.get_mem ((X.reword w T).atSide e) i
  generalize ((X.reword w T).atSide e).get i = q at hi hle
  rw [h4, IGBlueprint.Lib.N7_3Fin.atSide_pushed] at hi
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hi
  dsimp only at hle
  have h7 : e.sign * IGBlueprint.Lib.N7_3Fin.loc e W T m.1 < e.sign * x' := by
    have h8 : e.sign * IGBlueprint.Lib.N7_3Fin.loc e W T m.1 ≤ |IGBlueprint.Lib.N7_3Fin.loc e W T m.1| := by
      rw [← side_abs e]; exact le_abs_self _
    have h9 : |x| = e.sign * x := by rw [← side_abs e, abs_of_pos hx]
    linarith
  obtain ⟨z, hz, ha, he'⟩ := hd.surj (ordered_side hw hm) (y := x') h7
  have h6 := h3 z ha
  rw [he'] at h6
  have h8 : zipMap X T (x' : ℂ) = (z : ℂ) := by
    have := pt_zip (hX.geo hT0 hT) (real_mem_Hbar x')
    exact OnePoint.coe_injective (this.trans h6)
  rw [h8] at hfree
  have h9 : 0 < (z : ℂ).im := hfree
  rw [Complex.ofReal_im] at h9
  exact lt_irrefl _ h9

theorem half_mono' {r r' : ℝ} (h : r' ≤ r) : halfDisk r' ⊆ halfDisk r := fun _ hz =>
  ⟨hz.1, ball_subset_ball h hz.2⟩

/-- A boundary value of the field seen from a translated point, read through a chart of the original field. -/
theorem bv_translate {T Φ f : ℂ → ℂ} {a : ℂ → ℝ} {h h' : HField} {c σ r : ℝ}
    (k1 : DifferentiableOn ℂ T (halfDisk r)) (k2 : InjOn T (halfDisk r))
    (k3 : MapsTo T (halfDisk r) (points hWin)) (k4 : ContinuousOn a (halfDisk r))
    (hd : DifferentiableOn ℂ f (points hWin)) (hi : InjOn f (points hWin)) (hm : MapsTo f (points hWin) (points hWin))
    (hf : restrictField hWin h' = shift (coordField hWin f (fun _ => 0) σ h) c)
    (hΦ : ∀ z ∈ halfDisk r, f (T z) = Φ z) {v : ℝ} {J : Set ℝ}
    (hv : boundaryValue (coordField (hCap r) T a σ h') J v) :
    boundaryValue (coordField (hCap r) Φ a σ h) J (v + -c) := by
  have k1' : DifferentiableOn ℂ T (points (hCap r)) := by rw [cap_pts]; exact k1
  have k2' : InjOn T (points (hCap r)) := by rw [cap_pts]; exact k2
  have k3' : MapsTo T (points (hCap r)) (points hWin) := by rw [cap_pts]; exact k3
  have k4' : ContinuousOn a (points (hCap r)) := by rw [cap_pts]; exact k4
  have k5 : ContinuousOn (fun z => -σ * a z) (points (hCap r)) := continuousOn_const.mul k4'
  have e1 : coordField (hCap r) T a σ h' = shift (coordField (hCap r) Φ a σ h) c := by
    have q1 := IGBlueprint.Lib.N25_6Fin.pullAdd_restr k1' k2' k3' le_rfl k5 h'
    have q2 := IGBlueprint.Lib.N21_2.pullAdd_shift_window k1' k2' k3' k5 (coordField hWin f (fun _ => 0) σ h) c
    have q3 := IGBlueprint.Lib.N14_1.coordField_comp_on σ hd hi hm (continuousOn_const : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points hWin)) k1' k2' k3' k4' (j := Φ) (c := a)
      (fun z hz => hΦ z (by rwa [cap_pts] at hz)) (fun z _ => by dsimp only; ring) h
    refine q1.symm.trans ?_
    rw [hf]
    exact q2.trans (congrArg (fun x => shift x c) q3)
  have h3 := bv_shift (c := -c) hv
  rwa [e1, IGBlueprint.Lib.N25_2Pin.shift_shift, add_neg_cancel, IGBlueprint.Lib.N25_2Pin.shift_zero] at h3

end IGBlueprint.Lib.P4LineReal
