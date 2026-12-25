import IGBlueprint.Lib.PrintedR4ABranches
import IGBlueprint.Lib.PrintedR4ALawWindow
import IGBlueprint.Lib.PrintedR4ASegmWin
import IGBlueprint.Lib.PrintedR4ASegmDet
import IGBlueprint.Lib.N28_4FinNode
import IGBlueprint.Lib.N27_5Closed
import IGBlueprint.Lib.N28_2Proof
import IGBlueprint.Lib.N34_4WallStep
import IGBlueprint.Lib.N43_1FinCut
import IGBlueprint.Lib.N79_1CloDsc
import IGBlueprint.Lib.N22_1FinRsQ
import IGBlueprint.Lib.N21_2FieldSequence

/-!
# Facts used for the segment of the continued line
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal Real
open IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N31_1Fin
open IGBlueprint.Lib.N25_1Fin (Rg)

namespace IGBlueprint.PrintedIV.R4A

/-- The branch `j` of the logarithm on a disc about `o`, as a sheet over the singular point `0`. -/
noncomputable def branchSheet (o : ℂ) (j : ℤ) : Sheet := ⟨0, fun w => logBranch o w + (j : ℂ) * (2 * Real.pi * Complex.I)⟩

/-- The line off the singular point exists: `offGraph` is not an arbitrary choice for these data. -/
theorem offGraph_moved (k α β θ : ℝ) (z u : ℂ) (hk : flowing k) (hα : -chi k < α) (hz : 0 < z.im)
    (b : Steps) (hb : b.valid) (hu : Complex.exp u ∈ points (around hWin z)) :
    let moved : Background := .proper (around hWin z) (fun w => mirrorMean b α β z (w + z))
    OffGraph moved (.flow k α β) u (θ * chi k) (offGraph moved (.flow k α β) u (θ * chi k)) := by
  intro moved
  have hm := harmonic_mirrorMean hb α β hz
  obtain ⟨hHG, hHt, hHc, -⟩ := Lib.N43_1Fin.half_greenian
  have hbv : (Background.proper hWin (mirrorMean b α β z)).valid := Or.inl ⟨hHG, hHt, hm, rfl⟩
  obtain ⟨h1, h2, -, h4, h5⟩ := Lib.N25_1.properData_around hbv hHc hHt (show z ∈ points hWin from hz) 0
  simp only [add_zero] at h5
  have hfit : moved.fits (.flow k α β) := ⟨Or.inl ⟨h1, h4, h5, rfl⟩, h2, fun h => absurd h h4⟩
  have h0 : (0 : ℂ) ∈ points moved.U :=
    Lib.N25_1Fin.mem_around.2 (show (0 : ℂ) + z ∈ points hWin by rw [zero_add]; exact hz)
  exact (n29_12 moved (.flow k α β) u (θ * chi k) (Lib.N28_3.flow_good k α β hk hα) hk.2 hfit h0 hu).1

/-- Two continuous logarithms on a connected set differ by a constant. -/
lemma log_diff {S : Set ℂ} (hS : IsPreconnected S) {f g : ℂ → ℂ} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (h : ∀ x ∈ S, Complex.exp (f x) = Complex.exp (g x)) {x0 : ℂ} (hx0 : x0 ∈ S) :
    ∃ m : ℤ, ∀ x ∈ S, f x = g x + (m : ℂ) * (2 * π * Complex.I) := by
  have hint : ∀ x ∈ S, ∃ n : ℤ, f x - g x = (n : ℂ) * (2 * π * Complex.I) := by
    intro x hx
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h x hx)
    exact ⟨n, by rw [hn]; ring⟩
  set e : ℂ → ℝ := fun x => (f x - g x).im / (2 * π) with he
  have hen : ∀ (x : ℂ) (n : ℤ), f x - g x = (n : ℂ) * (2 * π * Complex.I) → e x = n := by
    intro x n hn
    have : (f x - g x).im = n * (2 * π) := by rw [hn]; simp
    rw [he]; simp only; rw [this]; field_simp
  have hec : ContinuousOn e S := (Complex.continuous_im.comp_continuousOn (hf.sub hg)).div_const _
  have hle : ∀ x ∈ S, ∀ y ∈ S, e x ≤ e y := by
    intro x hx y hy
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := hint x hx
    obtain ⟨n', hn'⟩ := hint y hy
    rw [hen x n hn, hen y n' hn'] at hlt
    have hnn : (n' : ℝ) + 1 ≤ n := by exact_mod_cast Int.cast_lt.1 hlt
    have hmem : (n' : ℝ) + 1 / 2 ∈ Icc (e y) (e x) := by
      rw [hen x n hn, hen y n' hn']; constructor <;> linarith
    obtain ⟨w, hw, hwg⟩ := hS.intermediate_value hy hx hec hmem
    obtain ⟨k, hk⟩ := hint w hw
    rw [hen w k hk] at hwg
    have : (2 * k : ℤ) = 2 * n' + 1 := by
      have : (2 * k : ℝ) = 2 * n' + 1 := by linarith
      exact_mod_cast this
    omega
  obtain ⟨m, hm⟩ := hint x0 hx0
  refine ⟨m, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := hint x hx
  have : e x = e x0 := le_antisymm (hle x hx x0 hx0) (hle x0 hx0 x hx)
  rw [hen x n hn, hen x0 m hm] at this
  have hnm : n = m := by exact_mod_cast this
  rw [hnm] at hn
  rw [← hn]; ring

/-- A field of a sheet depends only on the values of the logarithm in the window. -/
lemma field_congr {l l' : Sheet} {O U : Window} (h : ∀ x ∈ points O, l.log x = l'.log x) (p : Seed) (g : Fld U) :
    l.field O p g = l'.field O p g := by
  have h1 : regular O (l.insertion p) = regular O (l'.insertion p) := by
    refine congrArg Classical.epsilon (funext fun T => propext (forall_congr' fun φ => ?_))
    have : ∫ x, l.insertion p x * φ x = ∫ x, l'.insertion p x * φ x := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      show l.insertion p x * φ x = l'.insertion p x * φ x
      by_cases hx : x ∈ points O
      · have : l.insertion p x = l'.insertion p x := by
          show -p.A * (l.log x).im - p.b * (l.log x).re = -p.A * (l'.log x).im - p.b * (l'.log x).re
          rw [h x hx]
        rw [this]
      · have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hs => hx (φ.tsupport_subset hs)
        rw [this, mul_zero, mul_zero]
    rw [this]
  show restrictField O g + _ = restrictField O g + _
  rw [h1]

/-- The regular field, translated by `z` with a constant added, is unchanged modulo the period by a shift of
a multiple of the period. -/
lemma reduce_move_shift {B O : Window} {z : ℂ} {c r : ℝ} (hO : ∀ w ∈ points O, w + z ∈ points B) (n : ℤ)
    (T : Fld B) : reduceField r (moveField O z c (shift T (n * r))) = reduceField r (moveField O z c T) := by
  have h1 : moveField O z c (shift T (n * r)) = shift (moveField O z c T) (n * r) := by
    refine Lib.N25_2.fld_ext fun φ => ?_
    rw [Lib.N25_2Pin.shift_apply, moveField_apply hO, moveField_apply hO, Lib.N25_2Pin.shift_apply, mass_bk]
    ring
  rw [h1, reduce_shift_int]

lemma restrict_shift {V U : Window} (T : Fld U) (c : ℝ) (h : V ≤ U) :
    restrictField V (shift T c) = shift (restrictField V T) c := by
  rw [Lib.N25_2.restrictField_eq h, Lib.N25_2.restrictField_eq h]
  exact Lib.N25_2Pin.fld_ext fun φ => by
    rw [Lib.N25_2Pin.shift_apply, InteractingSLE.GFF.restrictDist_apply, InteractingSLE.GFF.restrictDist_apply,
      Lib.N25_2Pin.shift_apply]
    unfold mass
    rw [InteractingSLE.GFF.coe_testIncl h]

/-- A path which follows `y`, followed by a path `y'` equal to `y` up to the exit of `y'` from `W ⊆ V`,
follows `y'` up to that exit. -/
lemma sameTo_cut {x y y' : ℝ → ℂ} {V W : Set ℂ} {t : ℝ} (h : IGBlueprint.Lib.RingStrands.SameTo x y V)
    (hc : Continuous y')
    (hW : y' t ∉ W) (hin : ∀ r < t, y' r ∈ W) (heq : ∀ r ≤ t, y r = y' r) (hWV : closure W ⊆ V) :
    IGBlueprint.Lib.RingStrands.SameTo x y' W := by
  obtain ⟨T, T', hT, hT', e, he⟩ := h
  have htT : t < T' := by
    by_contra hle
    push Not at hle
    have h1 : y' T' ∈ closure W := by
      have h2 : y' '' closure (Iio t) ⊆ closure (y' '' Iio t) := image_closure_subset_closure_image hc
      rw [closure_Iio] at h2
      refine closure_mono ?_ (h2 ⟨T', hle, rfl⟩)
      rintro _ ⟨r, hr, rfl⟩; exact hin r hr
    exact hT'.1 (by rw [heq T' hle]; exact hWV h1)
  set T1 : Iic T := e.symm ⟨t, htT.le⟩ with hT1
  have he1 : (e T1 : ℝ) = t := by rw [hT1, e.apply_symm_apply]
  have hsub : Iic (T1 : ℝ) ⊆ Iic T := Iic_subset_Iic.2 T1.2
  have hle : ∀ r : Iic (T1 : ℝ), (e ⟨r, hsub r.2⟩ : ℝ) ≤ t := fun r => by
    have : e ⟨r, hsub r.2⟩ ≤ e T1 := e.monotone r.2
    exact le_of_le_of_eq (Subtype.coe_le_coe.2 this) he1
  set f : Iic (T1 : ℝ) → Iic t := fun r => ⟨e ⟨r, hsub r.2⟩, hle r⟩ with hf
  have hfm : StrictMono f := fun a b hab =>
    show (e ⟨a, hsub a.2⟩ : ℝ) < e ⟨b, hsub b.2⟩ from e.strictMono hab
  have hfs : Function.Surjective f := by
    intro s
    set r := e.symm ⟨s, le_trans s.2 htT.le⟩ with hr
    have hrT : (r : ℝ) ≤ T1 := e.symm.monotone (show (⟨s, le_trans s.2 htT.le⟩ : Iic T') ≤ ⟨t, htT.le⟩ from s.2)
    refine ⟨⟨r, hrT⟩, Subtype.ext ?_⟩
    show (e ⟨(r : ℝ), _⟩ : ℝ) = s
    rw [Subtype.coe_eta, hr, e.apply_symm_apply]
  have hval : ∀ r : Iic (T1 : ℝ), y' (f r) = x r := fun r => by
    rw [← heq _ (hle r), show y (f r) = y (e ⟨r, hsub r.2⟩) from rfl, he]
  refine ⟨T1, t, ⟨?_, fun r hr => ?_⟩, ⟨hW, hin⟩, StrictMono.orderIsoOfSurjective f hfm hfs, fun r => ?_⟩
  · have : y' t = x T1 := by rw [← heq t le_rfl, ← he1, he]
    rwa [← this]
  · have h1 := hval ⟨r, hr.le⟩
    change y' (f ⟨r, hr.le⟩) = x r at h1
    rw [← h1]
    refine hin _ ?_
    show (e ⟨r, _⟩ : ℝ) < t
    exact lt_of_lt_of_eq (Subtype.coe_lt_coe.2
      (e.strictMono (show (⟨r, hsub (mem_Iic.2 hr.le)⟩ : Iic T) < T1 from hr))) he1
  · rw [StrictMono.coe_orderIsoOfSurjective]; exact hval r

end IGBlueprint.PrintedIV.R4A
