import IGBlueprint.Lib.PrintedP4BankAny
import IGBlueprint.Lib.PrintedP4BankedIn
import IGBlueprint.Lib.N62_8FinBkMove
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N79_1RingUnique

/-!
# The heights of the field pass to its mean where the noise vanishes

If `h` has the flow line heights of a passage in the side charts which fit into `V`, and `h - M` has boundary value
zero on the cell charts of a closed set `K` off `V` which carries the passage near the point, then `M` has the same
heights in these side charts.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex InteractingSLE
open scoped NNReal ENNReal Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N30_2Fin IGBlueprint.Lib.N62_8Fin LQGMetric InteractingSLE.GFF
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

namespace IGBlueprint.PrintedIV

/-- A pullback by an injective holomorphic map is evaluated by one test function of the half plane, the same for
every field and every correction. -/
theorem pull_test {V : Window} {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hH : MapsTo f (points V) H) :
    ∃ Q : Test V → HTest, ∀ g : ℂ → ℝ, ContinuousOn g (points V) → ∀ (T : HField) (φ : Test V),
      pullAdd V f g T φ = T (Q φ) + ∫ z, g z * φ z := by
  have hd0 : ∀ z ∈ points V, deriv f z ≠ 0 := fun z hz =>
    IGBlueprint.Lib.N79_1Ring.deriv_ne_zero_of_injOn V.isOpen hd hi hz
  have hW : N4_1.imgWin V f hd hi ≤ hWin := by
    intro w hw
    have hw' : w ∈ f '' points V := hw
    obtain ⟨z, hz, rfl⟩ := hw'
    exact hH hz
  refine ⟨fun φ => testIncl (N4_1.imgWin V f hd hi) hWin (confPushTest (N4_1.bij_imgWin hd hi)
    (testIncl V V φ)), fun g hg T φ => ?_⟩
  have hg' : LocallyIntegrableOn g (points V) := hg.locallyIntegrableOn V.isOpen.measurableSet
  rw [N4_1.pullAdd_eq_pull hd hi hW le_rfl hd0 hg' T]
  show (restrictField V (distPullback (N4_1.bij_imgWin hd hi) (restrictDist (N4_1.imgWin V f hd hi) T))) φ
    + regular V g φ = _
  rw [IGBlueprint.Lib.N25_2.restrictField_eq le_rfl, restrictDist_apply, distPullback_apply, restrictDist_apply,
    IGBlueprint.Lib.N25_2.regular_apply hg']

/-- A zero boundary value of the pullback of `h - M` moves a boundary value from `h` to `M`. -/
theorem bv_mean {V : Window} {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hH : MapsTo f (points V) H) {a : ℂ → ℝ} (ha : ContinuousOn a (points V)) {σ b : ℝ} {I : Set ℝ} {h M : HField}
    (h1 : boundaryValue (coordField V f a σ h) I b)
    (h2 : boundaryValue (pullAdd V f (fun _ => 0) (h - M) : Fld V) I 0) :
    boundaryValue (coordField V f a σ M) I b := by
  obtain ⟨Q, hQ⟩ := pull_test hd hi hH
  have hga : ContinuousOn (fun z => -σ * a z) (points V) := continuousOn_const.mul ha
  have e : ∀ φ : Test V, coordField V f a σ M φ =
      coordField V f a σ h φ - (pullAdd V f (fun _ => 0) (h - M) : Fld V) φ := fun φ => by
    unfold coordField
    rw [hQ _ hga, hQ _ hga, hQ (fun _ => 0) continuousOn_const]
    simp only [sub_apply, zero_mul, integral_zero, add_zero]
    abel
  intro K hK hKH hKI Φ hΦ hc
  obtain ⟨a1, a2⟩ := h1 K hK hKH hKI Φ hΦ hc
  obtain ⟨-, b2⟩ := h2 K hK hKH hKI Φ hΦ hc
  refine ⟨a1, ?_⟩
  have := a2.sub b2
  rw [sub_zero] at this
  refine this.congr' (Eventually.of_forall fun n => ?_)
  simp only [e, zero_mul, sub_zero]
  abel

/-- **The heights pass to the mean.** -/
theorem bankedIn_mean {k : ℝ} {h M : HField} {c : Passage} {V O K : Set ℂ} {τ : ℝ} (hO : IsOpen O) (hK : IsClosed K)
    {Gs : ℕ → ℕ → ℂ → ℂ} (hGs : CellMaps K Gs)
    (hzero : ∀ cc : ChartIdx, cc.ok O K Gs → ratDiscCenter cc.centre ∈ H →
      boundaryValue (pullAdd (hCap cc.radius) (cutChart Gs cc) (fun _ => 0) (h - M) : Fld (hCap cc.radius))
        (Ioo (-((cc.radius : ℝ) / 4)) ((cc.radius : ℝ) / 4)) 0)
    (hVH : V ⊆ H \ K) (h0 : c.pos τ ∈ O)
    (hbank : ∀ σ r Φ L α ρ, SideChart c σ τ r Φ L α ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (-δ) δ, Φ (t : ℂ) ∈ K)
    (hh : BankedIn k h c V τ) : BankedIn k M c V τ := by
  intro σ r Φ L α ρ hc hm
  obtain ⟨r1, ⟨hr1, hr1r⟩, H1⟩ := hh σ r Φ L α ρ hc hm
  obtain ⟨δ, hδ, hK'⟩ := hbank σ r Φ L α ρ hc
  set r2 := min r1 δ with hr2def
  have hr2 : 0 < r2 := lt_min hr1 hδ
  have hr2r : r2 ≤ r := (min_le_left _ _).trans hr1r
  have hbase : base r2 ⊆ base r := fun z hz => ⟨hz.1, hz.2.trans_le hr2r⟩
  have hhalf : ∀ {m : ℝ}, m ≤ r → halfDisk m ⊆ halfDisk r := fun hm' z hz =>
    ⟨hz.1, ball_subset_ball hm' hz.2⟩
  have h00 : Φ 0 ∈ O := by
    have := (hc.mem 0 ⟨neg_lt_zero.2 hc.pos, hc.pos⟩).2
    rw [hc.at_, Complex.ofReal_zero] at this
    exact this ▸ h0
  obtain ⟨r3, ⟨hr3, hr32⟩, H3⟩ := bank_any_chart hO hK hGs hzero (Φ := Φ) hr2 (hc.cont.mono hbase)
    (hc.inj.mono hbase) (hc.diff.mono (hhalf hr2r))
    (fun t ht => hK' t ⟨(neg_le_neg (min_le_right _ _)).trans_lt ht.1, ht.2.trans_le (min_le_right _ _)⟩)
    ((hm.mono_left (hhalf hr2r)).mono_right hVH) h00
  have hr31 : r3 ≤ r1 := hr32.trans (min_le_left _ _)
  have hr3r : r3 ≤ r := hr31.trans hr1r
  refine ⟨r3, ⟨hr3, hr3r⟩, fun x hx y hy hxy => ?_⟩
  have hx1 : x ∈ Ioo (-r1) r1 := ⟨(neg_le_neg hr31).trans_lt hx.1, hx.2.trans_le hr31⟩
  have hy1 : y ∈ Ioo (-r1) r1 := ⟨(neg_le_neg hr31).trans_lt hy.1, hy.2.trans_le hr31⟩
  have A := H1 x hx1 y hy1 hxy
  have hα : ContinuousOn α (halfDisk r) := diag_cont (half_convex r) (half_open r) (half_nonempty hc.pos) hc.diff
    (hc.inj.mono half_base) (IGBlueprint.Lib.N27_3Fin.pairLift_mono hc.pair half_base) hc.diag
  have hmH : MapsTo Φ (halfDisk r) H := fun z hz => (hVH (hm hz)).1
  have A' := bv_shrink (U := hWin) (T := Φ) (a := α) hr31 (hc.diff.mono (hhalf hr1r))
    ((hc.inj.mono half_base).mono (hhalf hr1r)) (fun z hz => by
      exact hmH (hhalf hr1r hz)) (hα.mono (hhalf hr1r)) A
  have e : points (hCap r3) = halfDisk r3 := N25_5Fin.coe_hCap r3
  exact bv_mean (V := hCap r3) (f := Φ) (e ▸ hc.diff.mono (hhalf hr3r))
    (e ▸ (hc.inj.mono half_base).mono (hhalf hr3r)) (e ▸ hmH.mono_left (hhalf hr3r))
    (e ▸ hα.mono (hhalf hr3r)) A' (H3 r3 ⟨hr3, le_rfl⟩)

end IGBlueprint.PrintedIV
