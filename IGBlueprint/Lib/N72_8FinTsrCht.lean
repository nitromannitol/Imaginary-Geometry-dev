import IGBlueprint.Lib.N72_8FinTsrDefs
import IGBlueprint.Lib.N72_8FinSlrCht

/-!
# Node 72.8, `SeenReal`: the chart of the walk

`tf Ψ F`: the half-plane goes through the tube (`F`), then through the chart `Ψ` of the restarted stage. `tf_chart`: it is a chart into the window of the ride. `tf_real`: the real points
which go to real points are the points of the tube over the line; there the argument `ta` has its limit and the data have the height `η`. `tf_fld`: the field `G` is the passage field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Tsn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (passageField)
open Goi (plane corr corr_cont proj_facts)

/-- The chart. -/
def tf (Ψ : ℂ → ℂ) (F : SphereMap) : SphereMap := fun w => pt (Ψ (value (F w)))

/-- Its argument, with the value `a₀` on the line. -/
def ta (α : ℂ → ℝ) (τ : Tube) (a₀ : ℝ) (z : ℂ) : ℝ := if 0 < z.im then α (τ.ψ z) + τ.β z else a₀

/-- What is used of the continuation of the tube chart to the sphere. -/
structure Ext (τ : Tube) (N : Set ℂ) (F : SphereMap) : Prop where
  cont : ContinuousOn F (closure half)
  inj : InjOn F (closure half)
  eq : ∀ z : ℂ, 0 ≤ z.im → F (pt z) = pt (τ.ψ z)
  pole : F pole ∈ half
  into : ∀ w ∈ closure half, ∃ z ∈ N, F w = pt z

variable {k : ℝ} {W : Window} {g : Fld W} {A : ℝ → ℂ} {t a₀ η : ℝ} {v : Word} {Z : Stage} {h : HField} {Ψ : ℂ → ℂ} {α : ℂ → ℝ} {N : Set ℂ} {κ : ℝ → ℝ} {l r : ℝ}
  {s : Side} {τ : Tube} {b : Steps} {G : HField} {σ : ℝ → ℝ} {F : SphereMap} {p : ConeProfile} {x : DiskPair}

theorem cl_pt {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half := N4_5.pt_mem_closure_half hz

theorem Ext.up (E : Ext τ N F) (hτ : τ.Good) {w : Sph} (hw : w ∈ closure half) : ∃ z ∈ N, 0 ≤ z.im ∧ F w = pt z := by
  have m : MapsTo F half half := by
    rintro _ ⟨z, hz, rfl⟩
    rw [E.eq z (le_of_lt hz)]; exact ⟨_, hτ.maps hz, rfl⟩
  have h1 : F w ∈ closure half := m.closure_of_continuousOn E.cont hw
  obtain ⟨z, hz, e⟩ := E.into w hw
  rw [e] at h1
  exact ⟨z, hz, N9_4Fin.mem_shut.1 h1, e⟩

theorem Ext.mem (E : Ext τ N F) (hτ : τ.Good) {z : ℂ} (hz : 0 ≤ z.im) : τ.ψ z ∈ N ∧ 0 ≤ (τ.ψ z).im := by
  obtain ⟨z', h1, h2, e⟩ := E.up hτ (cl_pt hz)
  rw [E.eq z hz] at e
  rw [OnePoint.coe_injective e]; exact ⟨h1, h2⟩

theorem Ext.inj' (E : Ext τ N F) {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) (e : τ.ψ z = τ.ψ w) : z = w :=
  OnePoint.coe_injective (E.inj (cl_pt hz) (cl_pt hw) ((E.eq z hz).trans ((congrArg pt e).trans (E.eq w hw).symm)))

theorem Ext.psi_cont (E : Ext τ N F) : ContinuousOn τ.ψ {z | 0 ≤ z.im} := by
  have h1 : ContinuousOn (fun z : ℂ => value (F (pt z))) {z | 0 ≤ z.im} := fun z hz => by
    have h2 : ContinuousWithinAt (fun z : ℂ => F (pt z)) {z | 0 ≤ z.im} z :=
      ContinuousOn.comp (g := F) (f := fun z : ℂ => pt z) E.cont OnePoint.continuous_coe.continuousOn (fun z hz => cl_pt hz) z hz
    exact (N59_2Fin.continuousAt_value' (by rw [E.eq z hz]; exact OnePoint.coe_ne_infty _)).comp_continuousWithinAt (f := fun z : ℂ => F (pt z)) h2
  exact h1.congr fun z hz => (congrArg value (E.eq z hz)).symm

theorem tf_pt (E : Ext τ N F) {z : ℂ} (hz : 0 ≤ z.im) : tf Ψ F (pt z) = pt (Ψ (τ.ψ z)) := by unfold tf; rw [E.eq z hz]; rfl

theorem tf_loc (E : Ext τ N F) {z : ℂ} (hz : 0 ≤ z.im) : localCoord (tf Ψ F) z = Ψ (τ.ψ z) := by
  show value (tf Ψ F (pt z)) = _
  rw [tf_pt E hz]; rfl

theorem tf_cont (T : Tail k g A t a₀ η v Z h Ψ α N κ l r) (hτ : τ.Good) (E : Ext τ N F) : ContinuousOn (tf Ψ F) (closure half) := by
  refine OnePoint.continuous_coe.comp_continuousOn (T.cont.comp (fun w hw => ?_) fun w hw => ?_)
  · obtain ⟨z, -, -, e⟩ := E.up hτ hw
    exact (N59_2Fin.continuousAt_value' (by rw [e]; exact OnePoint.coe_ne_infty _)).comp_continuousWithinAt (E.cont w hw)
  · obtain ⟨z, h1, h2, e⟩ := E.up hτ hw
    show value (F w) ∈ _
    rw [e]; exact ⟨h1, h2⟩

theorem lift_congr {D : Set ℂ} (hD : IsOpen D) {f f' : ℂ → ℂ} {a a' : ℂ → ℝ} (h : Lift D f a) (e : EqOn f' f D) (e' : EqOn a' a D) : Lift D f' a' :=
  ⟨h.1.congr e', fun z hz => by
    rw [e' hz, (Filter.eventuallyEq_of_mem (hD.mem_nhds hz) e).deriv_eq]; exact h.2 z hz⟩

/-- **The chart.** -/
theorem tf_chart (T : Tail k g A t a₀ η v Z h Ψ α N κ l r) (hτ : τ.Good) (E : Ext τ N F) (hWH : points W ⊆ H) (hWi : InjOn (localCoord coneProjection) (points W)) :
    ChordChart (tf Ψ F) (tf Ψ F '' half) (tf Ψ F (pt 0)) (tf Ψ F pole) ∧ tf Ψ F '' half ⊆ half ∧ InjOn coneProjection (tf Ψ F '' half) ∧
      Lift H (localCoord (tf Ψ F)) (ta α τ a₀) ∧ MapsTo (localCoord (tf Ψ F)) H (points W) := by
  have uh := N59_2Fin.isOpen_uh
  have le : ∀ z ∈ H, 0 ≤ z.im := fun z hz => le_of_lt hz
  have q0 : MapsTo τ.ψ H (N ∩ H) := fun z hz => ⟨(E.mem hτ (le z hz)).1, hτ.maps hz⟩
  have ev : EqOn (localCoord (tf Ψ F)) (Ψ ∘ τ.ψ) H := fun z hz => tf_loc E (le z hz)
  have dF : DifferentiableOn ℂ (localCoord (tf Ψ F)) H := (T.diff.comp hτ.diff q0).congr ev
  have mF : MapsTo (localCoord (tf Ψ F)) H (points W) := fun z hz => by rw [ev hz]; exact T.maps (q0 hz)
  have iF : InjOn (localCoord (tf Ψ F)) H := fun z hz w hw e => by
    rw [ev hz, ev hw] at e
    exact E.inj' (le z hz) (le w hw) (T.inj (q0 hz) (q0 hw) e)
  have fp : ∀ z ∈ H, tf Ψ F (pt z) = pt (localCoord (tf Ψ F) z) := fun z _ => rfl
  have hh : tf Ψ F '' half ⊆ half := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, hWH (mF hz), rfl⟩
  have hinj : InjOn (tf Ψ F) half := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e; rw [iF hz hw (OnePoint.coe_injective e)]
  have im : tf Ψ F '' half = pt '' (localCoord (tf Ψ F) '' H) := by
    show tf Ψ F '' (pt '' H) = _
    rw [image_image, image_image]; exact image_congr fp
  have ho : IsOpen (tf Ψ F '' half) := by
    rw [im]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (N24_3Fin.isOpen_image uh dF iF)
  have hc := tf_cont T hτ E
  refine ⟨⟨⟨⟨N1_2.isRegion_half, ⟨ho, N1_2.isRegion_half.2.image _ (hc.mono subset_closure)⟩, ⟨mapsTo_image _ _, hinj, surjOn_image _ _⟩, hc.mono subset_closure, fun z hz _ => ?_⟩, hc⟩, rfl, rfl⟩,
    hh, ?_, ?_, mF⟩
  · obtain ⟨v, hv, e⟩ := hz
    obtain rfl : v = z := OnePoint.coe_injective e
    exact dF.differentiableAt (uh.mem_nhds hv)
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ e
    rw [fp z hz, fp w hw] at e ⊢
    exact congrArg pt (hWi (mF hz) (mF hw) (congrArg value e))
  · exact lift_congr uh (N14_1.lift_comp_on uh (T.opn.inter uh) T.diff hτ.diff q0 T.lift hτ.lift) ev fun z hz => ite_eq_left hz

/-- **The real points over the line.** -/
theorem tf_real (T : Tail k g A t a₀ η v Z h Ψ α N κ l r) (B : Twin k s v Z h N (κ r) τ b G σ) (E : Ext τ N F) (hWH : points W ⊆ H) {y q : ℝ} (hy : y ∉ b.changes)
    (e : tf Ψ F (realPt y) = realPt q) : y ∈ τ.J ∧ τ.ψ y ∈ N ∧ Ψ (τ.ψ y) = q ∧ b.value y + s.θ * chi k = η ∧ Tendsto (ta α τ a₀) (𝓝[H] (y : ℂ)) (𝓝 (ta α τ a₀ y)) := by
  have hτ := B.good
  have y0 : (0 : ℝ) ≤ (y : ℂ).im := by simp
  have e1 : Ψ (τ.ψ y) = q := OnePoint.coe_injective ((tf_pt E y0).symm.trans e)
  obtain ⟨hN, -⟩ := E.mem hτ y0
  have yne : y ≠ 0 := fun h => hy (h ▸ B.root)
  have hJ : y ∈ τ.J := by
    by_contra hJ
    have h1 : 0 < (Ψ (τ.ψ y)).im := hWH (T.maps ⟨hN, B.wall y hy hJ⟩)
    rw [e1, Complex.ofReal_im] at h1; exact lt_irrefl _ h1
  obtain ⟨r1, r2⟩ := hτ.real y hJ
  set x : ℝ := (τ.ψ y).re with hx
  have ex : τ.ψ y = (x : ℂ) := Complex.ext rfl (by rw [r1, Complex.ofReal_im])
  have xne : x ≠ 0 := fun h0 => by
    have h1 : τ.ψ y = τ.ψ ((0 : ℝ) : ℂ) := by rw [ex, h0, Complex.ofReal_zero, hτ.zero]
    exact yne (Complex.ofReal_injective (E.inj' y0 (by simp) h1))
  have hNx : (x : ℂ) ∈ N := ex ▸ hN
  rcases T.real x hNx xne with h1 | ⟨h1, h2, -⟩
  · rw [← ex, e1, Complex.ofReal_im] at h1; exact absurd h1 (lt_irrefl _)
  refine ⟨hJ, hN, e1, by rw [B.value y hJ hy]; exact h1, ?_⟩
  have e2 : ta α τ a₀ y = a₀ + 0 := by
    unfold ta; rw [ite_eq_right (by simp), add_zero]
  rw [e2]
  have h3 : Tendsto τ.ψ (𝓝[H] (y : ℂ)) (𝓝[H] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using hτ.maps hz⟩
    have := (E.psi_cont (y : ℂ) y0).tendsto
    rw [ex] at this
    exact this.mono_left (nhdsWithin_mono _ fun z hz => show (0 : ℝ) ≤ z.im from le_of_lt hz)
  refine ((h2.comp h3).add r2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (ite_eq_left (show 0 < z.im from hz)).symm

/-- **The passage field in a chart**, on a window, for an argument which is changed by a constant. (ADAPTED COPY of `Slr.passage_gen`.) -/
theorem passage_win (p : ConeProfile) (x : DiskPair) {V : Window} (cH : points V ⊆ H) {f : SphereMap} (hf : ChordChart f (f '' half) (f (pt 0)) (f pole)) (hU : f '' half ⊆ half)
    (hm : MapsTo (localCoord f) H (points W)) (hWH : points W ⊆ H) (hWi : InjOn (localCoord coneProjection) (points W)) {b : ℂ → ℝ} (hb : ContinuousOn b H) (e : ℝ) :
    shift (restrictField V (passageField p x f fun z => b z + e)) (e * chi (dual p.K)) = pullAdd V (localCoord f) (fun z => -chi (dual p.K) * b z) (plane p x W) := by
  obtain ⟨fp, Fd, -, Fi⟩ := N72_6Fin.Car.chart_facts hf hU
  have hHp : points hWin = H := rfl
  have hle : V ≤ hWin := cH
  obtain ⟨c1, c2⟩ := proj_facts hWH
  have Pd : DifferentiableOn ℂ (fun z => localCoord coneProjection (localCoord f z)) H := c1.comp Fd hm
  have Pm : MapsTo (fun z => localCoord coneProjection (localCoord f z)) H (points dWin) := fun z hz => c2 (hm hz)
  have Pi : InjOn (fun z => localCoord coneProjection (localCoord f z)) H := fun z hz w hw e => Fi hz hw (hWi (hm hz) (hm hw) e)
  have hcF : ContinuousOn (fun z => corr p (localCoord f z)) H := corr_cont.comp Fd.continuousOn fun z hz => hWH (hm hz)
  have hcc : ContinuousOn (fun z => corr p (localCoord f z) - chi (dual p.K) * (b z + e)) H := hcF.sub (continuousOn_const.mul (hb.add continuousOn_const))
  have e1 : passageField p x f (fun z => b z + e) =
      pullAdd hWin (fun z => localCoord coneProjection (localCoord f z)) (fun z => corr p (localCoord f z) - chi (dual p.K) * (b z + e)) (-x.2) := by
    refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) _
    · show value (coneProjection (f (pt z))) = value (coneProjection (pt (localCoord f z)))
      rw [fp z hz]
    · dsimp only
      unfold corr; ring
  rw [e1, N21_2.restrictField_pullAdd hle (by rw [hHp]; exact Pd) (by rw [hHp]; exact Pi) (by rw [hHp]; exact Pm) (by rw [hHp]; exact hcc)]
  have b1 := N21_2Fin.pullAdd_shift (Pd.mono cH) (Pi.mono cH) (Pm.mono_left cH) (hcc.mono cH) 0 (-(e * chi (dual p.K)))
    (g' := fun z => corr p (localCoord f z) + -chi (dual p.K) * b z) (fun z _ => by dsimp only; ring) (-x.2)
  rw [N21_2Fin.shift_zero, zero_sub, neg_neg] at b1
  rw [← b1]
  unfold plane
  rw [N4_6FieldCompose.pullAdd_comp c1 hWi c2 (corr_cont.mono hWH) (Fd.mono cH) (Fi.mono cH) (hm.mono_left cH) (b := fun z => -chi (dual p.K) * b z) (continuousOn_const.mul (hb.mono cH))]
  rfl

/-- **The field of the walk.** -/
theorem tf_fld {κ : ℝ → ℝ} (T : Tail (dual p.K) (shift (plane p x W) (s.θ * chi (dual p.K))) A t a₀ η v Z h Ψ α N κ l r) (hτ : τ.Good) (E : Ext τ N F) (hWH : points W ⊆ H)
    (hWi : InjOn (localCoord coneProjection) (points W)) (hG : restrictField τ.V (shift G (s.θ * chi (dual p.K))) = coordField τ.V τ.ψ τ.β (chi (dual p.K)) h) {V : Window} (hV : V ≤ τ.V) (e : ℝ) :
    restrictField V G = shift (restrictField V (passageField p x (tf Ψ F) fun z => ta α τ a₀ z + e)) (e * chi (dual p.K)) := by
  have uh := N59_2Fin.isOpen_uh
  obtain ⟨f1, f2, -, f4, f5⟩ := tf_chart T hτ E hWH hWi
  have cH : points τ.V ⊆ H := hτ.up
  have hle : τ.V ≤ hWin := cH
  have key := passage_win p x cH f1 f2 f5 hWH hWi f4.1 e
  set X' := chi (dual p.K) with hX
  set B : Window := win (N ∩ H) with hB
  have hBp : points B = N ∩ H := (T.opn.inter uh).interior_eq
  have hBle : B ≤ hWin := by show points B ⊆ points hWin; rw [hBp]; exact inter_subset_right
  have hd := hτ.diff.mono cH
  have hi : InjOn τ.ψ (points τ.V) := fun z hz w hw e => E.inj' (le_of_lt (cH hz)) (le_of_lt (cH hw)) e
  have hm : MapsTo τ.ψ (points τ.V) (points B) := fun z hz => by rw [hBp]; exact ⟨(E.mem hτ (le_of_lt (cH hz))).1, hτ.maps (cH hz)⟩
  have hc : ContinuousOn (fun z => -X' * τ.β z) (points τ.V) := continuousOn_const.mul (hτ.lift.1.mono cH)
  have Rd : DifferentiableOn ℂ Ψ (points B) := by rw [hBp]; exact T.diff
  have Ri : InjOn Ψ (points B) := by rw [hBp]; exact T.inj
  have Rm : MapsTo Ψ (points B) (points W) := by rw [hBp]; exact T.maps
  have Rc : ContinuousOn (fun z => -X' * α z) (points B) := by rw [hBp]; exact continuousOn_const.mul T.lift.1
  rw [N29_12Fin.restrict_shift hle] at hG
  unfold coordField at hG
  rw [← N25_6Fin.pullAdd_restr hd hi hm hBle hc h, T.fld] at hG
  unfold coordField at hG
  rw [N4_6FieldCompose.pullAdd_comp Rd Ri Rm Rc hd hi hm hc] at hG
  have Dd := Rd.comp hd hm
  have Di := Ri.comp hi hm
  have Dm := Rm.comp hm
  have Dc : ContinuousOn (fun z => -X' * α (τ.ψ z) + -X' * τ.β z) (points τ.V) := (Rc.comp hd.continuousOn hm).add hc
  have a2 := N21_2Fin.pullAdd_shift Dd Di Dm Dc (s.θ * X') 0 (g' := fun z : ℂ => -X' * α (τ.ψ z) + -X' * τ.β z) (fun z _ => by simp) (plane p x W)
  rw [sub_zero] at a2
  have a5 : pullAdd τ.V (Ψ ∘ τ.ψ) (fun z => -X' * α (τ.ψ z) + -X' * τ.β z) (plane p x W) = pullAdd τ.V (localCoord (tf Ψ F)) (fun z => -X' * ta α τ a₀ z) (plane p x W) := by
    refine N14_1.pullAdd_congrOn (fun z hz => (tf_loc E (le_of_lt (cH hz))).symm) (fun z hz => ?_) _
    rw [show ta α τ a₀ z = α (τ.ψ z) + τ.β z from ite_eq_left (cH hz)]; ring
  have a3 := hG.trans a2
  rw [a5, ← key] at a3
  have a4 := congrArg (fun h => restrictField V (shift h (-(s.θ * X')))) a3
  rw [N25_2Pin.shift_shift, N25_2Pin.shift_shift, N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero, N21_2.restrictField_trans hV hle, N29_12Fin.restrict_shift hV,
    N21_2.restrictField_trans hV hle] at a4
  rw [a4]
  congr 1; ring

end IGBlueprint.Lib.N72_8Fin.Tsn
