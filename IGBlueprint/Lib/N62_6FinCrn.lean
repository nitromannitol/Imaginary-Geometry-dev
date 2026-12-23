import IGBlueprint.Lib.N62_6FinFrm
import IGBlueprint.Lib.N62_7FinGeoA
import IGBlueprint.Lib.N62_1FinOut
import IGBlueprint.Lib.N62_5FinCor

/-!
# Node 62.6: the frames at the corners of the slit

`Into`: a coordinate of the half-plane near a corner. `frame_of`: such a coordinate, followed by the chart of the slit, is a `Frame` for the field of the
slit read in this coordinate.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_2Fin (Hyd)
open IGBlueprint.Lib.N62_7Fin (Slit dropped)
open IGBlueprint.Lib.N59_2Fin (hf ext)
open IGBlueprint.Lib.N65_1Fin (points_hv hv_le)

/-- A coordinate of the half-plane: the points of `G` are genuine, those of `W` are on the wall. -/
structure Into (τ : ℂ → ℂ) (β : ℂ → ℝ) (O : Set ℂ) (G W : Set ℝ) : Prop where
  op : IsOpen O
  off : (0:ℂ) ∉ O
  hol : DifferentiableOn ℂ τ (H ∩ O)
  cont : ContinuousOn τ ({z | 0 ≤ z.im} ∩ O)
  inj : InjOn τ ({z | 0 ≤ z.im} ∩ O)
  up : ∀ z ∈ O, 0 < z.im → 0 < (τ z).im
  gen : ∀ x : ℝ, (x:ℂ) ∈ O → 0 < x → ∃ t ∈ G, τ x = (t:ℂ)
  wal : ∀ x : ℝ, (x:ℂ) ∈ O → x < 0 → ∃ t ∈ W, τ x = (t:ℂ)
  lift : Lift (H ∩ O) τ β
  zero : ∀ x : ℝ, (x:ℂ) ∈ O → 0 < x → Tendsto β (𝓝[H ∩ O] (x:ℂ)) (𝓝 0)

variable {a : Arrival} {τ : ℂ → ℂ} {β : ℂ → ℝ} {O : Set ℂ} {G W : Set ℝ} {Ψ : SphereMap} {g : HField}

theorem Into.nonneg (I : Into τ β O G W) {z : ℂ} (hz : z ∈ {z : ℂ | 0 ≤ z.im} ∩ O) : 0 ≤ (τ z).im ∧
    ((τ z).im = 0 → ∃ t ∈ G ∪ W, τ z = (t:ℂ)) := by
  rcases (show 0 ≤ z.im from hz.1).eq_or_lt with h | h
  · have e : z = (z.re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact h.symm)
    have hz' : (z.re : ℂ) ∈ O := e ▸ hz.2
    have h0 : z.re ≠ 0 := fun h0 => I.off (by rw [h0] at hz'; exact_mod_cast hz')
    have h1 : ∃ t ∈ G ∪ W, τ z = (t:ℂ) := by
      rcases h0.lt_or_gt with h1 | h1
      · obtain ⟨t, ht, h2⟩ := I.wal _ hz' h1
        exact ⟨t, .inr ht, by rw [e]; exact h2⟩
      · obtain ⟨t, ht, h2⟩ := I.gen _ hz' h1
        exact ⟨t, .inl ht, by rw [e]; exact h2⟩
    exact ⟨by obtain ⟨t, -, h2⟩ := h1; rw [h2, Complex.ofReal_im], fun _ => h1⟩
  · have := I.up z hz.2 h
    exact ⟨this.le, fun h0 => absurd h0 this.ne'⟩

/-- The field of the slit without the angle of the ray. -/
def slitG (a : Arrival) : HField := shift a.unzipped (-(a.θ * chi a.k))

theorem slitG_eq (hH : Hyd a.z a.ray a.stem a.x a.corners.1 a.corners.2) :
    slitG a = pullAdd hWin (hf a.stem) (fun w => -chi a.k * a.stem.hydroArg w) a.h := by
  have hup : MapsTo (hf a.stem) H H := fun w hw => (hH.bij.mapsTo hw).1
  have hac : ContinuousOn a.stem.hydroArg H := hH.lift.1.1
  have h9 := N21_2Fin.pullAdd_shift (U := hWin) (V := hWin) (f := hf a.stem) (g := fun w => a.θ * chi a.k - chi a.k * a.stem.hydroArg w)
    (g' := fun w => -chi a.k * a.stem.hydroArg w) hH.near.diff hH.near.inj hup (continuousOn_const.sub (continuousOn_const.mul hac)) 0 (a.θ * chi a.k)
    (fun w _ => by ring) a.h
  rw [N25_2Pin.shift_zero, zero_sub] at h9
  rw [slitG, N62_5Fin.unz_eq hH, h9]

/-- **The frame at a corner.** -/
theorem frame_of (hH : Hyd a.z a.ray a.stem a.x a.corners.1 a.corners.2) (S : Slit a.stem a.z a.x a.port a.seam) (I : Into τ β O G W)
    (hG : ∀ t ∈ G, t < a.corners.1 ∨ a.corners.2 < t) (hW : W ⊆ Ioo a.corners.1 a.corners.2)
    (hd : ∃ s s' : Side, ∀ t ∈ G ∪ W, t ∉ dropped a.seam (a.port s) (a.port s'))
    (hΨ : ∀ z ∈ O, 0 ≤ z.im → Ψ (pt z) = a.stem.hydroChart (pt (τ z)))
    (hg : restrictField (win (H ∩ O)) g = pullAdd (win (H ∩ O)) τ (fun v => -chi a.k * β v) (slitG a)) :
    Frame a.k Ψ (hf a.stem ∘ τ) (fun z => a.stem.hydroArg (τ z) + β z) O .right g a.h := by
  have hm : MapsTo τ ({z | 0 ≤ z.im} ∩ O) {z | 0 ≤ z.im} := fun z hz => (I.nonneg hz).1
  have hmH : MapsTo τ (H ∩ O) H := fun z hz => I.up z hz.2 hz.1
  have hpt : ∀ v : ℂ, 0 ≤ v.im → a.stem.hydroChart (pt v) = pt (hf a.stem v) := fun v hv => N59_2Fin.hydroChart_pt hH.at1 hv
  have hopen : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hbase : ∀ x : ℝ, ((x:ℝ):ℂ) ∈ {z : ℂ | 0 ≤ z.im} := fun x => (Complex.ofReal_im x).ge
  have sr : ∀ y : ℝ, Side.right.sign * y = y := fun y => one_mul y
  have hup : MapsTo (hf a.stem) H H := fun w hw => (hH.bij.mapsTo hw).1
  have hac : ContinuousOn a.stem.hydroArg H := hH.lift.1.1
  have ptV : points (win (H ∩ O)) = H ∩ O := points_hv I.op
  refine ⟨I.op, fun z hz h0 => ?_, ?_, ?_, ?_, fun z hz h0 => ?_, fun x hx h0 => ?_, fun x hx h0 => ?_, I.off, ?_, fun x hx h0 => ?_, ?_⟩
  · rw [hΨ z hz h0, hpt _ (hm ⟨h0, hz⟩)]; rfl
  · exact hH.near.diff.comp I.hol hmH
  · exact hH.near.cont.comp I.cont hm
  · intro z hz z' hz' e
    obtain ⟨s, s', hd⟩ := hd
    refine I.inj hz hz' ?_
    have h1 := (N62_7Fin.geomStep _ _ _ _ _ S).2.2 s s'
    have mem : ∀ w ∈ {z : ℂ | 0 ≤ z.im} ∩ O, pt (τ w) ∈ closure half \ realPt '' dropped a.seam (a.port s) (a.port s') := by
      refine fun w hw => ⟨N10_8Fin.mem_closed.2 (hm hw), ?_⟩
      rintro ⟨t, ht, h2⟩
      have h3 : (t:ℂ) = τ w := OnePoint.coe_injective h2
      obtain ⟨t', ht', h4⟩ := (I.nonneg hw).2 (by rw [← h3, Complex.ofReal_im])
      rw [h4] at h3
      exact hd t' ht' (Complex.ofReal_injective h3 ▸ ht)
    have h2 := h1 (mem z hz) (mem z' hz') (by rw [hpt _ (hm hz), hpt _ (hm hz')]; exact congrArg pt e)
    exact OnePoint.coe_injective h2
  · exact hup (I.up z hz h0)
  · rw [sr] at h0
    obtain ⟨t, ht, e⟩ := I.gen x hx h0
    rw [Function.comp_apply, e]; exact N62_1Fin.out_im hH (hG t ht)
  · rw [sr] at h0
    obtain ⟨t, ht, e⟩ := I.wal x hx h0
    rw [Function.comp_apply, e]; exact hH.inner t (hW ht)
  · exact N14_1.lift_comp_on (hopen.inter I.op) hopen hH.near.diff I.hol hmH hH.lift.1 I.lift
  · rw [sr] at h0
    obtain ⟨t, ht, e⟩ := I.gen x hx h0
    have h1 : Tendsto τ (𝓝[H ∩ O] (x:ℂ)) (𝓝[H] (t:ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => hmH hz⟩
      have h2 := (I.cont x ⟨hbase x, hx⟩).tendsto
      rw [e] at h2
      exact h2.mono_left (nhdsWithin_mono _ fun z hz => ⟨le_of_lt (show 0 < z.im from hz.1), hz.2⟩)
    simpa using ((N62_1Fin.out_arg hH (hG t ht)).comp h1).add (I.zero x hx h0)
  · have hc : ContinuousOn (fun w => -chi a.k * a.stem.hydroArg w) (points hWin) := continuousOn_const.mul hac
    have g1 : DifferentiableOn ℂ τ (points (win (H ∩ O))) := by rw [ptV]; exact I.hol
    have g2 : InjOn τ (points (win (H ∩ O))) := by
      rw [ptV]; exact I.inj.mono fun z hz => (show z ∈ {z : ℂ | 0 ≤ z.im} ∩ O from ⟨le_of_lt (show 0 < z.im from hz.1), hz.2⟩)
    have g3 : MapsTo τ (points (win (H ∩ O))) (points hWin) := by rw [ptV]; exact hmH
    have g4 : ContinuousOn (fun v => -chi a.k * β v) (points (win (H ∩ O))) := by rw [ptV]; exact continuousOn_const.mul I.lift.1
    rw [hg, slitG_eq hH, N4_6FieldCompose.pullAdd_comp (U := hWin) hH.near.diff hH.near.inj hup hc g1 g2 g3 g4]
    congr 1
    funext z; ring

/-! ### The two coordinates -/

/-- The coordinate at the eastern corner. -/
theorem into_east {c p R : ℝ} (hR : R ≤ c - p) : Into (fun z => z + (c:ℂ)) (fun _ => 0) (ball 0 R \ {0}) (Ioi c) (Ioo p c) := by
  have hdiff : Differentiable ℂ fun z : ℂ => z + (c:ℂ) := by fun_prop
  refine ⟨isOpen_ball.sdiff isClosed_singleton, fun h => h.2 rfl, hdiff.differentiableOn, hdiff.continuous.continuousOn, fun z _ z' _ e => add_right_cancel e,
    fun z _ hz => by simpa using hz, fun x hx h0 => ⟨x + c, by show c < x + c; linarith, by push_cast; rfl⟩, fun x hx h0 => ?_, ⟨continuousOn_const, fun z hz => ?_⟩,
    fun x _ _ => tendsto_const_nhds⟩
  · have h1 : |x| < R := by simpa using hx.1
    have := (abs_lt.1 h1).1
    exact ⟨x + c, ⟨by linarith, by linarith⟩, by push_cast; rfl⟩
  · have h1 : deriv (fun z : ℂ => z + (c:ℂ)) z = 1 := by simp
    rw [h1]
    exact_mod_cast N27_3Fin.argOf_of_pos one_pos

/-- The coordinate at the western corner, with this corner at infinity. -/
theorem into_west {c p R : ℝ} (hR0 : 0 < R) (hR : 1 / R ≤ p - c) :
    Into (fun z => (c:ℂ) - z⁻¹) (fun z => -2 * z.arg) {z | R < ‖z‖} (Iio c) (Ioo c p) := by
  have hne : ∀ z ∈ {z : ℂ | R < ‖z‖}, z ≠ 0 := fun z hz h0 => by
    have : R < ‖z‖ := hz
    rw [h0, norm_zero] at this; linarith
  have him : ∀ z : ℂ, ((c:ℂ) - z⁻¹).im = z.im / Complex.normSq z := fun z => by
    rw [Complex.sub_im, Complex.ofReal_im, Complex.inv_im]; ring
  have hder : ∀ z : ℂ, z ≠ 0 → HasDerivAt (fun z => (c:ℂ) - z⁻¹) ((z ^ 2)⁻¹) z := fun z hz => by
    simpa using (hasDerivAt_inv hz).const_sub (c:ℂ)
  refine ⟨isOpen_lt continuous_const continuous_norm, fun h => hne 0 h rfl, fun z hz => (hder z (hne z hz.2)).differentiableAt.differentiableWithinAt,
    fun z hz => (hder z (hne z hz.2)).continuousAt.continuousWithinAt, fun z _ z' _ e => inv_injective (sub_right_injective e), fun z hz h0 => ?_, fun x hx h0 => ?_,
    fun x hx h0 => ?_, ⟨?_, fun z hz => ?_⟩, fun x hx h0 => ?_⟩
  · show 0 < ((c:ℂ) - z⁻¹).im
    rw [him]; exact div_pos h0 (Complex.normSq_pos.2 (hne z hz))
  · exact ⟨c - x⁻¹, by show c - x⁻¹ < c; linarith [inv_pos.2 h0], by push_cast; rfl⟩
  · have h1 : R < -x := by
      have h2 : R < ‖(x:ℂ)‖ := hx
      rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_neg h0] at h2
    have h2 : (-x)⁻¹ < 1 / R := by rw [one_div]; exact inv_strictAnti₀ hR0 h1
    have h3 : 0 < (-x)⁻¹ := inv_pos.2 (by linarith)
    rw [inv_neg] at h2 h3
    exact ⟨c - x⁻¹, ⟨by linarith, by linarith⟩, by push_cast; rfl⟩
  · refine continuousOn_const.mul fun z hz => (Complex.continuousAt_arg ?_).continuousWithinAt
    exact .inr (ne_of_gt (show 0 < z.im from hz.1))
  · have hz0 := hne z hz.2
    rw [(hder z hz0).deriv]
    have h1 := N27_1Fin.argOf_inv' (N27_3Fin.argOf_mul (N27_3Fin.argOf_arg hz0) (N27_3Fin.argOf_arg hz0))
    rw [← pow_two] at h1
    rwa [show -(z.arg + z.arg) = -2 * z.arg by ring] at h1
  · have h1 : ContinuousAt (fun z : ℂ => -2 * z.arg) (x:ℂ) := continuousAt_const.mul (Complex.continuousAt_arg (.inl (by simpa using h0)))
    have h2 := h1.tendsto
    rw [Complex.arg_ofReal_of_nonneg h0.le, mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds

end IGBlueprint.Lib.N62_6Fin
