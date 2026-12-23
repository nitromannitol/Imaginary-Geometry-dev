import IGBlueprint.Lib.N63_6FinFld
import IGBlueprint.Lib.N62_4CorRie
import IGBlueprint.Lib.N7_4FinC

/-!
# Node 63.6: charts of the window without the bank behind the far corner

`to_sym`, `of_sym`: the two notions of a symmetric chart. `slit_sym`: the window in the coordinates after the change of target.
`slit_field`: the fields after the change of target agree in these charts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib

theorem of_sym {L θ : ℂ → ℂ} (S : Sym L θ) : N5_2Fin.Sym 1 L where
  pos := one_pos
  diff := S.hol
  inj := S.inj
  real := fun x hx => by rw [S.real (abs_lt.1 hx)]; simp
  up := fun z hz h => S.maps ⟨h, hz⟩
  zero := S.zero

theorem to_sym {Q : ℂ → ℂ} (h : N5_2Fin.Sym 1 Q) : ∃ θ, Sym Q θ := by
  have hp : 0 < deriv Q 0 := by
    have h1 := h.deriv_re_pos (x := 0) (by simp)
    have h2 := h.deriv_im (x := 0) (by simp)
    rw [ofReal_zero] at h1 h2
    exact Complex.pos_iff.2 ⟨h1, h2.symm⟩
  obtain ⟨θ, h1, h2, -, h4⟩ := N62_4.exists_normalized_log h.diff h.inj hp fun z hz => h.conj_eq hz
  exact ⟨θ, h.diff, h.inj, h.zero, fun z hz => h.up z hz.2 hz.1, h1, h2, h4⟩

/-- The common map of the smaller window. -/
def IsSlit (c : ℝ) (m : ℂ → ℂ) : Prop :=
  N5_2Fin.Sym 1 m ∧ ∀ w, (∃ z ∈ ball (0:ℂ) 1, m z = w) ↔ w ∈ N62_4Cor.slitDisc 1 c 1

theorem exists_slit {c : ℝ} (hc : c ∈ Ioo (-1:ℝ) 0) : ∃ m, IsSlit c m := by
  obtain ⟨Q, h1, h2⟩ := N62_4Cor.exists_slitMap (r := 1) (l := c) (u := 1) (c := 0) ⟨hc.2, one_pos⟩ hc.1.le le_rfl
  exact ⟨Q, h1, fun w => by simpa using h2 w⟩

variable {r c : ℝ} {φ θ m : ℂ → ℂ}

theorem IsSlit.ball (h : IsSlit c m) : MapsTo m (ball 0 1) (ball 0 1) := fun z hz => ((h.2 _).1 ⟨z, hz, rfl⟩).1

theorem IsSlit.ne (h : IsSlit c m) {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) 1) : m z ≠ c := fun h1 => by
  have h2 := ((h.2 _).1 ⟨z, hz, rfl⟩).2
  rw [h1] at h2
  exact lt_irrefl _ (h2 (ofReal_im c)).1

/-- The window after the change of target. -/
def sl (r : ℝ) (φ m : ℂ → ℂ) (u : ℂ) : ℂ := ti r (φ (m u))

theorem slit_ne (S : Sym φ θ) (hc : c ∈ Ioo (-1:ℝ) 0) (hφ : φ c = (-r:ℝ)) {v : ℂ} (hv : v ∈ ball (0:ℂ) 1) (h : v ≠ c) : φ v ≠ -r := by
  intro h1
  apply h
  refine S.inj hv (real_ball ⟨hc.1, hc.2.trans one_pos⟩) ?_
  rw [h1, hφ]; push_cast; rfl

theorem slit_sym (S : Sym φ θ) (hr : 0 < r) (hc : c ∈ Ioo (-1:ℝ) 0) (hφ : φ c = (-r:ℝ)) (hm : IsSlit c m) :
    N5_2Fin.Sym 1 (sl r φ m) := by
  have hne : ∀ u ∈ ball (0:ℂ) 1, φ (m u) ≠ -r := fun u hu => slit_ne S hc hφ (hm.ball hu) (hm.ne hu)
  have hcomp := N5_2Fin.Sym.comp (of_sym S) hm.1 hm.ball
  refine ⟨one_pos, fun u hu => ?_, fun u hu v hv h => ?_, fun x hx => ?_, fun z hz h => ?_, ?_⟩
  · exact (ti_diff (hne u hu)).differentiableAt.comp_differentiableWithinAt u (hcomp.diff u hu)
  · refine hcomp.inj hu hv ?_
    have := congrArg (tm r) h
    unfold sl at this
    rwa [tm_ti hr (hne u hu), tm_ti hr (hne v hv)] at this
  · unfold sl
    rw [ti_im, hcomp.real x hx]; simp
  · exact ti_H hr (hcomp.up z hz h)
  · unfold sl
    rw [hm.1.zero, S.zero]; simp [ti]

theorem tm_sl (S : Sym φ θ) (hr : 0 < r) (hc : c ∈ Ioo (-1:ℝ) 0) (hφ : φ c = (-r:ℝ)) (hm : IsSlit c m) {u : ℂ}
    (hu : u ∈ ball (0:ℂ) 1) : tm r (sl r φ m u) = φ (m u) := tm_ti hr (slit_ne S hc hφ (hm.ball hu) (hm.ne hu))

theorem near_zero {θ' g : ℂ → ℂ} (h1 : ContinuousAt θ' 0) (h2 : (θ' 0).im = 0) (h3 : Tendsto g (𝓝[halfDisk 1] 0) (𝓝 0)) :
    ∀ᶠ u in 𝓝[halfDisk 1] (0:ℂ), |(θ' (g u)).im| < 1 := by
  have h4 : Tendsto (fun u => (θ' (g u)).im) (𝓝[halfDisk 1] 0) (𝓝 (θ' 0).im) :=
    (continuous_im.tendsto _).comp (h1.tendsto.comp h3)
  rw [h2] at h4
  have h5 := h4.eventually (ball_mem_nhds (0:ℝ) one_pos)
  filter_upwards [h5] with u hu
  simpa [Real.dist_eq] using hu

theorem slit_field {k s : ℝ} {φ' θ' Θ Θ' : ℂ → ℂ} (S : Sym φ θ) (S' : Sym φ' θ') (hr : 0 < r) (hs : 0 < s)
    (hc : c ∈ Ioo (-1:ℝ) 0) (hφ : φ c = (-r:ℝ)) (hφ' : φ' c = (-s:ℝ)) (hm : IsSlit c m)
    (T : Sym (sl r φ m) Θ) (T' : Sym (sl s φ' m) Θ') {f f' : HField}
    (hf : coordField (hCap 1) φ (fun u => (θ u).im) (chi k) f = coordField (hCap 1) φ' (fun u => (θ' u).im) (chi k) f') :
    coordField (hCap 1) (sl r φ m) (fun u => (Θ u).im) (chi k) (targetField k (-r) f) =
      coordField (hCap 1) (sl s φ' m) (fun u => (Θ' u).im) (chi k) (targetField k (-s) f') := by
  have hcap : points (hCap 1) = halfDisk 1 := N6_3Arg.points_hCap 1
  have h0b : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have h01 : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := ⟨by norm_num, one_pos⟩
  have im0 : ∀ {L τ : ℂ → ℂ}, Sym L τ → (τ 0).im = 0 := fun h => by simpa using h.realT h01
  have co : ∀ {g : ℂ → ℂ}, DifferentiableOn ℂ g (ball 0 1) → ContinuousAt g 0 := fun h =>
    (h.differentiableAt (isOpen_ball.mem_nhds h0b)).continuousAt
  have hmt : Tendsto m (𝓝[halfDisk 1] 0) (𝓝 0) := by
    have := (co hm.1.diff).tendsto.mono_left (nhdsWithin_le_nhds (s := halfDisk 1))
    rwa [hm.1.zero] at this
  have hsl : ∀ {L τ : ℂ → ℂ}, Sym L τ → Tendsto L (𝓝[halfDisk 1] 0) (𝓝[QuantumZipper.H] ((0:ℝ):ℂ)) := fun h => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with u hu using h.maps hu⟩
    have := (co h.hol).tendsto.mono_left (nhdsWithin_le_nhds (s := halfDisk 1))
    rw [h.zero] at this; simpa using this
  have hta : ∀ {q : ℝ}, 0 < q → ∀ {L τ : ℂ → ℂ}, Sym L τ → ∀ᶠ u in 𝓝[halfDisk 1] (0:ℂ), |targetArgument (-q) (L u)| < 1 :=
    fun hq L τ h => by
      have h5 := ((targ_zero (r := _) hq hq).comp (hsl h)).eventually (ball_mem_nhds (0:ℝ) one_pos)
      filter_upwards [h5] with u hu
      simpa [Real.dist_eq] using hu
  have hid : Tendsto (fun u : ℂ => u) (𝓝[halfDisk 1] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hNB : (𝓝[halfDisk 1] (0:ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
    have hd : 0 < min ε 1 / 2 := by positivity
    refine ⟨((min ε 1 / 2 : ℝ):ℂ)*I, ⟨by show 0 < (((min ε 1 / 2 : ℝ):ℂ)*I).im; simpa using hd, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hd]
      linarith [min_le_right ε 1]
    · rw [dist_zero_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hd]
      linarith [min_le_left ε 1]
  refine field_move (m := m) hr hs (by rw [hcap]; exact ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected) S S' hf ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rw [hcap]
  · exact hm.1.diff.mono inter_subset_right
  · exact hm.1.inj.mono inter_subset_right
  · exact fun u hu => ⟨hm.1.up u hu.2 hu.1, hm.ball hu.2⟩
  · exact T.hol.mono inter_subset_right
  · exact T.inj.mono inter_subset_right
  · exact T.maps
  · exact T.lift
  · exact T'.hol.mono inter_subset_right
  · exact T'.inj.mono inter_subset_right
  · exact T'.maps
  · exact T'.lift
  · exact fun u hu => tm_sl S hr hc hφ hm hu.2
  · exact fun u hu => tm_sl S' hs hc hφ' hm hu.2
  · obtain ⟨u, h1, h2, h3, h4, h5, h6, h7⟩ := ((near_zero (co T.thol) (im0 T) hid).and ((near_zero (co T'.thol) (im0 T') hid).and
      ((hta hr T).and ((hta hs T').and ((near_zero (co S.thol) (im0 S) hmt).and ((near_zero (co S'.thol) (im0 S') hmt).and
      self_mem_nhdsWithin)))))).exists
    exact ⟨u, h7, h1, h2, h3, h4, h5, h6⟩

end IGBlueprint.Lib.N63_6Fin
