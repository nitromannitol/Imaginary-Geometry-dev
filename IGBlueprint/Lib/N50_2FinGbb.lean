import IGBlueprint.Lib.N50_2FinGba

/-!
# Node 50.2, `LaterStep` and `InnerStep`: the grounded lift of a cell

`Gst.ground`: **the secants of the chart of a cell have one lift which is the argument along the walk, on both sides.** `Gst.grounded`: the cell is grounded.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N57_2Fin
open IGBlueprint.Lib.N47_2FinLaw (br ar0 Path01 cl_iff isOpen_H convex_H)

variable {Z : BankPair} {X : Curve} {T : Chamber} {f : SphereMap}

/-- The lift of the secants of the chart. -/
structure Grd (Z : BankPair) (f : SphereMap) (τ : ℂ → ℂ → ℝ) : Prop where
  pair : PairLift (closure H) (localCoord f) τ
  arg : ∀ (s : Side) (x : ℝ), 0 ≤ s.sign * x → ∀ t ∈ Ico (0:ℝ) 1, wk Z s t = localCoord f x → ∀ z ∈ closure H, z ≠ x →
    (∀ r ∈ Icc 0 t, wk Z s r ≠ localCoord f z) → br (wk Z s) t (localCoord f z) = ar0 (z - x) + τ x z

theorem im_H {z : ℂ} (hz : z ∈ H) : 0 < z.im := hz

theorem ne_real {z : ℂ} (hz : z ∈ H) (x : ℝ) : z ≠ x := fun e => by
  have := im_H hz
  rw [e, Complex.ofReal_im] at this; exact lt_irrefl _ this

section
variable (h : Gst Z X T f)
include h

/-- The two arguments differ by a constant along an edge. -/
theorem Gst.edge {τ : ℂ → ℂ → ℝ} (hτ : PairLift (closure H) (localCoord f) τ) (s : Side) {l : ℝ} (hl : l ∈ Ico (0:ℝ) 1)
    (el : (Z s).run l = T.leave) {x : ℝ} (hx : 0 ≤ s.sign * x) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (e : wk Z s t = localCoord f x) {z w : ℂ}
    (hz : z ∈ H) (hw : w ∈ H) :
    br (wk Z s) t (localCoord f z) - ar0 (z - x) - τ x z = br (wk Z s) l (localCoord f w) - ar0 (w - (0:ℝ)) - τ (0:ℝ) w := by
  obtain ⟨φ, l', m, h0, hlt, he, h1, h2, h2', h3, h4, h5⟩ := h.clock s
  obtain ⟨pW, zW, -⟩ := h.path s
  have hal : l = l' := (h.arc s).simple ⟨hl.1, hl.2.le⟩ ⟨h0, (hlt.trans_le he).le⟩ (el.trans h2.symm)
  have hreal : ∀ u : ℝ, (u : ℂ) ∈ closure H := fun u => cl_iff.2 (by simp)
  have hss : s.sign * (s.sign * x) = x := by
    cases s
    · show (-1:ℝ) * (-1 * x) = x; ring
    · show (1:ℝ) * (1 * x) = x; ring
  have hφ : ∀ u ∈ Ici (0:ℝ), φ u ∈ Ico (0:ℝ) 1 := fun u hu => ⟨h0.trans (h4 u hu).1, (h4 u hu).2.trans_le he⟩
  have ht' : t = φ (s.sign * x) := pW.inj ht (hφ _ hx) (by rw [e, h5 _ hx, hss])
  have hint : ∀ u : ℝ, ∀ r ∈ Ico (0:ℝ) 1, wk Z s r = localCoord f u → ∀ v ∈ H,
      ∃ j : ℤ, br (wk Z s) r (localCoord f v) - ar0 (v - u) - τ u v = j * fullTurn := fun u r hr er v hv => by
    have hne : ∀ q ∈ Icc 0 r, wk Z s q ≠ localCoord f v := fun q hq => h.off s hv ⟨hq.1, hq.2.trans_lt hr.2⟩
    have k1 := N47_2FinLaw.br_argOf hr.1 (pW.seg hr.2) hne
    have k2 := N47_2FinLaw.ar0_argOf (sub_ne_zero.2 (ne_real hv u))
    have k3 := (hτ.2 u (hreal u) v (subset_closure hv) (ne_real hv u).symm).1
    have k4 := N47_2FinLaw.argMul k2 k3
    rw [mul_div_cancel₀ _ (sub_ne_zero.2 (ne_real hv u)), ← er] at k4
    obtain ⟨j, hj⟩ := N27_1Fin.argOf_diff k1 k4
    exact ⟨j, by rw [← hj]; ring⟩
  -- in the point
  have A : ∀ v ∈ H, br (wk Z s) t (localCoord f v) - ar0 (v - x) - τ x v = br (wk Z s) t (localCoord f w) - ar0 (w - x) - τ x w := fun v hv => by
    refine N29_1.connected_turn_constant (U := H) convex_H.isPreconnected (d := fun v => br (wk Z s) t (localCoord f v) - ar0 (v - x) - τ x v)
      ?_ (fun v hv => hint x t ht e v hv) hv hw
    refine (ContinuousOn.sub ?_ ?_).sub ?_
    · intro v hv
      exact ContinuousAt.comp_continuousWithinAt (g := br (wk Z s) t) (N47_2FinLaw.br_cont ht.1 (pW.seg ht.2) pW.zero (im_H (h.mapsH hv)).le
        fun q hq => h.off s hv ⟨hq.1, hq.2.trans_lt ht.2⟩) ((h.cont.mono subset_closure) v hv)
    · intro v hv
      exact (ContinuousAt.comp (g := ar0) (f := fun v : ℂ => v - x) (N47_2FinLaw.ar0_cont (by simpa using (im_H hv).le) (sub_ne_zero.2 (ne_real hv x)))
        (continuousAt_id.sub continuousAt_const)).continuousWithinAt
    · exact hτ.1.comp (f := fun v : ℂ => ((x:ℂ), v)) (continuous_const.prodMk continuous_id).continuousOn
        fun v hv => ⟨hreal x, subset_closure hv, (ne_real hv x).symm⟩
  -- in the time
  have B := N29_1.connected_turn_constant (U := Icc (0:ℝ) (s.sign * x)) isPreconnected_Icc
    (d := fun u => br (wk Z s) (φ u) (localCoord f w) - ar0 (w - (s.sign * u : ℝ)) - τ (s.sign * u : ℝ) w) ?_
    (fun u hu => hint (s.sign * u) (φ u) (hφ u hu.1) (h5 u hu.1) w hw) (x := s.sign * x) (y := 0) ⟨hx, le_rfl⟩ ⟨le_rfl, hx⟩
  · simp only [hss, mul_zero, h1, ← ht', ← hal] at B
    exact (A z hz).trans B
  · have hsub : Icc (0:ℝ) (s.sign * x) ⊆ Ici 0 := fun u hu => hu.1
    have hmul : Continuous fun u : ℝ => ((s.sign * u : ℝ) : ℂ) := Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)
    refine (ContinuousOn.sub ?_ ?_).sub ?_
    · refine (N47_2FinLaw.br_time (hφ _ hx).1 (pW.seg (hφ _ hx).2) (z := localCoord f w) fun q hq =>
        h.off s hw ⟨hq.1, hq.2.trans_lt (hφ _ hx).2⟩).comp (h2'.mono hsub) fun u hu => ⟨(hφ u hu.1).1, h3.monotoneOn hu.1 hx hu.2⟩
    · intro u _
      exact (ContinuousAt.comp (g := ar0) (f := fun u : ℝ => w - ((s.sign * u : ℝ) : ℂ)) (N47_2FinLaw.ar0_cont (by simpa using (im_H hw).le)
        (sub_ne_zero.2 (ne_real hw _))) (continuousAt_const.sub hmul.continuousAt)).continuousWithinAt
    · exact hτ.1.comp (f := fun u : ℝ => (((s.sign * u : ℝ) : ℂ), w)) (hmul.prodMk continuous_const).continuousOn
        fun u _ => ⟨hreal _, subset_closure hw, (ne_real hw _).symm⟩

/-- **The secants of the chart have one lift which is the argument along the walks, on both sides.** -/
theorem Gst.ground : ∃ τ, Grd Z f τ := by
  obtain ⟨τ₀, hτ₀⟩ := N29_5Fin.exists_pairLift convex_H isOpen_H ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩ subset_closure Subset.rfl
    h.diff h.cont h.inj
  have hI : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  have hreal : ∀ u : ℝ, (u : ℂ) ∈ closure H := fun u => cl_iff.2 (by simp)
  obtain ⟨a, _, ha0, haa, ha1, ea, -⟩ := h.times .left
  obtain ⟨b, _, hb0, hbb, hb1, eb, -⟩ := h.times .right
  have ha : a ∈ Ico (0:ℝ) 1 := ⟨ha0, haa.trans_le ha1⟩
  have hb : b ∈ Ico (0:ℝ) 1 := ⟨hb0, hbb.trans_le hb1⟩
  have h2 := h.two ha hb ea eb hI
  have e0 : wk Z .left a = localCoord f (0:ℝ) := by
    show value ((Z .left).run a) = value (f (pt ((0:ℝ):ℂ)))
    rw [Complex.ofReal_zero, h.fit.1.1.2.1, ea]
  set N : ℝ := br (wk Z .left) a (localCoord f Complex.I) - ar0 (Complex.I - (0:ℝ)) - τ₀ (0:ℝ) Complex.I with hN
  obtain ⟨n, hn⟩ : ∃ n : ℤ, N = n * fullTurn := by
    obtain ⟨pW, -, -⟩ := h.path .left
    have k1 := N47_2FinLaw.br_argOf ha.1 (pW.seg ha.2) fun q hq => h.off .left hI ⟨hq.1, hq.2.trans_lt ha.2⟩
    have k2 := N47_2FinLaw.ar0_argOf (sub_ne_zero.2 (ne_real hI 0))
    have k3 := (hτ₀.2 (0:ℝ) (hreal 0) Complex.I (subset_closure hI) (ne_real hI 0).symm).1
    have k4 := N47_2FinLaw.argMul k2 k3
    rw [mul_div_cancel₀ _ (sub_ne_zero.2 (ne_real hI 0)), ← e0] at k4
    obtain ⟨j, hj⟩ := N27_1Fin.argOf_diff k1 k4
    exact ⟨j, by rw [← hj, hN]; ring⟩
  have hτ := N29_7Fin.pairLift_sub hτ₀ (-n)
  have hτe : ∀ z w, τ₀ z w - ((-n : ℤ) : ℝ) * (2 * π) = τ₀ z w + N := fun z w => by rw [hn]; unfold fullTurn; push_cast; ring
  simp only [hτe] at hτ
  refine ⟨fun z w => τ₀ z w + N, hτ, fun s x hx t ht e z hz hzx hoff => ?_⟩
  have key : ∀ v ∈ H, br (wk Z s) t (localCoord f v) - ar0 (v - x) - (τ₀ x v + N) = 0 := fun v hv => by
    have k : br (wk Z s) t (localCoord f v) - ar0 (v - x) - τ₀ x v = N := by
      cases s
      · exact h.edge hτ₀ .left ha ea hx ht e hv hI
      · exact (h.edge hτ₀ .right hb eb hx ht e hv hI).trans (by rw [hN, h2])
    linarith
  obtain ⟨pW, -, -⟩ := h.path s
  have hne : (𝓝[H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
  have c1 : Tendsto (fun v => br (wk Z s) t (localCoord f v)) (𝓝[H] z) (𝓝 (br (wk Z s) t (localCoord f z))) :=
    (N47_2FinLaw.br_cont ht.1 (pW.seg ht.2) pW.zero (cl_iff.1 (h.maps hz)) hoff).tendsto.comp (((h.cont z hz).mono subset_closure).tendsto)
  have c2 : Tendsto (fun v : ℂ => ar0 (v - x)) (𝓝[H] z) (𝓝 (ar0 (z - x))) :=
    ((ContinuousAt.comp (g := ar0) (f := fun v : ℂ => v - x) (N47_2FinLaw.ar0_cont (by simpa using cl_iff.1 hz) (sub_ne_zero.2 hzx))
      (continuousAt_id.sub continuousAt_const)).tendsto).mono_left nhdsWithin_le_nhds
  have c3 : Tendsto (fun v : ℂ => τ₀ x v + N) (𝓝[H] z) (𝓝 (τ₀ x z + N)) := by
    have k := (hτ.1 ((x:ℂ), z) ⟨hreal x, hz, hzx.symm⟩).tendsto.comp (f := fun v : ℂ => ((x:ℂ), v)) (x := 𝓝[H] z)
      (tendsto_nhdsWithin_iff.2 ⟨(continuous_const.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with v hv using ⟨hreal x, subset_closure hv, (ne_real hv x).symm⟩⟩)
    exact k
  have c4 := tendsto_nhds_unique ((c1.sub c2).sub c3) (tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with v hv using (key v hv).symm))
  linarith

/-- On one edge the times are ordered as the points. -/
theorem Gst.lt {s : Side} {x y : ℝ} (hx : 0 ≤ s.sign * x) (hy : 0 ≤ s.sign * y) {t v : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (hv : v ∈ Ico (0:ℝ) 1) (htv : t < v)
    (e1 : wk Z s t = localCoord f x) (e2 : wk Z s v = localCoord f y) : s.sign * x < s.sign * y := by
  obtain ⟨φ, l', m, h0, hlt, he, h1, h2, h2', h3, h4, h5⟩ := h.clock s
  obtain ⟨pW, zW, -⟩ := h.path s
  have hss : ∀ x : ℝ, s.sign * (s.sign * x) = x := fun x => by
    cases s
    · show (-1:ℝ) * (-1 * x) = x; ring
    · show (1:ℝ) * (1 * x) = x; ring
  have hφ : ∀ u ∈ Ici (0:ℝ), φ u ∈ Ico (0:ℝ) 1 := fun u hu => ⟨h0.trans (h4 u hu).1, (h4 u hu).2.trans_le he⟩
  have ht' : t = φ (s.sign * x) := pW.inj ht (hφ _ hx) (by rw [e1, h5 _ hx, hss])
  have hv' : v = φ (s.sign * y) := pW.inj hv (hφ _ hy) (by rw [e2, h5 _ hy, hss])
  rw [ht', hv'] at htv
  exact (h3.lt_iff_lt hx hy).1 htv

/-- **The cell is grounded.** -/
theorem Gst.grounded {τ : ℂ → ℂ → ℝ} (hτ : Grd Z f τ) (b : Steps) : (⟨f, τ, b⟩ : RoundCell).grounded Z := by
  refine ⟨hτ.pair, (turn_arg h.diff (h.inj.mono subset_closure) (N27_3Fin.pairLift_mono hτ.pair subset_closure)).1, fun s => ?_⟩
  obtain ⟨pW, zW, -⟩ := h.path s
  obtain ⟨a, ha, hab⟩ := N47_2FinLaw.walk_sec pW
  refine ⟨a, ⟨ha, fun t ht => ?_⟩, fun t ht v hv x hx y hy e1 e2 => ?_⟩
  · rw [hab 0 t le_rfl ht.1 ht.2, N47_2FinLaw.br_zero, zW, sub_zero]
    exact N47_2FinLaw.ar0_eq_arg (pW.up t ⟨ht.1.le, ht.2⟩) fun e => ht.1.ne' (pW.inj ⟨ht.1.le, ht.2⟩ ⟨le_rfl, one_pos⟩ (e.trans zW.symm))
  · have hv' : v ∈ Ico (0:ℝ) 1 := ⟨ht.1.trans hv.1.le, hv.2⟩
    have e1' : wk Z s t = localCoord f x := congrArg value e1
    have e2' : wk Z s v = localCoord f y := congrArg value e2
    have hlt := h.lt (le_of_lt hx) (le_of_lt hy) ht hv' hv.1 e1' e2'
    have hne := pW.ne hv.1 hv.2 ht.1
    have k := hτ.arg s x (le_of_lt hx) t ht e1' y (cl_iff.2 (by simp)) (fun e => hlt.ne' (by rw [Complex.ofReal_injective e])) (by rw [← e2']; exact hne)
    have habs : ∀ x : ℝ, x ∈ s.ray → |x| = s.sign * x := fun x hx => by
      cases s
      · have h1 : 0 < (-1:ℝ) * x := hx
        show |x| = -1 * x
        rw [abs_of_neg (by linarith)]; ring
      · have h1 : 0 < (1:ℝ) * x := hx
        show |x| = 1 * x
        rw [abs_of_pos (by linarith)]; ring
    rw [hab t v ht.1 hv.1 hv.2, e2', k, N47_2FinLaw.ar0_side s hx hy (by rw [habs x hx, habs y hy]; exact hlt)]
    exact add_comm _ _

end

end IGBlueprint.Lib.N50_2Fin
