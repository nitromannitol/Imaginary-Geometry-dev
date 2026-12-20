import IGBlueprint.Lib.N29_4HighRead
import IGBlueprint.Lib.N29_4BumpMean

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- On a valid path, capacity-continuous data are continuous in the original clock. -/
theorem capContinuous_continuous {a : HalfPath} (ha : a.valid) {f : ℝ≥0 → ℝ}
    (hf : a.capContinuous f) : Continuous f := by
  obtain ⟨g,hg,rfl⟩ := hf
  exact hg.comp_continuous (n29_3 a ha).2.2.1 (fun t => mem_range_self t)

theorem edge_continuous {a : HalfPath} (ha : a.valid) (s : Side) : Continuous (a.edge s) :=
  capContinuous_continuous ha ((n29_3 a ha).2.2.2.2.2.1 s).2.1

theorem mark_continuous {a : HalfPath} (ha : a.valid) {s : Side} {x : ℝ} (hx : 0 ≤ s.sign*x) :
    Continuous (a.mark s x) :=
  capContinuous_continuous ha (((n29_3 a ha).2.2.2.2.2.1 s).2.2.2 x hx).2.1

/-- The argument of a point in the upper half-plane after subtracting a real
number determines that real number. -/
theorem arg_real_sub_injective {z : ℂ} (hz : 0 < z.im) : Function.Injective (fun v : ℝ => (z-v).arg) := by
  intro v w he
  have hv : 0 < ‖z-(v : ℂ)‖ := norm_pos_iff.2 (by intro h; have hh := congrArg im h; simp at hh; linarith)
  have hw : 0 < ‖z-(w : ℂ)‖ := norm_pos_iff.2 (by intro h; have hh := congrArg im h; simp at hh; linarith)
  have hs := congrArg Real.sin he
  rw [sin_arg,sin_arg] at hs
  simp only [sub_im,ofReal_im,sub_zero] at hs
  have heN : ‖z-(v : ℂ)‖ = ‖z-(w : ℂ)‖ := by
    field_simp [hv.ne',hw.ne'] at hs
    nlinarith
  have hc := congrArg Real.cos he
  rw [cos_arg (norm_pos_iff.1 hv),cos_arg (norm_pos_iff.1 hw),heN] at hc
  simp only [sub_re,ofReal_re] at hc
  have hh := (div_left_inj' hw.ne').1 hc
  linarith

/-- Arguments against a continuously moving real mark in the high chart are continuous. -/
theorem high_mark_arg_continuous {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R r : ℝ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 8*R < r)
    {v : ℝ≥0 → ℝ} (hv : ContinuousOn v (Iic T)) :
    ContinuousOn (fun t => (a.g t (r*I)-v t).arg) (Iic T) := by
  have hr0 : 0 < r := (by positivity : 0 < 8*R).trans hr
  refine continuousOn_arg.comp ((high_read_continuous ha hR hK hr).1.sub
    (continuous_ofReal.comp_continuousOn hv)) fun t ht => Or.inr ?_
  have hb : fillH (a.track t) ⊆ closedBall (0 : ℂ) R :=
    (fillH_mono (image_mono (Icc_subset_Icc_right ht))).trans hK
  have hE : (r : ℂ)*I ∈ H \ fillH (a.track t) := by
    refine ⟨by change 0 < ((r : ℂ)*I).im; simpa [mul_im] using hr0,?_⟩
    apply ConformalImage.notMem_of_lt_norm_sub (x := 0) (by simpa using hb)
    simp [norm_mul,abs_of_pos hr0]
    linarith
  have h := (actual_mapOut ha t).1.2.mapsTo hE
  simpa using ne_of_gt (show 0 < (a.g t (r*I)).im from h)

theorem high_weightedArgs_continuous {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R r : ℝ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 8*R < r)
    {w : Word} (hw : w.legal) (s : Side) :
    ContinuousOn (fun t => a.weightedArgs w s t (a.g t (r*I))) (Iic T) := by
  unfold HalfPath.weightedArgs
  refine continuousOn_finset_sum _ fun i _ => continuousOn_const.mul
    (high_mark_arg_continuous ha hR hK hr (mark_continuous ha ?_).continuousOn)
  cases s
  · simpa [Word.atSide,Side.select,Side.sign,Word.xL] using hw.1.2.1 i
  · simpa [Word.atSide,Side.select,Side.sign,Word.xR] using hw.1.2.2.2 i

/-- A continuous real function with integer values on a dense set is constant
on each connected open part of its domain. -/
theorem integer_read_constant {D S : Set ℝ≥0} (hD : IsOpen D) (hc : IsPreconnected D)
    (hS : Dense S) {f : ℝ≥0 → ℝ} (hf : ContinuousOn f D)
    (hint : ∀ t ∈ D ∩ S, ∃ n : ℤ, f t = n) {t u : ℝ≥0} (ht : t ∈ D) (hu : u ∈ D) : f t = f u := by
  have hm (v : ℝ≥0) (hv : v ∈ D) : f v ∈ range ((↑) : ℤ → ℝ) := by
    have hcl := hS.open_subset_closure_inter hD hv
    haveI : (𝓝[D ∩ S] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hlim : Tendsto f (𝓝[D ∩ S] v) (𝓝 (f v)) := ((hf v hv).mono inter_subset_left).tendsto
    apply Real.isClosed_range_intCast.mem_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with s hs
    obtain ⟨n,hn⟩ := hint s hs
    exact ⟨n,hn.symm⟩
  let j := fun v => ⌊f v⌋
  have hj (v : ℝ≥0) (hv : v ∈ D) : (j v : ℝ) = f v := by
    obtain ⟨n,hn⟩ := hm v hv
    simp [j,←hn]
  have hjc : ContinuousOn j D := Int.isClosedEmbedding_coe_real.isEmbedding.continuousOn_iff.2 (hf.congr hj)
  exact (hj t ht).symm.trans ((congrArg (fun n : ℤ => (n : ℝ)) (hc.constant hjc ht hu)).trans (hj u hu))

/-- A fixed radius-one bump centered high on the imaginary axis. -/
def highBump (r : ℝ) (hr : 1 < r) : HTest :=
  GFF.bumpTest ((r : ℂ)*I) zero_lt_one (by
    intro z hz
    have hh := abs_im_le_norm (z-(r : ℂ)*I)
    rw [sub_im,mul_im,ofReal_re,I_im,mul_one,ofReal_im,I_re,zero_mul,add_zero,abs_le] at hh
    rw [mem_closedBall,dist_eq_norm] at hz
    change 0 < z.im
    linarith [hh.1])

/-- The high bump survives every cut in a bounded prefix window. -/
theorem highBump_survives {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R r : ℝ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 8*R+2 < r)
    {t : ℝ≥0} (ht : t ≤ T) : closedBall ((r : ℂ)*I) 1 ⊆ a.exterior t := by
  have hr0 : 0 < r := by linarith
  intro z hz
  have hN := norm_sub_norm_le ((r : ℂ)*I) ((r : ℂ)*I-z)
  rw [sub_sub_cancel,norm_sub_rev,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hr0] at hN
  rw [mem_closedBall,dist_eq_norm] at hz
  have hI := abs_im_le_norm (z-(r : ℂ)*I)
  rw [sub_im,mul_im,ofReal_re,I_im,mul_one,ofReal_im,I_re,zero_mul,add_zero,abs_le] at hI
  rw [exterior_eq_fill ha]
  have hb : fillH (a.track t) ⊆ closedBall (0 : ℂ) R :=
    (fillH_mono (image_mono (Icc_subset_Icc_right ht))).trans hK
  exact ⟨by change 0 < z.im; linarith [hI.1],
    ConformalImage.notMem_of_lt_norm_sub (x := 0) (by simpa using hb) (by simp; linarith)⟩

/-- On a bounded prefix window, a supplied continuous driver and one
continuous surviving high-bump mean force the integer shift to be constant
at all positive-capacity dense cuts within the window. -/
theorem integer_shift_constant_window {a : HalfPath} (ha : a.valid) {q p : ℝ}
    (hq : 0 < q) (hp : 0 < p) {w : Word} (hw : w.legal) (b : ℝ)
    {S : Set ℝ≥0} (hS : Dense S) {W W₀ : ℝ≥0 → ℝ} (hW₀ : a.capContinuous W₀) (hW : EqOn W₀ W S)
    (n : ℝ≥0 → ℤ) (m : ℝ≥0 → HTest → ℝ)
    (hf : ∀ t ∈ S, a.formula q w b t (W t) (n t*p) (m t))
    {T : ℝ≥0} {R r : ℝ} (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 8*R+2 < r)
    (hm : ContinuousOn (fun t => m t (highBump r (by linarith))) (Iic T))
    {t u : ℝ≥0} (ht : t ∈ S) (hu : u ∈ S) (htT : t < T) (huT : u < T)
    (htpos : 0 < a.cap t) (hupos : 0 < a.cap u) : n t = n u := by
  let z := (r : ℂ)*I
  let φ := highBump r (by linarith)
  let μ := fun t => m t φ/GFF.bumpMass
  let A := fun t => a.weightedArgs w .left t (a.g t z)+a.weightedArgs w .right t (a.g t z)
  let B := fun t => (a.g t z-a.edge .right t).arg-(a.g t z-a.edge .left t).arg
  let K := fun t => ((b-μ t-chi q*a.argDeriv t z)*Real.sqrt q-2*(a.g t z-W₀ t).arg-A t)/(p*B t)
  let D : Set ℝ≥0 := {t | 0 < a.cap t} ∩ Iio T
  have hD : IsOpen D := (isOpen_lt continuous_const (n29_3 a ha).2.2.1).inter isOpen_Iio
  have hcD : IsPreconnected D := by
    apply Set.OrdConnected.isPreconnected
    refine ⟨fun s hs u hu v hv => ⟨hs.1.trans_le ((n29_3 a ha).2.2.2.1 hv.1),hv.2.trans_lt hu.2⟩⟩
  have hsub : D ⊆ Iic T := fun v hv => (show v < T from hv.2).le
  have hr' : 8*R < r := by linarith
  have harg := high_read_continuous ha hR hK hr'
  have hA : ContinuousOn A (Iic T) := (high_weightedArgs_continuous ha hR hK hr' hw .left).add
    (high_weightedArgs_continuous ha hR hK hr' hw .right)
  have hB : ContinuousOn B (Iic T) := (high_mark_arg_continuous ha hR hK hr' (edge_continuous ha .right).continuousOn).sub
    (high_mark_arg_continuous ha hR hK hr' (edge_continuous ha .left).continuousOn)
  have hWarg := high_mark_arg_continuous ha hR hK hr' (capContinuous_continuous ha hW₀).continuousOn
  have hBne (v : ℝ≥0) (hv : v ∈ D) : B v ≠ 0 := by
    have hE : z ∈ a.exterior v := highBump_survives ha hR hK hr hv.2.le (mem_closedBall_self zero_le_one)
    have hH := (actual_mapOut ha v).1.2.mapsTo (by rwa [←exterior_eq_fill ha] : z ∈ H \ fillH (a.track v))
    intro hzero
    have he := arg_real_sub_injective (show 0 < (a.g v z).im from hH) (sub_eq_zero.1 hzero)
    exact (ne_of_gt ((n29_3 a ha).2.2.2.2.2.2.1 v hv.1)) he
  have hKc : ContinuousOn K D := by
    apply ContinuousOn.div
    · exact (((continuousOn_const.sub (hm.div_const _)).sub
        (continuousOn_const.mul harg.2)).mul continuousOn_const |>.sub
        (continuousOn_const.mul hWarg) |>.sub hA).mono hsub
    · exact (continuousOn_const.mul hB).mono hsub
    · exact fun v hv => mul_ne_zero hp.ne' (hBne v hv)
  have hread (v : ℝ≥0) (hv : v ∈ D ∩ S) : K v = n v := by
    have hE := highBump_survives ha hR hK hr hv.1.2.le
    have hh := formula_bump_read ha (hf v hv.2) zero_lt_one hE
    change m v φ = _ at hh
    rw [one_pow,one_mul] at hh
    have hμ : μ v = a.forceMean q w b v (W v) (n v*p) z := by
      unfold μ
      rw [hh,mul_div_cancel_right₀ _ GFF.bumpMass_pos.ne']
    unfold K B A
    rw [hμ,hW hv.2]
    unfold HalfPath.forceMean
    apply (div_eq_iff (mul_ne_zero hp.ne' (hBne v hv.1))).2
    have hs := Real.sqrt_pos.2 hq
    field_simp [hs.ne']
    ring
  have he := integer_read_constant hD hcD hS hKc (fun v hv => ⟨n v,hread v hv⟩)
    (show t ∈ D from ⟨htpos,htT⟩) (show u ∈ D from ⟨hupos,huT⟩)
  rw [hread t ⟨⟨htpos,htT⟩,ht⟩,hread u ⟨⟨hupos,huT⟩,hu⟩] at he
  exact_mod_cast he

/-- In the Green-bracket branch the integer is almost surely constant across
all positive-capacity dense cuts, using only countably many actual bump means. -/
theorem ae_integer_shift_constant {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} (hX : ∀ᵐ x ∂P, (X x).valid)
    {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal) (b : ℝ)
    {S : Ω → Set ℝ≥0} {W : Ω → ℝ≥0 → ℝ} {n : Ω → ℝ≥0 → ℤ} {p : ℝ}
    {M : ChordMeans Ω} (hs : ∀ᵐ x ∂P, Dense (S x) ∧ 0 ∈ S x ∧
      ∀ t ∈ S x, (X x).formula q w b t (W x t) (n x t*p) (M x t))
    (hp : AllowedShifts P F X w S W n p) (hc : GreenBrackets P F X M) :
    ∀ᵐ x ∂P, ∀ t ∈ S x, ∀ u ∈ S x, 0 < (X x).cap t → 0 < (X x).cap u → n x t = n x u := by
  rcases hp with ⟨_,hzero⟩ | ⟨hp,_,W₀,hW,_⟩
  · filter_upwards [hzero] with x hx t ht u hu _ _
    rw [hx t ht,hx u hu]
  · let φ : ℕ → HTest := fun j => highBump (j+2) (by
      have hj : 0 ≤ (j : ℝ) := by positivity
      linarith)
    have hcont : ∀ᵐ x ∂P, ∀ j : ℕ, ContinuousOn (fun t => M x t (φ j))
      {t | (t : WithTop ℝ≥0) < (X x).lifetime (φ j) (φ j)} :=
      ae_all_iff.2 fun j => (hc.1 (φ j)).1
    filter_upwards [hX,hs,hW,hcont] with x hx hSx hWx hCx t ht u hu htpos hupos
    let T := max t u+1
    have htT : t < T := (le_max_left t u).trans_lt (lt_add_of_pos_right _ (by positivity))
    have huT : u < T := (le_max_right t u).trans_lt (lt_add_of_pos_right _ (by positivity))
    obtain ⟨R,hR,hK⟩ := bounded_prefix_radius hx T
    obtain ⟨j,hj⟩ := exists_nat_gt (8*R+2)
    have hr : 8*R+2 < (j : ℝ)+2 := by linarith
    have hB := highBump_survives hx hR hK hr (t := T) le_rfl
    have hsurv : (X x).survives (φ j) T := (GFF.tsupport_bumpFun_subset zero_lt_one).trans hB
    have hl := (survives_iff_lifetime hx (φ j) (φ j) T).1 ⟨hsurv,hsurv⟩
    have hM : ContinuousOn (fun t => M x t (φ j)) (Iic T) := (hCx j).mono fun v hv =>
      (WithTop.coe_le_coe.2 hv).trans_lt hl
    exact integer_shift_constant_window hx hq hp hw b hSx.1 hWx.1 hWx.2 (n x) (M x)
      hSx.2.2 hR hK hr hM ht hu htT huT htpos hupos

end IGBlueprint.Lib.N29_4
