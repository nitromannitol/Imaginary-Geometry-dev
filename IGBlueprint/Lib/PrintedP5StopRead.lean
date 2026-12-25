import IGBlueprint.Lib.PrintedP5HeightDefs
import IGBlueprint.Lib.PrintedP5Read
import IGBlueprint.Lib.PrintedP5Local
import IGBlueprint.Lib.PrintedP5Means
import IGBlueprint.Lib.PrintedP5A3Closed
import IGBlueprint.Lib.PrintedP5PassStop
import IGBlueprint.Lib.PrintedP5PassGiven
import IGBlueprint.Lib.PrintedP5HeightRead
import IGBlueprint.Lib.N21_3PullMean
import IGBlueprint.Lib.N42_1FinRead
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.N37_3Cond
import IGBlueprint.Lib.N21_2
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N79_1FspShf
import IGBlueprint.Lib.N30_2Ker
import IGBlueprint.Lib.N30_4FinMix
import IGBlueprint.Lib.N27_1FinUni

/-!
# IG IV, Theorem 1.7: one line stopped at any positive stopping time

`offStopRead_of_heights`: the strong form for one line (`OffStopRead`) from the height of the line and from the fact
that the mean off the stopped line is read from the stopped line and the height.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5.StopRead

open IGBlueprint IGBlueprint.Lib IGBlueprint.PrintedP5
open IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N46_2Fin (Arcy size_lt)

/-- Testing a field against a fixed test function is measurable. -/
theorem meas_apply {U : Window} (φ : Test U) : Measurable fun T : Fld U => T φ :=
  (measurable_pi_apply φ).comp (comap_measurable _)

/-! ### Reference sizes -/

/-- The reference sizes `1 / (n + 1)`. -/
def refSize (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem refSize_pos (n : ℕ) : 0 < refSize n := by
  unfold refSize
  positivity

/-- The reference size chosen for a positive size lies below it. -/
theorem refSize_le {t : ℝ} (ht : 0 < t) : refSize ⌈t⁻¹⌉₊ ≤ t := by
  unfold refSize
  have h1 : t⁻¹ ≤ (⌈t⁻¹⌉₊ : ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ (by positivity)]
  have h2 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  nlinarith

/-- Countably many measurable maps, glued along a measurable index, give a measurable map. -/
theorem measurable_glue {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {g : ℕ → X → Y}
    (hg : ∀ n, Measurable (g n)) {i : X → ℕ} (hi : Measurable i) : Measurable fun x => g (i x) x :=
  (measurable_from_prod_countable_left (f := fun y : X × ℕ => g y.2 y.1) fun n => hg n).comp
    (measurable_id.prodMk hi)

/-- A statement almost sure for the law of the field holds almost surely on every sample space. -/
theorem ae_pull {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {h : Ω → X}
    {μ : Measure X} (hh : HasLawOn P h μ) {p : X → Prop} (hp : ∀ᵐ f ∂μ, p f) : ∀ᵐ x ∂P, p (h x) :=
  ae_of_ae_map hh.1 (by rw [hh.2]; exact hp)

theorem pair_eq {X Y : Type} {x x' : X} {y y' : Y} (hx : x = x') (hy : y = y') : (x, y) = (x', y') := by
  rw [hx, hy]

/-! ### The gauge changes a field by a multiple of the period -/

/-- Two fields of the whole plane with the same class differ by a multiple of the period. -/
theorem shift_of_reduce {r : ℝ} {h h' : Fld ⊤} (hr : reduceField r h = reduceField r h') :
    ∃ j : ℤ, h' = shift h (j * r) := by
  have h1 := Quot.eqvGen_exact hr
  clear hr
  induction h1 with
  | rel x y h => exact h
  | refl x => exact ⟨0, by rw [Int.cast_zero, zero_mul, N25_2Pin.shift_zero]⟩
  | symm x y _ ih =>
    obtain ⟨j, hj⟩ := ih
    refine ⟨-j, ?_⟩
    rw [hj, N25_2Pin.shift_shift, Int.cast_neg, neg_mul, add_neg_cancel, N25_2Pin.shift_zero]
  | trans x y z _ _ ih1 ih2 =>
    obtain ⟨j, hj⟩ := ih1
    obtain ⟨l, hl⟩ := ih2
    exact ⟨j + l, by rw [hl, hj, N25_2Pin.shift_shift, Int.cast_add, add_mul]⟩

/-- The field in its gauge is the field shifted by a multiple of the period, and by zero in a proper domain. -/
theorem pin_shift {b : Background} {p : Seed} (hb : offCoreFits b p) (hP : 0 < period p.q) (h : Fld b.U) :
    ∃ j : ℤ, b.gauge.pin h = shift h (j * period p.q) ∧ (b.U ≠ ⊤ → j = 0) := by
  rcases hb with ⟨hb, hU⟩ | rfl
  · rcases hb.1 with ⟨-, -, -, hg⟩ | ⟨hg, -⟩
    · refine ⟨0, ?_, fun _ => rfl⟩
      calc b.gauge.pin h = Gauge.absolute.pin h := by rw [hg]
        _ = h := rfl
        _ = shift h (((0 : ℤ) : ℝ) * period p.q) := by rw [Int.cast_zero, zero_mul, N25_2Pin.shift_zero]
    · exact absurd hg hU
  · obtain ⟨j, hj⟩ := shift_of_reduce (r := period p.q) (h := h)
      (h' := (reduceField (period p.q) h).rep) (N21_2.reduce_rep hP _).symm
    exact ⟨j, hj, fun hne => absurd rfl hne⟩

/-- The characters which are read are the same for the field and for the field in its gauge. -/
theorem cis_pin {b : Background} {p : Seed} (hb : offCoreFits b p) (hP : 0 < period p.q) (h : Fld b.U)
    {φ : Test b.U} (hφ : b.U = ⊤ → resonant (period p.q) φ) : cis (b.gauge.pin h φ) = cis (h φ) := by
  obtain ⟨j, hj, hj0⟩ := pin_shift hb hP h
  rw [hj]
  by_cases hU : b.U = ⊤
  · rcases hb with ⟨-, hU'⟩ | rfl
    · exact absurd hU hU'
    · exact (N21_2.cis_respects (hφ hU) h _ ⟨j, rfl⟩).symm
  · rw [hj0 hU, Int.cast_zero, zero_mul, N25_2Pin.shift_zero]

/-! ### Changing the constant and the line -/

/-- The values on the arcs survive a shift of the field, with the constant moved by the shift up to a multiple
of the period. -/
theorem offLine_shift {U : Window} {p : Seed} {a : OffRay} {J : Set ℝ} {v c c' d : ℝ} {K : Set ℂ}
    {M M' : Fld U} (h : offLine p a J v c K M) (hk : ∀ z ∈ points U \ K, hvalue M' z = hvalue M z + d) {i : ℤ}
    (hd : d = c' - c + i * period p.q) : offLine p a J v c' K M' := by
  subst hd
  intro s r hsr hJ hi
  obtain ⟨E, T, n, h1, h2, h3, h4⟩ := h s r hsr hJ hi
  refine ⟨E, T, n + i, h1, h2, h3, ?_⟩
  intro f G R hR hfc hfi hfd hfm hGc hGe hGr ρ hρ
  obtain ⟨w, hw, he, ho⟩ := h4 f G R hR hfc hfi hfd hfm hGc hGe hGr ρ hρ
  refine ⟨w, hw, ?_, ho⟩
  intro z hz
  rw [he hz]
  dsimp only
  rw [hk (f z) (hfm ⟨hz.1, Metric.ball_subset_ball hρ.2.le hz.2⟩)]
  push_cast
  ring

/-- The values on the arcs pass to any other line with the same stopped line. -/
theorem offLine_of_same {U : Window} {p : Seed} {a b : OffRay} {S v c : ℝ} {K : Set ℂ} {M : Fld U}
    (ha : Arcy a) (hb : Arcy b) (hS : 0 < S) (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = S)
    (h : offStopped a S = offStopped b S) (hl : offLine p a (Icc 0 (offTime a S)) v c K M) :
    offLine p b (Icc 0 (offTime b S)) v c K M := by
  have hbS := reached_of_eq ha.1 hS hs h
  have hF := follow hb ha hS hbS h.symm
  have hTs := (offTime_least hb.1 hbS).1
  intro s r hsr hJ hi
  have hsmem : s ∈ Icc 0 (offTime b S) := hJ ⟨le_rfl, hsr.le⟩
  have hrmem : r ∈ Icc 0 (offTime b S) := hJ ⟨hsr.le, le_rfl⟩
  have hx0 : 0 ≤ b.size s := by
    have h1 := size_mono hb le_rfl hsmem.1
    rwa [size_start hb.1] at h1
  have hxy : b.size s < b.size r := size_lt hb hsmem.1 hsr
  have hyS : b.size r ≤ S := (size_mono hb hrmem.1 hrmem.2).trans_eq hTs.2
  have hs'r' : offTime a (b.size s) < offTime a (b.size r) := hF.mono hsmem hrmem hsr
  have hxm := time_mem ha hs (x := b.size s) ⟨hx0, hxy.le.trans hyS⟩
  have hym := time_mem ha hs (x := b.size r) ⟨hx0.trans hxy.le, hyS⟩
  have hIcc : Icc (offTime a (b.size s)) (offTime a (b.size r)) ⊆ Icc 0 (offTime a S) :=
    Icc_subset_Icc hxm.1.1 hym.1.2
  have hsurj : Icc (offTime a (b.size s)) (offTime a (b.size r)) ⊆
      (fun t => offTime a (b.size t)) '' Icc s r :=
    intermediate_value_Icc hsr.le (hF.cont.mono hJ)
  have hai : InjOn a.pos (Icc (offTime a (b.size s)) (offTime a (b.size r))) := by
    intro u hu w hw he
    obtain ⟨u0, hu0, rfl⟩ := hsurj hu
    obtain ⟨w0, hw0, rfl⟩ := hsurj hw
    have e1 : a.u (offTime a (b.size u0)) = b.u u0 := hF.pos u0 (hJ hu0)
    have e2 : a.u (offTime a (b.size w0)) = b.u w0 := hF.pos w0 (hJ hw0)
    have : u0 = w0 := hi hu0 hw0 (by
      show Complex.exp (b.u u0) = Complex.exp (b.u w0)
      rw [← e1, ← e2]
      exact he)
    rw [this]
  have hpiece : b.piece s r = a.piece (offTime a (b.size s)) (offTime a (b.size r)) := by
    have h4 := piece_same hb ha hS hbS h.symm hx0 hxy hyS
    rwa [offTime_size hb hsmem.1, offTime_size hb hrmem.1] at h4
  have hpos : a.pos (offTime a (b.size s)) = b.pos s := congrArg Complex.exp (hF.pos s hsmem)
  obtain ⟨E, T, n, h1, h2, h3, h4⟩ := hl _ _ hs'r' hIcc hai
  refine ⟨E, T, n, h1, h2, by rw [h3, hpiece, hpos], ?_⟩
  intro f G R hR hfc hfi hfd hfm hGc hGe hGr ρ hρ
  have hGr' : ∀ y ∈ Ioo (-R) R, ∃ t ∈ Ioo (offTime a (b.size s)) (offTime a (b.size r)), G y = a.u t :=
    fun y hy => by
      obtain ⟨t, ht, he⟩ := hGr y hy
      have htm : t ∈ Icc 0 (offTime b S) := hJ (Ioo_subset_Icc_self ht)
      refine ⟨offTime a (b.size t), ⟨hF.mono hsmem htm ht.1, hF.mono htm hrmem ht.2⟩, ?_⟩
      rw [he]
      exact (hF.pos t htm).symm
  have o := h4 f G R hR hfc hfi hfd hfm hGc hGe hGr' ρ hρ
  rwa [hpos] at o

/-! ### The outer boundary values -/

/-- In a proper domain the mean given a record has the outer boundary values. -/
theorem outer_of_mean {b : Background} {p : Seed} (hb : b.fits p) (hU : b.U ≠ ⊤) [IsProbabilityMeasure b.law]
    {X : Type} [MeasurableSpace X] {S : Fld b.U → X} {A : Fld b.U → Window} {M : Fld b.U → Fld b.U}
    (hM : SplitMean b b.law (readSigma b.law S) id A M) {K : Fld b.U → Set ℂ}
    (hK : ∀ᵐ f ∂b.law, K f ⊆ points b.U ∧ points (A f) = points b.U \ K f) :
    ∀ᵐ f ∂b.law, offOuter b.U b.m (K f) (M f) := by
  rcases hb.1 with ⟨hG, -, hm, hg⟩ | ⟨hg, -⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hM
    have h3' : Recorded b.law (readSigma b.law S) (Gauge.absolute.pin ∘ M) := by
      rw [← hg]
      exact h3
    have hM' : SplitMean (Background.proper b.U b.m) b.law (readSigma b.law S) id A M :=
      ⟨h1, h2, h3', h4, h5⟩
    have hh : HasLawOn b.law id (gffLaw b.U b.m) :=
      ⟨aemeasurable_id, by rw [Measure.map_id]; exact ite_eq_right hU⟩
    exact offOuter_of_splitMean_closed hG hU hm hh hM' hK
  · exact absurd hg hU

/-! ### What holds for almost every field -/

/-- What a mean `Mf` read from a stopped line `c` and an integer `k` must satisfy. -/
def ReadGood (b : Background) (p : Seed) (v : ℝ) (Mf : Curve × ℤ → Fld b.U) (c : Curve) (k : ℤ) : Prop :=
  offOuter b.U b.m (offSet c) (Mf (c, k)) ∧ ∀ a : OffRay, Arcy a → offStopped a (curveSize c) = c →
    offLine p a (Icc 0 (offTime a (curveSize c))) v ((k : ℝ) * period p.q) (offSet c) (Mf (c, k))

/-- **The values off the stopped line.** For almost every field, the mean read from the stopped line and the
integer has the outer boundary values and the values of the height on every arc. -/
theorem field_good {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u : ℂ} (hu : Complex.exp u ∈ points b.U) {v : ℝ}
    {F : Fld b.U → OffRay} {W : ArcRule} {N : ℝ → Fld b.U → ℤ} {T : Fld b.U → ℝ} {M : Fld b.U → Fld b.U}
    (hF : OffGraph b p u v F) (hN : IsHeight b p v F W N) (hT : LineStop b F T) (hM : LineMean b F T M)
    {Mf : Curve × ℤ → Fld b.U} {H₀ : Fld b.U → Curve} {K : Fld b.U → ℤ}
    (hH₀ : ∀ᵐ f ∂b.law, H₀ f = offStopped (F f) (T f))
    (hE : ∀ᵐ f ∂b.law, b.gauge.pin (M f) = Mf (H₀ f, K f)) :
    ∀ᵐ f ∂b.law, ReadGood b p v Mf (H₀ f) (K f) := by
  have hflow : flowing p.q := ⟨hp.1, hk⟩
  have hP : 0 < period p.q := Lib.N26_1.period_pos hflow
  haveI : IsProbabilityMeasure b.law := Bgd.isProb (bgd_of_fits hb) hp hflow
  obtain ⟨m, -, -, hread⟩ := hN.line T hT M hM
  have hread' := ae_all_iff.2 fun n : ℕ => hread (refSize n) (refSize_pos n)
  have hloc := (offStopped_local hb hp hk h0 hu hF hT.1 hT.2).2.1
  have hout : ∀ᵐ f ∂b.law, b.U ≠ ⊤ → offOuter b.U b.m (offSet (offStopped (F f) (T f))) (M f) := by
    by_cases hU : b.U = ⊤
    · exact ae_of_all _ fun _ h => absurd hU h
    · rcases hb with ⟨hfit, -⟩ | rfl
      · have hK : ∀ᵐ f ∂b.law, offSet (offStopped (F f) (T f)) ⊆ points b.U ∧
            points (win (points b.U \ offSet (offStopped (F f) (T f)))) =
              points b.U \ offSet (offStopped (F f) (T f)) := by
          filter_upwards [hloc, line_good hF] with f h1 h2
          exact ⟨h1.2.2.1, (isOpen_off (b := b) h2.1.1 (T f)).interior_eq⟩
        filter_upwards [outer_of_mean hfit hU hM.mean hK] with f hf _
        exact hf
      · exact absurd rfl hU
  filter_upwards [hread', hout, hE, hH₀, hT.2, line_good hF, hM.mean.2.2.2.1] with f h1 h2 h3 h4 h5 h6 h7
  have r := (h1 ⌈(T f)⁻¹⌉₊ (refSize_le h5.1)).offLine
  have hopen := isOpen_off (b := b) h6.1.1 (T f)
  have hharm : HarmonicDist (M f) (points b.U \ offSet (offStopped (F f) (T f))) := by
    have h7' : HarmonicDist (M f) (points (win (points b.U \ offSet (offStopped (F f) (T f))))) := h7
    have e : points (win (points b.U \ offSet (offStopped (F f) (T f)))) =
        points b.U \ offSet (offStopped (F f) (T f)) := hopen.interior_eq
    rwa [e] at h7'
  obtain ⟨j, hj, hj0⟩ := pin_shift hb hP (M f)
  have hval := Lib.N79_1Fsp.hvalue_shift hopen sdiff_subset hharm (j * period p.q)
  unfold ReadGood
  rw [← h3, hj, h4, curveSize_stopped h6.1.1 h5.2]
  refine ⟨?_, fun a ha hae => ?_⟩
  · by_cases hU : b.U = ⊤
    · exact ⟨hval.1, fun h => absurd hU h⟩
    · rw [hj0 hU, Int.cast_zero, zero_mul, N25_2Pin.shift_zero]
      exact h2 hU
  · exact offLine_of_same h6.1 ha h5.1 h5.2 hae.symm
      (offLine_shift r hval.2 (i := j - K f + (N (refSize ⌈(T f)⁻¹⌉₊) f + m f)) (by push_cast; ring))

/-- **The integer is read from the stopped line and the mean in its gauge.** -/
theorem exists_kappa {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    {u : ℂ} {v : ℝ} {F : Fld b.U → OffRay} {W : ArcRule} {N : ℝ → Fld b.U → ℤ} {T : Fld b.U → ℝ}
    {M : Fld b.U → Fld b.U} (hF : OffGraph b p u v F) (hN : IsHeight b p v F W N) (hT : LineStop b F T)
    (hM : LineMean b F T M) :
    ∃ κ : Curve × Fld b.U → ℤ, Measurable κ ∧ ∀ᵐ f ∂b.law,
      (if b.U = ⊤ then 0 else N (refSize ⌈(T f)⁻¹⌉₊) f) = κ (offStopped (F f) (T f), b.gauge.pin (M f)) := by
  by_cases hU : b.U = ⊤
  · exact ⟨fun _ => 0, measurable_const, ae_of_all _ fun f => if_pos hU⟩
  · choose g hg hge using fun n : ℕ => read_height_of_mean hb hp hk hF hN hT hM (refSize_pos n) hU
    refine ⟨fun y => g ⌈(curveSize y.1)⁻¹⌉₊ y,
      measurable_glue hg (measurable_curveSize.comp measurable_fst).inv.nat_ceil, ?_⟩
    filter_upwards [ae_all_iff.2 hge, hT.2, line_good hF] with f h1 h2 h3
    rw [if_neg hU]
    show _ = g ⌈(curveSize (offStopped (F f) (T f)))⁻¹⌉₊ (offStopped (F f) (T f), b.gauge.pin (M f))
    rw [curveSize_stopped h3.1.1 h2.2]
    exact h1 _ (refSize_le h2.1)

/-- **The characters given the stopped line and the integer**, on the space of the field. -/
theorem field_cond {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    {u : ℂ} {v : ℝ} {F : Fld b.U → OffRay} {T : Fld b.U → ℝ} {M : Fld b.U → Fld b.U}
    (hF : OffGraph b p u v F) (hM : LineMean b F T M) {K : Fld b.U → ℤ} (hK : Measurable K)
    {H₀ : Fld b.U → Curve} (hH₀m : Measurable H₀) {Mf : Curve × ℤ → Fld b.U} (hMf : Measurable Mf)
    (hH₀ : ∀ᵐ f ∂b.law, H₀ f = offStopped (F f) (T f))
    (hE : ∀ᵐ f ∂b.law, b.gauge.pin (M f) = Mf (H₀ f, K f))
    {κ : Curve × Fld b.U → ℤ} (hκ : Measurable κ)
    (hKκ : ∀ᵐ f ∂b.law, K f = κ (offStopped (F f) (T f), b.gauge.pin (M f)))
    {φ : Test b.U} (hφ : b.U = ⊤ → resonant (period p.q) φ) :
    condExp (readSigma b.law fun f => (H₀ f, K f)) b.law (fun f => cis (f φ)) =ᵐ[b.law]
      fun f => charGaussian (Mf (H₀ f, K f) φ) (greenCov (points b.U \ closure (offSet (H₀ f))) φ φ) := by
  have hflow : flowing p.q := ⟨hp.1, hk⟩
  have hP : 0 < period p.q := Lib.N26_1.period_pos hflow
  haveI : IsProbabilityMeasure b.law := Bgd.isProb (bgd_of_fits hb) hp hflow
  have hGle := N42_1Fin.readSigma_le (P := b.law) fun f => (offStopped (F f) (T f), b.gauge.pin (M f))
  have hG'G : (readSigma b.law fun f => (H₀ f, K f)) ≤
      readSigma b.law fun f => (offStopped (F f) (T f), b.gauge.pin (M f)) :=
    N42_1Fin.readSigma_mono_of (f := fun y => (y.1, κ y)) (measurable_fst.prodMk hκ) (by
      filter_upwards [hH₀, hKκ] with f h1 h2
      exact pair_eq h1 h2)
  have hLm : Measurable[readSigma b.law fun f => (offStopped (F f) (T f), b.gauge.pin (M f))]
      fun f => Mf (H₀ f, K f) φ :=
    N42_1Fin.measurable_readSigma_of (f := fun y => Mf (y.1, κ y) φ)
      ((meas_apply φ).comp (hMf.comp (measurable_fst.prodMk hκ)))
      ((meas_apply φ).comp (hMf.comp (hH₀m.prodMk hK))) (by
        filter_upwards [hH₀, hKκ] with f h1 h2
        exact congrArg (fun y : Curve × ℤ => Mf y φ) (pair_eq h1 h2))
  have hres : condExp (readSigma b.law fun f => (offStopped (F f) (T f), b.gauge.pin (M f))) b.law
      (fun f => cis ((f - M f) φ)) =ᵐ[b.law]
      fun f => charGaussian 0 (greenCov (points (win (points b.U \ offSet (offStopped (F f) (T f))))) φ φ) :=
    hM.mean.2.2.2.2.2.2 φ
  have hsplit : (fun f : Fld b.U => cis (f φ)) =ᵐ[b.law]
      fun f => Complex.exp (Complex.I * ((Mf (H₀ f, K f) φ : ℝ) : ℂ)) * cis ((f - M f) φ) := by
    filter_upwards [hE] with f hf
    have e1 : Complex.exp (Complex.I * ((Mf (H₀ f, K f) φ : ℝ) : ℂ)) = cis (M f φ) := by
      rw [← hf, ← cis_pin hb hP (M f) hφ]
      unfold cis
      rw [mul_comm]
    rw [e1, ← N21_2.cis_add]
    congr 1
    show f φ = M f φ + (f φ - M f φ)
    ring
  have hfin : (fun f : Fld b.U => Complex.exp (Complex.I * ((Mf (H₀ f, K f) φ : ℝ) : ℂ)) *
      condExp (readSigma b.law fun f => (offStopped (F f) (T f), b.gauge.pin (M f))) b.law
        (fun f => cis ((f - M f) φ)) f) =ᵐ[b.law]
      fun f => charGaussian (Mf (H₀ f, K f) φ) (greenCov (points b.U \ closure (offSet (H₀ f))) φ φ) := by
    filter_upwards [hres, hH₀, line_good hF] with f h1 h2 h3
    rw [h1]
    have e : points (win (points b.U \ offSet (offStopped (F f) (T f)))) =
        points b.U \ closure (offSet (H₀ f)) := by
      rw [h2, (isClosed_offSet h3.1.1 (T f)).closure_eq]
      exact (isOpen_off (b := b) h3.1.1 (T f)).interior_eq
    rw [e]
    unfold charGaussian
    rw [← Complex.exp_add]
    congr 1
    rw [Complex.ofReal_zero]
    ring
  have hgr : Measurable fun D : Curve => greenCov (points b.U \ closure (offSet D)) φ φ :=
    measurable_green_closure b.U (fun C hC => measurableSet_disjoint_offSet hC) φ
  have hq : Measurable fun y : Curve × ℤ =>
      charGaussian (Mf y φ) (greenCov (points b.U \ closure (offSet y.1)) φ φ) :=
    N30_4Fin.measurable_charGaussian ((meas_apply φ).comp hMf) (hgr.comp measurable_fst)
  have hΦG' : Measurable[readSigma b.law fun f => (H₀ f, K f)]
      fun f => charGaussian (Mf (H₀ f, K f) φ) (greenCov (points b.U \ closure (offSet (H₀ f))) φ φ) :=
    N42_1Fin.measurable_readSigma_of hq (hq.comp (hH₀m.prodMk hK)) (ae_of_all _ fun _ => rfl)
  have h_G := (condExp_congr_ae hsplit).trans
    ((N37_3.condExp_phase_mul hGle hLm (fun f => cis ((f - M f) φ))).trans hfin)
  have hΦi := integrable_condExp.congr h_G
  exact (condExp_condExp_of_le hG'G hGle).symm.trans ((condExp_congr_ae h_G).trans
    (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (hG'G.trans hGle) hΦG'.stronglyMeasurable hΦi)))

end IGBlueprint.PrintedP5.StopRead

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib

/-- **One line, stopped at any positive stopping time**, from its height. -/
theorem offStopRead_of_heights {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u : ℂ} (hu : Complex.exp u ∈ points b.U) {v : ℝ}
    (hex : ∀ F : Fld b.U → OffRay, OffGraph b p u v F →
      ∃ (W : ArcRule) (N : ℝ → Fld b.U → ℤ), IsHeight b p v F W N)
    (hmean : ∀ (F : Fld b.U → OffRay) (W : ArcRule) (N : ℝ → Fld b.U → ℤ), OffGraph b p u v F →
      IsHeight b p v F W N → ∀ (T : Fld b.U → ℝ) (M : Fld b.U → Fld b.U), LineStop b F T → LineMean b F T M →
      ∀ q : ℝ, 0 < q → ∃ g : Curve × ℤ → Fld b.U, Measurable g ∧ ∀ᵐ f ∂b.law, q ≤ T f →
        b.gauge.pin (M f) = g (offStopped (F f) (T f), if b.U = ⊤ then 0 else N q f)) :
    OffStopRead b p u v := by
  intro F hF Ω _ P h hP hh a τ hτ hpos
  haveI := hP
  have hflow : flowing p.q := ⟨hp.1, hk⟩
  haveI : IsProbabilityMeasure b.law := Bgd.isProb (bgd_of_fits hb) hp hflow
  haveI : StandardBorelSpace (Fld b.U) := LQGMetric.standardBorelSpace_distOn _
  obtain ⟨T, hTm, hT1, hT2, hTτ⟩ := offStop_on_field hb hp hk h0 hu hF hh hτ hpos
  have hT : LineStop b F T := ⟨hT1, hT2⟩
  obtain ⟨W, N, hN⟩ := hex F hF
  obtain ⟨M, hM⟩ := exists_lineMean hb hp hk h0 hu hF hT
  choose g hg hge using fun n : ℕ =>
    hmean F W N hF hN T M hT hM (StopRead.refSize n) (StopRead.refSize_pos n)
  obtain ⟨κ, hκ, hKκ⟩ := StopRead.exists_kappa hb hp hk hF hN hT hM
  -- the integer: the height at the reference size below the stopping time, and zero in the plane
  obtain ⟨K, hKd⟩ : ∃ K : Fld b.U → ℤ,
      K = fun f => if b.U = ⊤ then 0 else N (StopRead.refSize ⌈(T f)⁻¹⌉₊) f := ⟨_, rfl⟩
  have hKm : Measurable K := by
    rw [hKd]
    by_cases hU : b.U = ⊤
    · simp only [if_pos hU]
      exact measurable_const
    · simp only [if_neg hU]
      exact StopRead.measurable_glue (g := fun n => N (StopRead.refSize n)) (fun n => hN.meas _)
        hTm.inv.nat_ceil
  have hK0 : b.U = ⊤ → ∀ f, K f = 0 := fun hU f => by
    rw [hKd]
    exact if_pos hU
  have hKK : ∀ᵐ f ∂b.law, K f = κ (offStopped (F f) (T f), b.gauge.pin (M f)) := by
    rw [hKd]
    exact hKκ
  -- a measurable version of the stopped line
  obtain ⟨H₀, hH₀m, hH₀⟩ : ∃ H₀ : Fld b.U → Curve, Measurable H₀ ∧
      ∀ᵐ f ∂b.law, H₀ f = offStopped (F f) (T f) :=
    ⟨_, hM.reads.1.measurable_mk, hM.reads.1.ae_eq_mk.symm⟩
  -- the mean, glued over the reference sizes
  obtain ⟨Mf, hMfd⟩ : ∃ Mf : Curve × ℤ → Fld b.U, Mf = fun y => g ⌈(curveSize y.1)⁻¹⌉₊ y := ⟨_, rfl⟩
  have hMf : Measurable Mf := by
    rw [hMfd]
    exact StopRead.measurable_glue hg (measurable_curveSize.comp measurable_fst).inv.nat_ceil
  have hE : ∀ᵐ f ∂b.law, b.gauge.pin (M f) = Mf (H₀ f, K f) := by
    filter_upwards [ae_all_iff.2 hge, hT2, line_good hF, hH₀] with f h1 h2 h3 h4
    rw [hMfd, hKd]
    show _ = g ⌈(curveSize (H₀ f))⁻¹⌉₊
      (H₀ f, if b.U = ⊤ then 0 else N (StopRead.refSize ⌈(T f)⁻¹⌉₊) f)
    rw [h4, curveSize_stopped h3.1.1 h2.2]
    exact h1 _ (StopRead.refSize_le h2.1)
  have hHx : ∀ᵐ x ∂P, H₀ (h x) = offStopped (F (h x)) (τ x) := by
    filter_upwards [StopRead.ae_pull hh hH₀, hTτ] with x h1 h2
    rw [h1, h2]
  have hgoodP := StopRead.ae_pull hh (line_good hF)
  refine ⟨K, hKm, hK0, ?_⟩
  intro H J
  refine ⟨fun c => condDistrib K H₀ b.law c, Mf, ?_, hMf, ?_, ?_⟩
  · exact N27_1Fin.given_congr (given_on_field hh (N30_4Fin.given_cond hH₀m.aemeasurable hKm.aemeasurable)) hHx
  · have hgood := StopRead.field_good hb hp hk h0 hu hF hN hT hM hH₀ hE
    have h1 : ∀ᵐ y ∂(b.law.map fun f => (H₀ f, K f)), StopRead.ReadGood b p v Mf y.1 y.2 :=
      AeFactor.ae_map_of_ae (hH₀m.prodMk hKm) hgood
    rw [← compProd_map_condDistrib hH₀m.aemeasurable hKm.aemeasurable] at h1
    have h2 := Measure.ae_ae_of_ae_compProd (p := fun y : Curve × ℤ => StopRead.ReadGood b p v Mf y.1 y.2) h1
    have h3 : ∀ᵐ f ∂b.law, ∀ᵐ k ∂condDistrib K H₀ b.law (H₀ f), StopRead.ReadGood b p v Mf (H₀ f) k :=
      ae_of_ae_map hH₀m.aemeasurable h2
    filter_upwards [StopRead.ae_pull hh h3, hgoodP, hHx, hpos] with x h6 h7 h8 h9
    rw [h8] at h6
    have hcs : curveSize (offStopped (F (h x)) (τ x)) = τ x := curveSize_stopped h7.1.1 h9.2
    filter_upwards [h6] with k hk
    refine ⟨hk.1, ?_⟩
    have hl := hk.2 (F (h x)) h7.1 (by rw [hcs])
    rwa [hcs] at hl
  · intro φ hφ
    have hcl := StopRead.field_cond hb hp hk hF hM hKm hH₀m hMf hH₀ hE hκ hKK hφ
    obtain ⟨R, hRm, hRe⟩ : ∃ R : Ω → Fld b.U, Measurable R ∧ h =ᵐ[P] R :=
      ⟨hh.1.mk h, hh.1.measurable_mk, hh.1.ae_eq_mk⟩
    have hmapR : P.map R = b.law := (Measure.map_congr hRe).symm.trans hh.2
    have hπ : Measurable fun f : Fld b.U => (H₀ f, K f) := hH₀m.prodMk hKm
    have hcis : Measurable fun f : Fld b.U => cis (f φ) := by
      unfold cis
      exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (StopRead.meas_apply φ)).mul_const _)
    have hgr : Measurable fun D : Curve => greenCov (points b.U \ closure (offSet D)) φ φ :=
      measurable_green_closure b.U (fun C hC => measurableSet_disjoint_offSet hC) φ
    have hq : Measurable fun y : Curve × ℤ =>
        charGaussian (Mf y φ) (greenCov (points b.U \ closure (offSet y.1)) φ φ) :=
      N30_4Fin.measurable_charGaussian ((StopRead.meas_apply φ).comp hMf) (hgr.comp measurable_fst)
    have hbi : Integrable (fun f : Fld b.U => cis (f φ)) (P.map R) :=
      (integrable_const (1 : ℝ)).mono' hcis.aestronglyMeasurable (ae_of_all _ fun f => by
        unfold cis
        exact (Complex.norm_exp_ofReal_mul_I _).le)
    have he : condExp (readSigma (P.map R) fun f => (H₀ f, K f)) (P.map R) (fun f : Fld b.U => cis (f φ))
        =ᵐ[P.map R] (fun y : Curve × ℤ =>
          charGaussian (Mf y φ) (greenCov (points b.U \ closure (offSet y.1)) φ φ)) ∘
          fun f : Fld b.U => (H₀ f, K f) := by
      rw [hmapR]
      exact hcl
    have hpull := N21_3.pull_condExp_record hRm hπ hq hcis hbi (integrable_condExp.congr he) he
    have hsig : (readSigma P fun x => (H x, J x)) = readSigma P ((fun f : Fld b.U => (H₀ f, K f)) ∘ R) := by
      refine N42_1Fin.readSigma_congr ?_
      filter_upwards [hHx, hRe] with x h1 h2
      show (offStopped (F (h x)) (τ x), K (h x)) = (H₀ (R x), K (R x))
      rw [← h1, h2]
    rw [hsig]
    have hb' : (fun x => cis (h x φ)) =ᵐ[P] (fun f : Fld b.U => cis (f φ)) ∘ R := by
      filter_upwards [hRe] with x hx
      show cis (h x φ) = cis (R x φ)
      rw [hx]
    refine (condExp_congr_ae hb').trans (hpull.trans ?_)
    filter_upwards [hHx, hRe, hgoodP] with x h1 h2 h3
    show charGaussian (Mf (H₀ (R x), K (R x)) φ) (greenCov (points b.U \ closure (offSet (H₀ (R x)))) φ φ) =
      charGaussian (Mf (offStopped (F (h x)) (τ x), K (h x)) φ)
        (greenCov (points b.U \ offSet (offStopped (F (h x)) (τ x))) φ φ)
    rw [← h2, h1, (isClosed_offSet h3.1.1 (τ x)).closure_eq]

end IGBlueprint.PrintedP5
