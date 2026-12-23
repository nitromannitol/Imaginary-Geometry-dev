import IGBlueprint.Lib.N79_1RingCode

/-! Borel versions, in the data of a cut, of the functions which the ring map defines on the strip. -/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology Real
open IGBlueprint.Lib.N79_1Cross IGBlueprint.Lib.N79_1Disk IGBlueprint.Lib.N79_1RingCode
  IGBlueprint.Lib.N79_1Edge

noncomputable section

namespace IGBlueprint.Lib.N79_1RingVersion

/-- The limit of the sums of the increments of the logarithm from the base point. -/
def liftApprox (F : ℂ → ℂ) (s : ℝ) (w : ℂ) : ℂ := limUnder atTop fun m => Lsum F s w m

theorem liftApprox_eq {F ζ : ℂ → ℂ} {s : ℝ} (hs : 0 < s) (h0 : ∀ w ∈ strip s, F w ≠ 0)
    (hζ : ContinuousOn ζ (strip s)) (hζe : ∀ w ∈ strip s, Complex.exp (ζ w) = F w)
    (hζ0 : Tendsto ζ (𝓝[strip s] (s : ℂ)) (𝓝 0)) {w : ℂ} (hw : w ∈ strip s) : liftApprox F s w = ζ w :=
  ((tendsto_const_nhds.congr' ((eventually_Lsum hs h0 hζ hζe hζ0 hw).mono fun _ h => h.symm))).limUnder_eq

variable {Y : Type*} [MeasurableSpace Y]

theorem measurable_liftApprox {F : Y → ℂ → ℂ} {s : Y → ℝ} (hF : Measurable fun p : Y × ℂ => F p.1 p.2)
    (hs : Measurable s) : Measurable fun p : Y × ℂ => liftApprox (F p.1) (s p.1) p.2 := by
  have hbase : ∀ m : ℕ, Measurable fun p : Y × ℂ => (base (s p.1) m : ℂ) := fun m =>
    Complex.measurable_ofReal.comp ((hs.comp measurable_fst).mul_const _)
  have hc : ∀ w : Y × ℂ → ℂ, Measurable w → Measurable fun p => F p.1 (w p) := fun w hw =>
    hF.comp (measurable_fst.prodMk hw)
  refine (StronglyMeasurable.limUnder fun m => ?_).measurable
  refine Measurable.stronglyMeasurable ?_
  unfold Lsum
  refine (Complex.measurable_log.comp (hc _ (hbase m))).add (Finset.measurable_sum _ fun j _ => ?_)
  exact Complex.measurable_log.comp
    ((hc _ ((hbase m).add (measurable_const.mul (measurable_snd.sub (hbase m))))).div
      (hc _ ((hbase m).add (measurable_const.mul (measurable_snd.sub (hbase m))))))

/-- The derivative read from the difference quotients at countably many steps. -/
def derivApprox (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  limUnder atTop fun n : ℕ => (F (w + 1 / ((n : ℂ) + 1)) - F w) / (1 / ((n : ℂ) + 1))

theorem derivApprox_eq {F : ℂ → ℂ} {w : ℂ} (h : DifferentiableAt ℂ F w) : derivApprox F w = deriv F w := by
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => ?_⟩
    exact one_div_ne_zero (Nat.cast_add_one_ne_zero n)
  refine ((h.hasDerivAt.tendsto_slope_zero.comp ht).congr fun n => ?_).limUnder_eq
  simp only [Function.comp_apply, smul_eq_mul, one_div]
  exact (div_eq_inv_mul _ _).symm

theorem measurable_derivApprox {F : Y → ℂ → ℂ} (hF : Measurable fun p : Y × ℂ => F p.1 p.2) :
    Measurable fun p : Y × ℂ => derivApprox (F p.1) p.2 := by
  refine (StronglyMeasurable.limUnder fun n => ?_).measurable
  refine Measurable.stronglyMeasurable ?_
  exact ((hF.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub hF).div measurable_const

/-- A continuous argument of `g` which tends to 0 at `s` is the limit of the increments of `g / ‖g‖`. -/
theorem arg_eq {g : ℂ → ℂ} {a : ℂ → ℝ} {s : ℝ} (hs : 0 < s) (hg : ∀ w ∈ strip s, g w ≠ 0)
    (ha : ContinuousOn a (strip s)) (he : ∀ w ∈ strip s, g w = ‖g w‖ * Complex.exp (a w * Complex.I))
    (h0 : Tendsto a (𝓝[strip s] (s : ℂ)) (𝓝 0)) {w : ℂ} (hw : w ∈ strip s) :
    a w = (liftApprox (fun z => g z / ‖g z‖) s w).im := by
  have hn : ∀ z ∈ strip s, (‖g z‖ : ℂ) ≠ 0 := fun z hz =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hg z hz))
  rw [liftApprox_eq (ζ := fun z => (a z : ℂ) * Complex.I) hs (fun z hz => div_ne_zero (hg z hz) (hn z hz))
    ((Complex.continuous_ofReal.comp_continuousOn ha).mul continuousOn_const)
    (fun z hz => (eq_div_iff (hn z hz)).2 (by rw [mul_comm]; exact (he z hz).symm)) ?_ hw]
  · simp
  · have := ((Complex.continuous_ofReal.tendsto 0).comp h0).mul_const Complex.I
    simpa [Function.comp_def] using this

variable {X : Type*} [MeasurableSpace X] {a b c : X → Curve} {s : X → ℝ}

/-- The disk chart and the code of the ring map are Borel functions of the cut. -/
theorem exists_ring_code [StandardBorelSpace X] (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hs : Measurable s) : ∃ θ : X → Maps × Code, Measurable θ ∧ ∀ x (f : Maps) (κ : Code),
      (x, f, κ) ∈ Graph a b c s → θ x = (f, κ) := by
  have := maps_standard
  have := code_standard
  have hG := measurableSet_graph ha hb hc hs
  have : StandardBorelSpace (Graph a b c s) := hG.standardBorel
  have hinj : Function.Injective fun q : Graph a b c s => q.1.1 := by
    rintro ⟨⟨x, f, κ⟩, h⟩ ⟨⟨x', f', κ'⟩, h'⟩ he
    have hx : x = x' := he
    subst hx
    have hf := diskGood_unique h.1 h.2.1 h'.2.1
    subst hf
    have hk := annGood_unique h.2.2 h'.2.2
    subst hk
    rfl
  have hemb : MeasurableEmbedding fun q : Graph a b c s => q.1.1 :=
    (measurable_fst.comp measurable_subtype_coe).measurableEmbedding hinj
  have : Nonempty Sph := ⟨pole⟩
  let d : Maps × Code := (ContinuousMap.const _ pole, ContinuousMap.const _ 0)
  have hE : Measurable fun q : Graph a b c s => q.1.2 := measurable_snd.comp measurable_subtype_coe
  refine ⟨Function.extend (fun q : Graph a b c s => q.1.1) (fun q => q.1.2) (fun _ => d),
    hemb.measurable_extend hE measurable_const, fun x f κ h => ?_⟩
  exact hemb.injective.extend_apply _ _ ⟨(x, f, κ), h⟩

theorem measurable_sfun : Measurable fun p : (Code × ℝ) × ℂ => sfun p.1.1 p.1.2 p.2 := by
  have hev : Measurable fun p : Code × Dom => p.1 p.2 := continuous_eval.measurable
  have hproj : Measurable proj := by
    classical
    have h := Measurable.dite (s := Ioo (0 : ℝ) 1) (f := fun u : Ioo (0 : ℝ) 1 => u)
      (g := fun _ : ((Ioo (0 : ℝ) 1)ᶜ : Set ℝ) => (⟨1 / 2, by norm_num, by norm_num⟩ : Ioo (0 : ℝ) 1))
      measurable_id measurable_const measurableSet_Ioo
    unfold proj
    convert h
  exact hev.comp (measurable_fst.fst.prodMk ((hproj.comp (measurable_const.sub
    ((Complex.measurable_re.comp measurable_snd).div measurable_fst.snd))).prodMk
    (Circle.exp.continuous.measurable.comp (Complex.measurable_im.comp measurable_snd))))

end IGBlueprint.Lib.N79_1RingVersion
