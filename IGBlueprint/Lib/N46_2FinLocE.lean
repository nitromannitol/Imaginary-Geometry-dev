import IGBlueprint.Lib.N46_2FinLocD
import IGBlueprint.Lib.N28_2P1Bank
import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N5_3LiftBase

/-!
# Node 46.2: the bank readings do not see the field off the slit

`Ready`: the conditions of `Curve.bankMark`, `slitLift` its argument. `bank_add`: a smooth function whose support misses
the image of the slit under the exponential changes no bank reading.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2P1 (Bump)

/-- The chart of a slit about `x`. -/
def slitMap (c : Curve) (x : ℚ) (z : ℂ) : ℂ := localCoord c.slitChart (z + (x : ℝ))

structure Ready (c : Curve) (x r : ℚ) : Prop where
  simple : c.Simple
  off : pole ∉ c.trace
  pos : 0 < r
  lt : r < |x|
  fin : ∀ z ∈ closure (halfDisk r), c.slitChart (pt (z + (x : ℝ))) ≠ pole
  inj : InjOn (Complex.exp ∘ slitMap c x) (closure (halfDisk r))

def slitLift (c : Curve) (x r : ℚ) : ℂ → ℝ :=
  Classical.epsilon fun g => Lift (halfDisk r) (slitMap c x) g ∧
    g (r/2*Complex.I) = (deriv (slitMap c x) (r/2*Complex.I)).arg

/-- The field at the bank. -/
def slitField (p : Seed) (c : Curve) (x r : ℚ) (h : PlaneField) : Fld (hCap r) :=
  pullAdd (hCap r) (Complex.exp ∘ slitMap c x)
    (fun z => -(p.A+p.σ)*(slitMap c x z).im-p.b*(slitMap c x z).re-p.σ*slitLift c x r z) h

def bankSeq (p : Seed) (c : Curve) (x r : ℚ) (h : PlaneField) (n : ℕ) : ℝ :=
  slitField p c x r h (bankTest (hCap r) (bumpIn (Ioo (-(r:ℝ)/2) (r/2))) n)

open Classical in
theorem bankMark_eq (c : Curve) (p : Seed) (h : PlaneField) (x r : ℚ) : c.bankMark p h x r =
    if Ready c x r then
      if ∃ m, Tendsto (bankSeq p c x r h) atTop (𝓝 m) then some (limUnder atTop (bankSeq p c x r h)) else none
    else none := by
  have e : Ready c x r ↔ c.Simple ∧ pole ∉ c.trace ∧ 0 < r ∧ r < |x| ∧
      (∀ z ∈ closure (halfDisk r), c.slitChart (pt (z+(x : ℝ))) ≠ pole) ∧
      InjOn (Complex.exp ∘ fun z => localCoord c.slitChart (z + (x : ℝ))) (closure (halfDisk r)) :=
    ⟨fun h => ⟨h.simple, h.off, h.pos, h.lt, h.fin, h.inj⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩
  by_cases hR : Ready c x r
  · rw [ite_eq_left hR]
    exact ite_eq_left (e.1 hR)
  · rw [ite_eq_right hR]
    exact ite_eq_right fun h => hR (e.2 h)

variable {c : Curve} {x r : ℚ}

theorem isOpen_hd (r : ℝ) : IsOpen (halfDisk r) := N26_2.isOpen_halfDisk r

theorem points_cap (r : ℝ) : points (hCap r) = halfDisk r := (isOpen_hd r).interior_eq

theorem Ready.pos' (h : Ready c x r) : (0 : ℝ) < r := by exact_mod_cast h.pos

theorem im_nonneg {r : ℝ} {z : ℂ} (hz : z ∈ closure (halfDisk r)) : 0 ≤ z.im := by
  have : z ∈ closure {w : ℂ | 0 < w.im} := closure_mono inter_subset_left hz
  rwa [Complex.closure_setOfPred_lt_im] at this

theorem Ready.slit (h : Ready c x r) : Slit c c.slitChart := slit_spec h.simple h.off

theorem Ready.cont (h : Ready c x r) : ContinuousOn (slitMap c x) (closure (halfDisk r)) := fun z hz => by
  have h1 : pt (z + (x : ℝ)) ∈ closure half := pt_mem_closure (by simpa using im_nonneg hz)
  refine ContinuousAt.comp_continuousWithinAt (g := value) (f := fun w : ℂ => c.slitChart (pt (w + (x : ℝ))))
    (contAt_value (h.fin z hz)) ?_
  refine (h.slit.1.2 _ h1).comp (f := fun w : ℂ => pt (w + (x : ℝ)))
    ((OnePoint.continuous_coe.comp (continuous_id.add continuous_const)).continuousWithinAt) fun w hw => ?_
  exact pt_mem_closure (by simpa using im_nonneg hw)

theorem Ready.diff (h : Ready c x r) : DifferentiableOn ℂ (slitMap c x) (halfDisk r) := fun z hz => by
  have h1 : pt (z + (x : ℝ)) ∈ half := ⟨_, (by
    have h2 : 0 < z.im := hz.1
    show 0 < (z + ((x : ℝ) : ℂ)).im
    simpa using h2), rfl⟩
  exact ((h.slit.1.1.2.2.2.2 _ h1 (h.fin z (subset_closure hz))).comp z
    (differentiableAt_id.add_const _)).differentiableWithinAt

theorem Ready.injc (h : Ready c x r) : InjOn (slitMap c x) (halfDisk r) := fun _ ha _ hb hab =>
  h.inj (subset_closure ha) (subset_closure hb) (congrArg Complex.exp hab)

theorem Ready.deriv_ne (h : Ready c x r) {z : ℂ} (hz : z ∈ halfDisk r) : deriv (slitMap c x) z ≠ 0 :=
  QuantumZipper.CA.deriv_ne_zero_of_injOn (isOpen_hd r) h.diff h.injc hz

theorem convex_hd (r : ℝ) : Convex ℝ (halfDisk r) :=
  (convex_halfSpace_im_gt 0).inter (convex_ball 0 r)

theorem Ready.center (h : Ready c x r) : ((r : ℝ)/2*Complex.I : ℂ) ∈ halfDisk r := by
  have h1 := h.pos'
  refine ⟨?_, ?_⟩
  · show 0 < ((r : ℝ)/2*Complex.I : ℂ).im
    simp; exact_mod_cast h.pos
  · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, norm_div, Complex.norm_real, Complex.norm_two,
      Real.norm_of_nonneg h1.le]
    linarith

theorem Ready.lift (h : Ready c x r) : Lift (halfDisk r) (slitMap c x) (slitLift c x r) ∧
    slitLift c x r (r/2*Complex.I) = (deriv (slitMap c x) (r/2*Complex.I)).arg := by
  refine Classical.epsilon_spec (p := fun g => Lift (halfDisk r) (slitMap c x) g ∧
    g (r/2*Complex.I) = (deriv (slitMap c x) (r/2*Complex.I)).arg) ?_
  have h0 : (r/2*Complex.I : ℂ) ∈ halfDisk r := by have := h.center; simpa using this
  obtain ⟨a, h1, h2, h3⟩ := N5_3LiftBase.exists_arg_lift_convex (convex_hd r) (h.diff.deriv (isOpen_hd r)).continuousOn
    (fun z hz => h.deriv_ne hz) h0 (a₀ := (deriv (slitMap c x) (r/2*Complex.I)).arg)
    ⟨h.deriv_ne h0, by unfold cis; exact (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  exact ⟨a, ⟨h1, h3⟩, h2⟩

/-- The function added at the bank is continuous. -/
theorem Ready.contg (h : Ready c x r) (p : Seed) : ContinuousOn
    (fun z => -(p.A+p.σ)*(slitMap c x z).im-p.b*(slitMap c x z).re-p.σ*slitLift c x r z) (points (hCap r)) := by
  rw [points_cap]
  have h1 := h.diff.continuousOn
  exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1)).sub
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1))).sub (continuousOn_const.mul h.lift.1.1)

theorem Ready.diffE (h : Ready c x r) : DifferentiableOn ℂ (Complex.exp ∘ slitMap c x) (points (hCap r)) := by
  rw [points_cap]; exact Complex.differentiable_exp.comp_differentiableOn h.diff

theorem Ready.injE (h : Ready c x r) : InjOn (Complex.exp ∘ slitMap c x) (points (hCap r)) := by
  rw [points_cap]; exact h.inj.mono subset_closure

/-- The real interval goes to the slit. -/
theorem Ready.real (h : Ready c x r) {t : ℝ} (ht : |t| < r) : slitMap c x t ∈ c.finiteTrace := by
  have hm : (t : ℂ) ∈ closure (halfDisk r) := by
    have hd : Dense (univ : Set ℝ) := dense_univ
    refine mem_closure_iff_nhds.2 fun O hO => ?_
    have hc : Tendsto (fun s : ℝ => (t : ℂ) + s * Complex.I) (𝓝[>] 0) (𝓝 (t : ℂ)) := by
      have : Continuous fun s : ℝ => (t : ℂ) + s * Complex.I := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have hb : ∀ᶠ w : ℂ in 𝓝 (t : ℂ), w ∈ ball (0 : ℂ) r := isOpen_ball.mem_nhds (by
      rw [mem_ball_zero_iff, Complex.norm_real]; exact ht)
    obtain ⟨s, h1, h2, h3⟩ := ((hc.eventually hO).and ((hc.eventually hb).and self_mem_nhdsWithin)).exists
    exact ⟨_, h1, by show 0 < ((t : ℂ) + s * Complex.I).im; simpa using h3, h2⟩
  have h1 := h.fin _ hm
  have e : ((t : ℂ) + (x : ℝ)) = ((t + x : ℝ) : ℂ) := by push_cast; ring
  rw [e] at h1
  have h2 := slit_real h.slit.1 h1
  show pt (value (c.slitChart (pt ((t : ℂ) + (x : ℝ))))) ∈ c.trace
  rw [e, pt_val h1]
  exact not_not.1 h2

/-- A smooth function added to the field. -/
theorem slitField_add (h : Ready c x r) (p : Seed) (g : PlaneField) (ψ : PlaneTest) (φ : Test (hCap r)) :
    slitField p c x r (g + regular ⊤ ψ) φ =
      slitField p c x r g φ + ∫ z, ψ (Complex.exp (slitMap c x z)) * φ z := by
  have hm : MapsTo (Complex.exp ∘ slitMap c x) (points (hCap r)) (points ⊤) := fun _ _ => trivial
  obtain ⟨χ, h1, -⟩ := N21_2Fin.exists_push h.diffE h.injE hm φ
  have h2 := h1.apply h.diffE h.injE hm (h.contg p)
  unfold slitField
  rw [h2, h2]
  have h3 : regular ⊤ ψ χ = ∫ z, ψ (Complex.exp (slitMap c x z)) * φ z := by
    rw [N25_2.regular_apply (ψ.continuous.locallyIntegrable.locallyIntegrableOn _)]
    exact h1.integral h.diffE h.injE hm ψ
  show g χ + regular ⊤ ψ χ + _ = _
  rw [h3]; ring

/-- The bank tests go to the slit. -/
theorem bank_supp (h : Ready c x r) {O : Set ℂ} (hO : IsOpen O) (hs : Complex.exp '' c.finiteTrace ⊆ O) :
    ∀ᶠ n in atTop, ∀ z ∈ tsupport (bankTest (hCap r) (bumpIn (Ioo (-(r:ℝ)/2) (r/2))) n),
      Complex.exp (slitMap c x z) ∈ O := by
  have hr := h.pos'
  obtain ⟨hb, hbs⟩ := N28_2P1.bump_Ioo (show -(r : ℝ)/2 < r/2 by linarith)
  have hnear : ∀ t ∈ tsupport (bumpIn (Ioo (-(r:ℝ)/2) (r/2))), halfDisk r ∈ 𝓝[H] (t : ℂ) := fun t ht => by
    have h1 := hbs ht
    refine inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds ?_)
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have h2 := N28_2P1.coe_bankTest hb (U := hCap r) (by rw [points_cap]; exact hnear)
  have h3 := N28_2P1.support_bankFun hb (A := {z | Complex.exp (slitMap c x z) ∈ O}) fun t ht => by
    have h1 := hbs ht
    have hta : |t| < r := abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have hm : Complex.exp (slitMap c x t) ∈ O := hs ⟨_, h.real hta, rfl⟩
    have hb1 : (t : ℂ) ∈ ball (0 : ℂ) r := by rw [mem_ball_zero_iff, Complex.norm_real]; exact hta
    have hcl : (t : ℂ) ∈ closure (halfDisk r) := by
      have : (t : ℂ) ∈ closure H := by
        show (t : ℂ) ∈ closure {w : ℂ | 0 < w.im}
        rw [Complex.closure_setOfPred_lt_im]; simp
      exact closure_mono (fun w (hw : w ∈ ball (0 : ℂ) r ∩ H) => (⟨hw.2, hw.1⟩ : w ∈ H ∩ ball (0 : ℂ) r)) (isOpen_ball.inter_closure ⟨hb1, this⟩)
    have hc : ContinuousWithinAt (fun z => Complex.exp (slitMap c x z)) (halfDisk r) t :=
      Complex.continuous_exp.continuousAt.comp_continuousWithinAt ((h.cont _ hcl).mono subset_closure)
    have h4 := hc.eventually (hO.mem_nhds hm)
    have h5 : 𝓝[H] (t : ℂ) = 𝓝[halfDisk r] (t : ℂ) := (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds hb1))).symm
    rw [h5]; exact h4
  filter_upwards [h2, h3] with n h4 h5
  rw [h4]; exact h5

/-- **The bank readings are local.** -/
theorem bank_add (p : Seed) (g : PlaneField) (ψ : PlaneTest)
    (hd : Disjoint (Complex.exp '' c.finiteTrace) (tsupport ψ)) :
    c.bankMark p (g + regular ⊤ ψ) x r = c.bankMark p g x r := by
  classical
  rw [bankMark_eq, bankMark_eq]
  by_cases h : Ready c x r
  swap
  · rw [ite_eq_right h, ite_eq_right h]
  rw [ite_eq_left h, ite_eq_left h]
  have he : bankSeq p c x r (g + regular ⊤ ψ) =ᶠ[atTop] bankSeq p c x r g := by
    filter_upwards [bank_supp h (isClosed_tsupport ψ).isOpen_compl
      (fun z hz hz' => Set.disjoint_left.1 hd hz hz')] with n hn
    unfold bankSeq
    rw [slitField_add h, add_eq_left]
    refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
    show ψ _ * _ = 0
    by_cases hz : z ∈ tsupport (bankTest (hCap r) (bumpIn (Ioo (-(r:ℝ)/2) (r/2))) n)
    · rw [image_eq_zero_of_notMem_tsupport (hn z hz), zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have h1 : ∀ m, Tendsto (bankSeq p c x r (g + regular ⊤ ψ)) atTop (𝓝 m) ↔ Tendsto (bankSeq p c x r g) atTop (𝓝 m) :=
    fun m => tendsto_congr' he
  simp only [h1]
  split_ifs with h2
  · obtain ⟨m, hm⟩ := h2
    rw [hm.limUnder_eq, ((h1 m).2 hm).limUnder_eq]
  · rfl

end IGBlueprint.Lib.N46_2Fin
