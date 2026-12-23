import IGBlueprint.Lib.N46_1JoinDefs
import IGBlueprint.Lib.N46_1WallValue
import IGBlueprint.Lib.N28_2P1Bank
import IGBlueprint.Lib.N21_2FinPull
import IGBlueprint.Lib.N21_2Anchor
import IGBlueprint.Lib.BankTest

/-! Piece J4 of the joining of node 46.1: the far bank readings of an arm which runs on the ray
from `0` of angle `π/2 + 2πm`. The bank mark moves by the same constant as the field, so the
reading of a bare sub-arc of the lower wall, read for the field with `2πm σ` added, gives the
reading on the ray of angle `π/2 + 2πm`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib

/-- Adding a constant to the field adds it to the bank mark. -/
theorem bankMark_shift (c : Curve) (p : Seed) (h : PlaneField) (y r : ℚ) (s : ℝ) :
    c.bankMark p (shift h s) y r = (c.bankMark p h y r).map (· + s) := by
  unfold Curve.bankMark
  simp only
  set f : ℂ → ℂ := fun z => localCoord c.slitChart (z + (y : ℝ)) with hf
  split_ifs with hc h1 h2 h2
  rotate_right
  · rfl
  all_goals
    obtain ⟨hcs, hcp, hr, -, hne, hinj⟩ := hc
    have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hUo : IsOpen (halfDisk (r : ℝ)) :=
      (isOpen_lt continuous_const Complex.continuous_im).inter Metric.isOpen_ball
    have hUc : Convex ℝ (halfDisk (r : ℝ)) :=
      (convex_halfSpace_im_gt 0).inter (convex_ball 0 _)
    have hfi : InjOn f (halfDisk (r : ℝ)) := fun z hz w hw e =>
      hinj (subset_closure hz) (subset_closure hw) (congrArg Complex.exp e)
    have hsl := (N46_2Fin.slit_spec hcs hcp).1
    have hfd : DifferentiableOn ℂ f (halfDisk (r : ℝ)) := by
      intro z hz
      have hw : z + ((y : ℝ) : ℂ) ∈ QuantumZipper.H := by
        show 0 < (z + ((y : ℝ) : ℂ)).im
        rw [Complex.add_im, Complex.ofReal_im, add_zero]
        exact hz.1
      have h1 : DifferentiableAt ℂ (localCoord c.slitChart) (z + ((y : ℝ) : ℂ)) :=
        hsl.1.2.2.2.2 _ (mem_image_of_mem pt hw) (hne z (subset_closure hz))
      exact (DifferentiableAt.comp (f := fun w : ℂ => w + ((y : ℝ) : ℂ)) z h1
        (differentiableAt_id.add_const _)).differentiableWithinAt
    have hfd0 : ∀ z ∈ halfDisk (r : ℝ), deriv f z ≠ 0 := fun z hz =>
      QuantumZipper.CA.deriv_ne_zero_of_injOn hUo hfd hfi hz
    have ha : ((r : ℂ) / 2 * Complex.I) ∈ halfDisk (r : ℝ) := by
      have e : (r : ℂ) / 2 * Complex.I = (((r : ℝ) / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      refine ⟨?_, ?_⟩
      · show 0 < ((r : ℂ) / 2 * Complex.I).im
        rw [e]; simpa using half_pos hrR
      · rw [Metric.mem_ball, dist_zero_right, e, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hrR)]
        exact half_lt_self hrR
    set α := Classical.epsilon fun g => Lift (halfDisk r) f g ∧
      g ((r : ℂ) / 2 * Complex.I) = (deriv f ((r : ℂ) / 2 * Complex.I)).arg with hαdef
    have hα : Lift (halfDisk r) f α ∧
        α ((r : ℂ) / 2 * Complex.I) = (deriv f ((r : ℂ) / 2 * Complex.I)).arg :=
      Classical.epsilon_spec (exists_arg_lift hUo hUc hfd hfd0 ha)
    set g : ℂ → ℝ := fun z => -(p.A + p.σ) * (f z).im - p.b * (f z).re - p.σ * α z with hg
    have hV : points (hCap (r : ℝ)) = halfDisk r := BankTest.points_hCap _
    have hgc : ContinuousOn g (points (hCap (r : ℝ))) := by
      rw [hV]
      exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hfd.continuousOn)).sub
        (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hfd.continuousOn))).sub
        (continuousOn_const.mul hα.1.1)
    have hed : DifferentiableOn ℂ (Complex.exp ∘ f) (points (hCap (r : ℝ))) := by
      rw [hV]
      exact Complex.differentiable_exp.comp_differentiableOn hfd
    have hei : InjOn (Complex.exp ∘ f) (points (hCap (r : ℝ))) := by
      rw [hV]
      exact hinj.mono subset_closure
    have hem : MapsTo (Complex.exp ∘ f) (points (hCap (r : ℝ))) (points (⊤ : Window)) :=
      fun _ _ => trivial
    have hpull : pullAdd (hCap (r : ℝ)) (Complex.exp ∘ f) g (shift h s)
        = shift (pullAdd (hCap (r : ℝ)) (Complex.exp ∘ f) g h) s := by
      have := N21_2Fin.pullAdd_shift (V := hCap (r : ℝ)) (U := ⊤) hed hei hem hgc s 0
        (g' := g) (fun z _ => (sub_zero _).symm) h
      rwa [sub_zero] at this
    set ψ := bumpIn (Ioo (-(r : ℝ) / 2) (r / 2)) with hψ
    set b := pullAdd (hCap (r : ℝ)) (Complex.exp ∘ f) g h with hb
    have hbump := N28_2P1.bump_Ioo (a := -(r : ℝ) / 2) (b := r / 2) (by linarith)
    have hmass : ∀ᶠ n in atTop, mass (bankTest (hCap (r : ℝ)) ψ n) = 1 := by
      refine N28_2P1.mass_bankTest hbump.1 fun x hx => ?_
      have h1 := hbump.2 hx
      rw [hV]
      have h2 : (x : ℂ) ∈ Metric.ball (0 : ℂ) (r : ℝ) := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [h1.1, h1.2]
      rw [show halfDisk (r : ℝ) = QuantumZipper.H ∩ Metric.ball 0 (r : ℝ) from rfl]
      exact inter_mem_nhdsWithin _ (Metric.isOpen_ball.mem_nhds h2)
    have hy : (fun n => shift b s (bankTest (hCap (r : ℝ)) ψ n))
        =ᶠ[atTop] fun n => b (bankTest (hCap (r : ℝ)) ψ n) + s := by
      filter_upwards [hmass] with n hn
      rw [N21_2.shift_apply_window, hn, mul_one]
    have hiff : ∀ m : ℝ, Tendsto (fun n => shift b s (bankTest (hCap (r : ℝ)) ψ n)) atTop (𝓝 (m + s))
        ↔ Tendsto (fun n => b (bankTest (hCap (r : ℝ)) ψ n)) atTop (𝓝 m) := by
      intro m
      rw [tendsto_congr' hy]
      refine ⟨fun h => ?_, fun h => h.add_const s⟩
      have := h.sub_const s
      simpa using this
  all_goals
    have hiff' : (∃ m, Tendsto (fun n => pullAdd (hCap (r : ℝ)) (Complex.exp ∘ f) g (shift h s)
          (bankTest (hCap (r : ℝ)) ψ n)) atTop (𝓝 m))
        ↔ ∃ m, Tendsto (fun n => b (bankTest (hCap (r : ℝ)) ψ n)) atTop (𝓝 m) := by
      rw [hpull]
      constructor
      · rintro ⟨m, hm⟩
        refine ⟨m - s, (hiff _).1 ?_⟩
        rwa [sub_add_cancel]
      · rintro ⟨m, hm⟩
        exact ⟨m + s, (hiff _).2 hm⟩
  · obtain ⟨m, hm⟩ := h2
    have hm' := (hiff m).2 hm
    rw [← hpull] at hm'
    show some (limUnder atTop fun n => pullAdd (hCap (r : ℝ)) (Complex.exp ∘ f) g (shift h s)
        (bankTest (hCap (r : ℝ)) ψ n))
      = some (limUnder atTop (fun n => b (bankTest (hCap (r : ℝ)) ψ n)) + s)
    rw [hm.limUnder_eq, hm'.limUnder_eq]
  · exact absurd (hiff'.1 h1) h2
  · exact absurd (hiff'.2 h2) h1
  · rfl

/-- The sheets of a ray from `0` go to infinity. -/
theorem ray_far (p : Seed) (hp : p.good) (hq : p.q < 4) (hav : avoid p.q ≤ p.ρ) (φ : ℝ) :
    ∀ᵐ x ∂wpField p.r, ∀ n : ℤ, Tendsto (fun t => ((rayLine p x.rep φ n).pos t).re) atTop atTop := by
  filter_upwards [ray_lines p hp hq hav φ] with x h n
  exact (h n).2.2.2

/-- J4. The far bank readings of an arm on the ray of angle `π/2 + 2πm`, with one rectangle and
one value for all `m`. -/
theorem ray_value (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (h298 : type_of% @IGBlueprint.n29_8) (h275 : type_of% @IGBlueprint.n27_5)
    (h29 : type_of% @IGBlueprint.n29_12) :
    ∃ I : ℕ → (ℚ → Option Curve) → ℚ × ℚ × ℚ × ℚ, ∃ V : ℕ → (ℚ → Option Curve) → ℝ,
      (∀ k, Measurable (I k)) ∧ (∀ k, Measurable (V k)) ∧
      ∀ m : ℤ, ∀ᵐ x ∂wpField p.r, ∀ n : ℤ,
        Runs (regularArms p x.rep u).1 (rayLine p x.rep (π / 2 + 2 * π * m) n) → ∀ᶠ k in atTop,
          let M := (regularPair p x.rep u).1.1
          (regularPair p x.rep u).1.2 (I k M).1 (I k M).2.1 (I k M).2.2.1 (I k M).2.2.2
            = some (V k M - n * p.r - 2 * π * p.σ * m) := by
  obtain ⟨I, hI, hA⟩ := late_subarcs_ray K p hK hp u h29
  obtain ⟨V0, hV0, hE⟩ := tail_value_rays K p hK hp u I hI h29
  obtain ⟨κ, hB⟩ := bare_slit_of K p hK hp (side_value K p hK hp)
  refine ⟨I, fun k m => κ (decide (0 < (I k m).2.2.1)) + V0 k m - π/2*p.σ, hI, ?_, fun m => ?_⟩
  · intro k
    refine Measurable.sub (Measurable.add ?_ (hV0 k)) measurable_const
    exact (measurable_from_top (f := fun y : ℚ => κ (decide (0 < y)))).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (hI k))))
  have hgood := hp.2.2.1
  have hr := N21_2.seed_r_pos hgood
  have hq : p.q < 4 := N40_2Rep.sector_q_lt hp
  set φ : ℝ := π / 2 + 2 * π * m with hφ
  set c₀ : ℝ := 2 * π * m * p.σ with hc0
  -- the bare slit and the covariance of the ray, at the field with `c₀` added
  have htr : ∀ᵐ x ∂wpField p.r,
      (∀ (n : ℤ) (σ₁ σ₂ : ℝ) (y r : ℚ),
        let S := wallSheet p (x.raise c₀).rep n
        let c := subArc S σ₁ σ₂
        let f := markChart c y
        σ₁ < σ₂ → Icc σ₁ σ₂ ⊆ S.I → Admissible c y r → Clear S c y r σ₁ σ₂ →
        ∀ L : ℂ → ℂ → ℝ, SidedLift f r L →
        ∀ x₁ x₂ : ℝ, x₁ ∈ Ioo (-(r:ℝ)) r → x₂ ∈ Ioo (-(r:ℝ)) r → x₁ < x₂ →
        ∀ t₁ t₂ : ℝ, t₁ ∈ S.I → t₂ ∈ S.I → f x₁ = S.pos t₁ → f x₂ = S.pos t₂ →
          c.bankMark p (x.raise c₀).rep y r
            = some (κ (decide (0 < y))
              + p.σ*(S.arg (min t₁ t₂) (max t₁ t₂) - L x₁ x₂) + S.offset)) ∧
      ∀ i : ℤ, originRay p (π / 2) (shift (x.raise c₀).rep ((i : ℝ) * p.r))
        = (originRay p (π / 2) (x.raise c₀).rep).addIndex i := by
    have h0 := hB.and (originRay_shift hgood hq (π / 2))
    rw [← N29_1.wpField_map_raise hgood c₀] at h0
    exact ae_of_ae_map (N29_1.measurable_modField_raise hr c₀).aemeasurable h0
  filter_upwards [hA φ, hE (fun x => originRay p φ x.rep)
    (ray_lines p hgood hq (sector_avoid_join hK hp) φ), htr] with x hA hE htr n hn
  obtain ⟨hBy, hcov⟩ := htr
  -- the representative of the raised field
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (x.raise c₀).rep = shift (shift x.rep c₀) ((j : ℝ) * p.r) :=
    ⟨_, N21_2.rep_reduce hr (shift x.rep c₀)⟩
  set y₀ := (x.raise c₀).rep with hy0
  have hback : shift y₀ (((-j : ℤ) : ℝ) * p.r) = shift x.rep c₀ := by
    rw [hj, N21_2.shift_shift]
    push_cast
    rw [show (j : ℝ) * p.r + -(j : ℝ) * p.r = 0 by ring, N21_2Fin.shift_zero]
  have hray : originRay p φ x.rep = (originRay p (π / 2) y₀).addIndex (-j) := by
    have h1 : originRay p φ x.rep = originRay p (π / 2) (shift x.rep c₀) := by
      have h2 : shift x.rep (φ * p.σ) = shift (shift x.rep c₀) (π / 2 * p.σ) := by
        rw [N21_2.shift_shift]
        congr 1
        rw [hφ, hc0]
        ring
      unfold originRay
      rw [h2]
    rw [h1, ← hback]
    exact hcov (-j)
  set S := sheets p (π / 2) (originRay p φ x.rep).sequence n with hS
  have hSy : S.pos = (wallSheet p y₀ (n - j)).pos ∧ S.I = (wallSheet p y₀ (n - j)).I := by
    have h := sheets_addIndex p (π / 2) (originRay p (π / 2) y₀) (-j) n
    rw [← hray, ← sub_eq_add_neg] at h
    exact h
  have hfield : x.rep = shift y₀ (-(c₀ + (j : ℝ) * p.r)) := by
    rw [hj, N21_2.shift_shift, N21_2.shift_shift,
      show c₀ + ((j : ℝ) * p.r + -(c₀ + (j : ℝ) * p.r)) = 0 by ring, N21_2Fin.shift_zero]
  filter_upwards [hA n hn, hE n hn] with k hk hk2
  intro M
  obtain ⟨huv, c, d, hc, hd, σ₁, σ₂, hkσ, hσ, hsub, hdc, had, hcl⟩ := hk
  change (I k M).1 < (I k M).2.1 at huv
  change (regularArms p x.rep u).1.sample (I k M).1 = some c at hc
  change (regularArms p x.rep u).1.sample (I k M).2.1 = some d at hd
  change d.after c = subArc S σ₁ σ₂ at hdc
  change Admissible (d.after c) (I k M).2.2.1 (I k M).2.2.2 at had
  change Clear S (d.after c) (I k M).2.2.1 (I k M).2.2.2 σ₁ σ₂ at hcl
  rw [hdc] at had hcl
  have hsame : ∀ a' d' : Curve, (regularArms p x.rep u).1.sample (I k M).1 = some a' →
      (regularArms p x.rep u).1.sample (I k M).2.1 = some d' →
        d'.after a' = subArc S σ₁ σ₂ := by
    intro a' d' h1 h2
    rw [hc] at h1
    rw [hd] at h2
    cases h1
    cases h2
    exact hdc
  obtain ⟨⟨L, hL⟩, hV⟩ := hk2 σ₁ σ₂ hsame hkσ hσ hsub had hcl huv
    (by rw [hc]; simp) (by rw [hd]; simp)
  obtain ⟨t₁, ht₁, t₂, ht₂, h1, h2, hv⟩ := hV L hL
  have hrr : (0 : ℝ) < ((I k M).2.2.2 : ℝ) := by exact_mod_cast had.2.2.1
  have harc : subArc S σ₁ σ₂ = subArc (wallSheet p y₀ (n - j)) σ₁ σ₂ := by
    unfold subArc
    rw [hSy.1]
  have hclear : Clear (wallSheet p y₀ (n - j)) (subArc (wallSheet p y₀ (n - j)) σ₁ σ₂)
      (I k M).2.2.1 (I k M).2.2.2 σ₁ σ₂ := by
    rw [← harc]
    unfold Clear at hcl ⊢
    rw [← hSy.1, ← hSy.2]
    exact hcl
  have harg : S.arg = (wallSheet p y₀ (n - j)).arg := by
    change logSecants S.I S.pos
      = logSecants (wallSheet p y₀ (n - j)).I (wallSheet p y₀ (n - j)).pos
    rw [hSy.1, hSy.2]
  have := hBy (n - j) σ₁ σ₂ (I k M).2.2.1 (I k M).2.2.2 hσ (hSy.2 ▸ hsub) (harc ▸ had) hclear
    L (harc ▸ hL) (-((I k M).2.2.2 : ℝ)/2) (((I k M).2.2.2 : ℝ)/2) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ (by linarith) t₁ t₂ (hSy.2 ▸ ht₁) (hSy.2 ▸ ht₂)
    (by rw [← harc, ← hSy.1]; exact h1) (by rw [← harc, ← hSy.1]; exact h2)
  rw [← harc, ← harg] at this
  change (if (I k M).1 < (I k M).2.1 then
    ((regularArms p x.rep u).1.sample (I k M).1).bind fun c =>
      ((regularArms p x.rep u).1.sample (I k M).2.1).bind fun d =>
        (d.after c).bankMark p x.rep (I k M).2.2.1 (I k M).2.2.2 else none) = _
  rw [if_pos huv, hc, hd]
  show (d.after c).bankMark p x.rep (I k M).2.2.1 (I k M).2.2.2 = _
  have hbm : (d.after c).bankMark p x.rep (I k M).2.2.1 (I k M).2.2.2
      = ((subArc S σ₁ σ₂).bankMark p y₀ (I k M).2.2.1 (I k M).2.2.2).map
          (· + -(c₀ + (j : ℝ) * p.r)) := by
    rw [hdc]
    conv_lhs => rw [hfield]
    exact bankMark_shift _ p y₀ _ _ _
  rw [hbm, this, Option.map_some]
  congr 1
  have ho : (wallSheet p y₀ (n - j)).offset = -(π/2)*p.σ - ((n - j : ℤ) : ℝ) * p.r := rfl
  change _ = κ (decide (0 < (I k M).2.2.1)) + V0 k M - π/2*p.σ - n*p.r - 2*π*p.σ*m
  rw [ho, hv, hc0]
  push_cast
  ring

end IGBlueprint.Lib.N46_1
