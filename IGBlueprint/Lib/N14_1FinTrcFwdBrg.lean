import IGBlueprint.Lib.N14_1FinTrcFwdDom
import IGBlueprint.Lib.N77_3FinFac

/-!
# From one arc to the common part of two regions

`X`, `Z` are two curves with regions `f`, `f'` on the same side; `β` is an arc from the ray of this side to the other ray, which meets the two curves only in
their common part `C`. The part of `β` up to its first visit of `X` is a cut of both regions, and beyond it the two regions are equal.

* `Brg`: the result, a chart `h` of the common part beyond the cut, with the embeddings `e`, `e'` into the coordinates of the two regions.
* `bridge`: the theorem.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht)
open QuantumZipper (H)

local notation "I" => unitInterval

/-- The common part of two regions beyond a cut. The sign `σ` belongs to the bank on the curves. -/
structure Brg (s : Side) (C : Set Sph) (β : ℝ → Sph) (b : ℝ) (f f' h e e' : SphereMap) (σ : ℝ) : Prop where
  sgn : σ = 1 ∨ σ = -1
  cap : Cap e
  cap' : Cap e'
  eq : ∀ p ∈ closure half, f (e p) = h p
  eq' : ∀ p ∈ closure half, f' (e' p) = h p
  top : e pole = pt 0
  top' : e' pole = pt 0
  goal : pole ∉ e '' closure half
  goal' : pole ∉ e' '' closure half
  cut : h '' Ct ⊆ β '' I
  crv : ∀ x : ℝ, 1 ≤ x → h (realPt (σ * x)) ∈ C
  wall : ∀ x : ℝ, 1 ≤ x → ∃ r ∈ s.ray, h (realPt (-(σ * x))) = realPt r ∧ |b| ≤ |r|
  wall' : ∀ r ∈ s.ray, |b| ≤ |r| → ∃ x : ℝ, 1 ≤ x ∧ h (realPt (-(σ * x))) = realPt r

theorem Dom.inv {s : Side} {X : Curve} {f : SphereMap} (h : Dom s X f) :
    ContinuousOn (InverseOn f (closure half)) (f '' closure half) ∧
    (∀ q ∈ f '' closure half, InverseOn f (closure half) q ∈ closure half ∧ f (InverseOn f (closure half) q) = q) := Inv_spec h.cht

theorem cont_val {x : Sph} (hx : x ≠ pole) : ContinuousAt value x := by
  obtain ⟨w, rfl⟩ : ∃ w : ℂ, x = pt w := ⟨value x, (N17_2Chart.pt_value hx).symm⟩
  exact N1_1.continuousAt_value w

/-- The preimage of the arc up to its first visit is a crosscut. -/
theorem Dom.crs {s : Side} {X : Curve} {f : SphereMap} (h : Dom s X f) {β : ℝ → Sph} (hβ : ContinuousOn β I) (hi : InjOn β I)
    {b t : ℝ} (hb : b ∈ s.ray) (h0 : β 0 = realPt b) (ht : t ∈ Ioc (0 : ℝ) 1) (h1 : β t ∈ X.openTrace) (h2 : ∀ r ∈ Ioo 0 t, β r ∈ f '' half) :
    ∃ (κ : ℝ → ℂ) (y₁ y₀ : ℝ), y₁ ∈ s.opp.ray ∧ y₀ ∈ s.ray ∧ f (realPt y₁) = realPt b ∧ f (realPt y₀) = β t ∧ Crs κ y₁ y₀ ∧
      ∀ r ∈ I, f (pt (κ r)) = β (t * r) := by
  have hbr : realPt b ∈ s.physicalRay := ⟨b, hb, rfl⟩
  have hr' := hbr
  rw [← h.ray] at hr'
  obtain ⟨_, ⟨y₁, hy₁, rfl⟩, e₁⟩ := hr'
  have hc := h1
  rw [← h.crv] at hc
  obtain ⟨_, ⟨y₀, hy₀, rfl⟩, e₀⟩ := hc
  have hs : ∀ r ∈ I, t * r ∈ Icc 0 t := fun r hr => ⟨mul_nonneg ht.1.le hr.1, mul_le_of_le_one_right ht.1.le hr.2⟩
  have hs' : ∀ r ∈ I, t * r ∈ I := fun r hr => ⟨(hs r hr).1, (hs r hr).2.trans ht.2⟩
  have hin : ∀ r ∈ I, β (t * r) ∈ f '' closure half := fun r hr => by
    rcases (hs r hr).1.lt_or_eq with h3 | h3
    · rcases (hs r hr).2.lt_or_eq with h4 | h4
      · exact image_mono subset_closure (h2 _ ⟨h3, h4⟩)
      · rw [h4, ← e₀]; exact ⟨_, real_closed _, rfl⟩
    · rw [← h3, h0, ← e₁]; exact ⟨_, real_closed _, rfl⟩
  obtain ⟨g1, g2⟩ := h.inv
  set g := InverseOn f (closure half) with hg
  have hne : ∀ r ∈ I, g (β (t * r)) ≠ pole := fun r hr e => by
    have h3 := (g2 _ (hin r hr)).2
    rw [e, h.f1] at h3
    rcases (hs r hr).1.lt_or_eq with h4 | h4
    · rcases (hs r hr).2.lt_or_eq with h5 | h5
      · obtain ⟨w, hw, e'⟩ := h2 _ ⟨h4, h5⟩
        have := h.up hw
        rw [e', ← h3] at this
        exact real_not 0 (by simpa [realPt] using this)
      · rw [h5] at h3
        have := h1
        rw [← h3, ← h.st] at this
        obtain ⟨a, ha, e'⟩ := this
        have := h.simple ⟨ha.1.le, ha.2.le⟩ ⟨le_rfl, zero_le_one⟩ e'
        exact ha.1.ne' this
    · rw [← h4, h0] at h3
      exact (ray_pt hbr).1 h3.symm
  have hv : ∀ r ∈ I, pt (value (g (β (t * r)))) = g (β (t * r)) := fun r hr => N17_2Chart.pt_value (hne r hr)
  have hfg : ∀ r ∈ I, f (pt (value (g (β (t * r))))) = β (t * r) := fun r hr => by rw [hv r hr]; exact (g2 _ (hin r hr)).2
  have hval : ∀ {r x : ℝ}, r ∈ I → f (realPt x) = β (t * r) → value (g (β (t * r))) = x := fun {r x} hr e => by
    have := h.cht.inj (by rw [hv r hr]; exact (g2 _ (hin r hr)).1) (real_closed x) ((hfg r hr).trans e.symm)
    exact OnePoint.coe_injective this
  refine ⟨fun r => value (g (β (t * r))), y₁, y₀, hy₁, hy₀, e₁, e₀, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hfg⟩
  · have h3 : ContinuousOn (fun r => β (t * r)) I := hβ.comp (by fun_prop) hs'
    intro r hr
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun r => g (β (t * r))) (cont_val (hne r hr)) ((g1.comp h3 hin) r hr)
  · intro r hr r' hr' e
    have h3 : β (t * r) = β (t * r') := by rw [← hfg r hr, ← hfg r' hr']; exact congrArg (fun z => f (pt z)) e
    exact mul_left_cancel₀ ht.1.ne' (hi (hs' r hr) (hs' r' hr') h3)
  · exact hval ⟨le_rfl, zero_le_one⟩ (by rw [mul_zero, h0, e₁])
  · exact hval ⟨zero_le_one, le_rfl⟩ (by rw [mul_one, e₀])
  · intro r hr
    have hrI : r ∈ I := ⟨hr.1.le, hr.2.le⟩
    obtain ⟨w, hw, e⟩ := h2 (t * r) ⟨mul_pos ht.1 hr.1, by nlinarith [ht.1, hr.2]⟩
    have := h.cht.inj (by rw [hv r hrI]; exact (g2 _ (hin r hrI)).1) (subset_closure hw) ((hfg r hrI).trans e.symm)
    rw [← this] at hw
    exact N17_2Chart.mem_half.1 hw
  · rw [mul_comm]; exact ray_mul hy₀ hy₁

/-- A connected set of finite real points contains the points between two of its points. -/
theorem real_between {A : Set Sph} (hA : IsPreconnected A) (hr : ∀ q ∈ A, ∃ x : ℝ, q = realPt x) {x y z : ℝ} (hx : realPt x ∈ A)
    (hy : realPt y ∈ A) (h1 : x ≤ z) (h2 : z ≤ y) : realPt z ∈ A := by
  have h3 : ContinuousOn (fun q => (value q).re) A := fun q hq => by
    obtain ⟨w, rfl⟩ := hr q hq
    exact (Complex.continuous_re.continuousAt.comp (cont_val (OnePoint.coe_ne_infty _))).continuousWithinAt
  have h4 := (hA.image _ h3).ordConnected
  obtain ⟨q, hq, e⟩ := h4.out ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩ (show z ∈ Icc (value (realPt x)).re (value (realPt y)).re from ⟨h1, h2⟩)
  obtain ⟨w, rfl⟩ := hr q hq
  have : w = z := e
  exact this ▸ hq

theorem half_line {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : IsPreconnected (insert pole ((fun x : ℝ => realPt (σ * x)) '' Ici 1)) := by
  have h1 : IsPreconnected ((fun x : ℝ => realPt (σ * x)) '' Ici 1) :=
    isPreconnected_Ici.image _ (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).continuousOn
  refine h1.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  have h2 : Tendsto (fun x : ℝ => realPt (σ * x)) atTop (𝓝 pole) := by
    refine tendsto_map'_iff.1 (OnePoint.tendsto_coe_infty.mono_left ?_)
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    refine tendsto_norm_atTop_iff_cobounded.1 ?_
    refine tendsto_atTop_mono (fun x => ?_) tendsto_id
    rcases hσ with rfl | rfl <;> simp [le_abs_self]
  exact mem_closure_of_tendsto h2 (eventually_ge_atTop 1 |>.mono fun x hx => ⟨x, hx, rfl⟩)

/-- **The two rays off a crosscut.** The chart takes the real ray of the sign `s` onto the segment from `y₁` to `0`. -/
theorem cap_ray {m : SphereMap} (hm : Cap m) (h0 : m pole = pt 0) {s y₁ : ℝ} (hs : s = 1 ∨ s = -1) (h1 : m (realPt s) = realPt y₁) {i : Side}
    (hy : y₁ ∈ i.ray) {y₀ : ℝ} (hy₀ : y₀ ∈ i.opp.ray) (hr : ∀ x : ℝ, 1 ≤ |x| → ∃ y ∈ uIcc y₁ y₀, m (realPt x) = realPt y) :
    (∀ x : ℝ, 1 ≤ x → ∃ y ∈ i.ray, |y| ≤ |y₁| ∧ m (realPt (s * x)) = realPt y) ∧
    ∀ y ∈ i.ray, |y| ≤ |y₁| → ∃ x : ℝ, 1 ≤ x ∧ m (realPt (s * x)) = realPt y := by
  have hab : ∀ x : ℝ, 1 ≤ x → 1 ≤ |s * x| := fun x hx => by
    rcases hs with rfl | rfl <;> simp <;> exact hx.trans (le_abs_self x)
  have hc := (half_line hs).image m (hm.cht.cont.mono (by
    rintro _ (rfl | ⟨x, _, rfl⟩)
    · exact N17_2Chart.pole_mem
    · exact real_closed _))
  set A := m '' insert pole ((fun x : ℝ => realPt (s * x)) '' Ici 1) with hA
  have hAr : ∀ q ∈ A, ∃ x : ℝ, q = realPt x := by
    rintro _ ⟨_, rfl | ⟨x, hx, rfl⟩, rfl⟩
    · exact ⟨0, by rw [h0]; simp [realPt]⟩
    · obtain ⟨y, _, e⟩ := hr _ (hab x hx); exact ⟨y, e⟩
  have hc' : IsPreconnected (m '' ((fun x : ℝ => realPt (s * x)) '' Ici 1)) := by
    refine IsPreconnected.image ?_ _ (hm.cht.cont.mono (by rintro _ ⟨x, _, rfl⟩; exact real_closed _))
    exact isPreconnected_Ici.image _ (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).continuousOn
  have h1' : realPt y₁ ∈ m '' ((fun x : ℝ => realPt (s * x)) '' Ici 1) := ⟨_, ⟨1, mem_Ici.2 le_rfl, rfl⟩, by simpa using h1⟩
  have h0' : realPt 0 ∉ m '' ((fun x : ℝ => realPt (s * x)) '' Ici 1) := by
    rintro ⟨_, ⟨x, _, rfl⟩, e⟩
    have := hm.cht.inj (real_closed _) N17_2Chart.pole_mem (e.trans (by rw [h0]; simp [realPt]))
    exact OnePoint.coe_ne_infty _ this
  have hsub : m '' ((fun x : ℝ => realPt (s * x)) '' Ici 1) ⊆ A := image_mono (subset_insert _ _)
  constructor
  · intro x hx
    obtain ⟨y, hy2, e⟩ := hr _ (hab x hx)
    have hyA : realPt y ∈ m '' ((fun x : ℝ => realPt (s * x)) '' Ici 1) := ⟨_, ⟨x, hx, rfl⟩, e⟩
    have hyi : y ∈ i.ray := by
      rcases ray_or y i with rfl | h2 | h2
      · exact absurd hyA h0'
      · exact h2
      · exfalso
        have h3 := ray_mul hy h2
        rcases le_total y₁ 0 with h4 | h4
        · exact h0' (real_between hc' (fun q hq => hAr q (hsub hq)) h1' hyA h4 (by by_contra h5; nlinarith [not_le.1 h5]))
        · exact h0' (real_between hc' (fun q hq => hAr q (hsub hq)) hyA h1' (by by_contra h5; nlinarith [not_le.1 h5]) h4)
    refine ⟨y, hyi, ?_, e⟩
    rcases mem_uIcc.1 hy2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> cases i <;>
      simp only [Side.ray, Side.sign, Side.opp, mem_ofPred_eq] at hy hyi hy₀
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
    · linarith
    · linarith
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
  · intro y hyi hle
    have h0A : realPt 0 ∈ A := ⟨pole, .inl rfl, by rw [h0]; simp [realPt]⟩
    have hyA : realPt y ∈ A := by
      cases i <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at hy hyi
      · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hle
        exact real_between hc hAr (hsub h1') h0A (by linarith) (by linarith)
      · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hle
        exact real_between hc hAr h0A (hsub h1') (by linarith) (by linarith)
    obtain ⟨_, rfl | ⟨x, hx, rfl⟩, e⟩ := hyA
    · rw [h0] at e
      have : (0 : ℂ) = (y : ℂ) := OnePoint.coe_injective e
      exact absurd (by exact_mod_cast this.symm) (ray_ne hyi)
    · exact ⟨x, hx, e⟩

end IGBlueprint.Lib.N14_1FinTrcFwd
