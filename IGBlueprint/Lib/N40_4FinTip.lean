import IGBlueprint.Lib.N40_4FinTlr
import IGBlueprint.Lib.N40_4FinTpv

/-!
# Node 40.4: the values at the tip of the tail

`Tl.comp`: the relation of the charts composes. `Tl.tip`: the values of the mean at the two sides of the tip of the whole path
(`side_lim`) give those for the tail, read in the chart of its past.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin

variable {X X' X'' : HalfPath} {s s' s'' : ℝ≥0} {F F' : ℂ → ℂ} {B B' : ℂ → ℝ} {d d' : ℝ}

theorem Tl.refl (X : HalfPath) (s : ℝ≥0) : Tl X s X s id (fun _ => 0) 0 :=
  ⟨fun y _ => by simp, fun y _ => by simp⟩

theorem Tl.comp (h : Tl X s X' s' F B d) (h' : Tl X' s' X'' s'' F' B' d') :
    Tl X s X'' s'' (F ∘ F') (fun z => B (F' z) + B' z) (d' + d) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rw [Complex.ofReal_add, ← add_assoc, h.fi _ (mem_shift hy d'), h'.fi y hy]; rfl
  · rw [Complex.ofReal_add, ← add_assoc, h.al _ (mem_shift hy d'), h'.fi y hy, h'.al y hy]; ring

variable {e : PlaneRay} {l : Lens} {κ : ℝ≥0 → ℝ} {W W' : ℝ≥0 → ℝ} {ζ : ℂ → ℂ} {z : ℝ → ℝ} {a x : ℝ}

theorem Tl.real (h : Tl X s X' s' F B d) (hv : X.valid) (hv' : X'.valid) {w : ℂ}
    (hF : Tendsto F (𝓝[H] (Fi X' s' x)) (𝓝 w)) : Fi X s ((x + d : ℝ) : ℂ) = w := by
  have hne : (𝓝[H] (x : ℂ)).NeBot := N29_7Fin.nhds_H_neBot (by simp)
  have h1 : Tendsto (fun y : ℂ => Fi X s (y + d)) (𝓝[H] (x : ℂ)) (𝓝 (Fi X s ((x + d : ℝ) : ℂ))) := by
    refine (Fi_lim hv s (x + d)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · rw [Complex.ofReal_add]
      exact (Continuous.tendsto (by fun_prop : Continuous fun y : ℂ => y + (d : ℂ)) _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy using mem_shift hy _
  have h2 : Tendsto (Fi X' s') (𝓝[H] (x : ℂ)) (𝓝[H] (Fi X' s' x)) := tendsto_nhdsWithin_iff.2
    ⟨Fi_lim hv' s' x, by filter_upwards [self_mem_nhdsWithin] with y hy using ((Fi_conf hv' s').2.mapsTo hy).1⟩
  refine tendsto_nhds_unique h1 ((hF.comp h2).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy using (h.fi y hy).symm

/-- **The values at the tip of the tail.** -/
theorem Tl.tip (h : Cross e l X κ) (hW : X.driven W) (hs : 0 < s) (hS : Side2 e l X κ W s ζ z) (hsH : X.η s ∈ H)
    (hv' : X'.valid) (hi' : Function.Injective X'.η) (hW' : X'.driven W')
    (hT : Tl X s X' s' F B (W s - W' s'))
    (hF : ∀ u' ≤ s', ∃ u, 0 < u ∧ u ≤ s ∧ a ≤ κ u ∧ Tendsto F (𝓝[H] (X'.η u')) (𝓝 (X.η u)))
    {p : Seed} (hp : p.good) {φ : ℝ} {J : ℂ → ℝ} {O : Set ℂ} {E : Set ℝ} (hE : E.Finite)
    (hO : ∀ v ∈ H, v ∉ X.track s → Complex.exp (l.liftMap v) ∈ O)
    (hD : ∀ θ ρ : ℝ, Fresh e a (κ s) θ → θ ∉ E → 0 < ρ → (∀ v ∈ H ∩ ball (θ : ℂ) ρ, Complex.exp (Psi e (κ s) v) ∈ O) →
      SideVal e p (κ s) φ J θ) :
    TipVal p.q X' s' (W' s') (mn p (fun v => l.liftMap (F v)) (fun v => l.argument (F v) - B v) φ J) := by
  set d := W s - W' s' with hd
  have key : ∀ x ∈ Ioo (X'.edge .left s') (X'.edge .right s'), ∃ u, 0 < u ∧ u ≤ s ∧ a ≤ κ u ∧ Fi X s ((x + d : ℝ) : ℂ) = X.η u := by
    intro x hx
    obtain ⟨u', hu', he⟩ := Fi_mid hv' hi' hW' hx
    obtain ⟨u, h1, h2, h3, h4⟩ := hF u' hu'.2
    exact ⟨u, h1, h2, h3, hT.real h.val hv' (by rw [← he]; exact h4)⟩
  set E₁ : Set ℝ := {x | x ∈ Ioo (X.edge .left s) (X.edge .right s) ∧ z x ∈ E} ∪ {X.edge .left s, X.edge .right s} with hE₁
  have hE₁f : E₁.Finite := (finite_pre hS hE).union (by simp)
  refine ⟨(fun x => x + d) ⁻¹' E₁, hE₁f.preimage ((add_left_injective d).injOn), fun x hx hxW hxE => ?_⟩
  obtain ⟨u, hu, hus, hau, he⟩ := key x hx
  have hin : x + d ∈ Ioo (X.edge .left s) (X.edge .right s) := by
    have hno : ∀ D : Side, ¬ D.sign * X.edge D s < D.sign * (x + d) := fun D hlt => by
      obtain ⟨w, -, h1, h2⟩ := Fi_out h.val hlt
      rw [he] at h1
      exact h2 (by rw [← h1]; exact ⟨u, ⟨zero_le, hus⟩, rfl⟩)
    have h1 := hno .left
    have h2 := hno .right
    simp only [Side.sign] at h1 h2
    refine ⟨lt_of_le_of_ne (by linarith) fun h3 => hxE (Or.inr (Or.inl h3.symm)),
      lt_of_le_of_ne (by linarith) fun h3 => hxE (Or.inr (Or.inr h3))⟩
  have hxW' : x + d ≠ W s := fun h1 => hxW (by rw [hd] at h1; linarith)
  have h1 := side_lim h hW hs hS hsH hp hO hD hin hxW' (fun h2 => hxE (Or.inl ⟨hin, h2⟩)) (fresh_late h hS hin hu hus he hau)
  have h2 : Tendsto (fun y : ℂ => y + (d : ℂ)) (𝓝[H] (x : ℂ)) (𝓝[H] ((x + d : ℝ) : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨by
    rw [Complex.ofReal_add]
    exact (Continuous.tendsto (by fun_prop : Continuous fun y : ℂ => y + (d : ℂ)) _).mono_left nhdsWithin_le_nhds, by
    filter_upwards [self_mem_nhdsWithin] with y hy using mem_shift hy _⟩
  have h3 : (x + d < W s) = (x < W' s') := by rw [hd]; exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  simp only [h3] at h1
  refine (h1.comp h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [Function.comp_apply]
  rw [hT.fi y hy, hT.al y hy]
  unfold lmean mn cor pr
  show _ + p.σ * _ = _ + p.σ * _
  ring

/-- The values at the tip of a path which starts after the time `a`. -/
theorem start_tip (h : Cross e l X κ) (hW : X.driven W) (hs : 0 < s) (hS : Side2 e l X κ W s ζ z) (hsH : X.η s ∈ H)
    (ha : ∀ u, 0 < u → a ≤ κ u) (hst : ∀ τ, Tendsto l.liftMap (𝓝[H] 0) (𝓝 (e.tipLog τ)) → a ≤ τ)
    {p : Seed} (hp : p.good) {φ : ℝ} {J : ℂ → ℝ} {O : Set ℂ} {E : Set ℝ} (hE : E.Finite)
    (hO : ∀ v ∈ H, v ∉ X.track s → Complex.exp (l.liftMap v) ∈ O)
    (hD : ∀ θ ρ : ℝ, Fresh e a (κ s) θ → θ ∉ E → 0 < ρ → (∀ v ∈ H ∩ ball (θ : ℂ) ρ, Complex.exp (Psi e (κ s) v) ∈ O) →
      SideVal e p (κ s) φ J θ) : TipVal p.q X s (W s) (mn p l.liftMap l.argument φ J) :=
  ⟨_, finite_pre hS hE, fun x hx hxW hxE => side_lim h hW hs hS hsH hp hO hD hx hxW (fun h2 => hxE ⟨hx, h2⟩)
    (fresh_start h hW hs hS hsH hx hxW ha hst)⟩

end IGBlueprint.Lib.N40_4Fin
