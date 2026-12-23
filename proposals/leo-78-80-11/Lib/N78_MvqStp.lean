import IGBlueprint.Lib.N78_MvqFld
import IGBlueprint.Lib.N78_MvqLft

/-!
# Node 78.1, `CornerStep`: one chart seen in another one

`f = F ∘ h` with a map `h` of the half-plane into itself, which has the boundary values `T` near `x₀` and is real on one side of `x₀`. `see`: the argument of
`h'` tends to `2 π n` on that side, and the arguments of the secants of `f` from `x₀` are read in those of `F`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N78_Mvq

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mvr
local notation "QH" => QuantumZipper.H

variable {f F h : ℂ → ℂ} {A B : ℂ → ℝ} {s t s' t' : ℝ} {Λf ΛF : ℂ × ℂ → ℝ} {T : ℝ → ℂ} {x₀ y₀ c d : ℝ}

/-- `f` is seen in `F` by the map `h`, near `x₀`; the wall is `(c, d)`. -/
structure See (f F h : ℂ → ℂ) (s t s' t' : ℝ) (T : ℝ → ℂ) (x₀ y₀ c d : ℝ) : Prop where
  mf : Mp f s t
  mF : Mp F s' t'
  diff : DifferentiableOn ℂ h QH
  maps : MapsTo h QH QH
  comp : ∀ y ∈ QH, f y = F (h y)
  lim : ∀ x ∈ Ioo s t, Tendsto h (𝓝[QH] (x : ℂ)) (𝓝 (T x))
  hx : x₀ ∈ Ioo s t
  hy : y₀ ∈ Ioo s' t'
  hT : T x₀ = y₀
  cd : c < d
  sub : Ioo c d ⊆ Ioo s t
  ends : x₀ = c ∨ x₀ = d
  real : ∀ x ∈ Ioo c d, (T x).im = 0

theorem See.inj (S : See f F h s t s' t' T x₀ y₀ c d) : InjOn h QH := fun x hx y hy e =>
  S.mf.inj hx hy (by rw [S.comp x hx, S.comp y hy, e])

theorem See.eq (S : See f F h s t s' t' T x₀ y₀ c d) {x : ℝ} (hx : x ∈ Ioo s t) (h1 : T x ∈ cl s' t') : f x = F (T x) := by
  have hnb : (𝓝[QH] (x : ℂ)).NeBot := N29_7Fin.nhds_H_neBot (by simp)
  refine tendsto_nhds_unique (S.mf.lim hx) (((S.mF.cont _ h1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨S.lim x hx, ?_⟩)).congr' ?_)
  · filter_upwards [self_mem_nhdsWithin] with u hu using Or.inl (S.maps hu)
  · filter_upwards [self_mem_nhdsWithin] with u hu using (S.comp u hu).symm

/-- **The arguments of `f` seen in `F`.** -/
theorem See.see (S : See f F h s t s' t' T x₀ y₀ c d) (hA : Lift QH f A) (hB : Lift QH F B) (hf : Sec f s t A Λf) (hF : Sec F s' t' B ΛF) : ∃ n : ℤ,
    (∀ x ∈ Ioo c d, Tendsto (fun u => A u - B (h u)) (𝓝[QH] (x : ℂ)) (𝓝 (2 * π * n))) ∧
    (∀ x ∈ Ioo s t, 0 < (T x).im → F y₀ ≠ F (T x) →
      Λf ((x₀ : ℂ), (x : ℂ)) = ΛF ((y₀ : ℂ), T x) + ((T x - y₀).arg - ((x : ℂ) - x₀).arg + n * (2 * π))) ∧
    ∀ x ∈ Ioo s t, ∀ y ∈ Ioo s' t', T x = (y : ℂ) → F y₀ ≠ F y → 0 < (y - y₀) * (x - x₀) →
      Λf ((x₀ : ℂ), (x : ℂ)) = ΛF ((y₀ : ℂ), (y : ℂ)) + n * (2 * π) := by
  obtain ⟨h', e1, e2, e3⟩ := extend (s := s) (t := t) S.diff.continuousOn S.lim
  have hC := lift_div S.diff S.maps S.mF.diff S.comp hA hB
  have hC' : Lift QH h' fun u => A u - B (h u) := by
    refine ⟨hC.1, fun u hu => ?_⟩
    have h5 : h' =ᶠ[𝓝 u] h := e1.eventuallyEq_of_mem (N29_7Fin.H_open.mem_nhds hu)
    rw [h5.deriv_eq]; exact hC.2 u hu
  have hm' : MapsTo h' QH QH := fun u hu => by rw [e1 hu]; exact S.maps hu
  have hM : Mp h' s t := ⟨S.diff.congr e1, (e1.injOn_iff).2 S.inj, e3⟩
  obtain ⟨Λh, hh⟩ := exists_sec hM hC'
  obtain ⟨n, m, -, -, -, hn, -⟩ := wall_lift S.diff S.maps S.inj hC S.cd fun x hx => by
    have := (Complex.continuous_im.tendsto _).comp (S.lim x (S.sub hx))
    rwa [S.real x hx] at this
  have hw : ∀ x ∈ Ioo c d, (h' x).im = 0 ∧ Tendsto (fun u => A u - B (h u)) (𝓝[QH] (x : ℂ)) (𝓝 (2 * π * n)) := fun x hx =>
    ⟨by rw [e2 x (S.sub hx)]; exact S.real x hx, hn x hx⟩
  have hx0 : h' x₀ = y₀ := by rw [e2 x₀ S.hx, S.hT]
  have h0i : (h' x₀).im = 0 := by rw [hx0]; simp
  have hy0 : (y₀ : ℂ) ∈ cl s' t' := cl_real S.hy
  have f0 : f x₀ = F y₀ := by rw [S.eq S.hx (by rw [S.hT]; exact hy0), S.hT]
  have rcl : ∀ x : ℝ, (x : ℂ) ∈ closure QH := fun x => N29_7Fin.H_mem_closure (by simp)
  have key : ∀ x ∈ Ioo s t, T x ∈ cl s' t' → F y₀ ≠ F (T x) → Λf ((x₀ : ℂ), (x : ℂ)) = ΛF ((y₀ : ℂ), T x) + Λh ((x₀ : ℂ), (x : ℂ)) := by
    intro x hx h1 h2
    have l' : ∀ x ∈ Ioo s t, Tendsto h' (𝓝[QH] (x : ℂ)) (𝓝 (T x)) := fun x hx => (S.lim x hx).congr' (by
      filter_upwards [self_mem_nhdsWithin] with v hv using (e1 hv).symm)
    refine chain hf hF hh hM.diff.continuousOn hm' (fun y hy => by rw [e1 hy]; exact S.comp y hy) hM.diff S.mF.diff
      (fun y hy => by rw [e1 hy]; ring)
      (Or.inr ⟨cl_real S.hx, cl_real hx, by simp only; rw [f0, S.eq hx h1]; exact h2⟩) (Or.inr ⟨hy0, h1, h2⟩)
      (Or.inr ⟨cl_real S.hx, cl_real hx, by simp only; rw [hx0, e2 x hx]; exact fun e => h2 (by rw [e])⟩) (rcl _) (rcl _) ?_ (l' x hx)
    have := l' x₀ S.hx
    rwa [S.hT] at this
  refine ⟨n, hn, fun x hx h1 h2 => ?_, fun x hx y hy h1 h2 h3 => ?_⟩
  · rw [key x hx (Or.inl h1) h2, wall_int hM hm' hh S.hx S.sub S.cd S.ends h0i hw (cl_real hx) (by rw [e2 x hx]; exact h1), e2 x hx, hx0]
  · rw [key x hx (h1 ▸ cl_real hy) (h1 ▸ h2), h1, wall_real hM hm' hh S.hx S.sub S.cd S.ends h0i hw hx (by rw [e2 x hx, h1]; simp)
      (by rw [e2 x hx, h1, hx0]; simpa using h3)]

/-- The values seen in `F`. -/
theorem See.val (S : See f F h s t s' t' T x₀ y₀ c d) {g : ℂ → ℝ} {χ v : ℝ} {n : ℤ} {x : ℝ} (hx : x ∈ Ioo s t)
    (hn : Tendsto (fun u => A u - B (h u)) (𝓝[QH] (x : ℂ)) (𝓝 (2 * π * n))) (hv : Tendsto (fun u => g (F u) - χ * B u) (𝓝[QH] (T x)) (𝓝 v)) :
    Tendsto (fun u => g (f u) - χ * A u) (𝓝[QH] (x : ℂ)) (𝓝 (v - χ * (2 * π * n))) := by
  have h1 : Tendsto h (𝓝[QH] (x : ℂ)) (𝓝[QH] (T x)) := tendsto_nhdsWithin_iff.2 ⟨S.lim x hx, by
    filter_upwards [self_mem_nhdsWithin] with u hu using S.maps hu⟩
  refine ((hv.comp h1).sub (hn.const_mul χ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [Function.comp_apply, S.comp u hu]; ring

end IGBlueprint.Lib.N78_Mvq
