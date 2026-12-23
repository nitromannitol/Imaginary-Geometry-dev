import IGBlueprint.Lib.N78_MvqSec

/-!
# Node 78.1, `CornerStep`: a slit seen from its tip

`fold`: the map `ψ` sends two real intervals, which end in one point, to the two sides of a slit. The arguments of the secants on the two sides differ by `π`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N78_Mvq

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N78_Mvr
local notation "QH" => QuantumZipper.H

variable {ψ : ℂ → ℂ} {a b σ : ℝ} {A : ℂ → ℝ} {Λ : ℂ × ℂ → ℝ} {yl yr : ℝ → ℝ}

theorem argOf_times {x y : ℝ} {z w : ℂ} (h1 : ArgOf x z) (h2 : ArgOf y w) : ArgOf (x + y) (z * w) := by
  refine ⟨mul_ne_zero h1.1 h2.1, ?_⟩
  rw [norm_mul]
  conv_lhs => rw [h1.2, h2.2]
  rw [show cis (x + y) = cis x * cis y by unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring]
  push_cast; ring

/-- The argument of the increment of `ψ`. -/
theorem Sec.incr (hL : Sec ψ a b A Λ) {u v : ℂ} (hD : (u, v) ∈ Dm ψ a b) (hne : v ≠ u) : ArgOf (Λ (u, v) + (u - v).arg) (ψ u - ψ v) := by
  have h1 := argOf_times (hL.arg _ hD) (argOf_principal (sub_ne_zero.2 hne.symm))
  rwa [show dslope ψ (u, v).1 (u, v).2 * (u - v) = ψ u - ψ v by
    simp only
    rw [dslope_of_ne _ hne, slope_def_field]
    have := sub_ne_zero.2 hne
    field_simp
    ring] at h1

/-- The two sides of a slit seen from its tip. -/
structure Folded (ψ : ℂ → ℂ) (a b σ : ℝ) (yl yr : ℝ → ℝ) : Prop where
  mp : Mp ψ a b
  contL : ContinuousOn yl (Ioc σ 1)
  contR : ContinuousOn yr (Ioc σ 1)
  mono : StrictMonoOn yl (Ioc σ 1)
  anti : StrictAntiOn yr (Ioc σ 1)
  tip : yl 1 = yr 1
  inL : ∀ τ ∈ Ioc σ 1, yl τ ∈ Ioo a b
  inR : ∀ τ ∈ Ioc σ 1, yr τ ∈ Ioo a b
  same : ∀ τ ∈ Ioc σ 1, ψ (yl τ) = ψ (yr τ)
  inj : ∀ τ ∈ Ioc σ 1, ∀ τ' ∈ Ioc σ 1, ψ (yl τ) = ψ (yl τ') → τ = τ'
  off : ∀ u ∈ QH, ∀ τ ∈ Ioc σ 1, ψ u ≠ ψ (yl τ)

theorem fold_in (h : Folded ψ a b σ yl yr) (hL : Sec ψ a b A Λ) {u : ℂ} (hu : u ∈ QH) {τ : ℝ} (hτ : τ ∈ Ioc σ 1) :
    Λ (u, (yl τ : ℂ)) + (u - yl τ).arg = Λ (u, (yr τ : ℂ)) + (u - yr τ).arg := by
  have hs : Icc τ 1 ⊆ Ioc σ 1 := fun v hv => ⟨hτ.1.trans_le hv.1, hv.2⟩
  have hu0 : 0 < u.im := hu
  have hne : ∀ x : ℝ, (x : ℂ) ≠ u := fun x hx => by rw [← hx] at hu0; simp at hu0
  have side : ∀ {y : ℝ → ℝ}, ContinuousOn y (Ioc σ 1) → (∀ τ ∈ Ioc σ 1, y τ ∈ Ioo a b) → (∀ τ ∈ Ioc σ 1, ψ (y τ) = ψ (yl τ)) →
      ContinuousOn (fun v => Λ (u, (y v : ℂ)) + (u - y v).arg) (Icc τ 1) ∧ ∀ v ∈ Icc τ 1, ArgOf (Λ (u, (y v : ℂ)) + (u - y v).arg) (ψ u - ψ (yl v)) := by
    intro y hc hi he
    have hD : ∀ v ∈ Icc τ 1, (u, (y v : ℂ)) ∈ Dm ψ a b := fun v hv =>
      Or.inr ⟨Or.inl hu, cl_real (hi v (hs hv)), by rw [he v (hs hv)]; exact h.off u hu v (hs hv)⟩
    have hyc : ContinuousOn (fun v => (y v : ℂ)) (Icc τ 1) := Complex.continuous_ofReal.comp_continuousOn (hc.mono hs)
    refine ⟨(hL.cont.comp (continuousOn_const.prodMk hyc) hD).add (contOn_arg.comp (continuousOn_const.sub hyc) fun v _ => ?_), fun v hv => ?_⟩
    · exact ⟨by simpa using hu0.le, sub_ne_zero.2 (hne _).symm⟩
    · rw [← he v (hs hv)]; exact Sec.incr hL (hD v hv) (hne _)
  obtain ⟨c1, d1⟩ := side h.contL h.inL fun _ _ => rfl
  obtain ⟨c2, d2⟩ := side h.contR h.inR fun τ hτ => (h.same τ hτ).symm
  obtain ⟨j, hj⟩ := arg_const isPreconnected_Icc c1 c2 d1 d2
  have h1 := hj 1 ⟨hτ.2, le_rfl⟩
  rw [h.tip] at h1
  have h2 := hj τ ⟨le_rfl, hτ.2⟩
  linarith

/-- The same for a boundary point `x`. -/
theorem fold_bd (h : Folded ψ a b σ yl yr) (hL : Sec ψ a b A Λ) {x τ : ℝ} (hx : x ∈ Ioo a b) (hτ : τ ∈ Ioc σ 1) (hne : ψ x ≠ ψ (yl τ)) :
    Λ ((x : ℂ), (yl τ : ℂ)) + ((x : ℂ) - yl τ).arg = Λ ((x : ℂ), (yr τ : ℂ)) + ((x : ℂ) - yr τ).arg := by
  have hnb : (𝓝[QH] (x : ℂ)).NeBot := nhds_H_neBot (by simp)
  have lim : ∀ {y : ℝ}, y ∈ Ioo a b → ψ y = ψ (yl τ) →
      Tendsto (fun u : ℂ => Λ (u, (y : ℂ)) + (u - y).arg) (𝓝[QH] (x : ℂ)) (𝓝 (Λ ((x : ℂ), (y : ℂ)) + ((x : ℂ) - y).arg)) := by
    intro y hy he
    have hxy : ψ x ≠ ψ y := by rw [he]; exact hne
    have hD : ((x : ℂ), (y : ℂ)) ∈ Dm ψ a b := Or.inr ⟨cl_real hx, cl_real hy, hxy⟩
    refine ((hL.cont _ hD).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun u : ℂ => (u, (y : ℂ))).tendsto _).mono_left
      nhdsWithin_le_nhds, ?_⟩)).add ((contOn_arg ((x : ℂ) - y) ⟨by simp, sub_ne_zero.2 fun e => hxy (by rw [e])⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).sub_const _, ?_⟩))
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact Or.inr ⟨Or.inl hu, cl_real hy, by simp only; rw [he]; exact h.off u hu τ hτ⟩
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have hu0 : 0 < u.im := hu
      refine ⟨by simpa using hu0.le, fun h2 => ?_⟩
      rw [show u = y from sub_eq_zero.1 h2] at hu0
      simp at hu0
  exact tendsto_nhds_unique (lim (h.inL τ hτ) rfl) ((lim (h.inR τ hτ) (h.same τ hτ).symm).congr' (by
    filter_upwards [self_mem_nhdsWithin] with u hu using (fold_in h hL hu hτ).symm))

/-- **The two sides differ by `π`.** -/
theorem fold (h : Folded ψ a b σ yl yr) (hL : Sec ψ a b A Λ) {τ τ' : ℝ} (h0 : σ < τ) (h1 : τ < τ') (h2 : τ' ≤ 1) :
    Λ ((yl τ' : ℂ), (yl τ : ℂ)) = Λ ((yr τ' : ℂ), (yr τ : ℂ)) + π := by
  have m : τ ∈ Ioc σ 1 := ⟨h0, h1.le.trans h2⟩
  have m' : τ' ∈ Ioc σ 1 := ⟨h0.trans h1, h2⟩
  have m1 : (1 : ℝ) ∈ Ioc σ 1 := ⟨m.1.trans_le m.2, le_rfl⟩
  have o1 : yl τ < yl τ' := h.mono m m' h1
  have o2 : yl τ' ≤ yl 1 := h.mono.monotoneOn m' m1 h2
  have o3 : yr 1 ≤ yr τ' := h.anti.antitoneOn m' m1 h2
  have o4 : yr τ' < yr τ := h.anti m m' h1
  have o5 := h.tip
  have ap : ∀ {x y : ℝ}, y < x → ((x : ℂ) - y).arg = 0 := fun hxy => by
    rw [← Complex.ofReal_sub]; exact Complex.arg_ofReal_of_nonneg (sub_pos.2 hxy).le
  have an : ∀ {x y : ℝ}, x < y → ((x : ℂ) - y).arg = π := fun hxy => by
    rw [← Complex.ofReal_sub]; exact Complex.arg_ofReal_of_neg (sub_neg.2 hxy)
  have n1 : ψ (yl τ') ≠ ψ (yl τ) := fun e => h1.ne' (h.inj _ m' _ m e)
  have n2 : ψ (yr τ) ≠ ψ (yl τ') := by rw [← h.same τ m]; exact n1.symm
  have e1 := fold_bd h hL (h.inL _ m') m n1
  have e2 := fold_bd h hL (h.inR _ m) m' n2
  rw [ap o1, an (by linarith)] at e1
  rw [ap (by linarith), ap o4] at e2
  rw [hL.symm (cl_real (h.inR _ m)) (cl_real (h.inL _ m')) n2, hL.symm (cl_real (h.inR _ m)) (cl_real (h.inR _ m'))
    (by rw [← h.same τ' m']; exact n2)] at e2
  linarith

end IGBlueprint.Lib.N78_Mvq
