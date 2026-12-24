import IGBlueprint.Lib.N78_MypNst

/-!
# Node 78.1, `SameStep`: an edge map with its boundary values

`Val φ J b`: the edge map `φ` with the values `b` on the interval `J`. The extended map `ext φ b` is continuous, injective and open on `H ∪ J`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Myp

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N37_4Fin (Edge)

/-- An edge map with its values. -/
structure Val (φ : ℂ → ℂ) (J : Set ℝ) (b : ℝ → ℝ) : Prop where
  ed : Edge φ J
  mono : StrictMonoOn b J
  cont : ContinuousOn b J
  lim : ∀ x ∈ J, Tendsto φ (𝓝[H] (x : ℂ)) (𝓝[H] (b x : ℂ))
  der : ∀ x ∈ J, ∃ d : ℝ, 0 < d ∧ Tendsto (deriv φ) (𝓝[H] (x : ℂ)) (𝓝 (d : ℂ))
  sur : ∀ x ∈ J, ∀ ρ > 0, ∃ δ > 0, ball (b x : ℂ) δ ∩ H ⊆ φ '' (ball (x : ℂ) ρ ∩ H)

theorem exists_Val {φ : ℂ → ℂ} {J : Set ℝ} (h : Edge φ J) : ∃ b, Val φ J b := by
  obtain ⟨b, h1, h2, h3⟩ := h.exists_val
  exact ⟨b, h, h1, h2, fun x hx => (h3 x hx).1, fun x hx => (h3 x hx).2.1, fun x hx => (h3 x hx).2.2⟩

theorem real_ne {x : ℝ} : (x : ℂ) ∉ H := fun h => by
  have h : 0 < ((x : ℝ) : ℂ).im := h
  rw [Complex.ofReal_im] at h; exact lt_irrefl _ h

theorem Wh_im {J : Set ℝ} {z : ℂ} (hz : z ∈ Wh J) : 0 ≤ z.im := by
  rcases hz with h | ⟨x, -, rfl⟩
  · exact (show 0 < z.im from h).le
  · exact (Complex.ofReal_im x).ge

namespace Val
variable {φ : ℂ → ℂ} {J : Set ℝ} {b : ℝ → ℝ}

theorem up (_ : Val φ J b) {z : ℂ} (hz : z ∈ H) : ext φ b z = φ z := ext_up hz

theorem im (h : Val φ J b) {z : ℂ} (hz : z ∈ Wh J) : 0 ≤ (ext φ b z).im := by
  rcases hz with hz | ⟨x, -, rfl⟩
  · rw [h.up hz]; exact (show 0 < (φ z).im from h.ed.maps hz).le
  · rw [ext_real]; exact (Complex.ofReal_im _).ge

theorem im_pos (h : Val φ J b) {z : ℂ} (hz : z ∈ Wh J) (hp : 0 < (ext φ b z).im) : z ∈ H := by
  rcases hz with hz | ⟨x, -, rfl⟩
  · exact hz
  · rw [ext_real, Complex.ofReal_im] at hp; exact absurd hp (lt_irrefl _)

theorem inj (h : Val φ J b) : InjOn (ext φ b) (Wh J) := by
  rintro z (hz | ⟨x, hx, rfl⟩) w (hw | ⟨x', hx', rfl⟩) e
  · rw [h.up hz, h.up hw] at e; exact h.ed.inj hz hw e
  · rw [h.up hz, ext_real] at e; exact absurd (e ▸ h.ed.maps hz) real_ne
  · rw [h.up hw, ext_real] at e; exact absurd (e.symm ▸ h.ed.maps hw) real_ne
  · rw [ext_real, ext_real] at e; rw [h.mono.injOn hx hx' (Complex.ofReal_injective e)]

theorem contOn (h : Val φ J b) : ContinuousOn (ext φ b) (Wh J) := by
  rintro z (hz | ⟨x, hx, rfl⟩)
  · have h1 : ContinuousAt φ z := (h.ed.diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)).continuousAt
    exact (h1.congr (by filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with w hw using (h.up hw).symm)).continuousWithinAt
  · unfold ContinuousWithinAt Wh
    rw [nhdsWithin_union, ext_real]
    refine Tendsto.sup ?_ ?_
    · refine ((h.lim x hx).mono_right nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using (h.up hw).symm
    · have h1 : Tendsto (fun w : ℂ => (b w.re : ℂ)) (𝓝[Complex.ofReal '' J] (x : ℂ)) (𝓝 (b x : ℂ)) := by
        refine (Complex.continuous_ofReal.tendsto _).comp ((h.cont x hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
        · have := (Complex.continuous_re.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := Complex.ofReal '' J))
          rwa [Complex.ofReal_re] at this
        · filter_upwards [self_mem_nhdsWithin] with w hw
          obtain ⟨t, ht, rfl⟩ := hw; rwa [Complex.ofReal_re]
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      obtain ⟨t, ht, rfl⟩ := hw
      rw [ext_real, Complex.ofReal_re]

/-- **The extended map is open** in the closed half plane. -/
theorem opn (h : Val φ J b) {z : ℂ} (hz : z ∈ Wh J) {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ w in 𝓝 (ext φ b z), 0 ≤ w.im → w ∈ ext φ b '' (ball z ρ ∩ Wh J) := by
  rcases hz with hz | ⟨x, hx, rfl⟩
  · have h1 : IsOpen (φ '' (ball z ρ ∩ H)) :=
      QuantumZipper.CA.isOpen_image_of_injOn QuantumZipper.isOpen_H h.ed.diff h.ed.inj (isOpen_ball.inter QuantumZipper.isOpen_H) inter_subset_right
    rw [h.up hz]
    filter_upwards [h1.mem_nhds ⟨z, ⟨mem_ball_self hρ, hz⟩, rfl⟩] with w hw _
    obtain ⟨u, ⟨hu, hu'⟩, rfl⟩ := hw
    exact ⟨u, ⟨hu, Or.inl hu'⟩, h.up hu'⟩
  · obtain ⟨δ, hδ, h1⟩ := h.sur x hx ρ hρ
    obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 h.ed.op x hx
    set η := min ε ρ / 2 with hη
    have hη0 : 0 < η := half_pos (lt_min hε hρ)
    have hηε : η < ε := by rw [hη]; linarith [min_le_left ε ρ]
    have hηρ : η < ρ := by rw [hη]; linarith [min_le_right ε ρ]
    have hs : Icc (x - η) (x + η) ⊆ J := fun t ht => h2 (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    have m1 : x - η ∈ Icc (x - η) (x + η) := ⟨le_rfl, by linarith⟩
    have m2 : x + η ∈ Icc (x - η) (x + η) := ⟨by linarith, le_rfl⟩
    have b1 : b (x - η) < b x := h.mono (hs m1) hx (by linarith)
    have b2 : b x < b (x + η) := h.mono hx (hs m2) (by linarith)
    rw [ext_real]
    have h3 : ∀ᶠ w : ℂ in 𝓝 (b x : ℂ), w.re ∈ Ioo (b (x - η)) (b (x + η)) :=
      Complex.continuous_re.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (by rw [Complex.ofReal_re]; exact ⟨b1, b2⟩))
    filter_upwards [ball_mem_nhds _ hδ, h3] with w hw hw' hi
    rcases hi.eq_or_lt with h0 | h0
    · obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by linarith) (h.cont.mono hs) (Ioo_subset_Icc_self hw')
      refine ⟨t, ⟨?_, Or.inr ⟨t, hs ht, rfl⟩⟩, ?_⟩
      · rw [mem_ball, Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      · rw [ext_real, e]; exact Complex.ext (by simp) (by simpa using h0)
    · obtain ⟨u, ⟨hu, hu'⟩, rfl⟩ := h1 ⟨hw, h0⟩
      exact ⟨u, ⟨hu, Or.inl hu'⟩, h.up hu'⟩

end Val
end IGBlueprint.Lib.N78_Myp
