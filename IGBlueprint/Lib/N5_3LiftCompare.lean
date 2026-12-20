import IGBlueprint.Lib.N5_3LiftEdge

/-! The relative index of two directed prefixes is zero about a point that can escape to the
outside without touching either prefix. The argument-increment proof uses two parameter
squares and a common escape path, avoiding a chosen branch of the winding number. -/

set_option autoImplicit false

noncomputable section

open Set Topology Filter unitInterval

namespace IGBlueprint.Lib.N5_3LiftCompare

open IGBlueprint IGBlueprint.Lib.N4_2 IGBlueprint.Lib.N5_3LiftBase IGBlueprint.Lib.N5_3LiftEdge

private theorem increment_of_same_arg {f : ℝ → ℂ} {a b : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1))
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, ArgOf (a t) (f t))
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ArgOf (b t) (f t)) : a 1 - a 0 = b 1 - b 0 := by
  have he := increment_eq (φ := fun t : I => a t) (ψ := fun t : I => b t) ha.domRestrict hb.domRestrict
    (fun t => (exp_eq_unit (hA t t.2)).trans (exp_eq_unit (hB t t.2)).symm)
  exact he

/-- Two prefix argument increments at `escape 0` agree when the prefixes have common endpoints,
and the same escape path avoids both and ends where both argument functions are principal. -/
theorem prefix_increments_eq_of_escape {α β escape : ℝ → ℂ}
    (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (he : ContinuousOn escape (Icc 0 1)) (h0 : α 0 = β 0) (h1 : α 1 = β 1)
    (hA : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, escape v ≠ α u)
    (hB : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, escape v ≠ β u)
    (hAp : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (escape 1 - α u).re)
    (hBp : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (escape 1 - β u).re)
    {a b : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1))
    (haA : ∀ t ∈ Icc (0 : ℝ) 1, ArgOf (a t) (escape 0 - α t))
    (hbB : ∀ t ∈ Icc (0 : ℝ) 1, ArgOf (b t) (escape 0 - β t)) :
    a 1 - a 0 = b 1 - b 0 := by
  let D : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  have hD : Convex ℝ D := (convex_Icc 0 1).prod (convex_Icc 0 1)
  have hz : (0, 0) ∈ D := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hQ (γ : ℝ → ℂ) (hc : ContinuousOn γ (Icc 0 1)) :
      ContinuousOn (fun p : ℝ × ℝ => escape p.2 - γ p.1) D :=
    (he.comp continuous_snd.continuousOn fun _ hp => hp.2).sub
      (hc.comp continuous_fst.continuousOn fun _ hp => hp.1)
  obtain ⟨A, hAc, -, hAL⟩ := exists_arg_lift_convex hD (hQ α hα)
    (fun p hp => sub_ne_zero.2 (hA p.1 hp.1 p.2 hp.2)) hz (haA 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨B, hBc, -, hBL⟩ := exists_arg_lift_convex hD (hQ β hβ)
    (fun p hp => sub_ne_zero.2 (hB p.1 hp.1 p.2 hp.2)) hz (hbB 0 ⟨le_rfl, zero_le_one⟩)
  have hbot (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g D) (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      ContinuousOn (fun u : ℝ => g (u, v)) (Icc 0 1) :=
    hg.comp (continuous_id.prodMk continuous_const).continuousOn fun u hu => ⟨hu, hv⟩
  have hside (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g D) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      ContinuousOn (fun v : ℝ => g (u, v)) (Icc 0 1) :=
    hg.comp (continuous_const.prodMk continuous_id).continuousOn fun v hv => ⟨hu, hv⟩
  have hzero : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hone : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have habot := increment_of_same_arg ha (hbot A hAc 0 hzero) haA
    (fun u hu => hAL (u, 0) ⟨hu, hzero⟩)
  have hbbot := increment_of_same_arg hb (hbot B hBc 0 hzero) hbB
    (fun u hu => hBL (u, 0) ⟨hu, hzero⟩)
  have hside0 := increment_of_same_arg (hside A hAc 0 hzero) (hside B hBc 0 hzero)
    (fun v hv => hAL (0, v) ⟨hzero, hv⟩)
    (fun v hv => by rw [h0]; exact hBL (0, v) ⟨hzero, hv⟩)
  have hside1 := increment_of_same_arg (hside A hAc 1 hone) (hside B hBc 1 hone)
    (fun v hv => hAL (1, v) ⟨hone, hv⟩)
    (fun v hv => by rw [h1]; exact hBL (1, v) ⟨hone, hv⟩)
  have haP : ContinuousOn (fun u => Complex.arg (escape 1 - α u)) (Icc 0 1) :=
    Complex.continuousOn_arg.comp (continuousOn_const.sub hα)
      fun u hu => Complex.mem_slitPlane_iff.2 (Or.inl (hAp u hu))
  have hbP : ContinuousOn (fun u => Complex.arg (escape 1 - β u)) (Icc 0 1) :=
    Complex.continuousOn_arg.comp (continuousOn_const.sub hβ)
      fun u hu => Complex.mem_slitPlane_iff.2 (Or.inl (hBp u hu))
  have hatop := increment_of_same_arg (hbot A hAc 1 hone) haP
    (fun u hu => hAL (u, 1) ⟨hu, hone⟩) (fun u hu => argOf_arg (sub_ne_zero.2 (hA u hu 1 hone)))
  have hbtop := increment_of_same_arg (hbot B hBc 1 hone) hbP
    (fun u hu => hBL (u, 1) ⟨hu, hone⟩) (fun u hu => argOf_arg (sub_ne_zero.2 (hB u hu 1 hone)))
  rw [h0, h1] at hatop
  linarith

/-- At two common points visited in the same order, the two normalized global secant lifts
agree if the later point has an escape to `1` missing both prefixes. -/
theorem secant_lifts_agree_of_escape {γ₁ γ₂ escape : ℝ → ℂ} {a₁ a₂ : ℝ × ℝ → ℝ}
    (hγ₁ : ContinuousOn γ₁ (Icc 0 1)) (hγ₂ : ContinuousOn γ₂ (Icc 0 1))
    (hi₁ : InjOn γ₁ (Icc 0 1)) (hi₂ : InjOn γ₂ (Icc 0 1))
    (h₀₁ : γ₁ 0 = -1) (h₀₂ : γ₂ 0 = -1) (h₁₁ : γ₁ 1 = 1) (h₁₂ : γ₂ 1 = 1)
    (hd₁ : ∀ t ∈ Icc 0 1, ‖γ₁ t‖ ≤ 1) (hd₂ : ∀ t ∈ Icc 0 1, ‖γ₂ t‖ ≤ 1)
    (ha₁ : ContinuousOn a₁ orderedTriangle) (ha₂ : ContinuousOn a₂ orderedTriangle)
    (ha₁' : ∀ p ∈ orderedTriangle, ArgOf (a₁ p) (secant γ₁ p))
    (ha₂' : ∀ p ∈ orderedTriangle, ArgOf (a₂ p) (secant γ₂ p)) (ha₀₁ : a₁ (0, 1) = 0) (ha₀₂ : a₂ (0, 1) = 0)
    {s₁ t₁ s₂ t₂ : ℝ} (hst₁ : (s₁, t₁) ∈ orderedTriangle) (hst₂ : (s₂, t₂) ∈ orderedTriangle)
    (hs : γ₁ s₁ = γ₂ s₂) (ht : γ₁ t₁ = γ₂ t₂)
    (he : ContinuousOn escape (Icc 0 1)) (he₀ : escape 0 = γ₁ t₁) (he₁ : escape 1 = 1)
    (heA : ∀ u ∈ Icc 0 s₁, ∀ v ∈ Icc (0 : ℝ) 1, escape v ≠ γ₁ u)
    (heB : ∀ u ∈ Icc 0 s₂, ∀ v ∈ Icc (0 : ℝ) 1, escape v ≠ γ₂ u) : a₁ (s₁,t₁) = a₂ (s₂,t₂) := by
  have hmap {s t : ℝ} (hst : (s,t) ∈ orderedTriangle) (u : ℝ) (hu : u ∈ Icc 0 1) :
      s * u ∈ Icc 0 s := ⟨mul_nonneg hst.1 hu.1, by nlinarith [hst.1, hu.2]⟩
  have hI {s : ℝ} (hs : s ≤ 1) : Icc 0 s ⊆ Icc 0 (1 : ℝ) := Icc_subset_Icc_right hs
  let A := fun u : ℝ => γ₁ (s₁ * u)
  let B := fun u : ℝ => γ₂ (s₂ * u)
  have hAc := (hγ₁.mono (hI (hst₁.2.1.le.trans hst₁.2.2))).comp
    (continuous_const.mul continuous_id).continuousOn (hmap hst₁)
  have hBc := (hγ₂.mono (hI (hst₂.2.1.le.trans hst₂.2.2))).comp
    (continuous_const.mul continuous_id).continuousOn (hmap hst₂)
  have htri {s t : ℝ} (hst : (s,t) ∈ orderedTriangle) (u : ℝ) (hu : u ∈ Icc 0 1) :
      (s * u, t) ∈ orderedTriangle := ⟨(hmap hst u hu).1, (hmap hst u hu).2.trans_lt hst.2.1, hst.2.2⟩
  have hP (γ : ℝ → ℂ) (h0 : γ 0 = -1) (h1 : γ 1 = 1) (hi : InjOn γ (Icc 0 1))
      (hd : ∀ t ∈ Icc 0 1, ‖γ t‖ ≤ 1) {s t : ℝ} (hst : (s,t) ∈ orderedTriangle)
      (u : ℝ) (hu : u ∈ Icc 0 1) : 0 < (escape 1 - γ (s * u)).re := by
    have hm := hI (hst.2.1.le.trans hst.2.2) (hmap hst u hu)
    have hne : γ (s * u) ≠ 1 := fun h => (lt_of_le_of_lt (hmap hst u hu).2
      (hst.2.1.trans_le hst.2.2)).ne (hi hm ⟨zero_le_one, le_rfl⟩ (h.trans h1.symm))
    rw [he₁, Complex.sub_re, Complex.one_re]
    exact sub_pos.2 (re_lt_one_of_ne (hd _ hm) hne)
  have heq := prefix_increments_eq_of_escape (α := A) (β := B) (escape := escape) hAc hBc he
    (by simp [A, B, h₀₁, h₀₂]) (by simpa [A, B] using hs)
    (fun u hu => heA _ (hmap hst₁ u hu)) (fun u hu => heB _ (hmap hst₂ u hu))
    (fun u hu => hP γ₁ h₀₁ h₁₁ hi₁ hd₁ hst₁ u hu) (fun u hu => hP γ₂ h₀₂ h₁₂ hi₂ hd₂ hst₂ u hu)
    (a := fun u => a₁ (s₁ * u, t₁)) (b := fun u => a₂ (s₂ * u, t₂))
    (ha₁.comp ((continuous_const.mul continuous_id).prodMk continuous_const).continuousOn (htri hst₁))
    (ha₂.comp ((continuous_const.mul continuous_id).prodMk continuous_const).continuousOn (htri hst₂))
    (fun u hu => by simpa only [he₀, A, secant] using ha₁' _ (htri hst₁ u hu))
    (fun u hu => by simpa only [he₀, ht, B, secant] using ha₂' _ (htri hst₂ u hu))
  have hstart₁ := principal_from_start hγ₁ hi₁ h₀₁ h₁₁ hd₁ ha₁ ha₁' ha₀₁ t₁
    ⟨hst₁.1.trans_lt hst₁.2.1, hst₁.2.2⟩
  have hstart₂ := principal_from_start hγ₂ hi₂ h₀₂ h₁₂ hd₂ ha₂ ha₂' ha₀₂ t₂
    ⟨hst₂.1.trans_lt hst₂.2.1, hst₂.2.2⟩
  simp only [mul_zero, mul_one] at heq
  rw [hstart₁, hstart₂, ht] at heq
  linarith

end IGBlueprint.Lib.N5_3LiftCompare
