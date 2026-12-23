import IGBlueprint.Lib.N68_4FinFwf
import IGBlueprint.Lib.N68_4FinRev

/-!
# Node 68.4: the record `Fw` with another clock

`Fw.clk`: an increasing change of the time which fixes all times off `[0, 1]`.
`ext_iso`: an increasing bijection of `[0, 1]` extends to such a change.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_4Fin

variable {p : ℝ → ℂ} {S : Set ℝ} {s l : ℝ → ℝ} {b c : ℝ}

theorem ext_iso (e : unitInterval ≃o unitInterval) : ∃ Φ : ℝ ≃o ℝ, (∀ t : unitInterval, Φ t = e t) ∧ (∀ t ≤ (0 : ℝ), Φ t = t) ∧ ∀ t, (1 : ℝ) ≤ t → Φ t = t := by
  set φ : ℝ → ℝ := fun t => if t ≤ 0 then t else if h : t ≤ 1 then (e ⟨cl 0 1 t, cl_mem zero_le_one t⟩ : ℝ) else t with hφ
  have e0 : e 0 = 0 := map_bot e
  have e1 : e 1 = 1 := map_top e
  have f1 : ∀ t : unitInterval, φ t = e t := fun t => by
    rcases t.2.1.eq_or_lt with h | h
    · have : t = 0 := Subtype.ext h.symm
      subst this; simp [hφ, e0]
    · have h2 : (⟨cl 0 1 t, cl_mem zero_le_one t⟩ : unitInterval) = t := Subtype.ext (cl_of t.2)
      simp only [hφ, not_le.2 h, t.2.2, ite_false, dite_true, h2]
  have f0 : ∀ t ≤ (0 : ℝ), φ t = t := fun t ht => by simp [hφ, ht]
  have f2 : ∀ t, (1 : ℝ) ≤ t → φ t = t := fun t ht => by
    rcases ht.eq_or_lt with h | h
    · have := f1 1; rw [e1] at this; rw [← h]; exact this
    · simp [hφ, not_le.2 h, not_le.2 (zero_lt_one.trans h)]
  have hmono : StrictMono φ := by
    have m1 : StrictMonoOn φ (Iic 0) := fun x hx y hy hxy => by rw [f0 x hx, f0 y hy]; exact hxy
    have m2 : StrictMonoOn φ (Icc 0 1) := fun x hx y hy hxy => by
      have h1 := f1 ⟨x, hx⟩; have h2 := f1 ⟨y, hy⟩
      simp only at h1 h2; rw [h1, h2]; exact e.strictMono (Subtype.mk_lt_mk.2 hxy)
    have m3 : StrictMonoOn φ (Ici 1) := fun x hx y hy hxy => by rw [f2 x hx, f2 y hy]; exact hxy
    have m12 : StrictMonoOn φ (Iic 1) := by
      have := m1.union m2 isGreatest_Iic (isLeast_Icc zero_le_one)
      rwa [Iic_union_Icc_eq_Iic zero_le_one] at this
    have := m12.union m3 isGreatest_Iic isLeast_Ici
    rw [Iic_union_Ici] at this
    exact strictMonoOn_univ.1 this
  have hsurj : Function.Surjective φ := fun y => by
    rcases le_total y 0 with h | h
    · exact ⟨y, f0 y h⟩
    rcases le_total y 1 with h' | h'
    · obtain ⟨t, ht⟩ := e.surjective ⟨y, h, h'⟩
      exact ⟨t, by rw [f1, ht]⟩
    · exact ⟨y, f2 y h'⟩
  exact ⟨hmono.orderIsoOfSurjective φ hsurj, f1, f0, f2⟩

section Clock

variable {Φ : ℝ ≃o ℝ} (h0 : ∀ t ≤ (0 : ℝ), Φ t = t) (h1 : ∀ t, (1 : ℝ) ≤ t → Φ t = t)
include h0 h1

theorem clk_mem {t : ℝ} : Φ t ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1 := by
  have a := Φ.le_iff_le (x := 0) (y := t)
  have b := Φ.le_iff_le (x := t) (y := 1)
  rw [h0 0 le_rfl] at a
  rw [h1 1 le_rfl] at b
  exact and_congr a b

theorem clk_symm {t : ℝ} : Φ.symm t ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1 := by
  rw [← clk_mem h0 h1, Φ.apply_symm_apply]

theorem qx_clk (t : ℝ) : qx (fun t => p (Φ t)) t = qx p (Φ t) := by
  have a := Φ.le_iff_le (x := t) (y := 0)
  have b := Φ.le_iff_le (x := t) (y := 1)
  rw [h0 0 le_rfl] at a
  rw [h1 1 le_rfl] at b
  unfold qx
  by_cases h : t ≤ 0
  · rw [ite_eq_left h, ite_eq_left (a.2 h), h0 t h]
    show _ * p (Φ 0) = _; rw [h0 0 le_rfl]
  by_cases h' : t ≤ 1
  · rw [ite_eq_right h, ite_eq_right (a.not.2 h), ite_eq_left h', ite_eq_left (b.2 h')]
  · rw [ite_eq_right h, ite_eq_right (a.not.2 h), ite_eq_right h', ite_eq_right (b.not.2 h'), h1 t (le_of_not_ge h')]
    show _ * p (Φ 1) = _; rw [h1 1 le_rfl]

theorem mq_clk (hP : Pth p) (rb : Reg p (Φ b)) (rc : Reg p (Φ c)) (hbc : b < c) : Mq (fun t => p (Φ t)) b c = Mq p (Φ b) (Φ c) := by
  have a1 : Φ (-1) = -1 := h0 _ (by norm_num)
  have a2 : Φ 2 = 2 := h1 _ (by norm_num)
  have hb := (clk_mem h0 h1).1 rb.1
  have hc := (clk_mem h0 h1).1 rc.1
  have g := hP.gd rb rc (Φ.strictMono hbc)
  have g' : Gd (qx p) (Φ (-1)) (Φ b) (qx p) (Φ c) (Φ 2) := by rw [a1, a2]; exact g
  have k := (box_mono (S := univ) Φ.continuous.continuousOn (Φ.monotone.monotoneOn _) (by linarith [hb.1]) (by linarith [hc.2]) (subset_univ _) (subset_univ _) g').2
  rw [a1, a2] at k
  have e : qx (fun t => p (Φ t)) = fun t => qx p (Φ t) := funext fun t => qx_clk h0 h1 t
  unfold Mq
  rw [← k, e]

/-- **Another clock.** -/
theorem Fw.clk (X : Fw p S s l) : Fw (fun t => p (Φ t)) (Φ ⁻¹' S) (fun t => Φ.symm (s (Φ t))) (fun t => Φ.symm (l (Φ t))) := by
  have hI := fun {t : ℝ} => clk_mem h0 h1 (t := t)
  have hJ := fun {t : ℝ} => clk_symm h0 h1 (t := t)
  have z0 : Φ 0 = 0 := h0 0 le_rfl
  have z1 : Φ 1 = 1 := h1 1 le_rfl
  have y0 : Φ.symm 0 = 0 := by rw [← z0, Φ.symm_apply_apply, z0]
  have reg : ∀ {t}, t ∈ Φ ⁻¹' S → Reg (fun t => p (Φ t)) t := fun {t} ht => by
    have h := X.reg _ ht
    exact ⟨hI.1 h.1, fun u hu e => Φ.injective (h.2 _ (hI.2 hu) e)⟩
  refine ⟨⟨X.pth.cont.comp Φ.continuous.continuousOn fun t ht => hI.2 ht, fun t ht => X.pth.disc _ (hI.2 ht), ?_, ?_⟩, fun w hw => ?_, fun t ht => reg ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show p (Φ 0) = _; rw [z0]; exact X.pth.zero
  · show p (Φ 1) = _; rw [z1]; exact X.pth.one
  · obtain ⟨u, hu, e⟩ := X.onto w hw
    exact ⟨Φ.symm u, hJ.2 hu, by show p _ = w; rw [Φ.apply_symm_apply]; exact e⟩
  · intro t ht
    have e : closure (Φ ⁻¹' S) = Φ ⁻¹' closure S := (Φ.toHomeomorph.preimage_closure S).symm
    rw [e]; exact X.dns (hI.2 ht)
  · intro r θ₁ θ₂ hr h2 h3 o1 o2
    refine X.ord (Φ r) θ₁ θ₂ (hI.2 hr) h2 h3 (fun t ht => ?_) fun t ht => ?_
    · have := o1 (Φ.symm t) ⟨Φ.le_symm_apply.2 ht.1, (hJ.2 ⟨(hI.2 hr).1.trans ht.1, ht.2⟩).2⟩
      rwa [Φ.apply_symm_apply] at this
    · have := o2 (Φ.symm t) ⟨(hJ.2 ⟨ht.1, ht.2.trans (hI.2 hr).2⟩).1, Φ.symm_apply_le.2 ht.2⟩
      rwa [Φ.apply_symm_apply] at this
  · intro c hc
    obtain ⟨m1, m2⟩ := X.mem _ hc
    exact ⟨Φ.symm_apply_lt.2 m1, Φ.lt_symm_apply.2 m2⟩
  · intro c hc d hd
    rcases X.dis _ hc _ hd with h | h | h
    · left; exact ⟨congrArg _ h.1, congrArg _ h.2⟩
    · exact .inr (.inl (Φ.symm.strictMono h))
    · exact .inr (.inr (Φ.symm.strictMono h))
  · intro c hc
    obtain ⟨g, G, hg⟩ := X.cell _ hc
    refine ⟨g, ⟨G.gc, G.gi, (hJ.2 ⟨G.s0, G.sl.trans G.l1⟩).1, (hJ.2 ⟨G.s0.trans G.sl, G.l1⟩).2, Φ.symm.monotone G.sl, ?_, fun t ht hn => G.off _ (hI.2 ht) fun h => hn ⟨Φ.symm_apply_le.2 h.1, Φ.le_symm_apply.2 h.2⟩⟩,
      fun d hd h2 h3 => hg _ hd (Φ.symm_apply_lt.1 h2) (Φ.lt_symm_apply.1 h3)⟩
    rw [← G.cov]
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨Φ t, ⟨Φ.symm_apply_le.1 ht.1, Φ.le_symm_apply.1 ht.2⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨Φ.symm t, ⟨Φ.symm.monotone ht.1, Φ.symm.monotone ht.2⟩, congrArg p (Φ.apply_symm_apply t)⟩
  · intro c hc
    have := X.root _ hc
    simp only [Φ.apply_symm_apply]; exact this
  · intro c hc b₁ m1 c₁ n1 b₂ m2 c₂ n2 i1 i2 i3 j1 j2 j3
    rw [mq_clk h0 h1 X.pth (X.reg _ m1) (X.reg _ n1) i2, mq_clk h0 h1 X.pth (X.reg _ m2) (X.reg _ n2) j2]
    exact X.con _ hc _ m1 _ n1 _ m2 _ n2 (Φ.symm_apply_lt.1 i1) (Φ.strictMono i2) (Φ.lt_symm_apply.1 i3) (Φ.symm_apply_lt.1 j1) (Φ.strictMono j2) (Φ.lt_symm_apply.1 j3)
  · intro c hc r hr
    have hr' : Φ r ∈ Ico 0 (s (Φ c)) := ⟨by rw [← z0]; exact Φ.monotone hr.1, Φ.lt_symm_apply.1 hr.2⟩
    obtain ⟨κ, θ, hθ, k1, k2, k3, k4, k5⟩ := X.free _ hc _ hr'
    exact ⟨κ, θ, hθ, k1, k2, k3, k4, fun t ht u hu => k5 t ht _ ⟨by rw [← z0]; exact Φ.monotone hu.1, Φ.monotone hu.2⟩⟩
  · intro c hc
    obtain ⟨t₀, ht, e, hn⟩ := X.turn _ hc
    refine ⟨Φ.symm t₀, ⟨by rw [← y0]; exact Φ.symm.monotone ht.1, Φ.symm.strictMono ht.2⟩, by simp only [Φ.apply_symm_apply]; exact e, ?_⟩
    have hm := X.mem _ hc
    have hR := X.reg _ hc
    have nz : Nz (fun t => p t - p (Φ c)) t₀ (s (Φ c)) := by
      have hsub : Icc t₀ (s (Φ c)) ⊆ Icc 0 1 := fun u hu => ⟨ht.1.trans hu.1, hu.2.trans (hm.1.le.trans hR.1.2)⟩
      exact nz_left (X.pth.cont.mono hsub) fun t ht' e' => by
        have := hR.2 t (hsub ht') e'
        linarith [ht'.2, hm.1]
    have k := inc_mono (γ := fun t => p t - p (Φ c)) (φ := Φ) (a := Φ.symm t₀) (b := Φ.symm (s (Φ c))) (Φ.symm.monotone ht.2.le) Φ.continuous.continuousOn (Φ.monotone.monotoneOn _)
      (by rw [Φ.apply_symm_apply, Φ.apply_symm_apply]; exact nz)
    rw [Φ.apply_symm_apply, Φ.apply_symm_apply] at k
    rw [k]; exact hn
  · intro c hc ε hε
    set σ := s (Φ c) with hσ
    have a1 : Φ (Φ.symm σ - ε) < σ := by rw [← Φ.lt_symm_apply]; linarith
    have a2 : σ < Φ (Φ.symm σ + ε) := by rw [← Φ.symm_apply_lt]; linarith
    obtain ⟨x, hx, x', hx', x0, e, hn⟩ := X.tch _ hc (min (σ - Φ (Φ.symm σ - ε)) (Φ (Φ.symm σ + ε) - σ)) (lt_min (by linarith) (by linarith))
    have b1 := min_le_left (σ - Φ (Φ.symm σ - ε)) (Φ (Φ.symm σ + ε) - σ)
    have b2 := min_le_right (σ - Φ (Φ.symm σ - ε)) (Φ (Φ.symm σ + ε) - σ)
    refine ⟨Φ.symm x, ⟨Φ.lt_symm_apply.2 (by linarith [hx.1]), Φ.symm.strictMono hx.2⟩, Φ.symm x', ⟨Φ.symm.strictMono hx'.1, Φ.symm_apply_lt.2 (by linarith [hx'.2])⟩,
      by rw [← y0]; exact Φ.symm.monotone x0, by simp only [Φ.apply_symm_apply]; exact e, fun t ht => ?_⟩
    simp only [Φ.apply_symm_apply]
    exact hn _ ⟨Φ.monotone ht.1, by rw [← z1]; exact Φ.monotone ht.2⟩

end Clock

end IGBlueprint.Lib.N68_4Fin
