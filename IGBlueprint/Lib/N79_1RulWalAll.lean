import IGBlueprint.Lib.N79_1RulWalFin

/-!
# `WallStep` (step 1b of 79.1): the chart of a component and the two continued lines

`Cel.wall`: a chart of a component, from a contact to a later contact or to a point of the right edge, has the data `Wall` for the two lines,
continued along the edge to the exit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N79_1RulWal

open IGBlueprint N29_1 N29_5Fin N79_1RulHld

variable {F K : ℝ → ℂ} {T T' h₀ M Y Y' : ℝ} {U : Set ℂ}

/-- The conjugate data exchange the two lines. -/
theorem Side1.cj {f : ℝ → ℂ} {T M y : ℝ} (h : Side1 f T M y) : Side1 (cj f) T M (-y) where
  proper := proper_cj h.proper
  re := fun t ht => by show (star (f t)).re < M; simpa using h.re t ht
  right := fun t ht => by show star (f t) = _; rw [h.right t ht]; apply Complex.ext <;> simp

/-- What is known of the continued lines. -/
structure Good (f : ℂ → ℂ) (F K Fh Kh : ℝ → ℂ) (T T' T₁ T₁' M Y Y' h h' a a' b b' : ℝ) : Prop where
  X : Fin F Fh T T₁ M Y h
  X' : Fin K Kh T' T₁' M Y' h'
  W : Wall f Fh Kh a a' b b'
  dis : ∀ s ≤ a, ∀ v, b' ≤ v → Fh s ≠ Kh v
  low : Y ≤ h
  high : h' ≤ Y'
  ha : a' ≤ T₁
  hb : b' ≤ T₁'

theorem Cel.wall (D : Duet F K T T' h₀ M Y Y') (C : Cel F K M U)
    (hcon : ∃ p₁ p₂ : ℂ, ∀ p ∈ closure U, p ∈ range F → p ∈ range K → p = p₁ ∨ p = p₂) {f : ℂ → ℂ} {q : ℂ} {a b : ℝ}
    (hc : ContinuousOn f (closure H)) (hi : InjOn f (closure H)) (hU : f '' H = U)
    (hl : Tendsto f (cocompact ℂ ⊓ 𝓟 (closure H)) (𝓝 q)) (hinf : ∀ z ∈ closure H, f z ≠ q) (h0 : f 0 = F a) (h0' : F a = K b)
    (hq : (∃ a' b', a < a' ∧ q = F a' ∧ q = K b') ∨ q.re = M) :
    ∃ (Fh Kh : ℝ → ℂ) (T₁ T₁' h h' a' b' : ℝ), Good f F K Fh Kh T T' T₁ T₁' M Y Y' h h' a a' b b' := by
  obtain ⟨caT, cbT⟩ := D.contact h0'
  have hF := D.sF.proper
  have hK := D.sK.proper
  have hcl : ∀ z ∈ closure H, f z ∈ closure U := fun z hz => hU ▸ hc.image_closure ⟨z, hz, rfl⟩
  have hreal : ∀ x : ℝ, f x ∉ U := fun x hx => by
    rw [← hU] at hx
    obtain ⟨z, hz, e⟩ := hx
    have := hi (subset_closure hz) (real_cl x) e
    have h1 : 0 < z.im := hz
    rw [this] at h1; simp at h1
  have hqU : q ∈ closure U := by
    have h1 : Tendsto (fun t : ℝ => ((t : ℂ) * Complex.I)) atTop (cocompact ℂ ⊓ 𝓟 (closure H)) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
      · refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
        simp only [dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
        exact tendsto_abs_atTop_atTop
      · filter_upwards [eventually_ge_atTop 0] with t ht using mem_cl.2 (by simpa using ht)
    refine mem_closure_of_tendsto (hl.comp h1) ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    show f _ ∈ U
    rw [← hU]; exact ⟨_, show 0 < ((t : ℂ) * Complex.I).im by simpa using ht, rfl⟩
  have hp : f 0 ∈ closure U := hcl 0 (mem_cl.2 le_rfl)
  have hUs : ∀ z ∈ U, z.re < M := fun z hz => (C.strip z hz).2
  have hUF : U ⊆ upSet F := fun z hz => (C.gap hz).1
  rcases hq with ⟨a', b', haa, e1, e2⟩ | hqM
  · -- the exit is a contact
    have hbb : b < b' := line_lt hF hK D.b h0' (e1.symm.trans e2) haa
    obtain ⟨caT', cbT'⟩ := D.contact (e1.symm.trans e2)
    have hpq : F a ≠ F a' := fun e => haa.ne (hF.inj e)
    have hoff : ∀ w ∈ closure U, w.re ≠ M := fun w hw hwM => by
      obtain ⟨p₀, h1⟩ := C.one D hw hwM
      refine hpq ((h1 _ (h0 ▸ hp) ⟨a, rfl⟩ ⟨b, h0'.symm⟩).trans (h1 _ (e1 ▸ hqU) ⟨a', rfl⟩ ⟨b', e2.symm.trans e1⟩).symm)
    obtain ⟨Fh, T₁, X⟩ := exists_fin D.sF Y
    obtain ⟨Kh, T₁', X'⟩ := exists_fin D.sK Y'
    obtain ⟨rfl, rfl⟩ := (X.triv rfl).resolve_right (not_not.2 D.sF)
    obtain ⟨rfl, rfl⟩ := (X'.triv rfl).resolve_right (not_not.2 D.sK)
    refine ⟨Fh, Kh, T₁, T₁', Y, Y', a', b', X, X', ⟨hc, hi, e1 ▸ hl, hF, hK, h0, h0.trans h0', e1.symm.trans e2, haa, hbb, fun x => ?_,
      fun x h1 h2 => ?_, fun z hz => hUF (hU ▸ ⟨z, hz, rfl⟩)⟩, fun s hs v hv e => ?_, le_rfl, le_rfl, caT'.le, cbT'.le⟩
    · rcases C.frontier D (hcl _ (real_cl x)) (hreal x) with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1
      · exact absurd h1.1 (hoff _ (hcl _ (real_cl x)))
    · obtain ⟨p₁, p₂, h3⟩ := hcon
      by_contra hx
      have n1 : f x ≠ Fh a := fun e => hx (by have := hi (real_cl x) (mem_cl.2 le_rfl) (e.trans h0.symm); exact_mod_cast this)
      have n2 : f x ≠ Fh a' := fun e => hinf _ (real_cl x) (e.trans e1.symm)
      have r1 := h3 _ (hcl _ (real_cl x)) h1 h2
      have r2 := h3 _ (h0 ▸ hp) ⟨a, rfl⟩ ⟨b, h0'.symm⟩
      have r3 := h3 _ (e1 ▸ hqU) ⟨a', rfl⟩ ⟨b', e2.symm.trans e1⟩
      rcases r1 with r1 | r1 <;> rcases r2 with r2 | r2 <;> rcases r3 with r3 | r3 <;>
        first
          | exact n1 (r1.trans r2.symm)
          | exact n2 (r1.trans r3.symm)
          | exact hpq (r2.trans r3.symm)
    · rcases hs.lt_or_eq with h1 | h1
      · linarith [line_lt hF hK D.b e h0' h1]
      · rw [h1, h0'] at e; linarith [hK.inj e]
  · -- the exit is on the edge
    have hqn : q ∉ U := fun h => (hUs q h).ne hqM
    have hqi : q.im ∈ Icc Y Y' := by
      rcases C.frontier D hqU hqn with ⟨t, h1⟩ | ⟨t, h1⟩ | h1
      · have h2 := D.sF.edge (t := t) (by rw [h1]; exact hqM)
        rw [← h1, h2, D.sF.im_right le_rfl]; exact ⟨le_rfl, D.ends.le⟩
      · have h2 := D.sK.edge (t := t) (by rw [h1]; exact hqM)
        rw [← h1, h2, D.sK.im_right le_rfl]; exact ⟨D.ends.le, le_rfl⟩
      · exact h1.2
    have eq : q = (M : ℂ) + (q.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hqM]
    obtain ⟨Fh, T₁, X⟩ := exists_fin D.sF q.im
    obtain ⟨Kh, T₁', X'⟩ := exists_fin D.sK q.im
    have e1 : q = Fh T₁ := eq.trans X.last.symm
    have e2 : q = Kh T₁' := eq.trans X'.last.symm
    have z1 : f 0 = Fh a := h0.trans (X.early a caT.le).symm
    have z2 : f 0 = Kh b := (h0.trans h0').trans (X'.early b cbT.le).symm
    refine ⟨Fh, Kh, T₁, T₁', q.im, q.im, T₁, T₁', X, X', ⟨hc, hi, e1 ▸ hl, X.proper, X'.proper, z1, z2, e1.symm.trans e2,
      caT.trans_le X.le, cbT.trans_le X'.le, fun x => ?_, fun x h1 h2 => ?_,
      fun z hz => X.up D.sF hqi.1 C.conn hUs hUF (Or.inl (eq ▸ hqU)) (hU ▸ ⟨z, hz, rfl⟩)⟩, fun s hs v hv e => ?_, hqi.1, hqi.2, le_rfl, le_rfl⟩
    · have h3 := hcl _ (real_cl x)
      rcases C.frontier D h3 (hreal x) with h1 | h1 | ⟨h1, h2, h4⟩
      · exact Or.inl (X.of_old D.sF h1 (C.re_cl h3).2)
      · exact Or.inr (X'.of_old D.sK h1 (C.re_cl h3).2)
      · have e3 : f x = (M : ℂ) + ((f x).im : ℂ) * Complex.I := by apply Complex.ext <;> simp [h1]
        rcases le_total (f x).im q.im with h5 | h5
        · obtain ⟨t, -, h6⟩ := X.cov (f x).im (by rw [uIcc_of_le hqi.1]; exact ⟨h2, h5⟩)
          exact Or.inl ⟨t, h6.trans e3.symm⟩
        · obtain ⟨t, -, h6⟩ := X'.cov (f x).im (by rw [uIcc_of_ge hqi.2]; exact ⟨h5, h4⟩)
          exact Or.inr ⟨t, h6.trans e3.symm⟩
    · have h3 := hcl _ (real_cl x)
      rcases (C.re_cl h3).2.lt_or_eq with h4 | h4
      · obtain ⟨p₀, h5⟩ := C.one D hqU hqM
        obtain ⟨s, -, h6, -⟩ := X.mem_old h1 h4
        obtain ⟨t, -, h7, -⟩ := X'.mem_old h2 h4
        have h8 := (h5 _ h3 ⟨s, h6⟩ ⟨t, h7⟩).trans (h5 _ hp ⟨a, h0.symm⟩ ⟨b, (h0.trans h0').symm⟩).symm
        exact_mod_cast hi (real_cl x) (mem_cl.2 le_rfl) h8
      · have h5 := X.mem_edge D.sF h1 h4
        have h6 := X'.mem_edge D.sK h2 h4
        rw [uIcc_of_le hqi.1] at h5
        rw [uIcc_of_ge hqi.2] at h6
        exact absurd (Complex.ext (h4.trans hqM.symm) (le_antisymm h5.2 h6.1)) (hinf _ (real_cl x))
    · rw [X.early s (hs.trans caT.le)] at e
      have h1 := D.sF.re s (lt_of_le_of_lt hs caT)
      rw [e] at h1
      linarith [X'.re_ge (X'.le.trans hv)]

end IGBlueprint.Lib.N79_1RulWal
