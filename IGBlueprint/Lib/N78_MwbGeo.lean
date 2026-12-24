import IGBlueprint.Lib.N78_MwbCor
import IGBlueprint.Lib.N78_MokCnt
import IGBlueprint.Lib.N79_1Edges
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N59_2FinCurve

/-!
# Node 78.1, `ChordStep`: the forbidden part of the left edge

`visits`: after a contact with the left edge a held line does not come back to a height between this contact and its start. `seg_place`: a closed chamber
of the second held line meets the heights `[force - 2π, force]` of the left edge, without the start `driver`, only if it is the first chamber, and then
between the two nearest contacts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Mwb

open IGBlueprint IGBlueprint.Lib N29_1 N29_5Fin
open IGBlueprint.Lib.N79_1RulWal IGBlueprint.Lib.N79_1RulHld
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1Rul (rail IsFirst nearest)

attribute [-instance] IGBlueprint.curveTopology

variable {I : AnnularCut} {A X : Curve} {D : Chamber}

theorem im_inj {a b : ℝ} : pt ((a : ℂ) * Complex.I) = pt ((b : ℂ) * Complex.I) ↔ a = b := by
  rw [pt_emb.injective.eq_iff, Complex.ext_iff]; simp

/-- The rest of an arm behind a contact with the left edge. -/
theorem arm_rest {e M Y y t : ℝ} (P : Arm A e M Y) (ht : t ∈ Ico (0 : ℝ) 1) (hy : A.run t = pt ((y : ℂ) * Complex.I)) : Arm (A.part t 1) y M Y := by
  have hs := N4_5B.simple_part P.simple ht.1 ht.2 le_rfl
  have htr := N15_1.trace_part A ht.1 ht.2.le le_rfl
  have hr : ∀ u ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc t 1, A.run v = (A.part t 1).run u := fun u hu => by
    have h : (A.part t 1).run u ∈ (A.part t 1).trace := ⟨u, hu, rfl⟩
    rwa [htr] at h
  have h0 : (A.part t 1).start = A.run t := N59_2Fin.start_part A t
  have h1 : (A.part t 1).finish = A.run 1 := N31_6.finish_part A t 1
  have hf : (A.part t 1).finish = A.finish := h1
  refine ⟨hs, (h0 : _ = A.run t).trans hy, hf.trans P.finish, fun h => ?_, fun u hu => ?_, fun u hu h => ?_, P.wide⟩
  · rw [htr] at h
    obtain ⟨v, hv, h⟩ := h
    exact P.pole ⟨v, ⟨ht.1.trans hv.1, hv.2⟩, h⟩
  · obtain ⟨v, hv, h⟩ := hr u hu
    rw [← h]; exact P.re v ⟨ht.1.trans hv.1, hv.2⟩
  · obtain ⟨v, hv, h2⟩ := hr u hu
    rw [← h2] at h
    have h3 := P.edge v ⟨ht.1.trans hv.1, hv.2⟩ h
    rw [h3] at h2
    exact hs hu ⟨zero_le_one, le_rfl⟩ (h2.symm.trans hf.symm)

/-- **After a contact at height `v` the line does not come back to a height `y` between `v` and its start.** -/
theorem visits {e M Y v y σ t : ℝ} (P : Arm A e M Y) (hσ : 0 ≤ σ) (hσt : σ < t) (ht : t ≤ 1) (hv : A.run σ = pt ((v : ℂ) * Complex.I))
    (hy : A.run t = pt ((y : ℂ) * Complex.I)) (h : v < y ∧ y < e ∨ e < y ∧ y < v) : False := by
  have ht1 : t < 1 := lt_of_le_of_ne ht fun h1 => by
    have h2 : A.run 1 = _ := P.finish
    rw [h1, h2, pt_emb.injective.eq_iff] at hy
    have := congrArg Complex.re hy
    simp at this; exact P.wide.ne' this
  have Q := arm_rest P ⟨hσ.trans hσt.le, ht1⟩ hy
  have htr := N15_1.trace_part A (hσ.trans hσt.le) ht le_rfl
  have hoff : ∀ u ∈ Icc (0 : ℝ) σ, A.run u ∉ (A.part t 1).trace := fun u hu h => by
    rw [htr] at h
    obtain ⟨w, hw, h⟩ := h
    have := P.simple ⟨(hσ.trans hσt.le).trans hw.1, hw.2⟩ ⟨hu.1, hu.2.trans (hσt.le.trans ht)⟩ h
    linarith [hu.2, hw.1]
  set W : Set ℂ := ext A '' Icc 0 σ with hW
  have hWc : IsPreconnected W := isPreconnected_Icc.image _ P.proper.cont.continuousOn
  have hI : ∀ u ∈ Icc (0 : ℝ) σ, u ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨hu.1, hu.2.trans (hσt.le.trans ht)⟩
  have hd : Disjoint W (range (ext (A.part t 1))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ h2
    have hu' := hI u hu
    rw [Arm.ext_mid hu'] at h2
    rcases Q.range_iff.1 h2 with ⟨h3, h4⟩ | h3 | ⟨h3, h4⟩
    · have h5 : value (A.run u) = (y : ℂ) * Complex.I :=
        Complex.ext (by simpa using le_antisymm h3 (P.re u hu').1) (by simpa using h4)
      have h6 := P.simple hu' ⟨hσ.trans hσt.le, ht⟩ ((P.run_pt hu').trans ((congrArg pt h5).trans hy.symm))
      linarith [hu.2]
    · rw [← P.run_pt hu'] at h3; exact hoff u hu h3
    · have h5 := P.edge u hu' (le_antisymm (P.re u hu').2 h3)
      linarith [hu.2]
  have m0 : (e : ℂ) * Complex.I ∈ W := ⟨0, ⟨le_rfl, hσ⟩, by rw [P.ext_left le_rfl]; simp⟩
  have m1 : (v : ℂ) * Complex.I ∈ W := ⟨σ, ⟨hσ, le_rfl⟩, by rw [Arm.ext_mid ⟨hσ, hσt.le.trans ht⟩, hv]; rfl⟩
  have n0 : pt ((e : ℂ) * Complex.I) ∉ (A.part t 1).trace := by
    have := hoff 0 ⟨le_rfl, hσ⟩
    rwa [show A.run 0 = _ from P.start] at this
  have n1 : pt ((v : ℂ) * Complex.I) ∉ (A.part t 1).trace := by rw [← hv]; exact hoff σ ⟨hσ, le_rfl⟩
  have dis := N29_5.disjoint_up_down Q.proper
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Set.disjoint_left.1 dis (Root782.side_up Q.proper hWc hd m0 (N78_Mok.arm_up Q h2 n0) m1) (N78_Mok.arm_down Q h1 n1)
  · exact Set.disjoint_left.1 dis (N78_Mok.arm_up Q h2 n1) (Root782.side_down Q.proper hWc hd m0 (N78_Mok.arm_down Q h1 n0) m1)

/-- A time of the arm behind the contact, from a time of the line. -/
theorem dev_time {e M Y H σ v : ℝ} (P : Arm A e M Y) (hσ : σ ∈ Icc (0 : ℝ) 1) (hv : A.run σ = pt ((v : ℂ) * Complex.I)) {y : ℝ}
    (hy : (y : ℂ) * Complex.I ∈ range (dev (ext A) σ H)) (hn : y ∉ uIcc v H) : ∃ t, σ < t ∧ t ≤ 1 ∧ A.run t = pt ((y : ℂ) * Complex.I) := by
  obtain ⟨u, hu⟩ := hy
  have h0 : ext A σ = (v : ℂ) * Complex.I := by rw [Arm.ext_mid hσ, hv]; rfl
  have him : (ext A σ).im = v := by rw [h0]; simp
  rcases le_or_gt u 0 with h | h
  · rw [dev_left h] at hu
    have h2 := congrArg Complex.im hu
    simp at h2
    exact absurd (h2 ▸ right_mem_uIcc) hn
  rcases le_or_gt u 1 with h1 | h1
  · rw [dev_mid h.le h1, him] at hu
    have h2 := congrArg Complex.im hu
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero] at h2
    exact absurd (h2 ▸ mid_uIcc h.le h1) hn
  · rw [dev_right (by rw [h0]; simp) h1.le] at hu
    have hs1 : σ + (u - 1) ≤ 1 := by
      by_contra h2
      rw [P.ext_right (not_le.1 h2).le] at hu
      have := congrArg Complex.re hu
      simp at this; linarith [P.wide, not_le.1 h2]
    have hI : σ + (u - 1) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hσ.1], hs1⟩
    refine ⟨σ + (u - 1), by linarith, hs1, ?_⟩
    rw [P.run_pt hI, ← Arm.ext_mid hI, hu]

/-- **A closed chamber meets the forbidden heights between the two nearest contacts only.** -/
theorem seg_between (hD : D ∈ I.disks A false) {y : ℝ} (hy : y ∈ Icc (I.force - fullTurn) I.force)
    (hc : pt ((y : ℂ) * Complex.I) ∈ closure D.U) {l l' : ℝ → ℂ} {φ φ' : ℝ → ℝ} {e e' s₀ s₀' H Y Y' M' Z : ℝ}
    (P : Arm A I.force I.modulus Z) (P' : Arm (AnnularCut.liftShift A (-1)) (I.force + fullTurn * ((-1 : ℤ) : ℝ)) I.modulus M')
    (hl : l = ext (AnnularCut.liftShift A (-1))) (hl' : l' = ext A) (W : Set2 I A false l l' φ φ' e e' s₀ s₀' H Y Y') :
    y ∈ Icc (l s₀).im (l' s₀').im := by
  have hD' : D ∈ chambers I (I.pieces A false).1 (I.pieces A false).2 (I.gap A false) := hD
  rw [W.gap] at hD'
  obtain ⟨d1, -, d3, -, -⟩ := hD'
  obtain ⟨U, eU, hU⟩ := W.P.read d1
  have hG : U ⊆ Gap l l' := fun z hz => by
    obtain ⟨w, hw, h1⟩ := d3 (eU ▸ ⟨z, hz, rfl⟩ : pt z ∈ D.U)
    rwa [← pt_emb.injective h1]
  have C := cel_of W.P hU hG
  have Dt := duet_of W.P
  have Q := W.P.X
  rw [eU] at hc
  have hc := N79_1RulHld.closure_pt.1 hc
  have run_at : ∀ {B : Curve} {e M Y σ : ℝ}, Arm B e M Y → σ ∈ Icc (0 : ℝ) 1 → (ext B σ).re = 0 → B.run σ = pt (((ext B σ).im : ℂ) * Complex.I) :=
    fun {B e M Y σ} R hσ h => by
      rw [R.run_pt hσ, ← Arm.ext_mid hσ]; exact congrArg pt (Complex.ext (by simpa using h) (by simp))
  have T : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  constructor
  · by_contra h
    have h := not_le.1 h
    refine C.not_down Dt hc (left_down Dt.sF.proper Dt.lF Dt.pF (by simp) (by simpa using h.trans Q.lt) fun hr => ?_)
    have hs : s₀ ∈ Icc (0 : ℝ) 1 := ⟨Q.D.s0, Q.s1⟩
    have hv := run_at P' hs (hl ▸ Q.D.re0)
    rw [← hl] at hv
    obtain ⟨t, h1, h2, h3⟩ := dev_time P' hs hv (hl ▸ hr) (fun h4 => by rw [uIcc_of_le Q.lt.le] at h4; exact absurd h4.1 (not_le.2 h))
    rcases hy.1.eq_or_lt with h4 | h4
    · have h5 := P'.simple ⟨hs.1.trans h1.le, h2⟩ ⟨le_rfl, zero_le_one⟩ (h3.trans ((im_inj.2 (by rw [← h4]; push_cast; ring)).trans P'.start.symm))
      linarith [hs.1]
    · exact visits P' hs.1 h1 h2 hv h3 (Or.inr ⟨by push_cast; linarith, h⟩)
  · by_contra h
    have h := not_le.1 h
    refine C.not_up Dt hc (left_up Dt.sK.proper Dt.lK Dt.pK (by simp) (by simpa using Q.lt'.trans h) fun hr => ?_)
    have hs : s₀' ∈ Icc (0 : ℝ) 1 := ⟨Q.D'.s0, Q.s1'⟩
    have hv := run_at P hs (hl' ▸ Q.D'.re0)
    rw [← hl'] at hv
    obtain ⟨t, h1, h2, h3⟩ := dev_time P hs hv (hl' ▸ hr) (fun h4 => by rw [uIcc_of_ge Q.lt'.le] at h4; exact absurd h4.2 (not_le.2 h))
    rcases hy.2.eq_or_lt with h4 | h4
    · have h5 := P.simple ⟨hs.1.trans h1.le, h2⟩ ⟨le_rfl, zero_le_one⟩ (h3.trans ((im_inj.2 h4).trans P.start.symm))
      linarith [hs.1]
    · exact visits P hs.1 h1 h2 hv h3 (Or.inl ⟨h, h4⟩)

section Half
variable {f : ℂ → ℂ} {T : ℂ → ℂ → ℝ} {σ : Side} {m G : ℝ → ℂ} {φ ρ : ℝ → ℝ} {c r₀ h₀ T₁ Y h a a' : ℝ} {s : Bool}

/-- A point of the left edge on a side: a time between 0 and 1, or a time of the held line. -/
theorem side_time (S : Half2 I A s D f T σ m G φ ρ c r₀ h₀ T₁ Y h a a') (hM : 0 < I.modulus) {t y : ℝ} (hy : y ≠ h₀)
    (ht : G t = (y : ℂ) * Complex.I) : (0 < t ∧ t ≤ 1 ∧ y ∈ uIcc (m r₀).im h₀) ∨
      (1 < t ∧ m (r₀ + (t - 1)) = (y : ℂ) * Complex.I ∧ r₀ + (t - 1) ≤ 1 ∧ r₀ + (t - 1) ≠ r₀) := by
  have hT : t < 2 - r₀ := by
    by_contra h1
    have h2 := S.B.X.re_ge (not_lt.1 h1)
    rw [ht] at h2; simp at h2; linarith
  rw [S.B.X.early t hT.le] at ht
  rcases le_or_gt t 0 with h1 | h1
  · rw [dev_left h1] at ht
    have := congrArg Complex.im ht
    simp at this; exact absurd this.symm hy
  rcases le_or_gt t 1 with h2 | h2
  · refine Or.inl ⟨h1, h2, ?_⟩
    rw [dev_mid h1.le h2] at ht
    have h3 := congrArg Complex.im ht
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero] at h3
    exact h3 ▸ mid_uIcc h1.le h2
  · rw [dev_right S.B.D.re0 h2.le] at ht
    exact Or.inr ⟨h2, ht, by linarith, by linarith⟩

end Half

/-- **The place of a forbidden height in the chart.** -/
theorem seg_place (hI : I.marked) (o : I.ordered (X, A)) (hD : D ∈ I.disks A false) {y : ℝ} (hy : y ∈ Icc (I.force - fullTurn) I.force)
    (hyd : y ≠ I.driver) {q : Sph} (hq : q ∈ closure half) (hqy : D.chart q = pt ((y : ℂ) * Complex.I)) :
    IsFirst I false D ∧ ∃ σ : Side, ∃ x ∈ σ.ray, q = realPt x ∧ |x| ≤ nearest I A D σ := by
  have hdm : D.marked := hD.2.1
  have hM : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨hs, hT, ⟨Z, P⟩, -⟩ := N78_Mhd.exists_seat (second := false) hI o
  obtain ⟨φ, φ', s₀, s₀', W⟩ := set_second hs P hT
  have hb := seg_between hD hy (hqy ▸ N79_1Rul.chart_image hdm ⟨q, hq, rfl⟩) P (P.shift (-1)) rfl rfl W
  obtain ⟨T, Pl, -, S⟩ := halves W hD
  have Q := W.P.X
  obtain ⟨n1, n2⟩ := W.near rfl
  -- the side of the height
  obtain ⟨σ, hσ⟩ : ∃ σ : Side, y ∈ uIcc (I.nearestBase A σ) I.driver ∧ ∀ τ : Side, τ ≠ σ →
      y ∉ uIcc (I.nearestBase A τ) I.driver ∧ ∀ t, pt (rail I A false τ t) ≠ pt ((y : ℂ) * Complex.I) := by
    have cover : ∀ {f R : ℝ → ℂ} {ψ : ℝ → ℝ}, Rep f R ψ → ∀ t, pt (R t) = pt ((y : ℂ) * Complex.I) → (f (ψ t)).re = 0 ∧ (f (ψ t)).im = y :=
      fun h t ht => by rw [← h.eq, pt_emb.injective ht]; simp
    rcases lt_or_gt_of_ne hyd with h | h
    · refine ⟨.right, by rw [n1, uIcc_of_le Q.lt.le]; exact ⟨hb.1, h.le⟩, fun τ hτ => ?_⟩
      cases τ
      · refine ⟨by rw [n2, uIcc_of_ge Q.lt'.le]; exact fun h1 => absurd h1.1 (not_le.2 h), fun t ht => ?_⟩
        obtain ⟨h1, h2⟩ := cover W.rep' t ht
        exact W.miss rfl _ h1 (h2 ▸ ⟨hb.1, h.le⟩)
      · exact absurd rfl hτ
    · refine ⟨.left, by rw [n2, uIcc_of_ge Q.lt'.le]; exact ⟨h.le, hb.2⟩, fun τ hτ => ?_⟩
      cases τ
      · exact absurd rfl hτ
      · refine ⟨by rw [n1, uIcc_of_le Q.lt.le]; exact fun h1 => absurd h1.2 (not_le.2 h), fun t ht => ?_⟩
        obtain ⟨h1, h2⟩ := cover W.rep t ht
        exact W.miss' rfl _ h1 (h2 ▸ ⟨h.le, hb.2⟩)
  obtain ⟨hσ1, hσ2⟩ := hσ
  obtain ⟨m, G, ψ, ρ, c, r₀, T₁, Y, h, a, a', S₁⟩ := S σ
  have hnr := S₁.near rfl
  -- on its own side the time is at most 1
  have own : ∀ t, G t = (y : ℂ) * Complex.I → 0 < t ∧ t ≤ 1 := fun t ht => by
    rcases side_time S₁ hM hyd ht with h1 | ⟨-, h1, -, h2⟩
    · exact ⟨h1.1, h1.2.1⟩
    · exact absurd (S₁.B.joint _ (by rw [h1]; simp) (by rw [h1, ← hnr]; simpa using hσ1)) h2
  -- the entrance and the exit
  have hq0 : q ≠ pt 0 := fun h0 => by
    rw [h0, N79_1Rul.chart_zero hdm, S₁.enter] at hqy
    obtain ⟨h1, h2⟩ := own a (pt_emb.injective hqy)
    rcases S₁.first rfl with ⟨h3, -⟩ | h3 <;> linarith
  have hqp : q ≠ pole := fun h0 => by
    rw [h0, (N79_1Rul.chart_strip hdm).1.2.2, ← side_end S₁ Pl hdm] at hqy
    obtain ⟨h1, h2⟩ := own a' (pt_emb.injective hqy)
    have h4 : a < a' := (S₁.L.gt (ray_mk σ one_pos).1).trans (S₁.L.lt _)
    rcases S₁.first rfl with ⟨-, h3⟩ | h3 <;> linarith
  obtain ⟨z, rfl⟩ := exists_pt hqp
  have hzim : z.im = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) (mem_cl.1 (N79_1RulHld.closure_pt.1 hq))
    obtain ⟨u, hu, hu'⟩ := N79_1RulMov.disk_sub hD ((N79_1Rul.chart_strip hdm).1.1.1.2.2.1.1 ⟨z, h, rfl⟩ : D.chart (pt z) ∈ D.U)
    rw [hqy] at hu'
    have := hu.1
    rw [pt_emb.injective hu'] at this; simp at this
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, Complex.ext (by simp) (by simpa using hzim)⟩
  have hx0 : x ≠ 0 := fun h => hq0 (by rw [h]; simp)
  have hfx := pt_emb.injective ((Pl.val _ (real_cl x)).symm.trans hqy)
  obtain ⟨τ, hτ⟩ : ∃ τ : Side, x ∈ τ.ray := by
    rcases lt_or_gt_of_ne hx0 with h | h
    · exact ⟨.left, show 0 < Side.left.sign * x by simp only [Side.sign]; linarith⟩
    · exact ⟨.right, show 0 < Side.right.sign * x by simp only [Side.sign]; linarith⟩
  by_cases hτσ : τ = σ
  · subst hτσ
    obtain ⟨h1, h2⟩ := own _ ((S₁.L.eq hτ).trans hfx)
    have ha : a = 0 := by
      rcases S₁.first rfl with h3 | h3
      · exact h3.1
      · linarith [S₁.L.gt hτ]
    have hF := S₁.first_iff.2 ⟨rfl, ha⟩
    obtain ⟨x₁, -, h3, h4⟩ := S₁.nearest Pl hdm hF
    refine ⟨hF, τ, x, hτ, rfl, ?_⟩
    rw [h4]
    by_contra h5
    have := S₁.L.mono (not_le.1 h5)
    linarith
  · exfalso
    obtain ⟨k1, k2⟩ := hσ2 τ hτσ
    obtain ⟨m', G', ψ', ρ', c', r', T', Y', h', b, b', S₂⟩ := S τ
    rcases side_time S₂ hM hyd ((S₂.L.eq hτ).trans hfx) with ⟨-, -, h1⟩ | ⟨h0, h1, h2, -⟩
    · rw [← S₂.near rfl] at h1; exact k1 h1
    · have h3 : r' + (ρ' |x| - 1) ∈ Icc (ψ' 0) (ψ' 1) := by
        rw [S₂.B.rep.zero, S₂.B.rep.one]; exact ⟨by linarith [S₂.B.D.s0], h2⟩
      obtain ⟨u, -, hu⟩ := intermediate_value_Icc zero_le_one S₂.B.rep.cont.continuousOn h3
      exact k2 u (congrArg pt (by rw [S₂.B.rep.eq, hu, h1]))

end IGBlueprint.Lib.N78_Mwb
