import IGBlueprint.Lib.N34_4LateBox
import IGBlueprint.Lib.N34_4CapOfGeom
import IGBlueprint.Lib.N34_4ClipNear
import IGBlueprint.Lib.N34_4ClipVisible
import IGBlueprint.Lib.N34_4LineIncreasing

/-!
# Node 34.4: the obstacle clauses at a late contact

From the germ of the free side and the choice of the disk and the pole: the two arms of the tip lie
on their sides, and the obstacle just before the contact is close to the obstacle at the contact and
sees the two arcs from infinity.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_4
open IGBlueprint.Lib.SphereRiemann
open QuantumZipper (H Hbar)

/-- The inverse of the boundary extension is continuous. -/
theorem ext_inv_cont44 {B : Set ℂ} {h : ℂ → ℂ} (hB : Obstacle44 B) (hh : Ext44 B h)
    (hi : InjOn h Hbar) : ContinuousOn (Function.invFunOn h Hbar) (h '' Hbar) := by
  obtain ⟨M, hM⟩ := hh.disp hB
  rintro w0 hw0
  set K : Set ℂ := Hbar ∩ closedBall 0 (‖w0‖ + 1 + M) with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)
  have hKi : InjOn h K := hi.mono inter_subset_left
  have hsub : h '' Hbar ∩ ball w0 1 ⊆ h '' K := by
    rintro _ ⟨⟨ζ, hζ, rfl⟩, hb⟩
    refine ⟨ζ, ⟨hζ, ?_⟩, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    rw [mem_ball, dist_eq_norm] at hb
    have h1 := hM ζ hζ
    have h2 : ‖ζ‖ ≤ ‖h ζ‖ + ‖h ζ - ζ‖ := by
      have := norm_sub_le (h ζ) (h ζ - ζ); rwa [sub_sub_cancel] at this
    have h3 : ‖h ζ‖ ≤ ‖w0‖ + ‖h ζ - w0‖ := by
      have := norm_add_le w0 (h ζ - w0); rwa [add_sub_cancel] at this
    linarith
  have heq : EqOn (Function.invFunOn h Hbar) (Function.invFunOn h K) (h '' K) := by
    rintro _ ⟨ζ, hζ, rfl⟩
    have e1 : ∃ x ∈ K, h x = h ζ := ⟨ζ, hζ, rfl⟩
    have e2 : ∃ x ∈ Hbar, h x = h ζ := ⟨ζ, hζ.1, rfl⟩
    exact (hi (Function.invFunOn_mem e2) hζ.1 (Function.invFunOn_eq e2)).trans
      (hKi (Function.invFunOn_mem e1) hζ (Function.invFunOn_eq e1)).symm
  have hw0K : w0 ∈ h '' K := hsub ⟨hw0, mem_ball_self one_pos⟩
  have h1 := (continuousOn_invFunOn_compact44 hKc (hh.cont.mono inter_subset_left) hKi w0 hw0K)
  have h2 : ContinuousWithinAt (Function.invFunOn h Hbar) (h '' K) w0 :=
    h1.congr heq (heq hw0K)
  exact h2.mono_of_mem_nhdsWithin (mem_of_superset
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ one_pos))) hsub)

/-- G8 from `line_increasing`: the two arms lie on their sides of the tip. -/
theorem clip_side {G U : Set ℂ} {T : ℂ → ℂ} {α β : ℝ → ℂ} {u t s xa xb σ : ℝ} (hG : ClipBox G U T)
    (hup : ∀ z ∈ U, 0 < (T z).im) (hd : DifferentiableOn ℂ T U) (h1 : ClipArc G U T α u)
    (h2 : ClipArc G U T β t) (hst : α s = β t) (hs : 0 < s) (hsa : s < xa) (hau : xa < u)
    (hb0 : 0 < xb) (hbt : xb < t) (hα : ∀ x ∈ Icc s xa, α x ∈ U) (hβ : ∀ y ∈ Icc xb t, β y ∈ U)
    (hsep : ∀ x ∈ Ioc s xa, ∀ y ∈ Icc xb t, α x ≠ β y) {h : ℂ → ℂ}
    (hh : Ext44 (T '' (G ∩ (α '' Icc 0 u ∪ β '' Icc 0 t))) h) (hi : InjOn h Hbar)
    (hva : ∀ x ∈ Icc s xa, T (α x) ∈ h '' Hbar) (hvb : ∀ y ∈ Icc xb t, T (β y) ∈ h '' Hbar)
    (hσ : σ = 1 ∨ σ = -1) {S : Set ℂ} (hSU : S ⊆ U)
    (hSd : T '' S ⊆ H \ InteractingSLE.fillH (T '' (G ∩ (α '' Icc 0 u ∪ β '' Icc 0 t))))
    (hside : SideGerm α σ s xa S) {x ωa ωb : ℝ} (hx : h x = T (α s)) (ha : h ωa = T (α xa))
    (hb : h ωb = T (β xb)) : 0 < σ * (ωa - x) ∧ σ * (ωb - x) < 0 := by
  set B : Set ℂ := T '' (G ∩ (α '' Icc 0 u ∪ β '' Icc 0 t)) with hBdef
  have hB : Obstacle44 B := clip_obstacle hG h1 h2
  set p : ℂ → ℂ := Function.invFunOn h Hbar with hpdef
  have hp : ∀ ζ ∈ Hbar, p (h ζ) = ζ := fun ζ hζ => by
    have e : ∃ x ∈ Hbar, h x = h ζ := ⟨ζ, hζ, rfl⟩
    exact hi (Function.invFunOn_mem e) hζ (Function.invFunOn_eq e)
  have hpc : ContinuousOn p (h '' Hbar) := ext_inv_cont44 hB hh hi
  have hhp : ∀ w ∈ h '' Hbar, h (p w) = w ∧ p w ∈ Hbar := fun w hw =>
    ⟨Function.invFunOn_eq hw, Function.invFunOn_mem hw⟩
  have hre : ∀ r : ℝ, ((r:ℝ):ℂ) ∈ Hbar := fun r => by
    show (0:ℝ) ≤ ((r:ℝ):ℂ).im; simp
  have hBH : ∀ z, z ∈ U → z ∈ α '' Icc 0 u ∪ β '' Icc 0 t → T z ∈ B ∧ T z ∈ H := fun z hz h' =>
    ⟨⟨z, ⟨hG.sub hz, h'⟩, rfl⟩, hup z hz⟩
  have hreal : ∀ w ∈ h '' Hbar, w ∈ B → w ∈ H → (p w).im = 0 := by
    intro w hw hwB hwH
    obtain ⟨e1, e2⟩ := hhp w hw
    refine le_antisymm (not_lt.1 fun hlt => ?_) e2
    have h3 : h (p w) ∈ H \ InteractingSLE.fillH B := hh.image ▸ mem_image_of_mem h hlt
    rw [e1] at h3
    exact h3.2 ⟨hwH, Or.inl (subset_closure hwB)⟩
  have hIa : ∀ τ ∈ Icc s xa, τ ∈ Icc 0 u := fun τ hτ => ⟨hs.le.trans hτ.1, hτ.2.trans hau.le⟩
  have hIb : ∀ τ ∈ Icc xb t, τ ∈ Icc 0 t := fun τ hτ => ⟨hb0.le.trans hτ.1, hτ.2⟩
  have ha' : ∀ τ ∈ Icc s xa, T (α τ) ∈ B ∧ T (α τ) ∈ H := fun τ hτ =>
    hBH _ (hα τ hτ) (Or.inl (mem_image_of_mem _ (hIa τ hτ)))
  have hb' : ∀ τ ∈ Icc xb t, T (β τ) ∈ B ∧ T (β τ) ∈ H := fun τ hτ =>
    hBH _ (hβ τ hτ) (Or.inr (mem_image_of_mem _ (hIb τ hτ)))
  set ψa : ℝ → ℝ := fun τ => (p (T (α τ))).re with hψa
  set ψb : ℝ → ℝ := fun τ => (p (T (β τ))).re with hψb
  have hψaE : ∀ τ ∈ Icc s xa, ((ψa τ : ℝ) : ℂ) = p (T (α τ)) := fun τ hτ =>
    Complex.ext (by simp [hψa]) (by simp [hreal _ (hva τ hτ) (ha' τ hτ).1 (ha' τ hτ).2])
  have hψbE : ∀ τ ∈ Icc xb t, ((ψb τ : ℝ) : ℂ) = p (T (β τ)) := fun τ hτ =>
    Complex.ext (by simp [hψb]) (by simp [hreal _ (hvb τ hτ) (hb' τ hτ).1 (hb' τ hτ).2])
  have hψac : ContinuousOn ψa (Icc s xa) := Complex.continuous_re.comp_continuousOn
    (hpc.comp (hG.cont.comp (h1.cont.mono hIa) fun τ hτ => hG.sub (hα τ hτ)) hva)
  have hψbc : ContinuousOn ψb (Icc xb t) := Complex.continuous_re.comp_continuousOn
    (hpc.comp (hG.cont.comp (h2.cont.mono hIb) fun τ hτ => hG.sub (hβ τ hτ)) hvb)
  have hψai : InjOn ψa (Icc s xa) := by
    intro τ hτ τ' hτ' he
    have he' : p (T (α τ)) = p (T (α τ')) := by rw [← hψaE τ hτ, ← hψaE τ' hτ', he]
    have h3 := congrArg h he'
    rw [(hhp _ (hva τ hτ)).1, (hhp _ (hva τ' hτ')).1] at h3
    exact h1.inj (hIa τ hτ) (hIa τ' hτ') (hG.inj (hG.sub (hα τ hτ)) (hG.sub (hα τ' hτ')) h3)
  have hsI : s ∈ Icc s xa := left_mem_Icc.2 hsa.le
  have haI : xa ∈ Icc s xa := right_mem_Icc.2 hsa.le
  have htI : t ∈ Icc xb t := right_mem_Icc.2 hbt.le
  have hbI : xb ∈ Icc xb t := left_mem_Icc.2 hbt.le
  have hxs : ψa s = x := by
    simp only [hψa, ← hx, hp _ (hre x), Complex.ofReal_re]
  have hxa : ψa xa = ωa := by
    simp only [hψa, ← ha, hp _ (hre ωa), Complex.ofReal_re]
  have hxt : ψb t = x := by
    simp only [hψb, ← hst, ← hx, hp _ (hre x), Complex.ofReal_re]
  have hxb : ψb xb = ωb := by
    simp only [hψb, ← hb, hp _ (hre ωb), Complex.ofReal_re]
  -- the arm of `α` goes in the direction of `σ`
  obtain ⟨f, x₀, κ, m, hκ, hfd, hfc, -, hfS, hfm⟩ := hside
  set D : Set ℂ := Hbar ∩ ball (x₀ : ℂ) κ with hD
  have hdiam : ∀ y ∈ Ioo (x₀ - κ) (x₀ + κ), (y:ℂ) ∈ D := fun y hy => by
    refine ⟨hre y, ?_⟩
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hmI : ∀ y ∈ Ioo (x₀ - κ) (x₀ + κ), m y ∈ Icc s xa := fun y hy =>
    Ioo_subset_Icc_self (hfm y hy).1
  have hsplit : ∀ z ∈ D, z ∈ H ∩ ball (x₀ : ℂ) κ ∨
      ∃ y ∈ Ioo (x₀ - κ) (x₀ + κ), z = (y:ℂ) := by
    intro z hz
    rcases (show (0:ℝ) ≤ z.im from hz.1).eq_or_lt with h0 | h0
    · have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h0])
      refine Or.inr ⟨z.re, ?_, hzr⟩
      have h3 := hz.2
      rw [hzr, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_lt] at h3
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
    · exact Or.inl ⟨h0, hz.2⟩
  have hfG : MapsTo f D G := by
    intro z hz
    rcases hsplit z hz with h0 | ⟨y, hy, rfl⟩
    · exact hG.sub (hSU (hfS (mem_image_of_mem f h0)))
    · rw [(hfm y hy).2.1]; exact hG.sub (hα _ (hmI y hy))
  have hTfv : MapsTo (fun z => T (f z)) D (h '' Hbar) := by
    intro z hz
    rcases hsplit z hz with h0 | ⟨y, hy, rfl⟩
    · have h3 := hSd (mem_image_of_mem T (hfS (mem_image_of_mem f h0)))
      rw [← hh.image] at h3
      have hsubH : (H : Set ℂ) ⊆ Hbar := fun w hw => le_of_lt (show 0 < w.im from hw)
      exact image_mono hsubH h3
    · show T (f y) ∈ h '' Hbar
      rw [(hfm y hy).2.1]; exact hva _ (hmI y hy)
  set Φ : ℂ → ℂ := fun z => p (T (f z)) with hΦ
  have hΦc : ContinuousOn Φ D := hpc.comp (hG.cont.comp hfc hfG) hTfv
  have hΦm : ∀ z ∈ H ∩ ball (x₀ : ℂ) κ,
      Φ z = ConformalImage.mapOut (InteractingSLE.fillH B) (T (f z)) ∧ Φ z ∈ H := by
    intro z hz
    have h3 := hSd (mem_image_of_mem T (hfS (mem_image_of_mem f hz)))
    obtain ⟨e1, e2⟩ := hh.left_inv hB h3
    have e3 := hp _ (show ConformalImage.mapOut (InteractingSLE.fillH B) (T (f z)) ∈ Hbar from
      le_of_lt (show 0 < (ConformalImage.mapOut (InteractingSLE.fillH B) (T (f z))).im from e2))
    rw [e1] at e3
    refine ⟨e3, ?_⟩
    show p (T (f z)) ∈ H
    rw [e3]; exact e2
  have hΦd : DifferentiableOn ℂ Φ (H ∩ ball (x₀ : ℂ) κ) := by
    have hg := (ConformalImage.isMapOut_mapOut hB.hull).1.1
    refine (hg.comp (hd.comp hfd fun z hz => hSU (hfS (mem_image_of_mem f hz)))
      fun z hz => hSd (mem_image_of_mem T (hfS (mem_image_of_mem f hz)))).congr ?_
    exact fun z hz => (hΦm z hz).1
  have hΦr : ∀ y ∈ Ioo (x₀ - κ) (x₀ + κ), Φ y = (ψa (m y) : ℂ) := fun y hy => by
    rw [hψaE _ (hmI y hy)]; simp only [hΦ, (hfm y hy).2.1]
  have hmono : ∀ y ∈ Ioo (x₀ - κ) (x₀ + κ), ∀ y' ∈ Ioo (x₀ - κ) (x₀ + κ), σ * y < σ * y' →
      m y < m y' := fun y hy y' hy' => (hfm y hy).2.2 y' hy'
  have hmi : InjOn m (Ioo (x₀ - κ) (x₀ + κ)) := by
    intro y hy y' hy' he
    by_contra hne
    have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    rcases lt_or_gt_of_ne (fun h => hne (mul_left_cancel₀ hσ0 h) : σ * y ≠ σ * y') with h | h
    · exact (hmono y hy y' hy' h).ne he
    · exact (hmono y' hy' y hy h).ne he.symm
  have hinc := line_increasing (Φ := Φ) (x₀ := x₀) (κ := κ) hΦd hΦc (fun z hz => (hΦm z hz).2)
    (fun y hy => by rw [hΦr y hy]; simp) (by
      intro y hy y' hy' he
      simp only [hΦr y hy, hΦr y' hy', Complex.ofReal_re] at he
      exact hmi hy hy' (hψai (hmI y hy) (hmI y' hy') he))
  have hdir : 0 < σ * (ωa - x) := by
    set y := x₀ - κ / 2 with hy
    set y' := x₀ + κ / 2 with hy'
    have hyI : y ∈ Ioo (x₀ - κ) (x₀ + κ) := ⟨by linarith, by linarith⟩
    have hy'I : y' ∈ Ioo (x₀ - κ) (x₀ + κ) := ⟨by linarith, by linarith⟩
    have hlt : y < y' := by linarith
    have h3 := hinc hyI hy'I hlt
    simp only [hΦr y hyI, hΦr y' hy'I, Complex.ofReal_re] at h3
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hsa.le hψac hψai with hM | hM
    · have h4 := hM hsI haI hsa
      rw [hxs, hxa] at h4
      rcases hσ with h | h
      · rw [h, one_mul]; linarith
      · have h5 := hM (hmI y' hy'I) (hmI y hyI) (hmono y' hy'I y hyI (by rw [h]; linarith))
        linarith
    · have h4 := hM hsI haI hsa
      rw [hxs, hxa] at h4
      rcases hσ with h | h
      · have h5 := hM (hmI y hyI) (hmI y' hy'I) (hmono y hyI y' hy'I (by rw [h]; linarith))
        linarith
      · rw [h]; linarith
  refine ⟨hdir, ?_⟩
  -- the other arm cannot go to the same side
  have hbne : ωb ≠ x := by
    intro he
    have h3 : T (β xb) = T (β t) := by rw [← hb, he, hx, hst]
    have h4 := h2.inj (hIb _ hbI) (hIb _ htI) (hG.inj (hG.sub (hβ _ hbI)) (hG.sub (hβ _ htI)) h3)
    exact hbt.ne h4
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  by_contra hcon
  have hpos : 0 < σ * (ωb - x) := lt_of_le_of_ne (not_lt.1 hcon)
    (mul_ne_zero hσ0 (sub_ne_zero.2 hbne)).symm
  set d : ℝ := min (σ * (ωa - x)) (σ * (ωb - x)) with hdd
  have hd0 : 0 < d := lt_min hdir hpos
  set z : ℝ := x + σ * d with hz
  have hzσ : σ * (z - x) = d := by rw [hz, add_sub_cancel_left, ← mul_assoc, hσ2, one_mul]
  have hbtw : ∀ w, d ≤ σ * (w - x) → z ∈ uIcc x w := by
    intro w hw
    rcases hσ with h | h
    · rw [h] at hw hz
      exact Icc_subset_uIcc ⟨by rw [hz]; linarith, by rw [hz]; linarith⟩
    · rw [h] at hw hz
      exact Icc_subset_uIcc' ⟨by rw [hz]; linarith, by rw [hz]; linarith⟩
  have hza : z ∈ ψa '' Icc s xa := by
    have h3 := intermediate_value_uIcc (a := s) (b := xa) (f := ψa) (by rwa [uIcc_of_le hsa.le])
    rw [uIcc_of_le hsa.le, hxs, hxa] at h3
    exact h3 (hbtw ωa (min_le_left _ _))
  have hzb : z ∈ ψb '' Icc xb t := by
    have h3 := intermediate_value_uIcc (a := xb) (b := t) (f := ψb) (by rwa [uIcc_of_le hbt.le])
    rw [uIcc_of_le hbt.le, hxt, hxb, uIcc_comm] at h3
    exact h3 (hbtw ωb (min_le_right _ _))
  obtain ⟨τ, hτ, hτz⟩ := hza
  obtain ⟨τ', hτ', hτ'z⟩ := hzb
  have hτs : τ ≠ s := by
    intro he
    rw [he, hxs] at hτz
    rw [← hτz, sub_self, mul_zero] at hzσ
    exact hd0.ne hzσ
  have h3 : p (T (α τ)) = p (T (β τ')) := by rw [← hψaE τ hτ, ← hψbE τ' hτ', hτz, hτ'z]
  have h4 := congrArg h h3
  rw [(hhp _ (hva τ hτ)).1, (hhp _ (hvb τ' hτ')).1] at h4
  exact hsep τ ⟨lt_of_le_of_ne hτ.1 hτs.symm, hτ.2⟩ τ' hτ'
    (hG.inj (hG.sub (hα τ hτ)) (hG.sub (hβ τ' hτ')) h4)

theorem clipArc_mono44 {G U : Set ℂ} {T : ℂ → ℂ} {γ : ℝ → ℂ} {q q' : ℝ}
    (h : ClipArc G U T γ q) (h0 : 0 ≤ q') (hq : q' ≤ q) : ClipArc G U T γ q' :=
  ⟨h0, h.cont.mono (Icc_subset_Icc_right hq), h.inj.mono (Icc_subset_Icc_right hq), h.out,
    fun l hl => h.edge l ⟨hl.1, hl.2.trans hq⟩⟩

/-- The clauses `near`, `late`, `side_a`, `side_b` of `LateGeom44` from the germ and the pole, with
`sm = s - δ`, `xa = s + δ`, `xb = t - δ`, `w = t + δ`. -/
theorem late_mine44 {k d : ℝ} {e : Side} {a b : Passage} (hS : Site44 k e a b d) {C : GateChart}
    {O : Window} (hC : C.good O) {s t u v r δ : ℝ} (hq : (s,t) ∈ a.gateContacts b) (hu : s < u)
    (hv : t < v) (hau : a.gateArc u) (hbv : b.gateArc v) {c : Code44} {M P S E N : Set ℂ}
    (hg : GermAt a.pos b.pos e.opp.sign s t u v E N S δ)
    (hp : Pole44 c C a b s t u r δ M P S) :
    (∀ ρ > (0:ℝ), ∃ δ' > (0:ℝ), ∀ s₀ t₁ : ℝ, (s₀,t₁) ∈ a.gateContacts b → t₁ ∈ Ioc (t - δ') t →
      s₀ ≤ s → InteractingSLE.fillH (obs44 c C M P a b u t) ⊆
        InteractingSLE.fillH (obs44 c C M P a b u t₁) ∪ closedBall (tipH44 c (C.map (a.pos s))) ρ) ∧
    (∃ δ' > (0:ℝ), ∀ s₀ t₁ : ℝ, (s₀,t₁) ∈ a.gateContacts b → t₁ ∈ Ioc (t - δ') t → s₀ ≤ s →
      Obstacle44 (obs44 c C M P a b u t₁) ∧
      ∀ h₁, Ext44 (obs44 c C M P a b u t₁) h₁ → InjOn h₁ Hbar ∧
        (fun z => tipH44 c (C.map z)) '' (a.pos '' Icc s₀ (s + δ) ∪ b.pos '' Icc (t - δ) (t + δ)) ⊆
          h₁ '' Hbar) ∧
    Obstacle44 (obs44 c C M P a b u t) ∧
    ∀ h, Ext44 (obs44 c C M P a b u t) h → InjOn h Hbar ∧
      ∃ (x ωa ωb : ℝ) (ω : ℂ), h x = tipH44 c (C.map (a.pos s)) ∧
        h ωa = tipH44 c (C.map (a.pos (s + δ))) ∧ h ωb = tipH44 c (C.map (b.pos (t - δ))) ∧
        (ω ∈ Hbar ∧ h ω = tipH44 c (C.map (b.pos (t + δ)))) ∧
        ωa - x ∈ e.opp.ray ∧ ωb - x ∈ e.ray := by
  have hδ := hg.pos
  obtain ⟨hδs, hδu, hδt, hδv⟩ := hg.fit
  have hgq := hq.1
  have hgt := hq.2.1
  have hst : a.pos s = b.pos t := hq.2.2
  have hs0 : 0 < s := hgq.1
  have ht0 : 0 < t := hgt.1
  have hu1 : u < 1 := hau.2.1
  have hv1 : v < 1 := hbv.2.1
  have hia : InjOn a.pos (Icc 0 u) := hau.2.2.1
  have hib : InjOn b.pos (Icc 0 t) := hbv.2.2.1.mono (Icc_subset_Icc_right hv.le)
  have hca : ContinuousOn a.pos (Icc 0 u) := hS.conta.mono fun x hx => ⟨hx.1, hx.2.trans_lt hu1⟩
  have hcbv : ContinuousOn b.pos (Icc 0 v) := hS.contb.mono fun x hx => ⟨hx.1, hx.2.trans_lt hv1⟩
  have hcb : ContinuousOn b.pos (Icc 0 t) := hcbv.mono (Icc_subset_Icc_right hv.le)
  have hG := late_box hC hp
  have h1 := late_arc_a hC hp hau hca
  have h2 := late_arc_b hC hp hbv hcbv ht0.le le_rfl hv
  have hTd := late_holo hC hp
  have hup : ∀ z ∈ lateU c C M P, 0 < (lateT c C z).im := fun z hz => late_up hz
  have hmono : ∀ t₁ : ℝ, t₁ ≤ t →
      obs44 c C M P a b u t₁ ⊆ obs44 c C M P a b u t := by
    intro t₁ h
    rw [late_obs, late_obs]
    exact image_mono (inter_subset_inter_right _ (union_subset_union_right _
      (image_mono (Icc_subset_Icc_right h))))
  have haU : ∀ x ∈ Icc (s - δ) (s + δ), a.pos x ∈ lateU c C M P := fun x hx =>
    hp.arcU (Or.inl (mem_image_of_mem _ hx))
  have hbU : ∀ y ∈ Icc (t - δ) (t + δ), b.pos y ∈ lateU c C M P := fun y hy =>
    hp.arcU (Or.inr (mem_image_of_mem _ hy))
  have hsI : s ∈ Icc (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
  have hgx : ∀ x, 0 < x → x ≤ u → a.gateArc x := fun x h0 h =>
    ⟨h0, h.trans_lt hu1, hia.mono (Icc_subset_Icc_right h), fun y hy => hau.2.2.2 ⟨hy.1, hy.2.trans h⟩⟩
  have hgy : ∀ y, 0 < y → y ≤ t → b.gateArc y := fun y h0 h =>
    ⟨h0, h.trans_lt (hv.trans hv1), hib.mono (Icc_subset_Icc_right h),
      fun z hz => hbv.2.2.2 ⟨hz.1, hz.2.trans (h.trans hv.le)⟩⟩
  have hord : ∀ x ∈ Ioc 0 u, ∀ y ∈ Ioc 0 t, ∀ x' ∈ Ioc 0 u, ∀ y' ∈ Ioc 0 t,
      a.pos x = b.pos y → a.pos x' = b.pos y' → (x ≤ x' ↔ y ≤ y') := by
    intro x hx y hy x' hx' y' hy' e1 e2
    exact (hS.order (x,y) ⟨hgx x hx.1 hx.2, hgy y hy.1 hy.2, e1⟩).2.2.2.1 (x',y')
      ⟨hgx x' hx'.1 hx'.2, hgy y' hy'.1 hy'.2, e2⟩
  have hsep : ∀ s₀ t₁, 0 < s₀ → t₁ ∈ Ioc 0 t → a.pos s₀ = b.pos t₁ → s₀ ≤ u →
      ∀ x ∈ Ioc s₀ u, ∀ y ∈ Icc 0 t₁, a.pos x ∈ lateU c C M P → a.pos x ≠ b.pos y := by
    intro s₀ t₁ hs₀ ht₁ hc hs₀u x hx y hy hxU he
    rcases hy.1.eq_or_lt with h0 | h0
    · exact h2.out (by rw [h0, ← he]; exact hG.sub hxU)
    · have h3 := (hord x ⟨hs₀.trans hx.1, hx.2⟩ y ⟨h0, hy.2.trans ht₁.2⟩ s₀ ⟨hs₀, hs₀u⟩ t₁ ht₁
        he hc).2 hy.2
      exact absurd hx.1 (not_lt.2 h3)
  -- the obstacle and its extension at a contact
  have hinjAt : ∀ s₀ t₁, 0 < s₀ → s₀ ≤ u → t₁ ∈ Ioc 0 t → a.pos s₀ = b.pos t₁ →
      Obstacle44 (obs44 c C M P a b u t₁) ∧
        ∀ h₁, Ext44 (obs44 c C M P a b u t₁) h₁ → InjOn h₁ Hbar := by
    intro s₀ t₁ hs₀ hs₀u ht₁ hc
    have h2' := clipArc_mono44 h2 ht₁.1.le ht₁.2
    rw [late_obs]
    refine ⟨clip_obstacle hG h1 h2', fun h₁ hh₁ => ?_⟩
    have huG : a.pos u ∉ lateG c C M P := fun h =>
      (hp.out _ h.1 (diff_subset h.2.2)).2.2 rfl
    exact clip_injOn hG h1 h2' huG ⟨hs₀.le, hs₀u⟩ hc.symm hh₁
  obtain ⟨hBt, hit⟩ := hinjAt s t hs0 hu.le ⟨ht0, le_rfl⟩ hst
  have hclos : ∀ h, Ext44 (obs44 c C M P a b u t) h →
      ∀ z, z ∈ lateU c C M P → z ∈ closure S → lateT c C z ∈ h '' Hbar := by
    intro h hh z hzU hzS
    have h3 : lateT c C z ∈ closure (H \ InteractingSLE.fillH (obs44 c C M P a b u t)) := by
      have hc : ContinuousAt (lateT c C) z := (hTd.differentiableAt (hG.openU.mem_nhds hzU)).continuousAt
      exact closure_mono hp.dom (mem_closure_image hc hzS)
    exact hh.surj_closure hBt h3
  have hva : ∀ h, Ext44 (obs44 c C M P a b u t) h → ∀ x ∈ Icc s (s + δ),
      lateT c C (a.pos x) ∈ h '' Hbar := fun h hh x hx =>
    hclos h hh _ (haU x ⟨by linarith [hx.1], hx.2⟩) (hg.arcs (Or.inl (mem_image_of_mem _ hx)))
  have hvb : ∀ h, Ext44 (obs44 c C M P a b u t) h → ∀ y ∈ Icc (t - δ) (t + δ),
      lateT c C (b.pos y) ∈ h '' Hbar := fun h hh y hy =>
    hclos h hh _ (hbU y hy) (hg.arcs (Or.inr (mem_image_of_mem _ hy)))
  refine ⟨?_, ?_, hBt, ?_⟩
  · intro ρ hρ
    obtain ⟨δ', hδ', H'⟩ := clip_near hG hup h1 h2 ⟨hs0, hu⟩ ht0 hst (haU s hsI) hord hρ
    refine ⟨δ', hδ', fun s₀ t₁ hc ht₁ hs₀ => ?_⟩
    rw [late_obs, late_obs]
    exact H' s₀ t₁ ⟨hc.1.1, hs₀⟩ ⟨hc.2.1.1, ht₁.2⟩ ht₁.1 hc.2.2
  · have hclosed : IsClosed (a.pos '' Icc 0 (s - δ)) :=
      (isCompact_Icc.image_of_continuousOn (hca.mono (Icc_subset_Icc_right (by linarith)))).isClosed
    have hnot : b.pos t ∉ a.pos '' Icc 0 (s - δ) := by
      rintro ⟨x, hx, he⟩
      rw [← hst] at he
      have := hia ⟨hx.1, by linarith [hx.2]⟩ ⟨hs0.le, hu.le⟩ he
      linarith [hx.2]
    have hbt : ContinuousWithinAt b.pos (Icc 0 t) t := hcb t (right_mem_Icc.2 ht0.le)
    obtain ⟨δ', hδ', H'⟩ := Metric.mem_nhdsWithin_iff.1
      (hbt (hclosed.isOpen_compl.mem_nhds hnot))
    refine ⟨δ', hδ', fun s₀ t₁ hc ht₁ hs₀ => ?_⟩
    have hs₀0 : 0 < s₀ := hc.1.1
    have ht₁' : t₁ ∈ Ioc 0 t := ⟨hc.2.1.1, ht₁.2⟩
    have hsm : s - δ < s₀ := by
      by_contra h
      have h3 : t₁ ∈ ball t δ' ∩ Icc 0 t := by
        refine ⟨?_, ht₁'.1.le, ht₁'.2⟩
        rw [mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
      exact H' h3 ⟨s₀, ⟨hs₀0.le, not_lt.1 h⟩, hc.2.2⟩
    obtain ⟨hB1, hi1⟩ := hinjAt s₀ t₁ hs₀0 (hs₀.trans hu.le) ht₁' hc.2.2
    refine ⟨hB1, fun h₁ hh₁ => ⟨hi1 h₁ hh₁, ?_⟩⟩
    have hBt' := hBt
    -- visibility passes from the time `t` to the earlier time `t₁`
    have htrans : ∀ z, lateT c C z ∈ closure (H \ InteractingSLE.fillH (obs44 c C M P a b u t)) →
        lateT c C z ∈ h₁ '' Hbar := fun z hz =>
      hh₁.surj_closure hB1 (closure_mono (diff_subset_diff_right
        (InteractingSLE.fillH_mono (hmono t₁ ht₁.2))) hz)
    have hcl : ∀ z, z ∈ lateU c C M P → z ∈ closure S →
        lateT c C z ∈ closure (H \ InteractingSLE.fillH (obs44 c C M P a b u t)) := by
      intro z hzU hzS
      have hc : ContinuousAt (lateT c C) z := (hTd.differentiableAt (hG.openU.mem_nhds hzU)).continuousAt
      exact closure_mono hp.dom (mem_closure_image hc hzS)
    rintro _ ⟨z, hz | hz, rfl⟩
    · have h2' := clipArc_mono44 h2 ht₁'.1.le ht₁'.2
      have hin : ∀ x ∈ Icc s₀ (s + δ), a.pos x ∈ lateU c C M P := fun x hx =>
        haU x ⟨by linarith [hx.1], hx.2⟩
      have hl : s + δ ∈ Ioc s₀ (s + δ) := ⟨by linarith, le_rfl⟩
      have hlv : lateT c C (a.pos (s + δ)) ∈ h₁ '' Hbar :=
        htrans _ (hcl _ (haU _ ⟨by linarith, le_rfl⟩)
          (hg.arcs (Or.inl (mem_image_of_mem _ ⟨by linarith, le_rfl⟩))))
      have hsep' : ∀ x ∈ Ioc s₀ (s + δ), ∀ y ∈ Icc 0 t₁, a.pos x ≠ b.pos y := fun x hx y hy =>
        hsep s₀ t₁ hs₀0 ht₁' hc.2.2 (hs₀.trans hu.le) x ⟨hx.1, hx.2.trans hδu.le⟩ y hy
          (hin x ⟨hx.1.le, hx.2⟩)
      rw [late_obs] at hh₁
      have h3 := clip_visible hG hup h1 h2' hs₀0 (by linarith : s₀ < s + δ) hδu hin hsep' hh₁
        (hi1 h₁ (by rwa [late_obs])) hl hlv
      obtain ⟨x, hx, rfl⟩ := hz
      exact h3 (mem_image_of_mem _ hx)
    · obtain ⟨y, hy, rfl⟩ := hz
      exact htrans _ (hcl _ (hbU y hy) (hg.arcs (Or.inr (mem_image_of_mem _ hy))))
  · intro h hh
    have hi := hit h hh
    have htI : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
    have hxbI : t - δ ∈ Icc (t - δ) (t + δ) := ⟨le_rfl, by linarith⟩
    have hwI : t + δ ∈ Icc (t - δ) (t + δ) := ⟨by linarith, le_rfl⟩
    have hsI' : s ∈ Icc s (s + δ) := ⟨le_rfl, by linarith⟩
    have haI : s + δ ∈ Icc s (s + δ) := ⟨by linarith, le_rfl⟩
    have hreal : ∀ z, z ∈ lateU c C M P → z ∈ a.pos '' Icc 0 u ∪ b.pos '' Icc 0 t →
        lateT c C z ∈ h '' Hbar → ∃ x : ℝ, h x = lateT c C z := by
      intro z hzU hzX ⟨ζ, hζ, he⟩
      have h0 : ζ.im = 0 := by
        refine le_antisymm (not_lt.1 fun hlt => ?_) hζ
        have h3 : h ζ ∈ H \ InteractingSLE.fillH (obs44 c C M P a b u t) :=
          hh.image ▸ mem_image_of_mem h hlt
        rw [he] at h3
        refine h3.2 ⟨hup z hzU, Or.inl (subset_closure ?_)⟩
        rw [late_obs]
        exact ⟨z, ⟨hG.sub hzU, hzX⟩, rfl⟩
      have hζr : ((ζ.re : ℝ) : ℂ) = ζ := Complex.ext (by simp) (by simp [h0])
      exact ⟨ζ.re, by rw [hζr, he]⟩
    have hXa : ∀ x ∈ Icc s (s + δ), a.pos x ∈ a.pos '' Icc 0 u ∪ b.pos '' Icc 0 t := fun x hx =>
      Or.inl (mem_image_of_mem _ ⟨hs0.le.trans hx.1, hx.2.trans hδu.le⟩)
    have haU' : ∀ x ∈ Icc s (s + δ), a.pos x ∈ lateU c C M P := fun x hx =>
      haU x ⟨by linarith [hx.1], hx.2⟩
    obtain ⟨x, hx⟩ := hreal _ (haU' s hsI') (hXa s hsI') (hva h hh s hsI')
    obtain ⟨ωa, ha⟩ := hreal _ (haU' _ haI) (hXa _ haI) (hva h hh _ haI)
    obtain ⟨ωb, hb⟩ := hreal _ (hbU _ hxbI)
      (Or.inr (mem_image_of_mem _ ⟨by linarith, by linarith⟩)) (hvb h hh _ hxbI)
    obtain ⟨ω, hω, hωe⟩ := hvb h hh _ hwI
    have hsgn : e.opp.sign = 1 ∨ e.opp.sign = -1 := by cases e <;> simp [Side.opp, Side.sign]
    have hsep' : ∀ x ∈ Ioc s (s + δ), ∀ y ∈ Icc (t - δ) t, a.pos x ≠ b.pos y := fun x hx y hy =>
      hsep s t hs0 ⟨ht0, le_rfl⟩ hst hu.le x ⟨hx.1, hx.2.trans hδu.le⟩ y
        ⟨by linarith [hy.1], hy.2⟩ (haU' x ⟨hx.1.le, hx.2⟩)
    have hS' : S ⊆ lateU c C M P := hp.SU
    have hdom := hp.dom
    rw [late_obs] at hh hdom
    have hside := clip_side (σ := e.opp.sign) (s := s) (xa := s + δ) (xb := t - δ) hG hup hTd h1 h2
      hst hs0 (by linarith) hδu (by linarith) (by linarith) haU'
      (fun y hy => hbU y ⟨hy.1, by linarith [hy.2]⟩) hsep' hh hi
      (hva h (by rwa [late_obs])) (fun y hy => hvb h (by rwa [late_obs]) y ⟨hy.1, by linarith [hy.2]⟩)
      hsgn hS' hdom hg.side (x := x) (ωa := ωa) (ωb := ωb) hx ha hb
    refine ⟨hi, x, ωa, ωb, ω, hx, ha, hb, ⟨hω, hωe⟩, hside.1, ?_⟩
    have h3 := hside.2
    have he : e.opp.sign = -e.sign := by cases e <;> simp [Side.opp, Side.sign]
    show 0 < e.sign * (ωb - x)
    rw [he] at h3; linarith

end IGBlueprint.Lib.N34_4
