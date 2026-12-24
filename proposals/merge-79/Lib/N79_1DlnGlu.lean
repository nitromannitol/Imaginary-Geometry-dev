import IGBlueprint.Lib.N79_1DlnArc
import IGBlueprint.Lib.N79_1SndJExtends

/-!
# 79.1, `TailNest`: the tail of a line which is longer or shorter than a line with a tail

`G` is line 2 up to the outer edge, with the lift `l` of its rest to the closed strip of `J`. The line stopped at `σ` has
the tail `C₁`. `glue`: the line stopped at `σ'` has a tail too, and it begins as `C₁` does. No probability.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dln

open IGBlueprint AnnularCut IGBlueprint.Lib IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail
open Set Filter Topology

variable {I J : AnnularCut} {Φ Φc : ℂ → ℂ}

/-- A point of the closed strip of `J` which is read in the region of `J`, below the outer edge, is in the open strip. -/
theorem open_of_region (hJ : J.marked) (hc : Closes I J Φ Φc) {w : ℂ} (hw : w ∈ closedStrip J.modulus)
    (hlt : (Φc w).re ≠ I.modulus) (hr : I.logPoint (Φc w) ∈ J.region) : w ∈ J.openStrip := by
  refine ⟨lt_of_le_of_ne hw.1 fun h => ?_, lt_of_le_of_ne hw.2 fun h => hlt ((hc.edge w hw).1 h)⟩
  rw [hc.comm w hw] at hr
  have m : J.logPoint w ∈ J.stub.trace := (strip_facts J hJ).edge w h.symm
  exact hr.2 fun h2 => connectedComponentIn_subset _ _ h2 m

/-- An injective path in the strip of `J` whose image goes up through the times `[T₀,σ]` of `G` is a tail. -/
theorem isTail_of_path (hJ : J.marked) (hc : Closes I J Φ Φc) {G : Curve} {σ T₀ : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) 1)
    (h0 : 0 ≤ T₀) (h1 : T₀ < σ) {F : ℝ → Sph} (Fc : ContinuousOn F (Icc 0 1)) (Fi : InjOn F (Icc 0 1))
    (F0 : F 0 = J.start true) (F1 : F 1 ∈ J.strip) (Ft : ∀ u ∈ Icc (0 : ℝ) 1, F u ∈ J.strip ∪ J.base) {θ : ℝ → ℝ}
    (hθ : Up θ T₀ σ) (e : ∀ u ∈ Icc (0 : ℝ) 1, pt (Φc (value (F u))) = G.run (θ u)) :
    IsStoppedTail I J Φc (G.part 0 σ) (Curve.ofFun F) := by
  obtain ⟨Hs, H0, H1, Htr, -⟩ := N79_1Lift.simple_ends Fc Fi
  have sub : F '' Icc 0 1 ⊆ J.strip ∪ J.base := by rintro _ ⟨u, hu, rfl⟩; exact Ft u hu
  refine ⟨⟨T₀ / σ, ⟨div_nonneg h0 hσ.1.le, (div_lt_one hσ.1).2 h1⟩, ?_⟩, Hs, H0.trans F0, H1 ▸ F1, Htr.trans sub⟩
  exact tail_of_clock hσ h0 h1 Fc
    ((cont_read hc).mono (sub.trans (strip_base_closed J hJ.2.2.2.1))) hθ e

/-- **The tail of the other line.** -/
theorem glue (hI : I.marked) (hJ : J.marked) (ho : J.outer = I.outer) (hr : ContinuousOn Φ J.openStrip ∧ ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w) (hc : Closes I J Φ Φc)
    {G : Curve} (Gs : G.Simple) {T₀ : ℝ} (h0 : 0 ≤ T₀) (eT : G.run T₀ = pt (Φc (J.force * Complex.I)))
    {l : ℝ → ℂ} (lc : ContinuousOn l (Icc T₀ 1))
    (hl : ∀ t ∈ Icc T₀ 1, l t ∈ closedStrip J.modulus ∧ G.run t = pt (Φc (l t)))
    {σ σ' : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) 1) (hσ' : σ' ∈ Ioc (0 : ℝ) 1) (hT' : T₀ < σ')
    (low : ∀ t ∈ Icc (0 : ℝ) σ', (value (G.run t)).re ≠ I.modulus)
    (inR : I.logPoint (value (G.run σ')) ∈ J.region)
    {C₁ : Curve} (hC : IsStoppedTail I J Φc (G.part 0 σ) C₁) :
    ∃ C₂, IsStoppedTail I J Φc (G.part 0 σ') C₂ ∧ ∀ E : Curve, (∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ (C₁.part 0 b).subarc E) →
      ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ (C₂.part 0 b).subarc E := by
  obtain ⟨⟨τ, hτ, eC⟩, Cs, C0, C1, Ct⟩ := hC
  have mJ : 0 < J.modulus := hJ.2.2.2.1
  have z01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have o01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have Ccl := Ct.trans (strip_base_closed J mJ)
  obtain ⟨θ, hθ, eθ⟩ := clock_of_tail Gs hσ hτ ((cont_read hc).mono Ccl) eC
  have στ : σ * τ ≤ σ := by nlinarith [hσ.1, hτ.2]
  have στI : σ * τ ∈ Icc (0 : ℝ) 1 := mul_unit hσ ⟨hτ.1, hτ.2.le⟩
  have T01 : T₀ ∈ Icc (0 : ℝ) 1 := ⟨h0, hT'.le.trans hσ'.2⟩
  -- both tails start at one time
  have eT₀ : σ * τ = T₀ := by
    refine Gs στI T01 ?_
    have h := eθ 0 z01
    rw [hθ.zero στ] at h
    rw [← h, eT]
    show pt (Φc (value C₁.start)) = _
    rw [C0]; rfl
  rw [eT₀] at hθ στ
  have CtI : ∀ u ∈ Icc (0 : ℝ) 1, C₁.run u ∈ J.strip ∪ J.base := fun u hu => Ct ⟨u, hu, rfl⟩
  rcases le_or_gt σ' σ with hle | hlt
  · -- the shorter line: a first part of the tail
    obtain ⟨v, hv, ev⟩ := hθ.surj ⟨hT'.le, hle⟩
    have v0 : 0 < v := hv.1.lt_of_ne fun h => hT'.ne (by rw [← ev, ← h, hθ.zero στ])
    have vI : v ∈ Ioc (0 : ℝ) 1 := ⟨v0, hv.2⟩
    set F : ℝ → Sph := fun u => C₁.run (v * u) with hF
    have Fc : ContinuousOn F (Icc 0 1) := ((run_cont C₁).comp (by fun_prop)).continuousOn
    have Fi : InjOn F (Icc 0 1) := fun a ha b hb e =>
      mul_left_cancel₀ v0.ne' (Cs (mul_unit vI ha) (mul_unit vI hb) e)
    have F1 : F 1 = C₁.run v := by simp only [hF, mul_one]
    have up : Up (fun u => θ (v * u)) T₀ σ' := by
      refine ⟨fun a ha b hb h => hθ.mono (mul_unit vI ha) (mul_unit vI hb) (mul_le_mul_of_nonneg_left h v0.le),
        fun a ha => ⟨(hθ.maps (mul_unit vI ha)).1, ?_⟩, fun t ht => ?_⟩
      · rw [← ev]; exact hθ.mono (mul_unit vI ha) hv (by nlinarith [ha.2])
      · obtain ⟨u, hu, eu⟩ := hθ.surj ⟨ht.1, ht.2.trans hle⟩
        rcases le_or_gt u v with h | h
        · exact ⟨u / v, ⟨div_nonneg hu.1 v0.le, (div_le_one v0).2 h⟩, by
            show θ (v * (u / v)) = t
            rw [mul_div_cancel₀ _ v0.ne', eu]⟩
        · refine ⟨1, o01, ?_⟩
          show θ (v * 1) = t
          rw [mul_one, ev]
          exact le_antisymm (by rw [← ev, ← eu]; exact hθ.mono hv hu h.le) ht.2
    have fin : F 1 ∈ J.strip := by
      rw [F1]
      have h := eθ v hv
      rw [ev] at h
      rcases CtI v hv with h1 | ⟨w, hw, ew⟩
      · exact h1
      · rw [← ew] at h ⊢
        have h' : G.run σ' = pt (Φc w) := h.symm
        have wc : w ∈ closedStrip J.modulus := by
          show w.re ∈ Icc 0 J.modulus
          rw [show w.re = 0 from hw]; exact ⟨le_rfl, mJ.le⟩
        have l1 := low σ' ⟨hσ'.1.le, le_rfl⟩
        rw [h'] at l1 inR
        exact ⟨w, open_of_region hJ hc wc l1 inR, rfl⟩
    refine ⟨Curve.ofFun F, isTail_of_path hJ hc hσ' h0 hT' Fc Fi ?_ fin (fun u hu => CtI _ (mul_unit vI hu)) up
      (fun u hu => eθ _ (mul_unit vI hu)), ?_⟩
    · show C₁.run (v * 0) = _
      rw [mul_zero]; exact C0
    · rintro E ⟨b, b0, b1, sub⟩
      obtain ⟨b', h1, h2, h3⟩ := begins (C := C₁) Fc Fi (a := b) (b := v * b) ⟨b0, b1⟩ fun x _ => by
        show C₁.run (v * (b * x)) = _
        rw [mul_assoc]
      refine ⟨b', h1, h2, ?_⟩
      rw [h3]
      exact N63_1Fin.subarc_trans (part_in_part C₁ b0 le_rfl (mul_nonneg v0.le b0.le) (by nlinarith [hv.2])) sub
  · -- the longer line: the tail, continued by the lift
    have hTσ : T₀ < σ := eT₀ ▸ (by nlinarith [hσ.1, hτ.2] : σ * τ < σ)
    have mem : ∀ t ∈ Icc σ σ', t ∈ Icc T₀ 1 := fun t ht => ⟨hTσ.le.trans ht.1, ht.2.trans hσ'.2⟩
    have memU : ∀ t ∈ Icc T₀ σ', t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨h0.trans ht.1, ht.2.trans hσ'.2⟩
    -- the two lifts agree at the end of the shorter line
    have meet : pt (l σ) = C₁.run 1 := by
      obtain ⟨w, hw, ew⟩ := C1
      have ew' : C₁.run 1 = pt w := ew.symm
      have h := eθ 1 o01
      rw [hθ.one hTσ.le, ew'] at h
      have h' : G.run σ = pt (Φc w) := h.symm
      have sI : σ ∈ Icc T₀ 1 := ⟨hTσ.le, hσ.2⟩
      have eq : Φc (l σ) = Φc w := OnePoint.coe_injective ((hl σ sI).2.symm.trans h')
      have wc : w ∈ closedStrip J.modulus := ⟨hw.1.le, hw.2.le⟩
      have lo : l σ ∈ J.openStrip := by
        refine open_of_region hJ hc (hl σ sI).1 ?_ ?_
        · have := low σ ⟨hσ.1.le, hlt.le⟩
          rwa [(hl σ sI).2] at this
        · rw [eq, hc.comm w wc]
          exact (strip_facts J hJ).mem w hw
      have RD := read_facts I J Φ hI hJ ho hr.1 hr.2
      rw [ew', RD.injOn lo hw (by rw [← hc.eq lo, ← hc.eq hw, eq])]
    set γ : ℝ → ℝ := fun u => σ + (2 * u - 1) * (σ' - σ) with hγ
    have dd : 0 < σ' - σ := sub_pos.2 hlt
    have γm : ∀ u ∈ Icc (1/2 : ℝ) 1, γ u ∈ Icc σ σ' := fun u hu => by
      have a1 := mul_nonneg (by linarith [hu.1] : 0 ≤ 2 * u - 1) dd.le
      have a2 := mul_le_mul_of_nonneg_right (by linarith [hu.2] : 2 * u - 1 ≤ 1) dd.le
      exact ⟨by simp only [hγ]; linarith, by simp only [hγ]; linarith⟩
    have γh : γ (1/2) = σ := by simp [hγ]
    have γ1 : γ 1 = σ' := by simp only [hγ]; ring
    have γc : Continuous γ := by fun_prop
    set F : ℝ → Sph := fun u => if u ≤ 1/2 then C₁.run (2 * u) else pt (l (γ u)) with hF
    set κ : ℝ → ℝ := fun u => if u ≤ 1/2 then θ (2 * u) else γ u with hκ
    have Fa : ∀ u, u ≤ 1/2 → F u = C₁.run (2 * u) := fun u h => ite_eq_left h
    have Fb : ∀ u, 1/2 ≤ u → F u = pt (l (γ u)) := fun u h => by
      rcases h.lt_or_eq with h | h
      · exact ite_eq_right (not_le.2 h)
      · rw [Fa u h.symm.le, ← h, γh, meet]; norm_num
    have κa : ∀ u, u ≤ 1/2 → κ u = θ (2 * u) := fun u h => ite_eq_left h
    have κb : ∀ u, 1/2 ≤ u → κ u = γ u := fun u h => by
      rcases h.lt_or_eq with h | h
      · exact ite_eq_right (not_le.2 h)
      · rw [κa u h.symm.le, ← h, γh]; norm_num; exact hθ.one hTσ.le
    have two : ∀ u, 0 ≤ u → u ≤ 1/2 → 2 * u ∈ Icc (0 : ℝ) 1 := fun u h h' => ⟨by linarith, by linarith⟩
    have split : Icc (0 : ℝ) 1 = Icc 0 (1/2) ∪ Icc (1/2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    have Fc : ContinuousOn F (Icc 0 1) := by
      rw [split]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · exact (((run_cont C₁).comp (by fun_prop : Continuous fun u : ℝ => 2 * u)).continuousOn).congr
          fun u hu => Fa u hu.2
      · exact (OnePoint.continuous_coe.comp_continuousOn (lc.comp γc.continuousOn fun u hu => mem _ (γm u hu))).congr
          fun u hu => Fb u hu.1
    have up : Up κ T₀ σ' := by
      have mA : ∀ u, 0 ≤ u → u ≤ 1/2 → κ u ∈ Icc T₀ σ := fun u h h' => by rw [κa u h']; exact hθ.maps (two u h h')
      refine ⟨fun a ha b hb h => ?_, fun u hu => ?_, fun t ht => ?_⟩
      · rcases le_or_gt b (1/2) with hb' | hb'
        · rw [κa a (h.trans hb'), κa b hb']
          exact hθ.mono (two a ha.1 (h.trans hb')) (two b hb.1 hb') (by linarith)
        · rcases le_or_gt a (1/2) with ha' | ha'
          · exact (mA a ha.1 ha').2.trans (by rw [κb b hb'.le]; exact (γm b ⟨hb'.le, hb.2⟩).1)
          · rw [κb a ha'.le, κb b hb'.le]
            have := mul_le_mul_of_nonneg_right (by linarith : 2 * a - 1 ≤ 2 * b - 1) dd.le
            simp only [hγ]; linarith
      · rcases le_or_gt u (1/2) with h | h
        · exact ⟨(mA u hu.1 h).1, (mA u hu.1 h).2.trans hlt.le⟩
        · rw [κb u h.le]
          have := γm u ⟨h.le, hu.2⟩
          exact ⟨hTσ.le.trans this.1, this.2⟩
      · rcases le_or_gt t σ with h | h
        · obtain ⟨u, hu, eu⟩ := hθ.surj ⟨ht.1, h⟩
          refine ⟨u / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
          rw [κa _ (by linarith [hu.2]), mul_div_cancel₀ _ (two_ne_zero), eu]
        · set y : ℝ := (t - σ) / (σ' - σ) with hy
          have y0 : 0 ≤ y := div_nonneg (by linarith) dd.le
          have y1 : y ≤ 1 := (div_le_one dd).2 (by linarith [ht.2])
          refine ⟨(1 + y) / 2, ⟨by linarith, by linarith⟩, ?_⟩
          rw [κb _ (by linarith)]
          show σ + (2 * ((1 + y) / 2) - 1) * (σ' - σ) = t
          have : 2 * ((1 + y) / 2) - 1 = y := by ring
          rw [this, hy, div_mul_cancel₀ _ dd.ne', add_sub_cancel]
    have Fe : ∀ u ∈ Icc (0 : ℝ) 1, pt (Φc (value (F u))) = G.run (κ u) := by
      intro u hu
      rcases le_or_gt u (1/2) with h | h
      · rw [Fa u h, κa u h]; exact eθ _ (two u hu.1 h)
      · rw [Fb u h.le, κb u h.le]; exact (hl _ (mem _ (γm u ⟨h.le, hu.2⟩))).2.symm
    have Fi : InjOn F (Icc 0 1) := by
      have key : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, F a = F b → κ a = κ b := fun a ha b hb e =>
        Gs (memU _ (up.maps ha)) (memU _ (up.maps hb)) (by rw [← Fe a ha, ← Fe b hb, e])
      have γi : ∀ a b, γ a = γ b → a = b := fun a b e => by
        have : (2 * a - 1) = (2 * b - 1) := mul_right_cancel₀ dd.ne' (add_left_cancel e)
        linarith
      have mix : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ 1/2 → 1/2 < b → F a = F b → a = b := by
        intro a ha b hb a2 b2 e
        have k := key a ha b hb e
        rw [κa a a2, κb b b2.le] at k
        have k1 := (hθ.maps (two a ha.1 a2)).2
        have k2 := mul_pos (by linarith : 0 < 2 * b - 1) dd
        rw [k] at k1
        exact absurd k1 (not_le.2 (by simp only [hγ]; linarith))
      intro a ha b hb e
      rcases le_or_gt a (1/2) with a2 | a2 <;> rcases le_or_gt b (1/2) with b2 | b2
      · rw [Fa a a2, Fa b b2] at e
        have := Cs (two a ha.1 a2) (two b hb.1 b2) e
        linarith
      · exact mix a ha b hb a2 b2 e
      · exact (mix b hb a ha b2 a2 e.symm).symm
      · have := key a ha b hb e
        rw [κb a a2.le, κb b b2.le] at this
        exact γi a b this
    have lowl : ∀ t ∈ Icc σ σ', (Φc (l t)).re ≠ I.modulus := fun t ht => by
      have := low t ⟨h0.trans (hTσ.le.trans ht.1), ht.2⟩
      rwa [(hl t (mem t ht)).2] at this
    have Ft : ∀ u ∈ Icc (0 : ℝ) 1, F u ∈ J.strip ∪ J.base := by
      intro u hu
      rcases le_or_gt u (1/2) with h | h
      · rw [Fa u h]; exact CtI _ (two u hu.1 h)
      · rw [Fb u h.le]
        have m := γm u ⟨h.le, hu.2⟩
        have cl := (hl _ (mem _ m)).1
        have lt : (l (γ u)).re < J.modulus :=
          lt_of_le_of_ne cl.2 fun e => lowl _ m ((hc.edge _ cl).1 e)
        rcases cl.1.lt_or_eq with h2 | h2
        · exact Or.inl ⟨_, ⟨h2, lt⟩, rfl⟩
        · exact Or.inr ⟨_, h2.symm, rfl⟩
    have F0 : F 0 = J.start true := by
      rw [Fa 0 (by norm_num), mul_zero]; exact C0
    have F1 : F 1 ∈ J.strip := by
      rw [Fb 1 (by norm_num), γ1]
      have m : σ' ∈ Icc σ σ' := right_mem_Icc.2 hlt.le
      have h := hl _ (mem _ m)
      rw [h.2] at inR
      exact ⟨_, open_of_region hJ hc h.1 (lowl _ m) inR, rfl⟩
    refine ⟨Curve.ofFun F, isTail_of_path hJ hc hσ' h0 hT' Fc Fi F0 F1 Ft up Fe, ?_⟩
    rintro E ⟨b, b0, b1, sub⟩
    obtain ⟨b', h1, h2, h3⟩ := begins (C := C₁) Fc Fi (a := b / 2) (b := b) ⟨by linarith, by linarith⟩ fun x hx => by
      rw [Fa _ (by nlinarith [hx.1, hx.2])]
      congr 1; ring
    exact ⟨b', h1, h2, by rw [h3]; exact sub⟩

end IGBlueprint.Lib.N79_1Dln
