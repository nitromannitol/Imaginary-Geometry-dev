import IGBlueprint.Lib.N4_1TransportRect
import IGBlueprint.Lib.N4_1TransportForce
import IGBlueprint.Lib.N4_1FlowReflection

/-! Force transport on an entire compact chart interval, from the
off-real flow and the capacity law. The real segment may meet the driver. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace IGBlueprint.Lib.N4_1

theorem slice_continuous {T l r : ℝ} {O : Set ℂ} {F : ℝ × ℂ → ℂ}
    (hvO : ∀ x ∈ Icc l r, (x : ℂ) ∈ O) (hc : ContinuousOn F (Icc 0 T ×ˢ O)) :
    ContinuousOn (fun p : ℝ × ℝ => (F (p.1,p.2)).re) (Icc 0 T ×ˢ Icc l r) := by
  have hp : Continuous (fun p : ℝ × ℝ => (p.1,(p.2 : ℂ))) :=
    continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)
  have hm : MapsTo (fun p : ℝ × ℝ => (p.1,(p.2 : ℂ))) (Icc 0 T ×ˢ Icc l r) (Icc 0 T ×ˢ O) :=
    fun _ h => ⟨h.1,hvO _ h.2⟩
  have h := Complex.continuous_re.comp_continuousOn (hc.comp hp.continuousOn hm)
  simp only [Function.comp_def] at h
  exact h

theorem real_curve_ac {T l r : ℝ} {O : Set ℂ} {f R : ℝ → ℂ → ℂ} {v : ℝ → ℝ}
    (hT : 0 ≤ T) (ho : IsOpen O) (hvO : ∀ x ∈ Icc l r, (x : ℂ) ∈ O)
    (hf : ∀ t ∈ Icc 0 T, DifferentiableOn ℂ (f t) O)
    (hv : AbsolutelyContinuousOnInterval v 0 T) (hin : MapsTo v (Icc 0 T) (Icc l r))
    (hF : ∀ z ∈ O, ContinuousOn (fun t => f t z) (Icc 0 T))
    (hR : ContinuousOn (fun p : ℝ × ℂ => R p.1 p.2) (Icc 0 T ×ˢ O))
    (h₁ : ContinuousOn (fun p : ℝ × ℂ => deriv (f p.1) p.2) (Icc 0 T ×ˢ O))
    (htime : ∀ x ∈ Icc l r, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun u => (f u x).re) (R t x).re t) :
    AbsolutelyContinuousOnInterval (fun t => (f t (v t)).re) 0 T := by
  have hac := ac_rectangle (a := l) (b := r) (v := v) hT (F := fun t x => (f t x).re)
    (R := fun t x => (R t x).re) (S := fun t x => (deriv (f t) x).re) hv hin
    (fun x hx => Complex.continuous_re.comp_continuousOn (hF x (hvO x hx)))
    htime (fun t ht x hx =>
      ((hf t ht).differentiableAt (ho.mem_nhds (hvO x hx))).hasDerivAt.real_of_complex)
    (slice_continuous hvO hR) (slice_continuous hvO h₁)
  exact hac

theorem force_on_chart {T l r : ℝ} {s a w v W V : ℝ → ℝ} {f : ℝ → ℂ → ℂ} {O : Set ℂ}
    (hT : 0 ≤ T) (ho : IsOpen O) (hc : Convex ℝ O)
    (hs : ContinuousOn s (Icc 0 T)) (hz : s 0 = 0)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt s (a t ^ 2) t)
    (hw : ContinuousOn w (Icc 0 T)) (hwO : ∀ t ∈ Icc 0 T, (w t : ℂ) ∈ O)
    (hvO : ∀ x ∈ Icc l r, (x : ℂ) ∈ O) (hin : MapsTo v (Icc 0 T) (Icc l r))
    (hf : ∀ t ∈ Icc 0 T, DifferentiableOn ℂ (f t) O)
    (hi : ∀ t ∈ Icc 0 T, InjOn (f t) O)
    (h₁ : ContinuousOn (fun p : ℝ × ℂ => deriv (f p.1) p.2) (Icc 0 T ×ˢ O))
    (h₂ : ContinuousOn (fun p : ℝ × ℂ => deriv (deriv (f p.1)) p.2) (Icc 0 T ×ˢ O))
    (ha : ∀ t ∈ Icc 0 T, deriv (f t) (w t) = a t) (hap : ∀ t ∈ Icc 0 T, 0 < a t)
    (hW : ∀ t ∈ Icc 0 T, f t (w t) = W (s t))
    (hV : ∀ t ∈ Icc 0 T, f t (v t) = V (s t))
    (hv : AbsolutelyContinuousOnInterval v 0 T)
    (he : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → w t ≠ v t ∧ HasDerivAt v (2/(v t-w t)) t)
    (hflow : ∀ t ∈ Icc 0 T, ∀ z ∈ O, z.im ≠ 0 → f t z = f 0 z + ∫ u in (0 : ℝ)..t,
      2 * deriv (f u) (w u) ^ 2 / (f u z - f u (w u)) - 2 * deriv (f u) z / (z - w u)) :
    IntervalIntegrable (fun u => 2/(V u - W u)) volume 0 (s T) ∧
      (∀ u ∈ Icc 0 (s T), V u = V 0 + ∫ y in (0 : ℝ)..u, 2/(V y - W y)) ∧
      ∀ᵐ u : ℝ, u ∈ Icc 0 (s T) → W u ≠ V u := by
  have hzero (t) (ht : t ∈ Icc 0 T) : deriv (f t) (w t) ≠ 0 := by
    rw [ha t ht]
    exact Complex.ofReal_ne_zero.mpr (hap t ht).ne'
  have hR := velocity_on_slab ho hc hw hwO hf hi hzero h₁ h₂
  have hchart := chart_flow_reflection ho hT hwO hf hi hR hflow
  have htime (x : ℝ) (hx : x ∈ Icc l r) (t) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun u => (f u x).re) (chartVelocity (f t) (w t) x).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hchart x (hvO x hx)).2 t ht)
  have hvc : ContinuousOn v (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using hv.continuousOn
  have hac := real_curve_ac (R := fun t => chartVelocity (f t) (w t)) hT ho hvO hf hv hin
    (fun z hz => (hchart z hz).1) hR h₁ htime
  exact transport_force (f := f) (v := v) (w := w) hT ho hc hs hz hd
    (fun u hu => ⟨hwO u hu,hvO _ (hin hu)⟩)
    hf hi h₁ ha hW hV hvc he (fun t ht => htime _ (hin (Ioo_subset_Icc_self ht)) t ht) hac

end IGBlueprint.Lib.N4_1
