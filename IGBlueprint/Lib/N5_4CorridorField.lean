import IGBlueprint.Lib.N4_1Mean
import IGBlueprint.Lib.N4_6
import IGBlueprint.Lib.N4_5

/-! The field-law comparison on a buffered corridor follows from two
calibrated collars and the matching ordinary heights; the launch
jump is removable for the difference of the harmonic means. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric Filter MeasureTheory
open IGBlueprint.Lib.N2_2Integrand

namespace IGBlueprint.Lib.N5_4

/-- Compare the actual restricted fields on any buffered observation
whose real contacts lie in the two calibrated matching intervals. -/
theorem equivalent_buffered_fields {w v : Word} {k : ℝ}
    {f : ℂ → ℂ} {a : ℂ → ℝ} {I : Set ℝ}
    (hf : DifferentiableOn ℂ f H) (hi : InjOn f QuantumZipper.Hbar)
    (hc : ContinuousOn f QuantumZipper.Hbar) (hm : MapsTo f H H) (ha : Lift H f a)
    (hI : IsOpen I)
    (hreal : ∀ t ∈ I, (f t).im = 0)
    (harg : ∀ t ∈ I, Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0))
    (hmatch : ∀ t ∈ I, t ≠ 0 →
      (f t).re ∉ w.marks ∧ t ∉ v.marks ∧ w.heights k (f t).re = v.heights k t)
    {Ob : Window} (hOb : points Ob ⊆ H) (hObc : IsCompact (closure (points Ob)))
    (hne : (points Ob).Nonempty) (hcontacts : ∀ t : ℝ, (t : ℂ) ∈ closure (points Ob) → t ∈ I) :
    Equivalent ((w.field k).map (coordField Ob f a (chi k)))
      ((v.field k).map (restrictField Ob)) := by

  have hflat : N4_1.FlatAt hWin Ob f := by
    intro t ht
    obtain ⟨d,hd,hdI⟩ := Metric.isOpen_iff.1 hI _ (hcontacts t ht)
    refine ⟨d,hd,inter_subset_right,hc.mono inter_subset_right,?_,hi.mono inter_subset_right⟩
    intro z hz him
    have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
    have hre : z.re ∈ ball t d := by
      change dist z.re t < d
      apply lt_of_le_of_lt _ (show dist z (t:ℂ) < d from hz)
      rw [Real.dist_eq,Complex.dist_eq]
      simpa using Complex.abs_re_le_norm (z-(t:ℂ))
    rw [hz']
    exact hreal z.re (hdI hre)
  have hflatId : N4_1.FlatAt hWin Ob id := fun _ _ =>
    ⟨1,one_pos,inter_subset_right,continuousOn_id,fun _ _ h => h,injOn_id _⟩
  let u (z : ℂ) := w.mean k (f z) - chi k*a z - v.mean k z
  have hu : InnerProductSpace.HarmonicOnNhd u H := by
    intro z hz
    exact ((N4_1.harmonicAt_comp ((mean_ext w k).1 _ (hm hz))
      (hf.analyticAt (N4_5.isOpen_QH.mem_nhds hz))).sub
      ((N4_1.harmonicOnNhd_lift N4_5.isOpen_QH hf ha z hz).const_smul (c := chi k))).sub
      ((mean_ext v k).1 _ hz)
  have hlim (t : ℝ) (ht : t ∈ I) (ht0 : t ≠ 0) :
      Tendsto u (𝓝[H] (t : ℂ)) (𝓝 0) := by
    obtain ⟨hw,hv,he⟩ := hmatch t ht ht0
    have htc : (t : ℂ) ∈ QuantumZipper.Hbar := by change 0 ≤ (t : ℂ).im; simp
    have htf : f t = ((f t).re : ℂ) := Complex.ext (by simp) (by simp [hreal t ht])
    have hchart : Tendsto f (𝓝[H] (t : ℂ)) (𝓝[H] ((f t).re : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_,eventually_nhdsWithin_of_forall hm⟩
      rw [← htf]
      exact (hc _ htc).tendsto.mono_left (nhdsWithin_mono _ fun z hz => (show 0 < z.im from hz).le)
    have hA := ((mean_ext w k).2.2 _ hw).comp hchart
    have hB := (mean_ext v k).2.2 _ hv
    have hC := (hA.sub ((harg t ht).const_mul (chi k))).sub hB
    change Tendsto u (𝓝[H] (t:ℂ)) (𝓝 (w.heights k (f t).re - chi k*0 - v.heights k t)) at hC
    rw [he,mul_zero,sub_zero,sub_self] at hC
    exact hC
  have hbound (t : ℝ) (ht : t ∈ I) :
      ∃ δ > 0, ∃ M, ∀ z ∈ ball (t : ℂ) δ ∩ H, |u z| ≤ M := by
    obtain ⟨A,hA⟩ := (mean_ext w k).2.1
    obtain ⟨B,hB⟩ := (mean_ext v k).2.1
    obtain ⟨δ,hδ,hδa⟩ := Metric.tendsto_nhdsWithin_nhds.1 (harg t ht) 1 one_pos
    refine ⟨δ,hδ,A+B+|chi k|,?_⟩
    intro z hz
    have ha' := hδa hz.2 hz.1
    rw [Real.dist_eq,sub_zero] at ha'
    have h₁ := hA _ (hm hz.2)
    have h₂ := hB _ hz.2
    have h₃ : |chi k * a z| ≤ |chi k| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ha'.le
    dsimp [u]
    linarith [abs_sub (w.mean k (f z) - chi k * a z) (v.mean k z),
      abs_sub (w.mean k (f z)) (chi k * a z)]
  have hlimall (t : ℝ) (ht : t ∈ I) : ∃ d > 0,
      ∀ s ∈ Ioo (t-d) (t+d), Tendsto u (𝓝[H] (s : ℂ)) (𝓝 0) := by
    obtain ⟨d,hd,hdI⟩ := Metric.isOpen_iff.1 hI t ht
    have hsub (s : ℝ) (hs : s ∈ Ioo (t-d) (t+d)) : s ∈ I := hdI (by
      rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hs.1,hs.2])
    refine ⟨d,hd,HarmRemovable.tendsto_zero_of_finite (finite_singleton 0)
      (hu.mono inter_subset_right) (fun s _ hs => hbound s (hsub s hs)) ?_⟩
    intro s hs hs0
    exact hlim s (hsub s hs) hs0
  have hcmp := N4_1.local_equiv_of_charts (O := hWin) (Ob := Ob)
    (M₁ := w.mean k) (M₂ := v.mean k) (f₁ := f) (f₂ := id)
    (a₁ := a) (a₂ := fun _ => 0) (σ := chi k)
    (mean_ext w k).1 (mean_ext v k).1 subset_rfl hOb hObc inter_subset_right hne
    hf (hi.mono fun z hz => (show 0 < z.im from hz).le) hm ha hflat
    differentiableOn_id (injOn_id _) (fun _ hz => hz) (N4_6.lift_id H) hflatId
    (fun t ht => by
      obtain ⟨d,hd,h⟩ := hlimall t (hcontacts t ht)
      exact ⟨d,hd,fun s hs => by simpa [u] using h s hs⟩)
  have e : coordField Ob id (fun _ => 0) (chi k) = restrictField (U := hWin) Ob := by
    funext h
    exact N4_6.pullAdd_id hOb _ (fun _ => by simp) h
  rw [e] at hcmp
  exact hcmp

end IGBlueprint.Lib.N5_4
