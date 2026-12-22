import IGBlueprint.Lib.N36_2FinReaCht
import IGBlueprint.Lib.N36_2FinMks
import IGBlueprint.Lib.N29_8PlaneFix

/-!
# Node 36.2, step `RealizeStep`: a scaled disk is determined by its window

`lens_same`: two scaled disks of the future of one mark with the same window have the same chart, and their arguments differ by a multiple
of the full turn. The two traversals follow the same path, so the change of the coordinates fixes `0` and `∞`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real Classical unitInterval

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N43_1Fin
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N34_5FinPrj (chartAt_pt points_window project_image)
open QuantumZipper.CA (realMobius)

variable {A A' : Curve} {f f' : SphereMap} {E : ℝ → Sph} {V : Set Sph} {g g' : I → I}

theorem Lnk.left_le (h : Lnk A f E V g) (h' : Lnk A' f' E V g') : g' 0 ≤ g 0 := by
  have hc : IsClosed (range g') := (isCompact_range h'.cont).isClosed
  obtain ⟨t, ht⟩ := (closure_minimal (fun u hu => h'.ran u hu) hc : closure {u : I | E u ∈ V} ⊆ range g') (h.ends 0)
  rw [← ht]
  exact h'.mono.monotone t.2.1

theorem Lnk.right_le (h : Lnk A f E V g) (h' : Lnk A' f' E V g') : g 1 ≤ g' 1 := by
  have hc : IsClosed (range g') := (isCompact_range h'.cont).isClosed
  obtain ⟨t, ht⟩ := (closure_minimal (fun u hu => h'.ran u hu) hc : closure {u : I | E u ∈ V} ⊆ range g') (h.ends 1)
  rw [← ht]
  exact h'.mono.monotone t.2.2

/-- The coordinate of the path at the time `u`. -/
def crd (A : Curve) (g : I → I) (u : I) : ℂ := value (A.run (Function.invFun g u : I))

theorem Lnk.crd_spec (h : Lnk A f E V g) {u : I} (hu : E u ∈ V) : crd A g u ∈ H ∧ pt (crd A g u) = A.run (Function.invFun g u : I) ∧
    f (pt (crd A g u)) = E u := by
  have h1 : g (Function.invFun g u) = u := Function.invFun_eq (h.ran u hu)
  have h2 : f (A.run (Function.invFun g u : I)) = E u := by rw [h.eq, h1]
  have h3 := h.bd _ (h.run_mem _) (by rw [h2]; exact hu)
  obtain ⟨x, hx, hxe⟩ := h3
  have h4 : crd A g u = x := by unfold crd; rw [← hxe]; rfl
  rw [h4]
  exact ⟨hx, hxe, by rw [hxe]; exact h2⟩

theorem Lnk.tend (h : Lnk A f E V g) (s : I) :
    Tendsto (fun u => A.run (Function.invFun g u : I)) (𝓝[{u : I | E u ∈ V}] (g s)) (𝓝 (A.run s)) := by
  have h1 : Tendsto (Function.invFun g) (𝓝[{u : I | E u ∈ V}] (g s)) (𝓝 s) := by
    refine (h.cont.isClosedEmbedding h.mono.injective).isInducing.tendsto_nhds_iff.2 ?_
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (eventually_mem_nhdsWithin.mono fun u hu =>
      (Function.invFun_eq (h.ran u hu)).symm)
  have h2 : Continuous fun s : I => A.run s := by
    have := N1_2.continuousOn_run A
    exact this.comp_continuous continuous_subtype_val Subtype.prop
  exact (h2.tendsto s).comp h1

variable {k : ℝ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {i : ℕ} {l l' : Lens}

theorem fit_valid {a b : Ray} (h : Fit k a b l) : l.valid := h.1.1.1

theorem prj_bij (G : Geo k q L R c) (h : Fit k (L i) (R i) l) : BijOn l.project H l.physical := by
  obtain ⟨g, K⟩ := link G h.1
  have hv := fit_valid h
  refine ⟨fun x hx => ?_, fun x hx y hy he => ?_, fun x hx => ?_⟩
  · rw [← project_image hv]; exact mem_image_of_mem _ hx
  · have h1 : l.chartAt (q i) (pt x) = l.chartAt (q i) (pt y) := by rw [chartAt_pt hv _ hx, chartAt_pt hv _ hy, he]
    exact OnePoint.coe_injective (K.bij.injOn ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h1)
  · rw [← project_image hv] at hx; exact hx

theorem prj_diff (hv : l.valid) : DifferentiableOn ℂ l.project H := (N34_5FinDsk.lift_conf hv).1.cexp

theorem arl_spec (hv : l.valid) (z : ℂ) : ContinuousOn (arl l) H ∧ ∀ ζ ∈ H, ArgOf (arl l ζ) (deriv (prj l z) ζ) := by
  obtain ⟨hL, hLi⟩ := N34_5FinDsk.lift_conf hv
  obtain ⟨hac, ha⟩ := N34_5FinDsk.arg_lens hv
  refine ⟨(Complex.continuous_im.comp_continuousOn hL.continuousOn).add hac, fun ζ hζ => ?_⟩
  have hd : HasDerivAt l.liftMap (deriv l.liftMap ζ) ζ := ((hL ζ hζ).differentiableAt (hWin.isOpen.mem_nhds hζ)).hasDerivAt
  have hd' : HasDerivAt (prj l z) (Complex.exp (l.liftMap ζ) * deriv l.liftMap ζ) ζ := hd.cexp.add_const z
  rw [hd'.deriv]
  exact N27_2.arg_mul (N34_5FinDsk.argOf_exp _) (ha ζ hζ)

/-- **A scaled disk is determined by its window.** -/
theorem lens_same (G : Geo k q L R c) (h : Fit k (L i) (R i) l) (h' : Fit k (L i) (R i) l') (hw : l.window (q i) = l'.window (q i)) :
    EqOn l.project l'.project H ∧ EqOn (l.chartAt (q i)) (l'.chartAt (q i)) (closure half) ∧
      ∃ n : ℤ, ∀ ζ ∈ H, arl l ζ = arl l' ζ + n * (2 * π) := by
  obtain ⟨g, K⟩ := link G h.1
  obtain ⟨g', K'⟩ := link G h'.1
  have hv := fit_valid h
  have hv' := fit_valid h'
  have eV : vis l' (q i) = vis l (q i) := by rw [vis_eq, vis_eq, hw]
  rw [eV] at K'
  have hb := prj_bij G h
  have hb' := prj_bij G h'
  have hp : l.physical = l'.physical := by
    have h1 := points_window l (q i)
    rw [hw, points_window l' (q i)] at h1
    exact (image_injective.2 (add_left_injective (q i)) h1).symm
  have hdi := prj_diff hv
  have hdi' := prj_diff hv'
  rw [← hp] at hb'
  obtain ⟨a, b, c', d, hdet, hM⟩ := N29_8Plane.exists_mob hdi hb hdi' hb'
  have e0 : g 0 = g' 0 := le_antisymm (K'.left_le K) (K.left_le K')
  have e1 : g 1 = g' 1 := le_antisymm (K.right_le K') (K'.right_le K)
  set U := {u : I | fw c (q i) u ∈ vis l (q i)} with hU
  have key : ∀ u ∈ U, realMobius a b c' d (crd _ g u) = crd _ g' u := fun u hu => by
    obtain ⟨a1, -, a3⟩ := K.crd_spec hu
    obtain ⟨b1, -, b3⟩ := K'.crd_spec hu
    obtain ⟨m1, m2⟩ := hM _ a1
    refine hb'.injOn m1 b1 ?_
    rw [← m2]
    rw [chartAt_pt hv _ a1] at a3
    rw [chartAt_pt hv' _ b1] at b3
    exact add_right_cancel (OnePoint.coe_injective (a3.trans b3.symm))
  have n0 : (𝓝[U] (g 0)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (K.ends 0)
  have n1 : (𝓝[U] (g 1)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (K.ends 1)
  have t0 : ∀ {B : Curve} {φ : SphereMap} {γ : I → I}, Lnk B φ (fw c (q i)) (vis l (q i)) γ → Tendsto (crd B γ) (𝓝[U] (γ 0)) (𝓝 0) :=
    fun {B φ γ} K => by
      have h1 := K.tend 0
      have h2 : B.run ((0 : I) : ℝ) = pt 0 := K.start
      rw [h2] at h1
      exact (N1_1.continuousAt_value 0).tendsto.comp h1
  have t1 : ∀ {B : Curve} {φ : SphereMap} {γ : I → I}, Lnk B φ (fw c (q i)) (vis l (q i)) γ →
      Tendsto (fun u => ‖crd B γ u‖) (𝓝[U] (γ 1)) atTop := fun {B φ γ} K => by
      have h1 := K.tend 1
      have h2 : B.run ((1 : I) : ℝ) = pole := K.finish
      rw [h2] at h1
      exact N29_8Plane.far_of_pole (h1.congr' (eventually_mem_nhdsWithin.mono fun u hu => (K.crd_spec hu).2.1.symm))
  have ev : ∀ u, ∀ᶠ v in 𝓝[U] u, v ∈ U := fun u => eventually_mem_nhdsWithin
  obtain ⟨s, hs, hsM⟩ := N29_8Plane.mob_dil hdet (F := 𝓝[U] (g 0)) (F' := 𝓝[U] (g 1)) (z := crd _ g)
    ((ev _).mono fun u hu => (K.crd_spec hu).1) (t0 K) ((e0 ▸ t0 K').congr' ((ev _).mono fun u hu => (key u hu).symm))
    ((ev _).mono fun u hu => (K.crd_spec hu).1) (t1 K) ((e1 ▸ t1 K').congr' ((ev _).mono fun u hu => congrArg norm (key u hu).symm))
  have hs1 : s = 1 := by
    obtain ⟨z, hz, z1, z2⟩ := h.2
    obtain ⟨w, hw, w1, w2⟩ := h'.2
    simp only [← hp] at w2
    obtain ⟨m1, m2⟩ := hM z hz
    have h5 : l'.project (realMobius a b c' d z) = l'.project w := by rw [← m2, z2, w2]
    have h6 := hb'.injOn m1 hw h5
    rw [hsM _ hz] at h6
    have h7 := congrArg norm h6
    rw [norm_mul, z1, w1, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_one] at h7
    exact h7
  have hE : EqOn l.project l'.project H := fun z hz => by
    rw [(hM z hz).2, hsM z hz, hs1, Complex.ofReal_one, one_mul]
  refine ⟨hE, ?_, ?_⟩
  · have h1 : EqOn (l.chartAt (q i)) (l'.chartAt (q i)) half := by
      rintro _ ⟨z, hz, rfl⟩
      show l.chartAt (q i) (pt z) = l'.chartAt (q i) (pt z)
      rw [chartAt_pt hv _ hz, chartAt_pt hv' _ hz, hE hz]
    exact h1.of_subset_closure K.cf K'.cf subset_closure subset_rfl
  · obtain ⟨c1, c2⟩ := arl_spec hv (q i)
    obtain ⟨d1, d2⟩ := arl_spec hv' (q i)
    refine N29_7Fin.arg_const N29_7Fin.convex_H.isPreconnected c1 d1 c2 fun ζ hζ => ?_
    have h1 : deriv (prj l (q i)) ζ = deriv (prj l' (q i)) ζ := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [hWin.isOpen.mem_nhds hζ] with y hy
      show l.project y + q i = l'.project y + q i
      rw [hE hy]
    rw [h1]; exact d2 ζ hζ

end IGBlueprint.Lib.N36_2Fin
