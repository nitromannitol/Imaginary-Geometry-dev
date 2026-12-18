import IGBlueprint.Lib.N4_6LiftDense

/-! Identification of the epsilon-selected lifted future with the actual
restarted generating path. Real contacts do not obstruct uniqueness because
chart fibre components are singletons and interior image-clock times are dense. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6Lifted

open IGBlueprint InteractingSLE IGBlueprint.Lib.PathMeasurable
open IGBlueprint.Lib.N4_6Zip IGBlueprint.Lib.N4_6FutureMap IGBlueprint.Lib.N4_6LiftDense
open IGBlueprint.Lib.N4_6LiftFactor IGBlueprint.Lib.N4_3Rep
open IGBlueprint.Lib.N4_5ZF (par raw_par)
local notation "I" => unitInterval

/-- The clock of a raw curve of non-singleton trace has positive length. -/
theorem clock_pos_of_nonsingleton {P : RawCurve} (h : ¬ (Curve.ofRaw P).trace.Subsingleton) :
    0 < Curve.clock P 1 := by
  rcases (clock_nonneg P 1).lt_or_eq with hp | hp
  · exact hp
  exfalso
  apply h
  rw [N4_7Dim.trace_ofRaw]
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
  exact (N6_2.const_of_clock_one hp.symm u).trans (N6_2.const_of_clock_one hp.symm v).symm

/-- The actual restarted path is the curve selected by `Stage.liftedFuture` at a
positive, strictly pre-lifetime capacity time. -/
theorem liftedFuture_eq {a b : Stage} (ha : a.generated) (hb : b.generated)
    (hWa : Continuous a.W) (hWb : Continuous b.W) (ha0 : a.W 0 = 0) (hb0 : b.W 0 = 0)
    {t : ℝ≥0} (ht : 0 < t) (htL : (t : ℝ≥0∞) < a.life) (hl : b.life = a.life - t)
    (hshift : ∀ s : ℝ≥0, (s : ℝ≥0∞) < b.life → b.W s = a.W (t+s)-a.W t) :
    a.liftedFuture t = b.path := by
  obtain ⟨r,V,γ,hr,hV,hV0,hγ,hVE,-⟩ := exists_global_prefix ha hWa ha0 htL
  let f := a.zipChart t
  let K := closure half
  have hK : IsCompact K := isClosed_closure.isCompact
  have hf : ContinuousOn f K := (zipChart_of_global ht hγ hV hV0 hr hVE).1
  have hfd (y : Sph) : IsTotallyDisconnected (K ∩ f ⁻¹' {y}) := zipChart_fibres ht hγ hV hV0 hr hVE y
  have hmap : a.future t = b.path.map f := future_eq_map ha hb hWa hWb ha0 hb0 ht htL hl hshift
  have hd : b.path.trace ⊆ K := by
    rw [path_eq_raw (good_of_generated hb)]
    exact N3_2.trace_raw hb
  have hp : ∃ c : Curve, c.start = pt 0 ∧ c.trace ⊆ K ∧ c.map f = a.future t :=
    ⟨b.path,N4_3Start.path_start hb,hd,hmap.symm⟩
  have hc := Classical.epsilon_spec hp
  let c := a.liftedFuture t
  have hcK : c.trace ⊆ K := hc.2.1
  have he : c.map f = b.path.map f := hc.2.2.trans hmap
  have hbr (u : I) : raw b u ∈ K := N3_2.trace_raw hb (by rw [N4_7Dim.trace_ofRaw]; exact mem_range_self u)
  let P := N17_2Chart.comp f (raw b) hf hbr
  have hP (u : I) : P u = f (raw b u) := rfl
  have hm : b.path.map f = Curve.ofRaw P := by
    rw [path_eq_raw (good_of_generated hb),N17_2Chart.map_ofRaw hK hbr hf]
  have hpos : 0 < b.life := by rw [hl]; exact tsub_pos_of_lt htL
  obtain ⟨q,hq0,hqL⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hpos
  obtain ⟨s,hs,hH⟩ := exists_interior_between hb hWb hb0 (ENNReal.coe_pos.1 hq0) hqL
  have h0 : raw b 0 = pt 0 := by
    have hh : par 0 = 0 := Subtype.ext (by simp [par])
    rw [← hh,raw_par hb,hb.1.1]
  have hS : raw b (par s) = pt (b.η s) := raw_par hb s
  have hneq : P 0 ≠ P (par s) := by
    intro h
    rw [hP,hP,h0,hS] at h
    have hcl0 : pt (0 : ℂ) ∈ K := N1_1.pt_mem_cl (by simp)
    have h' := zipChart_unique_interior ht hγ hV hV0 hr hVE (show pt (b.η s) ∈ half from ⟨_,hH,rfl⟩) hcl0 h
    have hz := OnePoint.coe_injective h'
    rw [← hz] at hH
    simpa [H,QuantumZipper.H] using hH
  have hL : 0 < Curve.clock P 1 := N6_3.clock_pos_of_ne hneq.symm
  have hn : ¬ (b.path.map f).trace.Subsingleton := by
    rw [hm,N4_7Dim.trace_ofRaw]
    exact fun h => hneq (h (mem_range_self 0) (mem_range_self (par s)))
  have hLc : 0 < Curve.clock (N17_2Chart.comp f c.rep hf (fun u => hcK (N17_2Chart.rep_mem_trace c u))) 1 := by
    apply clock_pos_of_nonsingleton
    rw [← N17_2Chart.map_eq hK hcK hf,he]
    exact hn
  have hLd : 0 < Curve.clock (N17_2Chart.comp f b.path.rep hf (fun u => hd (N17_2Chart.rep_mem_trace b.path u))) 1 := by
    apply clock_pos_of_nonsingleton
    rw [← N17_2Chart.map_eq hK hd hf]
    exact hn
  have hden : Dense {u : I | ∀ x ∈ K, ∀ y ∈ K,
      f x = (b.path.map f).rep u → f y = (b.path.map f).rep u → x = y} := by
    apply (dense_phi_interior hb hWb hb0 hP hL).mono
    rintro _ ⟨u,hu,rfl⟩
    have hrep : (b.path.map f).rep (Phi P u) = f (raw b u) := by
      rw [hm,IGBlueprint.Lib.N1_1.rep_ofRaw_Phi hL]
      rfl
    intro x hx y hy hx' hy'
    rw [hrep] at hx' hy'
    exact (zipChart_unique_interior ht hγ hV hV0 hr hVE hu hx hx').trans
      (zipChart_unique_interior ht hγ hV hV0 hr hVE hu hy hy').symm
  exact lift_eq_of_dense_unique hK hf hcK hd hfd hLc hLd he hden

end IGBlueprint.Lib.N4_6Lifted
