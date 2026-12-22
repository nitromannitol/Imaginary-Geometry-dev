import IGBlueprint.Lib.N27_5ExitIndex
import IGBlueprint.Lib.N27_5ExitFieldId
import IGBlueprint.Lib.N27_1_ShorePieces
import IGBlueprint.Lib.N25_1Replay
import IGBlueprint.Lib.N25_6ProperReadMeas

/-! The future of a ray after a clear time, read back through an opening as a simple arc in the
half plane, and the exit clock of the opening on it. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical unitInterval

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib N20_0 N25_6

theorem exit_f_real_norm {o : Opening} (hv : o.valid) (u : ℝ) : ‖o.f u‖ = 1 := by
  have hz : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
  have h1 : ‖(u : ℂ) - star o.z‖ = ‖(u : ℂ) - o.z‖ := by
    rw [show (u : ℂ) - star o.z = star ((u : ℂ) - o.z) by
      simp [Complex.star_def, Complex.conj_ofReal], norm_star]
  have h2 : ‖(u : ℂ) - o.z‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  unfold Opening.f
  rw [norm_div, norm_mul, exit_norm_poleImage hv, h1, one_mul, div_self h2]

/-- The future after the time `c`, mapped back through the opening. -/
theorem exit_arc_path {y : PlaneRay} (hc : y ∈ planeCont) {T : ℝ} (hg : y.geometricTo T)
    {c v : ℝ} (hcv : c < v) (hvT : v ≤ T) (hinj : InjOn y.η (Icc c v))
    (hdis : Disjoint (y.η '' Ioc c v) (y.trace c)) {o : Opening} (hv : o.valid)
    (h0 : cis (y.w c) = o.f 0) :
    let r := y.inward c
    let γ := fun t : ℝ => o.inv (r.tip t.toNNReal)
    ContinuousOn γ (Icc 0 (v - c)) ∧ InjOn γ (Icc 0 (v - c)) ∧ γ 0 = 0 ∧
      (∀ t ∈ Ioc 0 (v - c), γ t ∈ H) ∧
      ∀ t ∈ Icc 0 (v - c), o.f (γ t) = r.tip t.toNNReal ∧
        y.inv c (pt (o.f (γ t))) = pt (y.η (c + t)) := by
  intro r γ
  have hz : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
  have hW : Continuous r.W :=
    continuous_const.sub ((hc.1.1.comp (continuous_const.add NNReal.continuous_coe)).sub
      continuous_const)
  obtain ⟨-, hat, htipc, hstep⟩ := hg.2.2.2 c (hcv.le.trans hvT)
  have htime : ∀ t : ℝ≥0, (t : ℝ) ≤ v - c → c + (t : ℝ) ≤ T := fun t ht => by linarith
  have hD : ∀ t : ℝ≥0, (t : ℝ) ≤ v - c → r.tip t ∈ closure D := fun t ht =>
    RadSew.tip_mem_closure hW (hstep t (htime t ht)).1
  have h0' : r.tip 0 = o.f 0 := by
    have h00 : ((0 : ℝ≥0) : ℝ) ≤ v - c := by simpa using hcv.le
    rw [show r.tip 0 = radialTip r.W 0 from rfl,
      N20_2.radialTip_time_zero (hstep 0 (htime 0 h00)).1]
    simpa [r, PlaneRay.inward] using h0
  have hK : IsCompact (y.trace c) := N25_1.isCompact_trace_of_cont hc.1.2 hg.1 c
  have h0K : (0 : ℂ) ∈ y.trace c := mem_insert _ _
  have hread : ∀ t : ℝ≥0, (t : ℝ) ≤ v - c → y.inv c (pt (r.tip t)) = pt (y.η (c + t)) :=
    fun t ht => (hstep t (htime t ht)).2.1
  have hint : ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ v - c → ‖r.tip t‖ < 1 := by
    intro t ht0 ht
    have hle : ‖r.tip t‖ ≤ 1 := by
      have := hD t ht
      rwa [show D = ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero,
        mem_closedBall_zero_iff] at this
    refine hle.lt_of_ne fun h1 => ?_
    have h2 := N27_1.Q025.Items.circle_mem_hull hat.1 h0K hK h1
    rw [hread t ht] at h2
    obtain ⟨z, hzK, hzeq⟩ := h2
    have hz' : z = y.η (c + t) := OnePoint.coe_injective hzeq
    have ht0' : (0 : ℝ) < t := by exact_mod_cast ht0
    exact Set.disjoint_left.1 hdis ⟨c + t, ⟨by linarith, by linarith⟩, rfl⟩ (hz' ▸ hzK)
  have hne : ∀ t : ℝ≥0, (t : ℝ) ≤ v - c → r.tip t ≠ o.poleImage := by
    intro t ht
    rcases eq_or_lt_of_le (show 0 ≤ t from zero_le) with rfl | h
    · rw [h0']
      have h00 : ((0 : ℝ) : ℂ) ∈ QuantumZipper.Hbar := by show (0 : ℝ) ≤ Complex.im 0; simp
      simpa using ((opening_closed_specs o hz).2.2.1 _ h00).1
    · intro e
      have := hint t h ht
      rw [e, exit_norm_poleImage hv] at this
      exact lt_irrefl _ this
  have hspec : ∀ t : ℝ≥0, (t : ℝ) ≤ v - c → ContinuousAt o.inv (r.tip t) ∧
      o.inv (r.tip t) ∈ QuantumZipper.Hbar ∧ o.f (o.inv (r.tip t)) = r.tip t := fun t ht =>
    (opening_closed_specs o hz).2.2.2 _ (hD t ht) (hne t ht)
  have hco : ∀ t ∈ Icc 0 (v - c), ((t.toNNReal : ℝ≥0) : ℝ) = t := fun t ht =>
    Real.coe_toNNReal _ ht.1
  have hle : ∀ t ∈ Icc 0 (v - c), ((t.toNNReal : ℝ≥0) : ℝ) ≤ v - c := fun t ht => by
    rw [hco t ht]
    exact ht.2
  have h1 : ContinuousOn (fun t : ℝ => r.tip t.toNNReal) (Icc 0 (v - c)) :=
    htipc.comp continuous_real_toNNReal.continuousOn fun t ht => htime _ (hle t ht)
  have hfγ : ∀ t ∈ Icc 0 (v - c), o.f (γ t) = r.tip t.toNNReal := fun t ht =>
    (hspec _ (hle t ht)).2.2
  have hrd : ∀ t ∈ Icc 0 (v - c), y.inv c (pt (o.f (γ t))) = pt (y.η (c + t)) := by
    intro t ht
    rw [hfγ t ht, hread _ (hle t ht), hco t ht]
  refine ⟨?_, ?_, ?_, ?_, fun t ht => ⟨hfγ t ht, hrd t ht⟩⟩
  · intro t ht
    exact ContinuousAt.comp_continuousWithinAt (g := o.inv)
      (f := fun t : ℝ => r.tip t.toNNReal) (hspec _ (hle t ht)).1 (h1 t ht)
  · intro a ha b hb hab
    have h2 : pt (y.η (c + a)) = pt (y.η (c + b)) := by
      rw [← hrd a ha, ← hrd b hb, hab]
    have h3 := hinj ⟨by linarith [ha.1], by linarith [ha.2]⟩
      ⟨by linarith [hb.1], by linarith [hb.2]⟩ (OnePoint.coe_injective h2)
    linarith
  · show o.inv (r.tip (0 : ℝ).toNNReal) = 0
    have h00 : ((0 : ℝ) : ℂ) ∈ QuantumZipper.Hbar := by show (0 : ℝ) ≤ Complex.im 0; simp
    rw [Real.toNNReal_zero, h0']
    simpa using ((opening_closed_specs o hz).2.2.1 _ h00).2
  · intro t ht
    have ht' : t ∈ Icc 0 (v - c) := Ioc_subset_Icc_self ht
    have hb : 0 ≤ (γ t).im := (hspec _ (hle t ht')).2.1
    refine lt_of_le_of_ne hb fun him => ?_
    have hre : γ t = ((γ t).re : ℂ) := Complex.ext (by simp) (by simpa using him.symm)
    have h2 := hint _ (Real.toNNReal_pos.2 ht.1) (hle t ht')
    rw [← hfγ t ht', hre, exit_f_real_norm hv] at h2
    exact lt_irrefl _ h2

/-- The opening stops before the ray leaves the window, and the raw edge curve is continuous. -/
theorem exit_arc_clock {y : PlaneRay} (hc : y ∈ planeCont) {V : Window}
    (hg : y.geometricTo (y.exitTime V)) (hstop : y.stoppedAt V) {c : ℝ} (hcT : c ≤ y.exitTime V)
    {o : Opening} {N : Nest} (hu : o.usable N) (h0 : cis (y.w c) = o.f 0)
    (hFit : MapsTo (localCoord (y.inv c) ∘ o.f) (closure (points N.outer.inside)) (points V)) :
    let r := y.inward c
    let τ := o.exitClock N r
    0 < τ ∧ (τ : ℝ) ≤ y.exitTime V - c ∧ pt (o.inv (r.tip τ)) ∈ N.inner.edge.trace ∧
      ContinuousOn (fun x : ℝ => pt (o.inv (r.tip ((τ : ℝ) * x).toNNReal))) unitInterval ∧
      ∀ u ≤ τ, o.inv (r.tip u) ∈ closure (points N.inner.inside) ∧
        o.f (o.inv (r.tip u)) = r.tip u := by
  intro r τ
  have hv : o.valid := hu.1
  have hz : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
  set S : ℝ≥0 := (y.exitTime V - c).toNNReal with hSdef
  have hcap : (S : ℝ) = y.exitTime V - c := Real.coe_toNNReal _ (sub_nonneg.2 hcT)
  obtain ⟨-, hat, htipc, hstep⟩ := hg.2.2.2 c hcT
  have htime : ∀ u : ℝ≥0, u ≤ S → c + (u : ℝ) ≤ y.exitTime V := fun u hu => by
    linarith [NNReal.coe_le_coe.2 hu, hcap]
  have hW : Continuous r.W :=
    continuous_const.sub ((hc.1.1.comp (continuous_const.add NNReal.continuous_coe)).sub
      continuous_const)
  have hcont : ContinuousOn r.tip (Icc 0 S) := htipc.mono fun u hu => htime u hu.2
  have hD : ∀ u ≤ S, r.tip u ∈ closure D := fun u hu =>
    RadSew.tip_mem_closure hW (hstep u (htime u hu)).1
  have h0' : r.tip 0 = o.f 0 := by
    rw [show r.tip 0 = radialTip r.W 0 from rfl,
      N20_2.radialTip_time_zero (hstep 0 (htime 0 zero_le)).1]
    simpa [r, PlaneRay.inward] using h0
  have hEscape : r.tip S ∉ o.f '' closure (points N.inner.inside) := by
    rintro ⟨w, hw, hwEq⟩
    have hread := congrArg value (hstep S (htime S le_rfl)).2.1
    rw [show c + (S : ℝ) = y.exitTime V by linarith [hcap], ← hwEq] at hread
    have h := hFit (closure_mono (N4_1.inner_subset_outer hu.2.1) hw)
    change value (y.inv c (pt (o.f w))) ∈ points V at h
    rw [hread] at h
    exact hstop.1 h
  obtain ⟨τ0, hτ, hτS, hHit, hPrev, hInside⟩ :=
    opening_first_hit_prefix o N hu.2.1 hz hu.2.2 r S hcont hD h0' hEscape
  have hτeq : τ = τ0 := le_antisymm (csInf_le (OrderBot.bddBelow _) hHit)
    (le_csInf ⟨τ0, hHit⟩ fun u hu => le_of_not_gt fun h => hPrev u h hu)
  rw [hτeq]
  refine ⟨hτ, ?_, hHit, ?_, hInside⟩
  · rw [← hcap]
    exact_mod_cast hτS.le
  · intro x hx
    have hmem : ∀ x ∈ unitInterval, ((τ0 : ℝ) * x).toNNReal ≤ τ0 := fun x hx => by
      rw [Real.toNNReal_le_iff_le_coe]
      exact mul_le_of_le_one_right τ0.coe_nonneg hx.2
    have h1 : ContinuousOn (fun x : ℝ => r.tip ((τ0 : ℝ) * x).toNNReal) unitInterval :=
      (hcont.mono (Icc_subset_Icc_right hτS.le)).comp
        (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)).continuousOn
        fun x hx => ⟨zero_le, hmem x hx⟩
    have hh := hInside _ (hmem x hx)
    have hpole : r.tip ((τ0 : ℝ) * x).toNNReal ≠ o.poleImage := by
      have h2 := ((opening_closed_specs o hz).2.2.1 _ (cap_closure_Hbar hu.2.1.1 hh.1)).1
      rwa [hh.2] at h2
    have h3 := ((opening_closed_specs o hz).2.2.2 _ (hD _ ((hmem x hx).trans hτS.le)) hpole).1
    exact OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt
      (ContinuousAt.comp_continuousWithinAt (g := o.inv) (f := fun x : ℝ =>
        r.tip ((τ0 : ℝ) * x).toNNReal) h3 (h1 x hx))

/-- A point of the closure of the inner cap inside the half plane lies in the middle cap. -/
theorem exit_inner_middle {N : Nest} (hN : N.valid) {z : ℂ}
    (hz : z ∈ closure (points N.inner.inside)) (hzH : z ∈ H) : z ∈ points N.middle.inside := by
  obtain ⟨-, -, hsub, hdis⟩ := hN.2.2.2.1
  obtain ⟨z1, -, hcomp⟩ := hN.2.1.2.2.2.2.2.1
  have hpt : pt z ∈ closure (onSphere N.inner.inside) :=
    image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
  have hnot : pt z ∉ N.middle.edge.trace := Set.disjoint_left.1 hdis hpt
  have hcl : IsClosed N.middle.edge.trace := (N4_1.isCompact_trace N.middle.edge).isClosed
  have hO : IsOpen (H ∩ (fun w : ℂ => pt w) ⁻¹' N.middle.edge.traceᶜ) :=
    QuantumZipper.isOpen_H.inter (hcl.isOpen_compl.preimage OnePoint.continuous_coe)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO z ⟨hzH, hnot⟩
  obtain ⟨q, hq, hqd⟩ := Metric.mem_closure_iff.1 hz ε hε
  have hP : IsPreconnected ((fun w : ℂ => pt w) '' ball z ε) :=
    (convex_ball z ε).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have hPsub : (fun w : ℂ => pt w) '' ball z ε ⊆ half \ N.middle.edge.trace := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨mem_image_of_mem _ (hball hw).1, (hball hw).2⟩
  have hqmem : pt q ∈ onSphere N.middle.inside := hsub (mem_image_of_mem _ hq)
  rw [hcomp] at hqmem
  have hsubc : (fun w : ℂ => pt w) '' ball z ε ⊆
      connectedComponentIn (half \ N.middle.edge.trace) (pt q) :=
    hP.subset_connectedComponentIn (mem_image_of_mem _ (by rwa [mem_ball, dist_comm])) hPsub
  have hz' : pt z ∈ onSphere N.middle.inside := by
    rw [hcomp, connectedComponentIn_eq hqmem]
    exact hsubc (mem_image_of_mem _ (mem_ball_self hε))
  obtain ⟨w, hw, hwz⟩ := hz'
  rw [← OnePoint.coe_injective hwz]
  exact hw

end IGBlueprint.Lib.N27_5
