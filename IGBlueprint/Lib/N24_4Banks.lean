import IGBlueprint.Lib.N24_4Exit
import IGBlueprint.Lib.N21_3Adm
import IGBlueprint.Lib.N21_3CenterChart
import IGBlueprint.Lib.N21_3Fixed

/-! The same integer works on every bank, even after disconnection.
Use the limit from below, where the exterior formula still applies. -/
set_option autoImplicit false
noncomputable section
open Filter Set Topology InnerProductSpace
namespace IGBlueprint.Lib.N24_4
open N21_3
variable {e : PlaneRay} {p : Seed} {s d : ℝ}

theorem tendsto_shift_left (x d : ℝ) :
    Tendsto (fun t => t + d) (𝓝[<] x) (𝓝[<] (x+d)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · exact (tendsto_nhdsWithin_of_tendsto_nhds
      (continuousAt_id.add continuousAt_const))
  · filter_upwards [self_mem_nhdsWithin] with t ht using add_lt_add_left ht d

theorem mean_on_banks (he : e.generated) (hb : e.hasBanks p (s+d)) :
    ∃ n : ℤ, ∀ z ∈ (e.viewedAt d).outside s,
      (e.viewedAt d).mean p s z = e.mean p (s+d) ((Real.exp d : ℂ)*z) - p.b*d + n*p.r ∧
      (z ∉ (e.viewedAt d).exterior s →
        Tendsto (fun t => (e.viewedAt d).extMean p t z) (𝓝[<] ((e.viewedAt d).loss z))
          (𝓝 ((e.viewedAt d).mean p s z))) := by
  obtain ⟨n,h⟩ := exterior_mean he d p
  refine ⟨n,fun z hz => ?_⟩
  by_cases hx : z ∈ (e.viewedAt d).exterior s
  · refine ⟨?_,fun H => (H hx).elim⟩
    simp only [PlaneRay.mean, ite_eq_left hx, ite_eq_left ((exterior_view he d s z).mp hx)]
    exact h s z hx
  have hz0 : z ≠ 0 := fun h0 => hz (h0.symm ▸ zero_mem_trace _ _)
  have ht := hb.2 _ ⟨(outside_view e d s z).mp hz, mt (exterior_view he d s z).mpr hx⟩
  have ha := tendsto_shift_left ((e.viewedAt d).loss z) d
  rw [loss_view he d hz0 hx] at ha
  have hlim : Tendsto (fun t => (e.viewedAt d).extMean p t z)
      (𝓝[<] ((e.viewedAt d).loss z))
      (𝓝 (e.mean p (s+d) ((Real.exp d : ℂ)*z) - p.b*d + n*p.r)) := by
    refine (((ht.comp ha).sub tendsto_const_nhds).add tendsto_const_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t hlt
    exact (h t z (exterior_before (N24_5Scale.viewedAt_generated d he) hlt hz0)).symm
  have heq : (e.viewedAt d).mean p s z =
      e.mean p (s+d) ((Real.exp d : ℂ)*z) - p.b*d + n*p.r := by
    rw [PlaneRay.mean, ite_eq_right hx]
    exact hlim.limUnder_eq
  exact ⟨heq,fun _ => by rw [heq]; exact hlim⟩

theorem banks_view (he : e.generated) (hb : e.hasBanks p (s+d)) :
    (e.viewedAt d).hasBanks p s ∧
    ∃ n : ℤ, ∀ z ∈ (e.viewedAt d).outside s,
      (e.viewedAt d).mean p s z = e.mean p (s+d) ((Real.exp d : ℂ)*z) - p.b*d + n*p.r := by
  obtain ⟨n,h⟩ := mean_on_banks he hb
  refine ⟨⟨?_,fun z hz => (h z hz.1).2 hz.2⟩,n,fun z hz => (h z hz).1⟩
  intro z hz
  have hgen := N24_5Scale.viewedAt_generated d he s
  have ho := (isClosed_trace _ s hgen.1 hgen.2.2.1).isOpen_compl
  have hloc : (fun x => e.mean p (s+d) ((Real.exp d : ℂ)*x) - p.b*d + n*p.r) =ᶠ[𝓝 z]
      (e.viewedAt d).mean p s :=
    (ho.eventually_mem hz).mono fun w hw => (h w hw).1.symm
  apply (harmonicAt_congr_nhds hloc).mp
  have hOld := he (s+d)
  have hoOld := (isClosed_trace _ _ hOld.1 hOld.2.2.1).isOpen_compl
  have hc := N21_3.harmonicAt_comp hoOld hb.1
    (g := fun w => (Real.exp d : ℂ)*w) (analyticAt_const.mul analyticAt_id) ((outside_view e d s z).mp hz)
  exact (hc.sub (harmonicAt_const _ _)).add (harmonicAt_const _ _)

end IGBlueprint.Lib.N24_4
