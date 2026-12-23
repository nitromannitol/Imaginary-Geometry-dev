import IGBlueprint.Lib.N29_13FinDefs
import IGBlueprint.Lib.N29_13FinGrw

/-!
# Node 29.13: from a background to the plane

`exists_run`: a flow path up to a time, in a window where the field is the plane field, is the start of a `Run`.
`carryStep`: the step `CarryStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin

variable {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay}
  {φ : ℝ} {w : ℂ} {H : PlaneField} {x : ℝ → ℂ} {T : ℝ} {u₀ : ℂ}

theorem exists_run (hh : Gh hk hG F φ w H) (hc : Continuous x) (h0 : ∀ t ≤ 0, x t = u₀)
    (hfl : ∀ t ∈ Ioc 0 T, Fl hk hG F φ w p H x t) (hT : 0 < T) :
    ∃ z, Run hk hG F φ w H u₀ z ∧ ∀ s, Real.exp s ≤ T → z s = x (Real.exp s) := by
  have sh : ∀ c : ℝ, Continuous (fun t : ℝ => t + c) ∧ StrictMono (fun t : ℝ => t + c) := fun c =>
    ⟨continuous_id.add continuous_const, fun a b h => by show a + c < b + c; linarith⟩
  have hx1 : Fl hk hG F φ w p H (x ∘ fun t => t + (T - 1)) 1 :=
    Fl.comp (sh _).1 (sh _).2 (by show Fl hk hG F φ w p H x (1 + (T - 1)); rw [add_sub_cancel]; exact hfl T ⟨hT, le_rfl⟩)
  obtain ⟨y, y1, y2, y3, y4⟩ := grow (y₀ := x ∘ fun t => t + (T - 1)) rfl hh
    (fun t _ => (hc.comp (sh _).1).continuousAt) hx1 trivial
  let σ : ℝ → ℝ := fun s => Real.exp s + (1 - T)
  have hσ : Continuous σ := Real.continuous_exp.add continuous_const
  have hσm : StrictMono σ := fun a b h => by
    show Real.exp a + _ < Real.exp b + _
    linarith [Real.exp_strictMono h]
  have hval : ∀ s, Real.exp s ≤ T → y (σ s) = x (Real.exp s) := fun s hs => by
    rw [y2 _ (by show Real.exp s + (1 - T) ≤ 1; linarith)]
    show x (Real.exp s + (1 - T) + (T - 1)) = _
    congr 1; ring
  refine ⟨y ∘ σ, ⟨y1.comp hσ, ?_, fun s => Fl.comp hσ hσm ?_, fun v hv ht => ?_⟩, hval⟩
  · have h1 : Tendsto σ atBot (𝓝 (0 + (1 - T))) := Real.tendsto_exp_atBot.add_const _
    have h2 := (y1.tendsto (0 + (1 - T))).comp h1
    rw [y2 _ (by linarith)] at h2
    have e : (x ∘ fun t => t + (T - 1)) (0 + (1 - T)) = u₀ := by
      show x (0 + (1 - T) + (T - 1)) = u₀
      rw [show 0 + (1 - T) + (T - 1) = 0 by ring]; exact h0 0 le_rfl
    rwa [e] at h2
  · rcases lt_or_ge (σ s) 1 with h | h
    · have h1 : Real.exp s < T := by
        have : Real.exp s + (1 - T) < 1 := h
        linarith
      have h2 : Fl hk hG F φ w p H (x ∘ fun t => t + (T - 1)) (σ s) := by
        refine Fl.comp (sh _).1 (sh _).2 ?_
        have e : σ s + (T - 1) = Real.exp s := by show Real.exp s + (1 - T) + (T - 1) = _; ring
        show Fl hk hG F φ w p H x (σ s + (T - 1))
        rw [e]; exact hfl _ ⟨Real.exp_pos s, h1.le⟩
      refine h2.congr ?_
      filter_upwards [Iio_mem_nhds h] with r hr using y2 r (le_of_lt hr)
    · exact y3 _ h
  · refine y4.nolim (z := v) ⟨trivial, hv⟩ ?_
    have h1 : Tendsto (fun t : ℝ => Real.log (t - (1 - T))) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
    refine (ht.comp h1).congr' ?_
    filter_upwards [eventually_gt_atTop (1 - T)] with t ht
    show Complex.exp (y (Real.exp (Real.log (t - (1 - T))) + (1 - T))) = _
    rw [Real.exp_log (by linarith), sub_add_cancel]

/-- **The step `CarryStep`.** -/
theorem carryStep (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (φ : ℝ) (w : ℂ) (hp : p.good)
    (hF : PlaneVersion (sd p.q) F) : CarryStep p hk hG F φ w := by
  intro b u hb hw hu Q hQ
  subst hu
  have h28 : Frozen28_2 := N28_2Proof.n28_2
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hk) hk.2
  have hQ' : ∀ᵐ H ∂plaw p, Q H ∧ ∀ j : ℤ, Gh hk hG F (φ + j * p.r / p.σ) (Complex.exp u) H :=
    hQ.and (ae_all_iff.2 fun j => ae_gh frozen27_3 frozen27_5 h28 hp hk (fits_conic hp) hG hF _ _)
  have h1 := part_one frozen27_3 frozen27_5 h28 hp hk.2 hb (φ * (sd p.q).σ) hw
  filter_upwards [h1.2, ae_gh frozen27_3 frozen27_5 h28 hp hk hb hG hF φ (Complex.exp u),
    ae_carry_fld hp hb hQ'] with h h2 h3 h4 s hs hsub
  set a := offGraph b p u (φ * (sd p.q).σ) h with ha
  have hc : Continuous a.u := h2.1.1.1
  have h0 : ∀ t ≤ 0, a.u t = u := h2.1.1.2.1
  have hU : range a.pos ⊆ points b.U := h2.1.1.2.2.1.trans sdiff_subset
  have hfl : ∀ t > 0, Fl hk hG F φ (Complex.exp u) p h a.u t := fun t ht => fl_of_cont rfl h3 h2.1 ht
  -- a time after all the crossings
  have hpos : ∀ q ∈ s, 0 < q.1 ∧ q.1 < q.2 ∧ XP (ex a.u) (ex a.u) q.1 q.2 := fun q hq => by
    obtain ⟨hcr, hlt⟩ := hsub hq
    refine ⟨?_, hlt, XP.of_cross hcr⟩
    obtain ⟨-, ⟨⟨d, hd, hI, -⟩, -, -⟩, -⟩ := hcr
    exact hI ⟨by linarith, by linarith⟩
  obtain ⟨M, hM⟩ := (hs.image Prod.snd).bddAbove
  set T := max M 0 + 1 with hT
  have hT0 : 0 < T := by have := le_max_right M 0; linarith
  have hlt : ∀ q ∈ s, q.2 < T := fun q hq => by
    have := hM ⟨q, hq, rfl⟩
    have := le_max_left M 0
    linarith
  have hpc : Continuous a.pos := Complex.continuous_exp.comp hc
  obtain ⟨c, c1, -, c3⟩ := window_of b.U.isOpen (K := a.pos '' Icc 0 T) (isCompact_Icc.image hpc)
    ((isConnected_Icc hT0.le).image _ hpc.continuousOn) ((image_subset_range _ _).trans hU)
  obtain ⟨H, ⟨hQH, hGh⟩, i, hi⟩ := h4 c ⟨_, c1 ⟨0, ⟨le_rfl, hT0.le⟩, rfl⟩⟩ c3
  obtain ⟨z, hz, hzv⟩ := exists_run (T := T) (hGh (-i)) hc h0 (fun t ht =>
    (hfl t ht.1).transfer (subset_closure.trans c3.2) hi (c1 ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩)) hT0
  refine ⟨H, hQH, -i, z, hz, ?_⟩
  -- the crossings in the new time
  have hgm : ∀ t, 0 < t → t < T → Germ (ex a.u) (ex z) t (Real.log t) := fun t h5 h6 => by
    have h7 : ∀ᶠ r in 𝓝 t, 0 < r ∧ r < T := inter_mem (Ioi_mem_nhds h5) (Iio_mem_nhds h6)
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h7
    rw [Real.closedBall_eq_Icc] at hball
    exact ⟨ε, hε, Real.log, rfl, Real.continuousOn_log.mono fun r hr => (hball hr).1.ne',
      fun r hr r' _ hrr => Real.log_lt_log (hball hr).1 hrr, fun r hr => by
        show Complex.exp (z (Real.log r)) = Complex.exp (a.u r)
        rw [hzv _ (by rw [Real.exp_log (hball hr).1]; exact (hball hr).2.le), Real.exp_log (hball hr).1]⟩
  refine encard_le_encard_of_injOn (f := fun q => (Real.log q.1, Real.log q.2)) (fun q hq => ?_) ?_
  · obtain ⟨p1, p2, p3⟩ := hpos q hq
    exact ⟨Real.log_lt_log p1 p2, p3.germ (hgm _ p1 (p2.trans (hlt q hq))) (hgm _ (p1.trans p2) (hlt q hq))⟩
  · intro q hq q' hq' he
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    obtain ⟨p1, p2, -⟩ := hpos q hq
    obtain ⟨p1', p2', -⟩ := hpos q' hq'
    exact Prod.ext (Real.log_injOn_pos p1 p1' e1) (Real.log_injOn_pos (p1.trans p2) (p1'.trans p2') e2)

end IGBlueprint.Lib.N29_13Fin
