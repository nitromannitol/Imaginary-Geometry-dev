import IGBlueprint.Lib.N79_1FedPtdStp
import IGBlueprint.Lib.N79_1FedTafTms
import IGBlueprint.Lib.N79_1FedRun

/-!
# `LateDoor` of node 79.1: the path in the door

`exists_ride`: near the contact the path is the image of one continuous curve `D` in the half disc. `ride_in`: at the times at which the tip of the restarted path
is inside, `D` is inside and it is the point of the restarted path. `ride_read`: the chart `f` takes `D` to the tips of the restarted path, at all times near the contact.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedPtd

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N79_1Edge (rot continuous_rot injective_rot rot_pt)
open IGBlueprint.Lib.N79_1FedCon (mem_disc)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {p : PairParameters} {I : AnnularCut} {x o ρ t ξ η : ℝ} {r : Radial} {A : Curve} {τ s : ℝ≥0} {Pt : ℝ≥0 → ℂ} {θ : ℝ → ℝ≥0} {d : Door} {D : ℝ → ℂ}
  {k : ℤ} {K : Set ℂ} {f : ℂ → ℂ} {a : ℂ → ℝ}

/-- Near the time `t` the path `A` is the image of `D` in the half disc of the door, at the radial times `θ`, later than `s`. -/
structure Ride (s : ℝ≥0) (d : Door) (A : Curve) (θ : ℝ → ℝ≥0) (t ξ η : ℝ) (D : ℝ → ℂ) : Prop where
  pos : 0 < η
  sub : Icc (t - η) (t + η) ⊆ Ioo 0 1
  mem : ∀ v ∈ Icc (t - η) (t + η), D v ∈ d.core
  eq : ∀ v ∈ Icc (t - η) (t + η), A.run v = rot (pt (d.Θ (D v)))
  cont : ContinuousOn D (Icc (t - η) (t + η))
  root : D t = ξ
  late : ∀ v ∈ Icc (t - η) (t + η), s < θ v

theorem core_low (hd : 0 < d.ε) {ζ : ℂ} (h : ζ ∈ d.core) : ζ ∈ d.low := by
  have : (0:ℝ) < d.ε := by exact_mod_cast hd
  exact ⟨h.1, h.2.trans (by linarith)⟩

theorem exists_ride (hd : d.On K o ρ) (hθ : Continuous θ) (ht : t ∈ Ioo (0:ℝ) 1) (hs : s < θ t) (hξ : |ξ + d.c| < d.ε) (e : A.run t = rot (pt (d.Θ ξ)))
    (hA : ∀ᶠ u in 𝓝 t, A.run u ∈ (fun ζ => rot (pt (d.Θ ζ))) '' d.core) : ∃ η D, Ride s d A θ t ξ η D := by
  have hε : (0:ℝ) < d.ε := by exact_mod_cast hd.pos
  have h1 : ∀ᶠ u in 𝓝 t, (∃ ζ ∈ d.core, rot (pt (d.Θ ζ)) = A.run u) ∧ s < θ u ∧ u ∈ Ioo (0:ℝ) 1 :=
    hA.and ((hθ.continuousAt.eventually_const_lt hs).and (Ioo_mem_nhds ht.1 ht.2))
  obtain ⟨η, hη, hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h1
  rw [Real.closedBall_eq_Icc] at hb
  choose! D hD1 hD2 using fun u hu => (hb (x := u) hu).1
  set Kc : Set ℂ := {ζ | 0 ≤ ζ.im} ∩ closedBall ((-d.c : ℝ) : ℂ) d.ε with hKc
  have hcK : IsCompact Kc := (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)
  have hcl : Kc ⊆ d.low := fun ζ hζ => ⟨hζ.1, by
    have := hζ.2
    rw [mem_closedBall_iff_norm, Complex.ofReal_neg, sub_neg_eq_add] at this
    exact this.trans_lt (by linarith)⟩
  have hcore : ∀ ζ ∈ d.core, ζ ∈ Kc := fun ζ hζ => ⟨hζ.1, by
    rw [mem_closedBall_iff_norm, Complex.ofReal_neg, sub_neg_eq_add]; exact hζ.2.le⟩
  set F : ℂ → Sph := fun ζ => rot (pt (d.Θ ζ)) with hF
  have hFi : InjOn F d.low := fun z hz w hw h => hd.inj hz hw (OnePoint.coe_injective (injective_rot h))
  have hFc : ContinuousOn F d.low := (continuous_rot.comp OnePoint.continuous_coe).comp_continuousOn hd.cont
  have : CompactSpace Kc := isCompact_iff_compactSpace.1 hcK
  have hemb : IsClosedEmbedding (Kc.domRestrict F) :=
    (continuousOn_iff_continuous_domRestrict.1 (hFc.mono hcl)).isClosedEmbedding (injOn_iff_injective.1 (hFi.mono hcl))
  have htm : t ∈ Icc (t - η) (t + η) := ⟨by linarith, by linarith⟩
  refine ⟨η, D, hη, fun u hu => (hb hu).2.2, hD1, fun v hv => (hD2 v hv).symm, ?_, ?_, fun v hv => (hb hv).2.1⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h2 : Continuous fun v : Icc (t - η) (t + η) => (⟨D v, hcore _ (hD1 v v.2)⟩ : Kc) := by
      rw [hemb.isEmbedding.continuous_iff]
      have : (Kc.domRestrict F ∘ fun v : Icc (t - η) (t + η) => (⟨D v, hcore _ (hD1 v v.2)⟩ : Kc)) = fun v : Icc (t - η) (t + η) => A.run (v : ℝ) := funext fun v => hD2 (v : ℝ) v.2
      rw [this]
      exact (N17_2Window.continuous_run A).comp continuous_subtype_val
    exact continuous_subtype_val.comp h2
  · refine hFi (core_low hd.pos (hD1 t htm)) (core_low hd.pos ⟨by simp, ?_⟩) ((hD2 t htm).trans e)
    rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]; exact hξ

/-- A tip is off the domain of its time. -/
theorem tip_off_dom (hA : AllGen r.W) {q : ℝ≥0} (h : q ≤ s) : radialTip r.W q ∉ radialDomain r.W s := fun hq => by
  have h1 := N20_2.radialDomain_anti h hq
  rw [(hA.gen0 q).2.2.2.2.2] at h1
  exact (connectedComponentIn_subset _ _ h1).2 ⟨q, ⟨bot_le, le_rfl⟩, rfl⟩

/-- **A point of the door at a time at which the restarted tip is inside.** -/
theorem ride_in (hA : AllGen r.W) (hP : Rp I x r A τ Pt) (hd : d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ) {u : ℝ≥0} (hu : u ≤ τ) (hsu : s < u) {ζ : ℂ} (hζ : ζ ∈ d.core)
    (e : pt (Pt u) = rot (pt (d.Θ ζ))) (hin : 0 < (radialCoverTip (r.rest s).W (u - s)).im) :
    0 < ζ.im ∧ stubMap I (-Complex.I * d.Θ ζ) = r.inv s (Complex.exp (Complex.I * radialCoverTip (r.rest s).W (u - s))) ∧
      refArg I (-Complex.I * d.Θ ζ) = (radialCoverInv r.W s (radialCoverTip (r.rest s).W (u - s))).re := by
  have hS : AllGen (r.rest s).W := N28_1Fin.allGen_shift hA s
  set T' := radialCoverTip (r.rest s).W (u - s) with hT'
  have hadd : s + (u - s) = u := add_tsub_cancel_of_le hsu.le
  obtain ⟨h1, h2⟩ := tip_after hA (s := s) (u - s)
  rw [hadd] at h1 h2
  have hex : Complex.exp (Complex.I * T') = (r.rest s).tip (u - s) := N23_1.radialCoverTip_exp hS.cont (hS.gen0 _)
  have hTu : radialCoverTip r.W u = radialCoverInv r.W s T' := by rw [hT', ← tip_step hA, hadd]
  have hlt : ‖radialTip r.W u‖ < 1 := by
    rw [← N23_1.radialCoverTip_exp hA.cont (hA.gen0 u), Complex.norm_exp, Real.exp_lt_one_iff]
    simpa using h2 hin
  have e1 : Pt u = -Complex.I * d.Θ ζ := OnePoint.coe_injective (e.trans (rot_pt _))
  have hre := hP.bd u hu hlt
  obtain ⟨a1, a2, a3⟩ := hP.ins u hu hre
  have e2 : stubMap I (Pt u) = r.inv s (Complex.exp (Complex.I * T')) := by rw [a2, ← h1, hex]
  have hdom : radialTip r.W u ∈ radialDomain r.W s := by
    rw [← h1, ← hex]
    refine (RadGen.bijOn_radialInv (RadSew.contW hA.cont s)).mapsTo ?_
    rw [D, mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]
    simpa using hin
  refine ⟨hζ.1.lt_of_ne fun h0 => ?_, by rw [← e1, e2], by rw [← e1, a3, hTu]⟩
  -- a real point is a turn of a point of the past
  have hε : (0:ℝ) < d.ε := by exact_mod_cast hd.pos
  have hζr : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simp [← h0])
  have h3 : |ζ.re + d.c| < 2 * (d.ε : ℝ) := by
    have := hζ.2
    rw [hζr, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  have h4 := (hd.wall _ h3).2
  rw [← hζr] at h4
  obtain ⟨A', τ', Pt', hP', q, q1, q2, e3⟩ := h4
  have e4 : -Complex.I * d.Θ ζ + (k * (2 * π) : ℝ) * Complex.I = Pt' q := OnePoint.coe_injective e3
  rw [← e1] at e4
  have h5 : 0 < (Pt' q).re := by
    rw [← e4, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]; exact hre
  have h6 := (hP'.ins q q2 h5).2.1
  rw [← e4, stub_period, a2] at h6
  exact tip_off_dom hA q1 (h6 ▸ hdom)

theorem ride_time (hrun : ∀ v ∈ Icc (0:ℝ) 1, A.run v = pt (Pt (θ v))) (hR : Ride s d A θ t ξ η D) {v : ℝ}
    (hv : v ∈ Icc (t - η) (t + η)) : pt (Pt (θ v)) = rot (pt (d.Θ (D v))) := by
  rw [← hrun v ⟨(hR.sub hv).1.le, (hR.sub hv).2.le⟩, hR.eq v hv]

/-- **The times at which the restarted tip is inside are dense.** -/
theorem ride_dense (hA : AllGen r.W) (hθ : Continuous θ) (hθm : StrictMonoOn θ (Icc 0 1)) (hR : Ride s d A θ t ξ η D) {l m : ℝ} (hl : t - η ≤ l) (hlm : l < m)
    (hm : m ≤ t + η) : ∃ v ∈ Icc l m, 0 < (radialCoverTip (r.rest s).W (θ v - s)).im := by
  have hS : AllGen (r.rest s).W := N28_1Fin.allGen_shift hA s
  have h1 : l ∈ Icc (t - η) (t + η) := ⟨hl, hlm.le.trans hm⟩
  have h2 : m ∈ Icc (t - η) (t + η) := ⟨hl.trans hlm.le, hm⟩
  have h3 : θ l < θ m := hθm ⟨(hR.sub h1).1.le, (hR.sub h1).2.le⟩ ⟨(hR.sub h2).1.le, (hR.sub h2).2.le⟩ hlm
  obtain ⟨v', hv', hin⟩ := N80_3Fin.Fol.tip_inside hS (tsub_lt_tsub_right_of_le (hR.late l h1).le h3)
  obtain ⟨v, hv, e⟩ := intermediate_value_Icc hlm.le hθ.continuousOn (show s + v' ∈ Icc (θ l) (θ m) from
    ⟨(tsub_le_iff_left.1 hv'.1.le), by
      have := hv'.2.le; have h4 := add_le_add_right this s; rwa [add_tsub_cancel_of_le (hR.late m h2).le] at h4⟩)
  refine ⟨v, hv, ?_⟩
  rw [e, add_tsub_cancel_left]
  rw [← N23_1.radialCoverTip_exp hS.cont (hS.gen0 v'), Complex.norm_exp, Real.exp_lt_one_iff] at hin
  simpa using hin

/-- **One point of the door is in the domain after the past.** -/
theorem ride_start (hA : AllGen r.W) (hP : Rp I x r A τ Pt) (hd : d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ) (hθ : Continuous θ) (hθm : StrictMonoOn θ (Icc 0 1))
    (hle : ∀ v, θ v ≤ τ) (hrun : ∀ v ∈ Icc (0:ℝ) 1, A.run v = pt (Pt (θ v))) (hR : Ride s d A θ t ξ η D) :
    ∃ ζ ∈ points (halfDisc d.c (2 * (d.ε : ℝ))), stubMap I (-Complex.I * d.Θ ζ) ∈ r.inv s '' points dWin := by
  obtain ⟨v, hv, h1⟩ := ride_dense hA hθ hθm hR le_rfl (show t - η < t + η by linarith [hR.pos]) le_rfl
  have h2 := ride_in hA hP hd (hle v) (hR.late v hv) (hR.mem v hv) (ride_time hrun hR hv) h1
  refine ⟨D v, mem_disc.2 ⟨h2.1, (core_low hd.pos (hR.mem v hv)).2⟩, _, ?_, h2.2.1.symm⟩
  rw [N21_1Pair.points_diskWin, IGBlueprint.D, mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]
  simpa using h1

theorem disc_real {c ε : ℝ} {ζ : ℂ} (h : ‖ζ + c‖ < 2 * ε) : ζ ∈ ball ((-c : ℝ) : ℂ) (2 * ε) := by
  rw [mem_ball_iff_norm, Complex.ofReal_neg, sub_neg_eq_add]; exact h

/-- **The chart takes the curve in the door to the tips of the restarted path.** -/
theorem ride_read (hA : AllGen r.W) (hP : Rp I x r A τ Pt) (hd : d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ) (hθ : Continuous θ) (hθm : StrictMonoOn θ (Icc 0 1))
    (hle : ∀ v, θ v ≤ τ) (hrun : ∀ v ∈ Icc (0:ℝ) 1, A.run v = pt (Pt (θ v))) (hR : Ride s d A θ t ξ η D) (hf : After I r s d f a) :
    ∀ v ∈ Icc (t - η) (t + η), radialCoverTip (r.rest s).W (θ v - s) = f (D v) := by
  have hS : AllGen (r.rest s).W := N28_1Fin.allGen_shift hA s
  set N : Set ℝ := {v | v ∈ Icc (t - η) (t + η) ∧ 0 < (radialCoverTip (r.rest s).W (θ v - s)).im} with hN
  have h1 : EqOn (fun v => radialCoverTip (r.rest s).W (θ v - s)) (fun v => f (D v)) N := fun v hv => by
    obtain ⟨b1, b2, b3⟩ := ride_in hA hP hd (hle v) (hR.late v hv.1) (hR.mem v hv.1) (ride_time hrun hR hv.1) hv.2
    have hm := (core_low hd.pos (hR.mem v hv.1)).2
    obtain ⟨-, c2, c3⟩ := hf.eq (D v) (mem_disc.2 ⟨b1, hm⟩)
    have hup := hf.into.good.cht.up _ (disc_real hm) b1
    obtain ⟨-, -, -, hmH, hiH, hexp, -⟩ := N23_1.radialCoverInv_spec hA.cont (hA.gen0 s)
    have g1 := hexp _ hv.2.le
    have g2 := hexp _ hup.le
    refine hiH hv.2 hup (Complex.ext (b3.symm.trans c3) ?_)
    have g3 : Complex.exp (Complex.I * radialCoverInv r.W s (radialCoverTip (r.rest s).W (θ v - s))) = Complex.exp (Complex.I * radialCoverInv r.W s (f (D v))) := by
      rw [g1, g2]; exact b2.symm.trans c2
    have g4 := congrArg norm g3
    rw [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp] at g4
    simpa using g4
  have h2 : ContinuousOn (fun v => radialCoverTip (r.rest s).W (θ v - s)) (Icc (t - η) (t + η)) :=
    ((N23_1Fin.continuous_coverTip hS).comp (hθ.sub continuous_const)).continuousOn
  have h3 : ContinuousOn (fun v => f (D v)) (Icc (t - η) (t + η)) :=
    hf.into.good.cht.diff.continuousOn.comp hR.cont fun v hv => disc_real (core_low hd.pos (hR.mem v hv)).2
  refine h1.of_subset_closure h2 h3 (fun v hv => hv.1) ?_
  rw [← closure_Ioo (by linarith [hR.pos] : t - η ≠ t + η)]
  refine closure_minimal (fun v hv => mem_closure_iff_nhds.2 fun O hO => ?_) isClosed_closure
  obtain ⟨l, m, hlm, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (inter_mem hO (Ioo_mem_nhds hv.1 hv.2))
  obtain ⟨l', hl1, hl2⟩ := exists_between hlm.1
  obtain ⟨v', hv', h4⟩ := ride_dense hA hθ hθm hR (hsub ⟨hl1, hl2.trans hlm.2⟩).2.1.le hl2 hv.2.le
  have h5 := hsub ⟨hl1.trans_le hv'.1, hv'.2.trans_lt hlm.2⟩
  exact ⟨v', h5.1, ⟨h5.2.1.le, h5.2.2.le⟩, h4⟩

end IGBlueprint.Lib.N79_1FedPtd
