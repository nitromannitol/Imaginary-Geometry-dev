import IGBlueprint.Lib.N28_2ContactExterior
import IGBlueprint.Lib.N28_2CapSide
import IGBlueprint.Lib.N28_2PushLift
import IGBlueprint.Lib.N28_2PushTimes
import IGBlueprint.Lib.N28_2Bridge
import IGBlueprint.Lib.N28_1_NextExterior
import IGBlueprint.Lib.N28_1JordanGeom

/-! # Node 28.2: a small helper record pushes forward

The pushed record lives on the true strand. Its radius and times come from `push_times`, its
chart, lift and offset from `push_lift`. The loop of the true strand closed at the base of the
pushed record puts the chart box outside (`cap_out_of_cluster`), and `cap_exit` gives the exit
time of the true strand. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint.Lib.N34_4
open IGBlueprint.Lib.N27_5 (Lab Draw diskLaw0)
open IGBlueprint.Lib.N30_1RayLoops

namespace PushCapAux

theorem real_mem_closure {R ξ : ℝ} (hR : 0 < R) (hξ : |ξ| ≤ R) :
    (ξ : ℂ) ∈ closure (halfDisk R) := by
  have h1 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp only [Function.comp_apply]
    push_cast
    ring
  have h2 : Tendsto (fun ε : ℝ => (1 - (ε : ℂ)) * ξ + Complex.I * ((ε : ℂ) * R / 2)) (𝓝 0)
      (𝓝 (ξ : ℂ)) := by
    have hc : Continuous fun ε : ℝ => (1 - (ε : ℂ)) * ξ + Complex.I * ((ε : ℂ) * R / 2) := by
      fun_prop
    simpa using hc.tendsto 0
  refine mem_closure_of_tendsto (h2.comp h1) (Eventually.of_forall fun n => ?_)
  change (1 - ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)) * ξ +
    Complex.I * (((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * R / 2) ∈ halfDisk R
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hε1 : 1 / ((n : ℝ) + 2) < (1 : ℝ) := by
    rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  generalize (1 / ((n : ℝ) + 2) : ℝ) = ε at hε hε1 ⊢
  have e1 : (1 - (ε : ℂ)) * ξ = (((1 - ε) * ξ : ℝ) : ℂ) := by push_cast; ring
  have e2 : (ε : ℂ) * R / 2 = ((ε * R / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2]
  refine ⟨?_, ?_⟩
  · change 0 < Complex.im _
    have h3 : 0 < ε * R / 2 := by positivity
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.I_mul_im, Complex.ofReal_re]
    exact h3
  · rw [mem_ball_zero_iff]
    calc _ ≤ ‖(((1 - ε) * ξ : ℝ) : ℂ)‖ + ‖Complex.I * ((ε * R / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = (1 - ε) * |ξ| + ε * R / 2 := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < 1 - ε),
          abs_of_pos (by positivity : 0 < ε * R / 2)]
      _ ≤ (1 - ε) * R + ε * R / 2 := by
        have : 0 ≤ 1 - ε := by linarith
        gcongr
      _ < R := by nlinarith

theorem cap_mem_closure {R : ℝ} {z : ℂ} (h : z ∈ closure H) (hz : ‖z‖ < R) :
    z ∈ closure (halfDisk R) := by
  have := (Metric.isOpen_ball (x := (0 : ℂ)) (ε := R)).inter_closure
    ⟨mem_ball_zero_iff.2 hz, h⟩
  rwa [inter_comm] at this

theorem follow_at {C : GateChart} {k l r : ℝ} {a A : Passage} {φ : ℝ → ℝ}
    (h : N27_3.Follows C k a A l r φ) {x : ℝ} (hx : x ∈ Ioo l r) :
    A.pos (φ x) ∈ points C.cap ∧ C.map (A.pos (φ x)) = a.pos x := by
  obtain ⟨-, I, hI, -, τ, hτx, -, -, -, hpos, -⟩ := h.2.2 x hx
  have := hpos x (mem_of_mem_nhds hI)
  rwa [hτx] at this

end PushCapAux

open PushCapAux in
set_option maxHeartbeats 1000000 in
/-- The deterministic core of `push_cap`. -/
theorem push_cap_det {F : Frame} {p : Seed} {x : PlanePair p} {y : Draw} {t : ℝ}
    (hk0 : flowing p.q) (hx : PlaneReg p x) (hg : x.1.generated)
    (K : ContactData F p x y t) {f : Fld F.V} (P : HelperPacket K f)
    (hloop : ∀ j ∈ Icc t K.S, ∀ o ∈ Ico K.u K.d, x.1.η j = x.1.η o → x.1.closes o j)
    {u v r : ℝ} (hu : P.s < u) (hv : P.t' < v) (hau : P.a.gateArc u)
    (hbv : P.b.gateArc v) (hr : 0 < r) :
    ∃ r' > 0, ∀ R M Q q, capData P.C P.e P.a P.b P.s P.t' u v r' R M Q q →
      ∃ R' κ, Pushed P u r R M Q q R' κ := by
  obtain ⟨r', hr', hT⟩ := push_times hx K P hu hv hau hbv hr
  refine ⟨r', hr', fun R M Q q h => ?_⟩
  obtain ⟨T⟩ := hT R M Q q h
  have hcap := h
  obtain ⟨⟨hval, hcov, hfinv, hpast⟩, hMbox, hMcap, hMr, hQbox, hQM, hqQ, hqR, hqc, hqi, hqd,
    hqM, hqa, hqb, hqdis⟩ := h
  obtain ⟨hr2, hlift, hold, -, hinc, ⟨xx, yy, hreal, hang⟩, -, -, -, hball, hcirc⟩ := hval
  obtain ⟨-, -, -, -, -, hR0a, hR0b, -, -, -, -⟩ := hreal
  have hA : K.A.pos = x.1.η := (hx.strand K.i (F.m 0)).2.1
  have hB : K.B.pos = x.1.η := (hx.strand K.i (F.m 1)).2.1
  obtain ⟨-, -, hCd, hCi, -, -, -, -⟩ := P.good
  have hηc : Continuous x.1.η := hx.cont
  -- order of the times
  have hcu : K.c < K.u := K.before.1
  have hinjc : InjOn x.1.η (Ico K.c t) := K.before.2.2
  have hac : K.c < K.a := K.ha.1
  have hau' : K.a < K.u := K.ha.2
  have hdt : K.d < t := K.hdt
  have hdb : K.d < K.b := K.hb.1
  have hbt : K.b < t := K.hb.2
  have hsS : K.s < K.S := K.hs.2
  have huw : K.u ≤ K.w := K.w_mem.1
  have hwd : K.w < K.d := K.w_mem.2
  have hφ := P.fol₀
  have hψ := P.fol₁
  have huo : K.u ≤ T.o := T.u_le
  have how : T.o ≤ K.w := T.o_le
  have htj : t ≤ T.j := T.t_le
  have hjs : T.j ≤ K.s := T.j_mem.2
  have hoI : T.o ∈ Icc T.p₀ T.p₁ := Ioo_subset_Icc_self T.o_mem
  have hwI : K.w ∈ Icc T.p₀ T.p₁ := Ioo_subset_Icc_self T.w_mem
  have hjI : T.j ∈ Icc T.q₀ K.s := Ioc_subset_Icc_self T.j_mem
  have hou : T.o ∈ Ico K.a K.d :=
    ⟨(T.a_lt.trans T.o_mem.1).le, T.o_mem.2.trans T.p_lt⟩
  have hjb : T.j ∈ Ioc K.b K.s := ⟨T.b_lt.trans T.j_mem.1, hjs⟩
  obtain ⟨κ, hoff, hwl, x', y', hre, hang'⟩ := push_lift hk0 hx P hcap hou (T.follow₀ _ hoI)
    T.old_time hjb (T.follow₁ _ hjI) T.inc_time
  have hre' := hre
  obtain ⟨-, -, -, -, -, hf0A, hf0B, -, -, -, -⟩ := hre'
  have hηo : P.C.map (R.chart.f 0) = x.1.η T.o := by rw [← hA]; exact hf0A
  have hηj : P.C.map (R.chart.f 0) = x.1.η T.j := by rw [← hB]; exact hf0B
  have hηoj : x.1.η T.o = x.1.η T.j := hηo.symm.trans hηj
  -- the two monotone helper readings
  have hpI : Icc T.p₀ T.p₁ ⊆ Icc K.a K.d := Icc_subset_Icc T.a_lt.le T.p_lt.le
  have hqI : Icc T.q₀ K.s ⊆ Icc K.b K.s := Icc_subset_Icc T.b_lt.le le_rfl
  set α : ℝ → ℝ := fun ρ => P.φ (K.f₀ ρ) with hα
  set β : ℝ → ℝ := fun ρ => P.ψ (K.f₁ ρ) with hβ
  have hαm : StrictMonoOn α (Icc T.p₀ T.p₁) := fun ρ h ρ' h' hl =>
    hφ.1 (T.follow₀ ρ h) (T.follow₀ ρ' h') (K.ride₀.2.2.1 (hpI h) (hpI h') hl)
  have hβm : StrictMonoOn β (Icc T.q₀ K.s) := fun ρ h ρ' h' hl =>
    hψ.1 (T.follow₁ ρ h) (T.follow₁ ρ' h') (K.ride₁.2.2.1 (hqI h) (hqI h') hl)
  have hαc : ContinuousOn α (Icc T.p₀ T.p₁) :=
    hφ.2.1.comp (K.ride₀.2.2.2.1.mono hpI) fun ρ h => T.follow₀ ρ h
  have hβc : ContinuousOn β (Icc T.q₀ K.s) :=
    hψ.2.1.comp (K.ride₁.2.2.2.1.mono hqI) fun ρ h => T.follow₁ ρ h
  have hαη : ∀ ρ ∈ Icc T.p₀ T.p₁,
      P.a.pos (α ρ) ∈ points P.C.cap ∧ P.C.map (P.a.pos (α ρ)) = x.1.η ρ := by
    intro ρ h
    have h1 := follow_at hφ (T.follow₀ ρ h)
    refine ⟨h1.1, h1.2.trans ?_⟩
    rw [(K.ride₀.2.2.2.2.1 ρ (hpI h)).2.2, hA]
  have hβη : ∀ ρ ∈ Icc T.q₀ K.s,
      P.b.pos (β ρ) ∈ points P.C.cap ∧ P.C.map (P.b.pos (β ρ)) = x.1.η ρ := by
    intro ρ h
    have h1 := follow_at hψ (T.follow₁ ρ h)
    refine ⟨h1.1, h1.2.trans ?_⟩
    rw [(K.ride₁.2.2.2.2.1 ρ (hqI h)).2.2, hB]
  have hαpos : ∀ ρ ∈ Icc T.p₀ T.p₁, α ρ ∈ Icc 0 u := fun ρ h =>
    ⟨((hφ.2.2 _ (T.follow₀ ρ h)).1.1).le, (T.range₀ ρ h).le⟩
  have hαo : α T.o = R.old := T.old_time
  have hβj : β T.j = R.incoming := T.inc_time
  -- the chart maps
  have h24 : closure (halfDisk 2) ⊆ closure (halfDisk 4) :=
    closure_mono (inter_subset_inter_right _ (Metric.ball_subset_ball (by norm_num)))
  have h0D : (0 : ℂ) ∈ closure (halfDisk 2) := by
    have := real_mem_closure (R := 2) (ξ := 0) (by norm_num) (by norm_num)
    simpa using this
  have hDM : ∀ ζ ∈ closure (halfDisk 4), q ζ ∈ M := fun ζ h => interior_subset (hqM h)
  have hqcap : MapsTo q (closure (halfDisk 4)) (points P.C.cap) := fun ζ h => hMcap (hDM ζ h)
  set G : ℂ → ℂ := P.C.map ∘ q with hG
  have hGc : ContinuousOn G (closure (halfDisk 4)) := hCd.continuousOn.comp hqc hqcap
  have hGi : InjOn G (closure (halfDisk 4)) := hCi.comp hqi hqcap
  have hGd : DifferentiableOn ℂ G (halfDisk 4) := hCd.comp hqd (hqcap.mono_left subset_closure)
  have hGR : EqOn G (P.C.map ∘ R.chart.f) (closure (halfDisk 2)) := fun z hz =>
    congrArg P.C.map (hqR hz)
  have hG0 : G 0 = x.1.η T.j := (hGR h0D).trans hηj
  have hζD : ∀ ξ : ℝ, |ξ| ≤ 4 → (ξ : ℂ) ∈ closure (halfDisk 4) := fun ξ h =>
    real_mem_closure (by norm_num) h
  have hcapD : ∀ z ∈ closure H, ‖z‖ ≤ 1 → z ∈ closure (halfDisk 2) := fun z h h1 =>
    cap_mem_closure h (by linarith)
  -- facts near a point of the chart box
  have hV : ∀ m ∈ M, P.C.map m ∈ points F.O ∧ dist (P.C.map m) (x.1.η K.w) < r ∧
      P.C.map m ∉ x.1.η '' Icc K.d K.b ∧
      (∀ ρ ∈ Icc K.a K.d, x.1.η ρ = P.C.map m → ρ ∈ Ioo T.p₀ T.p₁) ∧
      (∀ ρ ∈ Icc K.b K.s, x.1.η ρ = P.C.map m → T.q₀ < ρ) ∧ P.C.map m ≠ x.1.η K.S :=
    fun m hm => (T.nbhd m hm).self_of_nhds
  -- the two diameter sides
  have hsideA : G '' (Complex.ofReal '' (P.e.opp.ray ∩ Icc (-4) 4)) ⊆
      K.A.pos '' Ioc T.o K.d := by
    rintro _ ⟨ζ, hζ, rfl⟩
    obtain ⟨τ, hτ, hτq⟩ := hqa (mem_image_of_mem q hζ)
    have hqζ : q ζ ∈ M := by
      obtain ⟨ξ, hξ, rfl⟩ := hζ
      exact hDM _ (hζD ξ (abs_le.2 hξ.2))
    have hτu : τ ∈ Icc 0 u := ⟨(hold.1.trans hτ.1).le, hτ.2⟩
    have hτ' := T.near₀ _ hqζ τ hτu hτq
    obtain ⟨ρ, hρ, hαρ⟩ := intermediate_value_Ioo (T.o_mem.1.trans T.o_mem.2).le hαc hτ'
    have hρI : ρ ∈ Icc T.p₀ T.p₁ := Ioo_subset_Icc_self hρ
    have hoρ : T.o < ρ := (hαm.lt_iff_lt hoI hρI).1 (by rw [hαo, hαρ]; exact hτ.1)
    refine ⟨ρ, ⟨hoρ, (hpI hρI).2⟩, ?_⟩
    change K.A.pos ρ = P.C.map (q ζ)
    rw [hA, ← hτq, ← hαρ]
    exact (hαη ρ hρI).2.symm
  have hsideB : G '' (Complex.ofReal '' (P.e.ray ∩ Icc (-4) 4)) ⊆
      K.B.pos '' Ico K.b T.j := by
    rintro _ ⟨ζ, hζ, rfl⟩
    obtain ⟨τ, hτ, hτq⟩ := hqb (mem_image_of_mem q hζ)
    have hqζ : q ζ ∈ M := by
      obtain ⟨ξ, hξ, rfl⟩ := hζ
      exact hDM _ (hζD ξ (abs_le.2 hξ.2))
    have hτv : τ ∈ Icc 0 v := ⟨hτ.1, (hτ.2.trans (hinc.2.trans hfinv)).le⟩
    have hτ' := T.near₁ _ hqζ τ hτv hτq
    have hcont : ContinuousOn β (Icc T.q₀ T.j) := hβc.mono (Icc_subset_Icc_right hjs)
    obtain ⟨ρ, hρ, hβρ⟩ := intermediate_value_Ioo T.j_mem.1.le hcont
      (show τ ∈ Ioo (β T.q₀) (β T.j) from ⟨hτ', by rw [hβj]; exact hτ.2⟩)
    have hρI : ρ ∈ Icc T.q₀ K.s := ⟨hρ.1.le, hρ.2.le.trans hjs⟩
    refine ⟨ρ, ⟨(T.b_lt.trans hρ.1).le, hρ.2⟩, ?_⟩
    change K.B.pos ρ = P.C.map (q ζ)
    rw [hB, ← hτq, ← hβρ]
    exact (hβη ρ hρI).2.symm
  -- the obstacle
  have hQV : ∀ z ∈ Q, ∃ m ∈ M, P.C.map m = z := fun z hz => by
    obtain ⟨m, hm, h⟩ := hQM hz
    exact ⟨m, interior_subset hm, h⟩
  have hobst : obst44 P.C P.a P.b u R M ∩ Q =
      (K.A.pos '' Icc K.a K.d ∪ K.B.pos '' Icc K.b T.j) ∩ Q := by
    rw [hA, hB]
    apply Subset.antisymm
    · rintro z ⟨⟨m, ⟨hm, hmo⟩, rfl⟩, hzQ⟩
      refine ⟨?_, hzQ⟩
      rcases hmo with ⟨τ, hτ, hτm⟩ | ⟨τ, hτ, hτm⟩
      · have hτ' := T.near₀ _ hm τ hτ hτm
        obtain ⟨ρ, hρ, hαρ⟩ := intermediate_value_Ioo (T.o_mem.1.trans T.o_mem.2).le hαc hτ'
        have hρI : ρ ∈ Icc T.p₀ T.p₁ := Ioo_subset_Icc_self hρ
        refine Or.inl ⟨ρ, hpI hρI, ?_⟩
        rw [← hτm, ← hαρ]
        exact (hαη ρ hρI).2.symm
      · have hτv : τ ∈ Icc 0 v := ⟨hτ.1, hτ.2.trans (hinc.2.trans hfinv).le⟩
        have hτ' := T.near₁ _ hm τ hτv hτm
        have hcont : ContinuousOn β (Icc T.q₀ T.j) := hβc.mono (Icc_subset_Icc_right hjs)
        obtain ⟨ρ, hρ, hβρ⟩ := intermediate_value_Ioc T.j_mem.1.le hcont
          (show τ ∈ Ioc (β T.q₀) (β T.j) from ⟨hτ', by rw [hβj]; exact hτ.2⟩)
        have hρI : ρ ∈ Icc T.q₀ K.s := ⟨hρ.1.le, hρ.2.trans hjs⟩
        refine Or.inr ⟨ρ, ⟨(T.b_lt.trans hρ.1).le, hρ.2⟩, ?_⟩
        rw [← hτm, ← hβρ]
        exact (hβη ρ hρI).2.symm
    · rintro z ⟨hz, hzQ⟩
      refine ⟨?_, hzQ⟩
      obtain ⟨m, hm, hmz⟩ := hQV z hzQ
      have hV' := hV m hm
      rw [hmz] at hV'
      rcases hz with ⟨ρ, hρ, hρz⟩ | ⟨ρ, hρ, hρz⟩
      · have hρI : ρ ∈ Icc T.p₀ T.p₁ := Ioo_subset_Icc_self (hV'.2.2.2.1 ρ hρ hρz)
        have hma : m = P.a.pos (α ρ) :=
          hCi (hMcap hm) (hαη ρ hρI).1 (by rw [hmz, (hαη ρ hρI).2, hρz])
        exact ⟨m, ⟨hm, Or.inl ⟨α ρ, hαpos ρ hρI, hma.symm⟩⟩, hmz⟩
      · have hρq := hV'.2.2.2.2.1 ρ ⟨hρ.1, hρ.2.trans hjs⟩ hρz
        have hρI : ρ ∈ Icc T.q₀ K.s := ⟨hρq.le, hρ.2.trans hjs⟩
        have hmb : m = P.b.pos (β ρ) :=
          hCi (hMcap hm) (hβη ρ hρI).1 (by rw [hmz, (hβη ρ hρI).2, hρz])
        refine ⟨m, ⟨hm, Or.inr ⟨β ρ, ⟨?_, ?_⟩, hmb.symm⟩⟩, hmz⟩
        · exact ((hψ.2.2 _ (T.follow₁ ρ hρI)).1.1).le
        · rw [← hβj]
          exact (hβm.le_iff_le hρI hjI).2 hρ.2
  -- the closed loop
  have hcl := hloop T.j ⟨htj, hjs.trans hsS.le⟩ T.o ⟨huo, how.trans_lt hwd⟩ hηoj.symm
  obtain ⟨hoj, heq, hinjoj, -, -, hdom⟩ := hcl
  set J : Set ℂ := x.1.η '' Icc T.o T.j with hJdef
  have hJ : LQGMetric.JordanMap.IsJordanCurve J :=
    N30_1RayLoops.isJordanCurve_image_loop hoj hηc.continuousOn hinjoj heq
  have hGr : ∀ ξ : ℝ, |ξ| < 4 → G ξ ∈ J := by
    intro ξ hξ
    have hξ4 : ξ ∈ Icc (-4 : ℝ) 4 := abs_le.1 hξ.le
    have hcases : ξ = 0 ∨ ξ ∈ P.e.ray ∨ ξ ∈ P.e.opp.ray := by
      rcases lt_trichotomy ξ 0 with h | h | h
      · rcases P.e with _ | _
        · exact Or.inr (Or.inl (show 0 < (-1 : ℝ) * ξ by linarith))
        · exact Or.inr (Or.inr (show 0 < (-1 : ℝ) * ξ by linarith))
      · exact Or.inl h
      · rcases P.e with _ | _
        · exact Or.inr (Or.inr (show 0 < (1 : ℝ) * ξ by linarith))
        · exact Or.inr (Or.inl (show 0 < (1 : ℝ) * ξ by linarith))
    rcases hcases with h0 | hray | hopp
    · rw [h0, Complex.ofReal_zero, hG0]
      exact ⟨T.j, ⟨hoj.le, le_rfl⟩, rfl⟩
    · obtain ⟨σ, hσ, hσv⟩ := hsideB (mem_image_of_mem _ (mem_image_of_mem _ ⟨hray, hξ4⟩))
      rw [hB] at hσv
      exact ⟨σ, ⟨((how.trans_lt hwd).trans (hdb.trans_le hσ.1)).le, hσ.2.le⟩, hσv⟩
    · obtain ⟨σ, hσ, hσv⟩ := hsideA (mem_image_of_mem _ (mem_image_of_mem _ ⟨hopp, hξ4⟩))
      rw [hA] at hσv
      exact ⟨σ, ⟨hσ.1.le, hσ.2.trans (hdt.le.trans htj)⟩, hσv⟩
  have hGmem : ∀ ζ ∈ halfDisk 4, G ζ ∈ points F.O ∧ G ζ ∉ x.1.η '' Icc K.d K.b := fun ζ hζ =>
    have h := hV _ (hDM ζ (subset_closure hζ))
    ⟨h.1, h.2.2.1⟩
  have hGQ : ∀ ζ ∈ halfDisk 4, G ζ ∈ Q := fun ζ hζ => interior_subset (hqQ (subset_closure hζ))
  have hoffobst : ∀ ζ ∈ halfDisk 4,
      G ζ ∉ x.1.η '' Icc K.a K.d ∪ x.1.η '' Icc K.b T.j := by
    intro ζ hζ h
    have h1 : G ζ ∈ obst44 P.C P.a P.b u R M ∩ Q := by
      rw [hobst, hA, hB]
      exact ⟨h, hGQ ζ hζ⟩
    obtain ⟨m, ⟨hm, hmo⟩, hmz⟩ := h1.1
    have : m = q ζ := hCi (hMcap hm) (hqcap (subset_closure hζ)) hmz
    exact Set.disjoint_left.1 hqdis (mem_image_of_mem q hζ) (this ▸ hmo)
  have hoJ : ∀ ζ ∈ halfDisk 4, G ζ ∉ J := by
    rintro ζ hζ ⟨ρ, hρ, hρz⟩
    rcases le_total ρ K.d with h1 | h1
    · exact hoffobst ζ hζ (Or.inl ⟨ρ, ⟨hau'.le.trans (huo.trans hρ.1), h1⟩, hρz⟩)
    rcases le_total ρ K.b with h2 | h2
    · exact (hGmem ζ hζ).2 ⟨ρ, ⟨h1, h2⟩, hρz⟩
    · exact hoffobst ζ hζ (Or.inr ⟨ρ, ⟨h2, hρ.2⟩, hρz⟩)
  -- the approach to the base of the loop
  have hjl : Icc T.q₀ K.s ∈ 𝓝[<] T.j :=
    mem_of_superset (Ioo_mem_nhdsLT T.j_mem.1)
      fun z hz => ⟨hz.1.le, hz.2.le.trans hjs⟩
  have hβL : Tendsto β (𝓝[<] T.j) (𝓝[<] R.incoming) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← hβj]
      exact (hβc T.j hjI).mono_left (nhdsWithin_le_of_mem hjl)
    · filter_upwards [Ioo_mem_nhdsLT T.j_mem.1] with z hz
      change β z < R.incoming
      rw [← hβj]
      exact hβm ⟨hz.1.le, hz.2.le.trans hjs⟩ hjI hz.2
  have hpastj : ∀ᶠ z in 𝓝[<] T.j, x.1.η z ∉ x.1.η '' Icc K.a K.d := by
    have h1 := (T.nbhd _ (hDM 0 (h24 h0D)))
    have h2 : P.C.map (q 0) = x.1.η T.j := hG0
    rw [h2] at h1
    have h3 := nhdsWithin_le_nhds (s := Iio T.j) ((hηc.tendsto T.j).eventually h1)
    filter_upwards [h3, hβL.eventually hpast, Ioo_mem_nhdsLT T.j_mem.1] with z hz hzp hzq
    rintro ⟨ρ, hρ, hρz⟩
    have hzI : z ∈ Icc T.q₀ K.s := ⟨hzq.1.le, hzq.2.le.trans hjs⟩
    have hρI : ρ ∈ Icc T.p₀ T.p₁ := Ioo_subset_Icc_self (hz.2.2.2.1 ρ hρ hρz)
    have h4 : P.a.pos (α ρ) = P.b.pos (β z) :=
      hCi (hαη ρ hρI).1 (hβη z hzI).1 (by rw [(hαη ρ hρI).2, (hβη z hzI).2, hρz])
    exact hzp ⟨α ρ, hαpos ρ hρI, h4⟩
  have hρJ : ∀ᶠ ρ in 𝓝[<] T.o, ρ ∈ Ioo K.a T.o ∧ x.1.η ρ ∉ J := by
    obtain ⟨l, hl, hls⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hpastj
    have hl' : l < T.j := hl
    have hnot : x.1.η T.o ∉ x.1.η '' Icc t l := by
      rintro ⟨σ, hσ, hσo⟩
      have hjS : T.j ∈ Icc t K.S := ⟨htj, hjs.trans hsS.le⟩
      have hσS : σ ∈ Icc t K.S := ⟨hσ.1, hσ.2.trans (hl'.le.trans hjS.2)⟩
      have := K.inj hσS hjS (hσo.trans hηoj)
      exact absurd (this ▸ hσ.2) (not_le.2 hl')
    have h1 : ∀ᶠ ρ in 𝓝 T.o, x.1.η ρ ∉ x.1.η '' Icc t l :=
      (hηc.tendsto T.o).eventually
        ((isCompact_Icc.image hηc).isClosed.isOpen_compl.mem_nhds hnot)
    have hao : K.a < T.o := hau'.trans_le huo
    filter_upwards [Ioo_mem_nhdsLT hao, nhdsWithin_le_nhds (s := Iio T.o) h1] with ρ hρ hρl
    refine ⟨hρ, ?_⟩
    rintro ⟨σ, hσ, hσρ⟩
    have hρc : ρ ∈ Ico K.c t :=
      ⟨(hac.trans hρ.1).le, hρ.2.trans ((how.trans_lt hwd).trans hdt)⟩
    rcases lt_or_ge σ t with hσt | hσt
    · have hσc : σ ∈ Ico K.c t := ⟨(hcu.le.trans (huo.trans hσ.1)), hσt⟩
      have := hinjc hσc hρc hσρ
      exact absurd (this ▸ hσ.1) (not_le.2 hρ.2)
    rcases le_or_gt σ l with hσl | hσl
    · exact hρl ⟨σ, ⟨hσt, hσl⟩, hσρ⟩
    rcases hσ.2.lt_or_eq with hσj | hσj
    · exact hls ⟨hσl, hσj⟩ ⟨ρ, ⟨hρ.1.le, (hρ.2.trans (how.trans_lt hwd)).le⟩, hσρ.symm⟩
    · have hoc : T.o ∈ Ico K.c t :=
        ⟨hcu.le.trans huo, (how.trans_lt hwd).trans hdt⟩
      have := hinjc hρc hoc (hσρ.symm.trans (by rw [hσj]; exact hηoj.symm))
      exact hρ.2.ne this
  have hout : MapsTo G (halfDisk 4) (InteractingSLE.WangWu.jordanOut J) := by
    refine cap_out_of_cluster hJ hGc hGi hGr hoJ (z := 0) ?_ ?_
    · refine ⟨?_, by simp⟩
      exact closure_mono (show halfDisk 2 ⊆ H from inter_subset_left) h0D
    · rw [hG0, ← hηoj]
      have hfr : ∀ᶠ ρ in 𝓝[<] T.o, x.1.η ρ ∈ InteractingSLE.WangWu.jordanIn J ∧
          x.1.η ρ ∉ G '' halfDisk 4 := by
        filter_upwards [hρJ] with ρ hρ
        have hρj : ρ ≤ T.j := (hρ.1.2.trans hoj).le
        refine ⟨?_, ?_⟩
        · have h1 : x.1.η ρ ∈ Jᶜ := hρ.2
          rw [InteractingSLE.WangWu.compl_eq_jordanIn_union_jordanOut] at h1
          refine h1.resolve_right fun h2 => ?_
          have h3 : pt (x.1.η ρ) ∈ x.1.domain T.j := by
            rw [hdom]
            exact N30_1RayLoops.pt_mem_unboundedComp_of_jordanOut hJ h2
          exact N21_3.unboundedComp_subset _ h3
            (mem_image_of_mem _ (Or.inr ⟨ρ, hρj, rfl⟩))
        · rintro ⟨ζ, hζ, hζρ⟩
          have h1 := hV _ (hDM ζ (subset_closure hζ))
          have hρa : ρ ∈ Icc K.a K.d :=
            ⟨hρ.1.1.le, (hρ.1.2.trans (how.trans_lt hwd)).le⟩
          have hρI : ρ ∈ Icc T.p₀ T.p₁ :=
            Ioo_subset_Icc_self (h1.2.2.2.1 ρ hρa hζρ.symm)
          have h4 : q ζ = P.a.pos (α ρ) :=
            hCi (hqcap (subset_closure hζ)) (hαη ρ hρI).1 (by rw [(hαη ρ hρI).2]; exact hζρ)
          exact Set.disjoint_left.1 hqdis (mem_image_of_mem q hζ)
            (Or.inl ⟨α ρ, hαpos ρ hρI, h4.symm⟩)
      exact Filter.Tendsto.frequently (l₁ := 𝓝[<] T.o) (f := x.1.η)
        ((hηc.tendsto T.o).mono_left nhdsWithin_le_nhds) hfr.frequently
  have hdomG : MapsTo (pt ∘ G) (halfDisk 4) (x.1.domain T.j) := fun z hz => by
    rw [hdom]
    exact N30_1RayLoops.pt_mem_unboundedComp_of_jordanOut hJ (hout hz)
  -- the exit of the true strand
  have hjS : T.j ≤ K.S := hjs.trans hsS.le
  have hclos : MapsTo x.1.η (Icc T.j K.S) (closure (InteractingSLE.WangWu.jordanOut J)) := by
    intro w hw
    have h1 : pt (x.1.η w) ∈ closure (x.1.domain T.j) :=
      N28_1NextExterior.tip_in_old_closure hg hw.1
    have h2 := OnePoint.isOpenMap_coe.preimage_closure_subset_closure_preimage h1
    refine closure_mono (fun z hz => ?_) h2
    have h3 : pt z ∈ unboundedComp J := by rw [← hdom]; exact hz
    have h4 : z ∈ Jᶜ := fun h => N21_3.unboundedComp_subset J h3 (mem_image_of_mem _ h)
    rw [InteractingSLE.WangWu.compl_eq_jordanIn_union_jordanOut] at h4
    refine h4.resolve_left fun h => ?_
    exact Set.disjoint_left.1 (N28_1NextExterior.exterior_avoids_inside_closure hJ) h3
      (mem_image_of_mem _ (subset_closure h))
  have hstart : x.1.η T.j ∈ G '' (closure H ∩ Metric.ball 0 1) := by
    refine ⟨0, ⟨?_, by simp⟩, hG0⟩
    exact closure_mono (show halfDisk 2 ⊆ H from inter_subset_left) h0D
  have hfar : x.1.η K.S ∉ G '' (closure H ∩ Metric.closedBall 0 1) := by
    rintro ⟨ζ, ⟨hζc, hζ1⟩, hζS⟩
    have hζ4 : ζ ∈ closure (halfDisk 4) :=
      h24 (hcapD ζ hζc (mem_closedBall_zero_iff.1 hζ1))
    exact (hV _ (hDM ζ hζ4)).2.2.2.2.2 hζS
  obtain ⟨n, hn, hstay, hexit⟩ := cap_exit hJ hGc hGi hGr (by norm_num : (1 : ℝ) < 4) hout
    (β := x.1.η) hjS hηc.continuousOn hclos hstart hfar
  have hsn : K.s < n := by
    refine lt_of_not_ge fun hns => ?_
    have hnI : n ∈ Icc T.q₀ K.s := ⟨(T.j_mem.1.trans hn.1).le, hns⟩
    have hsI : K.s ∈ Icc T.q₀ K.s := ⟨T.q_lt.le, le_rfl⟩
    have hβn : β n ∈ Ico R.incoming R.finish := by
      refine ⟨?_, ?_⟩
      · rw [← hβj]
        exact (hβm.le_iff_le hjI hnI).2 hn.1.le
      · exact ((hβm.le_iff_le hnI hsI).2 hns).trans_lt hcov.2.1.2
    obtain ⟨ζ, ⟨hζc, hζ1⟩, hζf⟩ := hball _ hβn
    obtain ⟨ξ, ⟨hξc, hξ1⟩, hξn⟩ := hexit
    have hζ1' : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ1
    have hξ1' : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.1 hξ1
    have hζ2 := hcapD ζ hζc hζ1'.le
    have hξ2 := hcapD ξ hξc hξ1'.le
    have h1 : G ζ = G ξ := by
      rw [hξn, hGR hζ2, Function.comp_apply, hζf]
      exact (hβη n hnI).2
    have := hGi (h24 hζ2) (h24 hξ2) h1
    rw [this, hξ1'] at hζ1'
    exact lt_irrefl _ hζ1'
  have htail : ∀ z ∈ Ico T.j n, K.B.pos z ∈
      (pushChart P.C R κ).f '' (closure H ∩ Metric.ball 0 1) := by
    intro z hz
    obtain ⟨ζ, ⟨hζc, hζ1⟩, hζz⟩ := hstay z hz
    refine ⟨ζ, ⟨hζc, hζ1⟩, ?_⟩
    change P.C.map (R.chart.f ζ) = K.B.pos z
    rw [hB, ← hζz, hGR (hcapD ζ hζc (mem_ball_zero_iff.1 hζ1).le)]
    rfl
  have hex : K.B.pos n ∈ (pushChart P.C R κ).f '' (closure H ∩ circle) := by
    obtain ⟨ξ, ⟨hξc, hξ1⟩, hξn⟩ := hexit
    refine ⟨ξ, ⟨hξc, hξ1⟩, ?_⟩
    change P.C.map (R.chart.f ξ) = K.B.pos n
    rw [hB, ← hξn, hGR (hcapD ξ hξc (mem_sphere_zero_iff_norm.1 hξ1).le)]
    rfl
  have hnS : n < K.S := hn.2
  have hcovers : (⟨pushChart P.C R κ, pushArg P.C R κ, T.o, T.j, n⟩ : RecordCap).covers
      K.A K.B K.w K.s := by
    refine ⟨how, ⟨hjs, hsn⟩, K.meet hx, ?_⟩
    obtain ⟨ζ, hζ, hζf⟩ := hcov.2.2.2
    refine ⟨ζ, hζ, ?_⟩
    change P.C.map (R.chart.f ζ) = K.A.pos K.w
    rw [hζf, hA]
    exact (hαη K.w hwI).2
  have hpast' : ∀ᶠ z in 𝓝[<] T.j, K.B.pos z ∉ K.A.pos '' Icc K.a K.d := by
    rw [hA, hB]
    exact hpastj
  refine ⟨⟨pushChart P.C R κ, pushArg P.C R κ, T.o, T.j, n⟩, κ, ?_, hobst, ?_,
    fun z _ => rfl, fun z _ => rfl, hoff⟩
  swap
  · change P.C.map (P.b.pos R.incoming) = K.B.pos T.j
    rw [← hR0b]
    exact hf0B
  refine ⟨⟨⟨huo, how.trans_lt hwd⟩, ⟨htj, hjs⟩, hnS, hcovers, hpast', rfl, hwl,
    ⟨x', y', hre, hang'⟩, htail, hex⟩, hQbox, ?_, hGc, hGi, hGd, hqQ, hdomG, hGR, hsideA,
    hsideB⟩
  intro z hz
  obtain ⟨m, hm, hmz⟩ := hQV z hz
  have hV' := hV m hm
  rw [hmz] at hV'
  exact ⟨hV'.1, by rw [Metric.mem_ball, hA]; exact hV'.2.1⟩

section

variable {p : Seed} (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q) {F : Frame}
  (hv : F.valid p) {τ : PlaneRay → ℝ} (hτ : RecordStop p.rayLaw PlaneRay.past τ)

include hp hk hc hv hτ

/-- A small helper record pushes forward. -/
theorem push_cap : ∀ᵐ x ∂entrance p, ∀ y, F.Regular p y →
    ∀ (K : ContactData F p x y (τ x.1)) (f : Fld F.V) (P : HelperPacket K f),
      P.e.sign * P.g.height p.q = p.r →
      ∀ u > P.s, ∀ v > P.t', P.a.gateArc u → P.b.gateArc v →
      ∀ r > 0, ∃ r' > 0, ∀ R M Q q, capData P.C P.e P.a P.b P.s P.t' u v r' R M Q q →
        ∃ R' κ, Pushed P u r R M Q q R' κ := by
  filter_upwards [plane_reg hp hk, plane_generated hp, contact_exterior hp hk] with x hx hg hloop
    y _ K f P _ u hu v hv' hau hbv r hr
  exact push_cap_det ⟨hp.1, hk⟩ hx hg K P (hloop F y _ K) hu hv' hau hbv hr

end

end IGBlueprint.Lib.N28_2
