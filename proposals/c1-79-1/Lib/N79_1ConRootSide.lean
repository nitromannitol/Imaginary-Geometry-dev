import IGBlueprint.Lib.N79_1ConMeetJoin
import IGBlueprint.Lib.N79_1ConMeetSide

/-! ## `RootSide` from the planar step: the edge line and the line 2 of a cut start on the same side of the contact -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N62_4ChartLaw
open IGBlueprint AnnularCut IGBlueprint.Lib IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1
  IGBlueprint.Root79Tail IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N62_7Fin
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open QuantumZipper InteractingSLE
open scoped NNReal ENNReal Real Classical

lemma curve_part (c : Curve) (u w : ℝ) (huw : u ≤ w) :
    (c.part u w).trace = c.run '' Icc u w ∧ (c.part u w).run 0 = c.run u ∧ (c.part u w).finish = c.run w := by
  set Gf : ℝ → Sph := fun s => c.run (u + (w - u) * s) with hG
  have Gc : ContinuousOn Gf (Icc (0:ℝ) 1) :=
    ((run_cont_c c).comp (by fun_prop : Continuous fun s : ℝ => u + (w - u) * s)).continuousOn
  obtain ⟨κ, hκ⟩ := exists_clocked Gc
  have im : (fun s : ℝ => u + (w - u) * s) '' Icc (0:ℝ) 1 = Icc u w := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have h1 := mul_nonneg (sub_nonneg.2 huw) hx.1
      have h2 := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.2 huw)
      exact ⟨by linarith, by linarith⟩
    · have := intermediate_value_Icc (f := fun s : ℝ => u + (w - u) * s) (zero_le_one (α := ℝ))
        (by fun_prop : Continuous fun s : ℝ => u + (w - u) * s).continuousOn
      simpa using this
  refine ⟨?_, ?_, ?_⟩
  · show (Curve.ofFun Gf).trace = _
    rw [hκ.trace, ← im, image_image]
  · have h0 := hκ.run 0 ⟨le_rfl, zero_le_one⟩
    rw [hκ.toClk.zero] at h0
    show (Curve.ofFun Gf).run 0 = _
    rw [h0]; simp [hG]
  · show (Curve.ofFun Gf).finish = _
    rw [hκ.finish]; simp [hG]

/-- A usual path, moved to `-y` and stopped on leaving the half disc. -/
lemma exit_facts {a : Stage} (hg : a.generated) (hl : a.life = ⊤) (hs : a.path.Simple) {y c ε : ℝ}
    (hx : |(-y) + c| < ε) (R : Curve)
    (hR : R = (a.path.map (translate ((-y : ℝ) : ℂ))).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε})ᶜ) :
    R.Simple ∧ (∀ u ∈ Icc (0:ℝ) 1, ∃ ζ : ℂ, R.run u = pt ζ ∧ 0 ≤ ζ.im) ∧ R.run 0 = pt ((-y : ℝ) : ℂ) ∧
      (∀ u ∈ Icc (0:ℝ) 1, u < 1 → ‖value (R.run u) + c‖ < ε) ∧ ε ≤ ‖value (R.run 1) + c‖ := by
  have I0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have fc : ContinuousOn a.fromTime (Icc (0:ℝ) 1) :=
    IGBlueprint.Lib.PathMeasurable.fromTime_continuousOn_good (IGBlueprint.Lib.PathMeasurable.good_of_generated hg)
  obtain ⟨κa, ka⟩ := exists_clocked fc
  have A0 : a.path.run 0 = pt 0 := by
    have h : a.path.start = a.fromTime 0 := ka.start
    have e : a.fromTime 0 = pt (a.η 0) := by simp [Stage.fromTime]
    have z : a.η 0 = 0 := hg.1.1
    rw [z] at e
    exact h.trans e
  have A1 : a.path.run 1 = pole := by
    have h : a.path.finish = a.fromTime 1 := ka.finish
    have e : a.fromTime 1 = pole := by simp [Stage.fromTime, Stage.endPoint, hl]
    exact h.trans e
  have pts : ∀ s ∈ Icc (0:ℝ) 1, a.path.run s = pole ∨ ∃ z : ℂ, a.path.run s = pt z ∧ 0 ≤ z.im := by
    intro s hs'
    have m : a.path.run s ∈ (Curve.ofFun a.fromTime).trace := mem_image_of_mem _ hs'
    rw [ka.trace] at m
    obtain ⟨u, -, e⟩ := m
    rw [← e]
    unfold Stage.fromTime
    split
    · exact Or.inr ⟨_, rfl, hg.2.1 _ (by rw [hl]; exact le_top)⟩
    · exact Or.inl (by simp [Stage.endPoint, hl])
  set f : Sph → Sph := translate ((-y : ℝ) : ℂ) with hf
  have fpt : ∀ z : ℂ, f (pt z) = pt (z + ((-y : ℝ) : ℂ)) := fun z => rfl
  have fpole : f pole = pole := rfl
  have tc : Continuous f := by
    have e : f = (Homeomorph.addRight ((-y : ℝ) : ℂ)).onePointCongr := by
      funext x
      induction x using OnePoint.rec <;> rfl
    rw [e]
    exact Homeomorph.continuous _
  have fi : Function.Injective f := by
    intro u v e
    induction u using OnePoint.rec with
    | infty => induction v using OnePoint.rec with
      | infty => rfl
      | coe w => exact absurd e.symm (OnePoint.coe_ne_infty _)
    | coe z => induction v using OnePoint.rec with
      | infty => exact absurd e (OnePoint.coe_ne_infty _)
      | coe w =>
        have : z + ((-y : ℝ) : ℂ) = w + ((-y : ℝ) : ℂ) := OnePoint.coe_injective e
        rw [add_right_cancel this]
  set B : Curve := a.path.map f with hB
  have Bc : ContinuousOn (fun s => f (a.path.run s)) (Icc (0:ℝ) 1) := (tc.comp (run_cont_c a.path)).continuousOn
  obtain ⟨κb, kb⟩ := exists_clocked Bc
  have Bs : B.Simple := kb.simple (fi.comp_injOn hs)
  have B1 : B.run 1 = pole := by
    have h : B.finish = f (a.path.run 1) := kb.finish
    rw [A1, fpole] at h
    exact h
  have B0 : B.run 0 = pt ((-y : ℝ) : ℂ) := by
    have h : B.start = f (a.path.run 0) := kb.start
    rw [A0, fpt, zero_add] at h
    exact h
  have Bpts : ∀ x ∈ Icc (0:ℝ) 1, B.run x = pole ∨ ∃ z : ℂ, B.run x = pt z ∧ 0 ≤ z.im := by
    intro x hx'
    have m : B.run x ∈ (Curve.ofFun fun s => f (a.path.run s)).trace := mem_image_of_mem _ hx'
    rw [kb.trace] at m
    obtain ⟨u, hu, e⟩ := m
    rw [← e]
    show f (a.path.run u) = pole ∨ ∃ z : ℂ, f (a.path.run u) = pt z ∧ 0 ≤ z.im
    rcases pts u hu with h | ⟨z, h, hz⟩
    · exact Or.inl (by rw [h, fpole])
    · exact Or.inr ⟨_, by rw [h, fpt], by simpa using hz⟩
  set S : Set Sph := pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε} with hS
  set D : Set Sph := pt '' ball (-(c:ℂ)) ε with hD
  have Do : IsOpen D := OnePoint.isOpen_image_coe.2 isOpen_ball
  have nrm : ∀ z : ℂ, z ∈ ball (-(c:ℂ)) ε ↔ ‖z + c‖ < ε := fun z => by
    rw [mem_ball, dist_eq_norm, sub_neg_eq_add]
  have same : ∀ x ∈ Icc (0:ℝ) 1, (B.run x ∈ Sᶜ ↔ B.run x ∈ Dᶜ) := by
    intro x hx'
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨z, hz, e⟩
      exact ⟨z, (nrm z).2 hz.2, e⟩
    · rintro ⟨z, hz, e⟩
      rcases Bpts x hx' with h | ⟨z', h, hz'⟩
      · exact absurd (e.trans h) (OnePoint.coe_ne_infty _)
      · have : z = z' := OnePoint.coe_injective (e.trans h)
        exact ⟨z, ⟨this ▸ hz', (nrm z).1 hz⟩, e⟩
  have ft : B.firstTime Sᶜ = B.firstTime Dᶜ := by
    unfold Curve.firstTime
    congr 2
    ext x
    exact ⟨fun h => ⟨h.1, (same x h.1).1 h.2⟩, fun h => ⟨h.1, (same x h.1).2 h.2⟩⟩
  set τ : ℝ := B.firstTime Dᶜ with hτ
  have le_of : ∀ x ∈ Icc (0:ℝ) 1, B.run x ∈ Dᶜ → τ ≤ x := fun x hx' h => by
    refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨hx', h⟩)
    rintro z (rfl | hz)
    exacts [zero_le_one, hz.1.1]
  have lt1 : τ < 1 := by
    set K : Set Sph := pt '' closedBall (-(c:ℂ)) ε with hK
    have Kc : IsClosed K := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    have DK : D ⊆ K := image_mono ball_subset_closedBall
    have m : B.run ⁻¹' Kᶜ ∈ 𝓝 (1:ℝ) := by
      refine (run_cont_c B).continuousAt.preimage_mem_nhds (Kc.isOpen_compl.mem_nhds ?_)
      rw [B1]
      rintro ⟨z, -, e⟩
      exact OnePoint.coe_ne_infty _ e
    have : ∀ᶠ x in 𝓝[<] (1:ℝ), x ∈ Ioo (0:ℝ) 1 ∧ B.run x ∈ Kᶜ := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one, nhdsWithin_le_nhds m] with x h1 h2
      exact ⟨h1, h2⟩
    obtain ⟨x, h1, h2⟩ := this.exists
    exact (le_of x (Ioo_subset_Icc_self h1) fun h => h2 (DK h)).trans_lt h1.2
  obtain ⟨τI, τD⟩ := IGBlueprint.Lib.N6_3MeetEvent.run_firstTime_mem (c := B) Do.isClosed_compl lt1
  have B0D : B.run 0 ∈ D := by
    rw [B0]
    exact ⟨_, (nrm _).2 (by rwa [← ofReal_add, norm_real, Real.norm_eq_abs]), rfl⟩
  have τ0 : 0 < τ := τI.1.lt_of_ne fun e => by
    rw [← e] at τD
    exact τD B0D
  have before : ∀ x ∈ Icc (0:ℝ) 1, x < τ → B.run x ∈ D := fun x hx' h => by
    by_contra n
    exact h.not_ge (le_of x hx' n)
  have RB : R = B.part 0 τ := by
    rw [hR]
    show B.through Sᶜ = _
    unfold Curve.through
    rw [ft]
  set Fr : ℝ → Sph := fun s => B.run (0 + (τ - 0) * s) with hFr
  have RF : R = Curve.ofFun Fr := RB
  have Frc : ContinuousOn Fr (Icc (0:ℝ) 1) :=
    ((run_cont_c B).comp (by fun_prop : Continuous fun s : ℝ => 0 + (τ - 0) * s)).continuousOn
  obtain ⟨κ, kr⟩ := exists_clocked Frc
  have par : ∀ w ∈ Icc (0:ℝ) 1, 0 + (τ - 0) * w ∈ Icc (0:ℝ) 1 ∧ 0 + (τ - 0) * w ≤ τ := by
    intro w hw
    have h1 := mul_nonneg τ0.le hw.1
    have h2 := mul_le_mul_of_nonneg_left hw.2 τ0.le
    exact ⟨⟨by linarith, by linarith [τI.2]⟩, by linarith⟩
  have Rs : R.Simple := by
    rw [RF]
    refine kr.simple fun u hu v hv e => ?_
    have := Bs (par u hu).1 (par v hv).1 e
    exact mul_left_cancel₀ τ0.ne' (by linarith)
  have rep : ∀ u ∈ Icc (0:ℝ) 1, ∃ w ∈ Icc (0:ℝ) 1, κ w = u ∧ R.run u = B.run (0 + (τ - 0) * w) := by
    intro u hu
    obtain ⟨w, hw, e⟩ := kr.surj hu
    refine ⟨w, hw, e, ?_⟩
    rw [RF, ← e, kr.run w hw]
  have fin : ∀ w ∈ Icc (0:ℝ) 1, ∃ z : ℂ, B.run (0 + (τ - 0) * w) = pt z ∧ 0 ≤ z.im := by
    intro w hw
    rcases Bpts _ (par w hw).1 with h | h
    swap
    · exact h
    have := Bs (par w hw).1 I1 (h.trans B1.symm)
    exact absurd ((par w hw).2.trans_lt lt1) (by rw [this]; exact lt_irrefl _)
  refine ⟨Rs, fun u hu => ?_, ?_, fun u hu u1 => ?_, ?_⟩
  · obtain ⟨w, hw, -, e⟩ := rep u hu
    rw [e]
    exact fin w hw
  · obtain ⟨w, hw, -, -⟩ := rep 0 I0
    have h : (Curve.ofFun Fr).start = Fr 0 := kr.start
    rw [← RF] at h
    have e : Fr 0 = B.run 0 := by simp [hFr]
    exact h.trans (e.trans B0)
  · obtain ⟨w, hw, e1, e⟩ := rep u hu
    have w1 : w < 1 := hw.2.lt_of_ne fun h => by
      rw [h, kr.toClk.one] at e1
      exact u1.ne e1.symm
    have lt : 0 + (τ - 0) * w < τ := by
      have := mul_lt_mul_of_pos_left w1 τ0
      linarith
    obtain ⟨z, hz, ez⟩ := before _ (par w hw).1 lt
    rw [e, ← ez]
    exact (nrm z).1 hz
  · have h : (Curve.ofFun Fr).finish = Fr 1 := kr.finish
    rw [← RF] at h
    have e : Fr 1 = B.run τ := by simp [hFr]
    have h' : R.run 1 = B.run τ := h.trans e
    obtain ⟨z, hz, -⟩ := fin 1 I1
    have e1 : 0 + (τ - 0) * 1 = τ := by ring
    rw [e1] at hz
    rw [h', hz]
    show ε ≤ ‖z + c‖
    refine not_lt.1 fun n => τD ?_
    rw [← hτ, hz]
    exact ⟨z, (nrm z).2 n, rfl⟩

theorem rootSide (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) : RootSide p := by
  intro J hm hsep
  obtain ⟨-, lev, -, nest, -, -⟩ := hL J hm hsep
  have hq0 : (0:ℝ) < p.q := hp.1.1
  have mJ : 0 < J.modulus := hm.2.2.2.1
  have levs : ∀ᵐ h ∂J.gaussian p, ∀ n : ℕ, 1/((n:ℝ)+1) < J.modulus → ∃ A, J.lineBefore p h true A ∧
      (∃ w, A.finish = pt w ∧ w.re = J.modulus - 1/((n:ℝ)+1)) ∧
      A.firstTime (pt '' {z : ℂ | z.re = J.modulus - 1/((n:ℝ)+1)}) = 1 := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : 1/((n:ℝ)+1) < J.modulus
    · filter_upwards [lev true n hn] with h hh _
      exact hh
    · exact ae_of_all _ fun h c => absurd c hn
  have nice := edgeNice_ae p hp J hm (C := univ) MeasurableSet.univ (fun u _ => ae_of_all _ fun z => mem_univ _)
  filter_upwards [levs, nest, nice] with h hlev hnest hnice
  intro A hA c ε y hok off a t b ha hat htb hb hsub hbase
  have I0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨(ha.trans hat).le, (htb.trans hb).le⟩
  -- depth along a line 2
  have dep : ∀ K : Curve, J.lineBefore p h true K → ∀ s ∈ Icc (0:ℝ) 1,
      0 ≤ (value (K.run s)).re ∧ (value (K.run s)).re < J.modulus ∧ pt (value (K.run s)) = K.run s := by
    intro K hK s hs
    rcases hK.2.2.2.1 (mem_image_of_mem K.run hs) with ⟨v, hv, e⟩ | ⟨v, hv, e⟩ <;>
      (have wv : value (K.run s) = v := by rw [← e]; rfl) <;> rw [wv]
    · exact ⟨hv.1.le, hv.2, e⟩
    · have v0 : v.re = 0 := hv
      exact ⟨v0.ge, v0 ▸ mJ, e⟩
  have vc : ∀ K : Curve, J.lineBefore p h true K → ContinuousOn (fun s => value (K.run s)) (Icc (0:ℝ) 1) := by
    intro K hK
    exact (cont_value univ).comp (IGBlueprint.Root79Back.crun K) fun s hs =>
      ⟨_, mem_univ _, (dep K hK s hs).2.2⟩
  obtain ⟨sm, hsm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one (α := ℝ)))
    (continuous_re.comp_continuousOn (vc A hA))
  set Dm : ℝ := (value (A.run sm)).re with hDm
  have le_Dm : ∀ s ∈ Icc (0:ℝ) 1, (value (A.run s)).re ≤ Dm := fun s hs => hmax hs
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (dep A hA sm hsm).2.1)
  have Dm0 : 0 ≤ Dm := (dep A hA sm hsm).1
  obtain ⟨An, hAn, ⟨w, hw, hwre⟩, -⟩ := hlev n (by rw [← hDm] at hn; linarith)
  rw [← hDm] at hn
  have pre : A.Prefix An := by
    rcases hnest true A An hA hAn with h1 | ⟨τ, hτ, e⟩
    · exact h1
    exfalso
    have f : An.finish = A.run τ := by rw [← e]; exact (curve_part A 0 τ hτ.1).2.2
    have : (value (A.run τ)).re = w.re := by
      rw [← f, hw]
      rfl
    have := le_Dm τ hτ
    linarith
  obtain ⟨τ, hτ, eA⟩ := pre
  obtain ⟨tr, r0, fn⟩ := curve_part An 0 τ hτ.1
  rw [eA] at tr r0 fn
  have τ0 : 0 < τ := hτ.1.lt_of_ne fun e => by
    have : A.run 1 = A.run 0 := by
      have f : A.run 1 = An.run τ := fn
      rw [f, r0, ← e]
    exact one_ne_zero (hA.1 I1 I0 this)
  obtain ⟨σ, σc, σm, σt, σe, σ0, σ1⟩ := arc_mono hAn.1 (f := A.run) zero_lt_one
    (IGBlueprint.Root79Back.crun A) hA.1 (fun x hx => by
      have : A.run x ∈ A.trace := mem_image_of_mem _ hx
      rw [tr] at this
      exact image_mono (Icc_subset_Icc le_rfl hτ.2) this)
    I0 hτ τ0.le r0 fn
  -- the edge line
  set Le := J.edgeLine p true c ε y h with hLe
  obtain ⟨Ls, -, Lsmp⟩ := hnice c ε y hok
  obtain ⟨m, -, mm, mt, me⟩ := sub_mono hA.1 Ls ha.le (hat.trans htb) hb.le hsub
  have hε' : (0:ℝ) < ε := by exact_mod_cast hok.1
  have legal := legal_of_off p J hq0 (c := c) (ε := ε) (y := y) hε' off hok.2.2.2.2
  obtain ⟨sta, stg, sa, -⟩ := Lsmp legal
  set a' := σ a with ha'
  set b' := σ b with hb'
  set t' := σ t with ht'
  have aI : a ∈ Icc (0:ℝ) 1 := ⟨ha.le, (hat.trans (htb.trans hb)).le⟩
  have bI : b ∈ Icc (0:ℝ) 1 := ⟨(ha.trans (hat.trans htb)).le, hb.le⟩
  have at' : a' < t' := σm aI htI hat
  have tb' : t' < b' := σm htI bI htb
  have a'0 : 0 ≤ a' := (σt aI).1
  have b'1 : b' < 1 := by
    have : b' < τ := σ1 ▸ σm bI I1 hb
    exact this.trans_le hτ.2
  have t'1 : t' < 1 := tb'.trans b'1
  have back : ∀ u w : ℝ, u ∈ Icc (0:ℝ) 1 → w ∈ Icc (0:ℝ) 1 → u ≤ w → ∀ x ∈ Icc (σ u) (σ w),
      ∃ z ∈ Icc u w, σ z = x := fun u w hu hw huw x hx =>
    intermediate_value_Icc huw (σc.mono (Icc_subset_Icc hu.1 hw.2)) hx
  have ab : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc aI.1 bI.2
  have iab_a : a ∈ Icc a b := ⟨le_rfl, (hat.trans htb).le⟩
  have iab_b : b ∈ Icc a b := ⟨(hat.trans htb).le, le_rfl⟩
  have ab' : Icc a' b' ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc a'0 b'1.le
  obtain ⟨φ, φc, φm, φt, φe, -, -⟩ := arc_mono Ls (f := An.run) (at'.trans tb')
    ((IGBlueprint.Root79Back.crun An).mono ab') (hAn.1.mono ab') (fun x hx => by
      obtain ⟨z, hz, e⟩ := back a b aI bI (hat.trans htb).le x hx
      rw [← e, σe z (ab hz), ← me z hz]
      exact mem_image_of_mem _ (mt hz))
    (mt iab_a) (mt iab_b) (mm iab_a iab_b (hat.trans htb)).le
    (by rw [ha', σe a aI, me a iab_a]) (by rw [hb', σe b bI, me b iab_b])
  -- the raw line
  set R := J.rawLine p true c ε y h with hR
  have hx : |(-y) + (c:ℝ)| < ε := by
    rw [show (-y) + (c:ℝ) = -(y - c) by ring, abs_neg]
    exact hok.2.2.1
  obtain ⟨Rs, Rpt, R0, Rin, Rout⟩ := exit_facts sa.usual.gen sa.usual.top sa.usual.simple hx R sa.line
  have eLe : Le = Curve.ofFun (fun s => pt (-Complex.I*value (R.run s))) := rfl
  have Fc : ContinuousOn (fun s => pt (-Complex.I*value (R.run s))) (Icc (0:ℝ) 1) := by
    refine OnePoint.continuous_coe.comp_continuousOn (continuousOn_const.mul ?_)
    refine (cont_value univ).comp (IGBlueprint.Root79Back.crun R) fun s hs => ?_
    obtain ⟨z, hz, -⟩ := Rpt s hs
    exact ⟨z, mem_univ _, hz.symm⟩
  obtain ⟨κ, kR⟩ := exists_clocked Fc
  set E : ℝ → ℂ := fun s => Complex.I * value (Le.run s) with hE
  have rep : ∀ s ∈ Icc (0:ℝ) 1, ∃ u ∈ Icc (0:ℝ) 1, κ u = s ∧ Le.run s = pt (-Complex.I*value (R.run u)) ∧
      E s = value (R.run u) := by
    intro s hs
    obtain ⟨u, hu, e⟩ := kR.surj hs
    have e1 : Le.run s = pt (-Complex.I*value (R.run u)) := by rw [eLe, ← e, kR.run u hu]
    refine ⟨u, hu, e, e1, ?_⟩
    show Complex.I * value (Le.run s) = _
    rw [e1]
    show Complex.I * (-Complex.I*value (R.run u)) = _
    rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  have at_clock : ∀ u ∈ Icc (0:ℝ) 1, E (κ u) = value (R.run u) := by
    intro u hu
    obtain ⟨u', hu', e, -, e'⟩ := rep (κ u) (kR.maps hu)
    have e1 : Le.run (κ u) = pt (-Complex.I*value (R.run u)) := by rw [eLe, kR.run u hu]
    show Complex.I * value (Le.run (κ u)) = _
    rw [e1]
    show Complex.I * (-Complex.I*value (R.run u)) = _
    rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  have Lefin : ∀ s ∈ Icc (0:ℝ) 1, pt (value (Le.run s)) = Le.run s := by
    intro s hs
    obtain ⟨u, -, -, e, -⟩ := rep s hs
    rw [e]; rfl
  have EC : ContinuousOn E (Icc (0:ℝ) 1) :=
    continuousOn_const.mul ((cont_value univ).comp (IGBlueprint.Root79Back.crun Le) fun s hs =>
      ⟨_, mem_univ _, Lefin s hs⟩)
  have Ei : InjOn E (Icc (0:ℝ) 1) := by
    intro u hu v hv e
    have e' : value (Le.run u) = value (Le.run v) := mul_left_cancel₀ I_ne_zero e
    exact Ls hu hv ((Lefin u hu).symm.trans ((congrArg pt e').trans (Lefin v hv)))
  have Eim : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ (E s).im := by
    intro s hs
    obtain ⟨u, hu, -, -, e⟩ := rep s hs
    obtain ⟨z, hz, zim⟩ := Rpt u hu
    rw [e, hz]
    exact zim
  -- the long line 2
  set L : ℝ → ℂ := fun s => Complex.I * value (An.run s) with hLd
  have LC : ContinuousOn L (Icc (0:ℝ) 1) := continuousOn_const.mul (vc An hAn)
  have Li : InjOn L (Icc (0:ℝ) 1) := by
    intro u hu v hv e
    have e' : value (An.run u) = value (An.run v) := mul_left_cancel₀ I_ne_zero e
    exact hAn.1 hu hv (by rw [← (dep An hAn u hu).2.2, ← (dep An hAn v hv).2.2, e'])
  have Lim : ∀ s : ℝ, (L s).im = (value (An.run s)).re := fun s => by simp [hLd]
  set ht : ℝ := (value (A.run t)).im with hht
  have hz0 : value (A.run t) = (ht:ℂ)*Complex.I := by
    obtain ⟨z, hz, e⟩ := hbase
    have e' : value (A.run t) = z := by rw [← e]; rfl
    refine Complex.ext ?_ ?_
    · rw [e', show z.re = 0 from hz]; simp
    · simp [hht]
  have t'I : t' ∈ Icc a' b' := ⟨at'.le, tb'.le⟩
  have hv : L 0 = ((-J.force : ℝ) : ℂ) := by
    have s0 : An.run 0 = pt ((J.force:ℂ)*Complex.I) := hAn.2.1
    show Complex.I * value (An.run 0) = _
    rw [s0]
    show Complex.I * ((J.force:ℂ)*Complex.I) = _
    rw [mul_comm (J.force:ℂ), ← mul_assoc, I_mul_I]
    push_cast; ring
  have hLx : L t' = ((-ht : ℝ) : ℂ) := by
    show Complex.I * value (An.run t') = _
    rw [ht', σe t htI, hz0, mul_comm (ht:ℂ), ← mul_assoc, I_mul_I]
    push_cast; ring
  have hy : E 0 = ((-y : ℝ) : ℂ) := by
    have h0 := at_clock 0 I0
    rw [kR.toClk.zero] at h0
    rw [h0, R0]
    rfl
  have EL : ∀ s ∈ Icc a' b', E (φ s) = L s := fun s hs => by
    exact congrArg (fun z => Complex.I * value z) (φe s hs)
  have ia' : a' ∈ Icc a' b' := ⟨le_rfl, (at'.trans tb').le⟩
  have ib' : b' ∈ Icc a' b' := ⟨(at'.trans tb').le, le_rfl⟩
  have q0q : φ a' < φ t' := φm ia' t'I at'
  have q1 : φ t' < 1 := (φm t'I ib' tb').trans_le (φt ib').2
  have key := IGBlueprint.Lib.N79_1Side.same_side (E := E) (L := L) EC LC Ei Li Eim
    (fun s hs => (Lim s).symm ▸ (dep An hAn s hs).1) hy hv (q0 := φ a') (q := φ t') (t0 := a') (t := t')
    (x := -ht) (φt ia').1 q0q q1 a'0 at' t'1 (by rw [EL t' t'I, hLx]) hLx (φ := φ)
    (φc.mono (Icc_subset_Icc le_rfl tb'.le))
    (fun s hs => ⟨φm.monotoneOn ia' ⟨hs.1, hs.2.trans tb'.le⟩ hs.1,
      φm.monotoneOn ⟨hs.1, hs.2.trans tb'.le⟩ t'I hs.2⟩) rfl rfl
    (fun s hs => (EL s ⟨hs.1, hs.2.trans tb'.le⟩).symm) (fun δ δ0 => by
      have t'I1 : t' ∈ Icc (0:ℝ) 1 := ab' t'I
      have c1 : ∀ᶠ s in 𝓝[Icc (0:ℝ) 1] t', ‖L s - L t'‖ < δ := by
        have := (LC t' t'I1).eventually (Metric.ball_mem_nhds (L t') δ0)
        filter_upwards [this] with s hs
        rwa [← dist_eq_norm]
      have c2 : ∀ᶠ s in 𝓝[>] t', ‖L s - L t'‖ < δ := by
        have le : 𝓝[>] t' ≤ 𝓝[Icc (0:ℝ) 1] t' := by
          rw [← nhdsWithin_Ioo_eq_nhdsGT t'1]
          exact nhdsWithin_mono _ fun z hz => ⟨t'I1.1.trans hz.1.le, hz.2.le⟩
        exact c1.filter_mono le
      have c3 : ∀ᶠ s in 𝓝[>] t', s ∈ Ioo t' b' := Ioo_mem_nhdsGT tb'
      obtain ⟨s, h1, h2⟩ := (c2.and c3).exists
      have si : s ∈ Icc a' b' := ⟨(at'.trans h2.1).le, h2.2.le⟩
      refine ⟨φ s, ⟨φm t'I si h2.1, (φt si).2⟩, s, ⟨h2.1, h2.2.le.trans b'1.le⟩, EL s si, ?_⟩
      rw [EL s si, ← hLx]
      exact h1)
    (c := -((c:ℝ):ℂ)) (R := ε) (fun s hs => by
      have sI : s ∈ Icc (0:ℝ) 1 := ⟨hs.1, hs.2.trans q1.le⟩
      obtain ⟨u, hu, e1, -, e⟩ := rep s sI
      have u1 : u < 1 := hu.2.lt_of_ne fun c1 => by
        rw [c1, kR.toClk.one] at e1
        exact (hs.2.trans_lt q1).ne e1.symm
      rw [sub_neg_eq_add, e]
      exact Rin u hu u1) (by
      have h1 := at_clock 1 I1
      rw [kR.toClk.one] at h1
      rw [sub_neg_eq_add, h1]
      exact Rout)
    (fun s hs => by
      obtain ⟨z, hz, e⟩ := back 0 t I0 htI htI.1 s (by rw [σ0]; exact hs)
      have zI : z ∈ Icc (0:ℝ) 1 := ⟨hz.1, hz.2.trans htI.2⟩
      have f : (value (An.run 1)).re = J.modulus - 1/((n:ℝ)+1) := by
        have f' : An.run 1 = pt w := hw
        rw [f']
        exact hwre
      rw [Lim, Lim, f, ← e, σe z zI]
      have := le_Dm z zI
      linarith)
  have e : (-y - -ht) * (-J.force - -ht) = (y - ht) * (J.force - ht) := by ring
  rwa [e] at key

/-- The join of `MeetOn2` with the planar step used. -/
theorem meetOn2_of_named (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (hS : EdgeSmall p) (hH : EdgeHeights p) (hD : EdgeSides p) (hM : ContactOffMarks p)
    (hN : MeetOn2New p) : MeetOn2 p :=
  meetOn2_of_old p hp hL hS hH hD hM (rootSide p hp hL) hN


end IGBlueprint.Root79Line2
