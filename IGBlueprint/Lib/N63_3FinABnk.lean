import IGBlueprint.Lib.N63_3FinAArm
import IGBlueprint.Lib.N63_3FinASwi
import IGBlueprint.Lib.N64_4FinLog
import IGBlueprint.Lib.N63_1FinOld

/-!
# Node 63.3: `BankStep`

The function `qr d s` on `[0, qe d s]` is the lifted arm of the side `s` in the time of the join: the plane ray up to the switch, then the arc
of the common disk. `fin_host`: the arc is constant on no interval, and it visits the open half-plane there. `bank_det`: the statement for one host.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_3Fin (cat cat_l cat_r join_fun)
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked map_ofFun ofFun_reparam ofFun_congr ofFun_run)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)

variable {d : Host} {s : Side}

/-- On each interval the arc has two different points of the open half-plane. -/
def MvHalf (A : Curve) : Prop := ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ Icc a b, ∃ t' ∈ Icc a b, A.run t ∈ half ∧ A.run t' ∈ half ∧ A.run t ≠ A.run t'

/-- **The arc after the switch moves on each interval.** -/
theorem fin_host (I : Inp) : Every fun d => ∀ s, active d s → MvHalf (finalArc d s) := by
  have h0 : ∀ K, ∃ S : Set Sample, narrow K → Carrier (dual K) S := fun K => by
    by_cases h : narrow K
    · obtain ⟨S, h1⟩ := N62_8Fin.rigidStep (N63_1Fin.dual_flow h); exact ⟨S, fun _ => h1.1⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose S hS using h0
  intro K z L R hK hR
  filter_upwards [N63_1Fin.stg_host I (S := S) hS K z L R hK hR] with h a i j hc s hs p q hp hpq hq
  obtain ⟨X, G, hX⟩ := a i j hc s hs
  set d := N50_2Fin.hst K z L R h i j
  have hX : X.path = N63_1Fin.pre d.K (depth d) (N63_1Fin.field d) s := hX
  set P := N63_1Fin.pos (depth d) s
  have hA : finalArc d s = X.path.map (translate (P : ℂ)) := by
    rw [N63_1Fin.finalArc_eq, hX]; unfold N63_1Fin.arc; exact ite_eq_left hs
  have hc1 : ContinuousOn (fun x => translate (P : ℂ) (X.path.run x)) (Icc 0 1) :=
    ((N63_1Fin.trl_cont P).comp (N17_2Window.continuous_run _)).continuousOn
  obtain ⟨φ, hφ⟩ := exists_clocked hc1
  have hrun : ∀ x ∈ Icc (0:ℝ) 1, (finalArc d s).run (φ x) = translate (P : ℂ) (X.path.run x) := fun x hx => by rw [hA]; exact hφ.run x hx
  obtain ⟨x, hx, rfl⟩ := hφ.surj (show p ∈ Icc (0:ℝ) 1 from ⟨hp, hpq.le.trans hq⟩)
  obtain ⟨y, hy, rfl⟩ := hφ.surj (show q ∈ Icc (0:ℝ) 1 from ⟨hp.trans hpq.le, hq⟩)
  have hxy : x < y := lt_of_not_ge fun h => absurd (hφ.mono hy hx h) (not_le.2 hpq)
  obtain ⟨m, m1, m2⟩ : ∃ m, x < m ∧ m < y := exists_between hxy
  obtain ⟨r₁, r1, r2⟩ := G.leaves x m hx.1 m1 (m2.trans_le hy.2)
  obtain ⟨r₂, r3, r4⟩ := G.leaves r₁ m (hx.1.trans r1.1.le) r1.2 (m2.trans_le hy.2)
  have k1 : r₁ ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans r1.1.le, (r1.2.trans m2).le.trans hy.2⟩
  have k2 : r₂ ∈ Icc (0:ℝ) 1 := ⟨k1.1.trans r3.1.le, (r3.2.trans m2).le.trans hy.2⟩
  refine ⟨φ r₁, ⟨hφ.mono hx k1 r1.1.le, hφ.mono k1 hy (r1.2.trans m2).le⟩, φ r₂, ⟨hφ.mono hx k2 (r1.1.trans r3.1).le, hφ.mono k2 hy (r3.2.trans m2).le⟩, ?_, ?_, ?_⟩
  · rw [hrun _ k1]; exact N63_1Fin.trl_up P r2
  · rw [hrun _ k2]; exact N63_1Fin.trl_up P r4
  · rw [hrun _ k1, hrun _ k2]
    exact fun e => r3.1.ne (G.inj ⟨k1.1, (r1.2.trans m2).trans_le hy.2⟩ ⟨k2.1, (r3.2.trans m2).trans_le hy.2⟩ (N63_1Fin.trl_inj P e))

theorem Ctx.arc_cl (C : Ctx d) (s : Side) : (finalArc d s).trace ⊆ closure half := by
  by_cases hs : active d s
  · obtain ⟨-, -, h5⟩ := (C.two s).2.2
    exact (h5 hs).2.2.2.2.2.1
  · have : finalArc d s = Curve.const pole := ite_eq_right hs
    rw [this, DefectA06.trace_const]
    exact singleton_subset_iff.2 N17_2Chart.pole_mem

theorem map_of_run {c : Curve} {F : SphereMap} (hF : ContinuousOn F c.trace) : c.map F = Curve.ofFun fun u => F (c.run u) := by
  have h := (N17_2Window.continuous_run c).continuousOn (s := Icc (0:ℝ) 1)
  conv_lhs => rw [← ofFun_run c]
  exact map_ofFun h (hF.comp h fun u hu => ⟨u, hu, rfl⟩)

/-- **The arm in the time of the bank.** -/
theorem arm_eq (C : Ctx d) (hA : Arv (N63_1Fin.arm d s)) :
    ContinuousOn (fun x => qr d s (2*x)) (Icc 0 1) ∧ N63_1Fin.arm d s = Curve.ofFun fun x => qr d s (2*x) := by
  set F := (pre d s).run with hF
  set G := fun x => outD d ((finalArc d s).run x) with hG
  have hacl := C.arc_cl s
  have hoD := N63_1Fin.outD_cont C.R
  have hGc : ContinuousOn G (Icc 0 1) := hoD.comp (N17_2Window.continuous_run _).continuousOn fun x hx => hacl ⟨x, hx, rfl⟩
  have hFG : F 1 = G 0 := by
    obtain ⟨-, -, -, h1, -, -⟩ := C.fol s
    show (pre d s).finish = outD d (finalArc d s).start
    rw [(C.two s).2.2.1]; exact h1
  have hcat : ContinuousOn (cat F G) (Icc 0 1) := N64_4Fin.cat_cont (N17_2Window.continuous_run _).continuousOn hGc hFG
  have hmaps : MapsTo (cat F G) (Icc 0 1) (d.outC '' closure half) := fun x hx => by
    rcases le_or_gt x (1/2) with h | h
    · rw [cat_l _ _ h]; exact C.pre_cl hA.sub ⟨2*x, ⟨by linarith [hx.1], by linarith⟩, rfl⟩
    · rw [cat_r _ _ h]
      obtain ⟨h1, h2⟩ := N63_1Fin.com_spec C.X C.R (hacl ⟨2*x-1, ⟨by linarith, by linarith [hx.2]⟩, rfl⟩ : (finalArc d s).run (2*x-1) ∈ closure half)
      exact ⟨_, h1, h2⟩
  have hqr : ∀ x, d.invC (cat F G x) = qr d s (2*x) := fun x => by
    rcases le_or_gt x (1/2) with h | h
    · rw [cat_l _ _ h]; unfold qr; rw [ite_eq_left (by linarith)]
    · rw [cat_r _ _ h]; unfold qr; rw [ite_eq_right (by linarith)]; rfl
  have hcc : ContinuousOn (fun x => d.invC (cat F G x)) (Icc 0 1) := (invC_cont C).comp hcat hmaps
  have hout := N63_1Fin.outC_cont C.X
  have e1 : N63_1Fin.actualArm d s = Curve.ofFun (cat F G) := by
    obtain ⟨-, -, -, -, -, h2⟩ := C.fol s
    rw [h2]
    show (pre d s).join _ = _
    conv_lhs => rw [← ofFun_run (pre d s), map_of_run (hoD.mono hacl)]
    exact join_fun (N17_2Window.continuous_run _).continuousOn hGc hFG
  have e2 : (N63_1Fin.actualArm d s).map d.invC = N63_1Fin.arm d s := by
    show ((N63_1Fin.arm d s).map d.outC).map d.invC = _
    rw [N17_2Chart.map_map N63_1Fin.compact_cl (N63_1Fin.compact_cl.image_of_continuousOn hout) hA.sub hout (mapsTo_image _ _) (invC_cont C)]
    have hrc := (N17_2Window.continuous_run (N63_1Fin.arm d s)).continuousOn (s := Icc (0:ℝ) 1)
    have h3 : ContinuousOn (d.invC ∘ d.outC) (N63_1Fin.arm d s).trace := ((invC_cont C).comp hout (mapsTo_image _ _)).mono hA.sub
    rw [map_of_run h3]
    refine (ofFun_congr hrc fun u hu => ?_).trans (ofFun_run _)
    exact (invC_out C (hA.sub ⟨u, hu, rfl⟩)).symm
  refine ⟨hcc.congr fun x _ => (hqr x).symm, ?_⟩
  rw [← e2, e1, map_ofFun hcat hcc]
  exact congrArg Curve.ofFun (funext hqr)

/-- **`BankStep` for one host.** -/
theorem bank_det (C : Ctx d) (hA : Arv (N63_1Fin.arm d s)) (hM : active d s → MvHalf (finalArc d s)) :
    Par (qr d s) (qe d s) (N63_1Fin.arm d s) ∧ Opens (qr d s) (qe d s) ∧
      ∃ T₀ ∈ Ioc (0 : ℝ) 1, (∀ T ∈ Ico 0 T₀, qr d s T ∈ half) ∧ qr d s T₀ ∉ half ∧ (T₀ = 1 → active d s) := by
  obtain ⟨hgc, hJ⟩ := arm_eq C hA
  set f := qr d s with hf
  set R := qe d s with hR
  obtain ⟨φ, hφ⟩ := exists_clocked hgc
  have hrun : ∀ T ∈ Icc (0:ℝ) 2, (N63_1Fin.arm d s).run (φ (T/2)) = f T := fun T hT => by
    have := hφ.run (T/2) ⟨by linarith [hT.1], by linarith [hT.2]⟩
    rw [← hJ, mul_div_cancel₀ _ (two_ne_zero' ℝ)] at this; exact this
  have hR' : (active d s ∧ R = 2) ∨ (¬ active d s ∧ R = 1) := by
    by_cases h : active d s
    · exact Or.inl ⟨h, ite_eq_left h⟩
    · exact Or.inr ⟨h, ite_eq_right h⟩
  have hR1 : 1 ≤ R := by rcases hR' with h | h <;> rw [h.2]; norm_num
  have hR2 : R ≤ 2 := by rcases hR' with h | h <;> rw [h.2]; norm_num
  have hin : ∀ {T}, T ∈ Icc 0 R → T ∈ Icc (0:ℝ) 2 := fun h => ⟨h.1, h.2.trans hR2⟩
  have hhf : ∀ {T}, T ∈ Icc (0:ℝ) 2 → T/2 ∈ Icc (0:ℝ) 1 := fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
  have hfc : ContinuousOn f (Icc 0 2) := by
    refine (hgc.comp (f := fun T : ℝ => T/2) (by fun_prop) fun T hT => hhf hT).congr fun T _ => ?_
    show f T = f (2*(T/2)); rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  have z0 : (0:ℝ) ∈ Icc (0:ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have z1 : (1:ℝ) ∈ Icc (0:ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have f0 : f 0 ∈ half := by rw [← hrun 0 z0, zero_div, hφ.zero]; exact hA.init
  have hpn : pole ∉ half := fun ⟨w, _, h⟩ => OnePoint.coe_ne_infty w h
  have hin1 : ¬ active d s → f 1 = pole := fun h => by
    rw [hf, C.qr_one, show foot d s = pole from not_not.1 h]; exact N63_1Fin.com_pole C.X C.hc C.R
  have f1 : f 1 ∉ half := by
    by_cases h : active d s
    · obtain ⟨p, -, e⟩ := C.foot_real h
      rw [hf, C.qr_one, e]; exact N7_3Fin.realPt_not_half p
    · rw [hin1 h]; exact hpn
  have hlast : f R = pole := by
    rcases hR' with h | h
    · rw [h.2, ← hrun 2 ⟨by norm_num, le_rfl⟩, div_self (two_ne_zero' ℝ), hφ.one]; exact hA.last
    · rw [h.2]; exact hin1 h.1
  -- the bank is constant on no interval
  have hflat : ∀ a b, 0 ≤ a → a < b → b ≤ R → ∃ c ∈ Icc a b, ∃ c' ∈ Icc a b, f c ≠ f c' := fun a b ha hab hb => by
    rcases le_or_gt b 1 with h | h
    · have hL : 0 < N1_1.Lc (pre d s) := N1_1.Lc_pos_of_ne fun e => f1 (by
        have e' : (pre d s).run 0 = (pre d s).run 1 := e
        have : f 0 = f 1 := by
          show qr d s 0 = qr d s 1
          unfold qr; rw [ite_eq_left zero_le_one, ite_eq_left le_rfl, e']
        rw [← this]; exact f0)
      have h4 := N67_1Fin.not_flat hL ha hab h
      unfold Curve.Nontrivial at h4
      rw [N47_3Fin.trace_part _ ha hab.le h] at h4
      obtain ⟨_, ⟨c, m1, rfl⟩, _, ⟨c', m2, rfl⟩, h5⟩ := h4
      refine ⟨c, m1, c', m2, fun e => h5 ?_⟩
      rw [← C.out_qr hA.sub ⟨ha.trans m1.1, m1.2.trans h⟩, ← C.out_qr hA.sub ⟨ha.trans m2.1, m2.2.trans h⟩]
      exact congrArg d.outC e
    · have hs : active d s := by
        rcases hR' with h' | h'
        · exact h'.1
        · rw [h'.2] at hb; exact absurd h (not_lt.2 hb)
      obtain ⟨m, m1, m2⟩ : ∃ m, max a 1 < m ∧ m < b := exists_between (max_lt hab h)
      have m3 := (le_max_left _ _).trans_lt m1
      have m4 := (le_max_right _ _).trans_lt m1
      obtain ⟨t, t1, t', t2, t3, t4, t5⟩ := hM hs (m-1) (b-1) (by linarith) (by linarith) (by linarith)
      have key : ∀ u ∈ Icc (m-1) (b-1), f (u+1) = common d ((finalArc d s).run u) := fun u hu => by
        show qr d s (u+1) = _
        unfold qr; rw [ite_eq_right (by linarith [hu.1]), add_sub_cancel_right]
      refine ⟨t+1, ⟨by linarith [t1.1], by linarith [t1.2]⟩, t'+1, ⟨by linarith [t2.1], by linarith [t2.2]⟩, ?_⟩
      rw [key t t1, key t' t2]
      exact fun e => t5 (C.shr.inc.inj t3 t4 e)
  have hstr : ∀ a b, 0 ≤ a → a < b → b ≤ R → φ (a/2) < φ (b/2) := fun a b ha hab hb => by
    have ma : a ∈ Icc (0:ℝ) 2 := ⟨ha, hab.le.trans (hb.trans hR2)⟩
    have mb : b ∈ Icc (0:ℝ) 2 := ⟨ha.trans hab.le, hb.trans hR2⟩
    refine lt_of_le_of_ne (hφ.mono (hhf ma) (hhf mb) (by linarith)) fun he => ?_
    have hcon : ∀ c ∈ Icc a b, f c = f a := fun c hc => by
      have mc : c ∈ Icc (0:ℝ) 2 := ⟨ha.trans hc.1, hc.2.trans mb.2⟩
      rw [← hrun c mc, ← hrun a ma]
      exact congrArg _ (le_antisymm ((hφ.mono (hhf mc) (hhf mb) (by linarith [hc.2])).trans he.ge) (hφ.mono (hhf ma) (hhf mc) (by linarith [hc.1])))
    obtain ⟨c, hc, c', hc', h⟩ := hflat a b ha hab hb
    exact h ((hcon c hc).trans (hcon c' hc').symm)
  have honly : ∀ t ∈ Icc 0 R, f t = pole → t = R := fun t ht he => by
    by_contra hn
    have h1 := hA.only _ (hφ.maps (hhf (hin ht))) ((hrun t (hin ht)).trans he)
    have h2 := hstr t R ht.1 (lt_of_le_of_ne ht.2 hn) le_rfl
    rw [h1] at h2
    exact absurd (hφ.maps (hhf (hin ⟨by linarith, le_rfl⟩))).2 (not_le.2 h2)
  have hend : φ (R/2) = 1 := hA.only _ (hφ.maps (hhf (hin ⟨by linarith, le_rfl⟩))) ((hrun R (hin ⟨by linarith, le_rfl⟩)).trans hlast)
  refine ⟨⟨by linarith, hfc.mono fun T hT => hin hT, fun t ht => ?_, ?_, hlast, honly⟩, fun T hT T' hTT' => ?_, ?_⟩
  · rw [← hrun t (hin ht)]; exact hA.sub ⟨_, hφ.maps (hhf (hin ht)), rfl⟩
  · rw [hJ]
    rcases hR' with h | h
    · rw [h.2]
    · rw [h.2]
      have hmap : MapsTo (fun x : ℝ => min (2*x) 1) (Icc 0 1) (Icc 0 1) := fun x hx => ⟨le_min (by linarith [hx.1]) zero_le_one, min_le_right _ _⟩
      refine ofFun_reparam (g := fun x => f (1*x)) (φ := fun x => min (2*x) 1) ?_ ⟨fun x _ y _ hxy => min_le_min_right _ (by linarith), hmap, fun y hy => ?_⟩ fun x hx => ?_
      · simp only [one_mul]; exact hfc.mono (Icc_subset_Icc_right (by norm_num))
      · exact ⟨y/2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by simp only; rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]; exact min_eq_left hy.2⟩
      · show f (1 * min (2*x) 1) = f (2*x)
        rw [one_mul]
        rcases le_total (2*x) 1 with h1 | h1
        · rw [min_eq_left h1]
        · rw [min_eq_right h1]
          have hx2 : 2*x ∈ Icc (0:ℝ) 2 := ⟨by linarith, by linarith [hx.2]⟩
          have h2 := hφ.mono (hhf z1) (hhf hx2) (by linarith)
          rw [h.2] at hend
          rw [hend] at h2
          rw [← hrun _ hx2, le_antisymm (hφ.maps (hhf hx2)).2 h2, hA.last]
          exact hin1 h.1
  · set b := min T' R
    have hTb : T < b := lt_min hTT' hT.2
    have mT : T ∈ Icc 0 R := ⟨hT.1, hT.2.le⟩
    have mb : b ∈ Icc 0 R := ⟨hT.1.trans hTb.le, min_le_right _ _⟩
    obtain ⟨t, ht, h1⟩ := hA.opn _ _ (hφ.maps (hhf (hin mT))).1 (hstr T b hT.1 hTb mb.2) (hφ.maps (hhf (hin mb))).2
    obtain ⟨x, hx, rfl⟩ := hφ.surj (show t ∈ Icc (0:ℝ) 1 from
      ⟨(hφ.maps (hhf (hin mT))).1.trans ht.1.le, ht.2.le.trans (hφ.maps (hhf (hin mb))).2⟩)
    have h2 : T/2 < x := lt_of_not_ge fun h => absurd (hφ.mono hx (hhf (hin mT)) h) (not_le.2 ht.1)
    have h3 : x < b/2 := lt_of_not_ge fun h => absurd (hφ.mono (hhf (hin mb)) hx h) (not_le.2 ht.2)
    refine ⟨2*x, ⟨by linarith, by linarith [min_le_left T' R]⟩, ?_⟩
    rw [← hrun (2*x) ⟨by linarith [hx.1], by linarith [hx.2]⟩, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]; exact h1
  · have hAc : IsCompact (Icc (0:ℝ) 1 ∩ f ⁻¹' halfᶜ) := isCompact_Icc.of_isClosed_subset
      ((hfc.mono (Icc_subset_Icc_right (by norm_num))).preimage_isClosed_of_isClosed isClosed_Icc N60_1Fin.half_open.isClosed_compl) inter_subset_left
    obtain ⟨T₀, h1, h2⟩ := hAc.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, f1⟩
    refine ⟨T₀, ⟨lt_of_le_of_ne h1.1.1 fun e => h1.2 (by rw [← e]; exact f0), h1.1.2⟩, fun T hT => ?_, h1.2, fun e => ?_⟩
    · by_contra hn
      exact absurd (h2 ⟨⟨hT.1, hT.2.le.trans h1.1.2⟩, hn⟩) (not_le.2 hT.2)
    · by_contra hs
      have hR3 : R = 1 := by rcases hR' with h | h; exacts [absurd h.1 hs, h.2]
      obtain ⟨t, ht, h3⟩ := hA.hit
      obtain ⟨x, hx, rfl⟩ := hφ.surj (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1.le, ht.2.le⟩)
      rw [hR3] at hend
      have h4 : x < 1/2 := lt_of_not_ge fun h => absurd (hφ.mono (hhf z1) hx h) (not_le.2 (by rw [hend]; exact ht.2))
      have h5 : f (2*x) ∉ half := by
        rw [← hrun (2*x) ⟨by linarith [hx.1], by linarith [hx.2]⟩, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]; exact h3
      have h6 := h2 ⟨⟨by linarith [hx.1], by linarith⟩, h5⟩
      linarith

/-- **`BankStep`.** -/
theorem bankStep : BankStep := by
  intro I _ K z L R hK hR
  filter_upwards [ctx_host I K z L R hK hR, arv_host I K z L R hK hR, fin_host I K z L R hK hR] with h a b c i j hc s
  exact bank_det (a i j hc) (b i j hc s) (c i j hc s)

end IGBlueprint.Lib.N63_3Fin
