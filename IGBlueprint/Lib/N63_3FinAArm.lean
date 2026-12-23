import IGBlueprint.Lib.N63_3FinATgt
import IGBlueprint.Lib.N63_3FinPac
import IGBlueprint.Lib.N63_7FinPol
import IGBlueprint.Lib.N68_3FinSid

/-!
# Node 63.3: the visits of the lifted arm to the line

`Arv J`: the curve `J` is at infinity only at its end, it runs along the line on no interval, and it visits the line before its end. `arv_of`: the image of a bank
has this property when the radial path has the visits `Vis`. `arv_host`: the lifted arms of a clean host.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N49_3Fin (toH toD toH_toD norm_toD_frontier toH_frontier continuous_toH)
open IGBlueprint.Lib.N57_2Fin (Is Kap liftC wp wp_zero lc lc_exp lc_zero cover_wp)
open IGBlueprint.Lib.N63_7Fin (Eo eo_map out_cont out_inj out_base cover_out)

/-- **The visits of a lifted arm.** -/
structure Arv (J : Curve) : Prop where
  len : 0 < N1_1.Lc J
  sub : J.trace ⊆ closure half
  init : J.run 0 ∈ half
  last : J.run 1 = pole
  only : ∀ t ∈ Icc (0 : ℝ) 1, J.run t = pole → t = 1
  opn : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ Ioo a b, J.run t ∈ half
  hit : ∃ t ∈ Ioo (0 : ℝ) 1, J.run t ∉ half

/-- A curve which runs along the line on an interval visits all points of an interval of the line. -/
theorem line_run {J : Curve} (hL : 0 < N1_1.Lc J) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hf : ∀ t ∈ Ioo a b, J.run t ∈ frontier half)
    (hp : ∀ t ∈ Ioo a b, J.run t ≠ pole) : ∃ c₁ c₂ : ℝ, c₁ < c₂ ∧ ∀ y ∈ Ioo c₁ c₂, ∃ t ∈ Ioo a b, J.run t = realPt y := by
  set a' := (2*a+b)/3 with ha'
  set b' := (a+2*b)/3 with hb'
  have h1 : a < a' := by rw [ha']; linarith
  have h2 : a' < b' := by rw [ha', hb']; linarith
  have h3 : b' < b := by rw [hb']; linarith
  have h4 := N67_1Fin.not_flat hL (ha.trans h1.le) h2 (h3.le.trans hb)
  unfold Curve.Nontrivial at h4
  rw [N47_3Fin.trace_part J (ha.trans h1.le) h2.le (h3.le.trans hb)] at h4
  obtain ⟨_, ⟨t₁, m1, rfl⟩, _, ⟨t₂, m2, rfl⟩, h5⟩ := h4
  have hin : ∀ t ∈ Icc a' b', t ∈ Ioo a b := fun t ht => ⟨h1.trans_le ht.1, ht.2.trans_lt h3⟩
  set V : ℝ → ℝ := fun t => (value (J.run t)).re with hV
  have hVG : ∀ t ∈ Icc a' b', J.run t = realPt (V t) := fun t ht => by
    rcases N17_2Far.frontier_half_cases (hf t (hin t ht)) with h | ⟨x, h⟩
    · exact absurd h (hp t (hin t ht))
    · show J.run t = realPt (value (J.run t)).re
      rw [h]; rfl
  have hVc : ContinuousOn V (Icc a' b') := fun t ht =>
    (Complex.continuous_re.continuousAt.comp ((WindSwap.continuousAt_value (hp t (hin t ht))).comp
      (N17_2Window.continuous_run J).continuousAt)).continuousWithinAt
  have hne : V t₁ ≠ V t₂ := fun h => h5 (by rw [hVG t₁ m1, hVG t₂ m2, h])
  have hint : uIcc (V t₁) (V t₂) ⊆ V '' uIcc t₁ t₂ := intermediate_value_uIcc (hVc.mono (uIcc_subset_Icc m1 m2))
  refine ⟨min (V t₁) (V t₂), max (V t₁) (V t₂), min_lt_max.2 hne, fun y hy => ?_⟩
  obtain ⟨t, ht, e⟩ := hint ⟨hy.1.le, hy.2.le⟩
  have ht' := uIcc_subset_Icc m1 m2 ht
  exact ⟨t, hin t ht', by rw [hVG t ht', e]⟩

variable {r : Radial} {v : ℂ} {Z : BankPair}

/-- The rational angles are dense on the line. -/
theorem rat_line (hv : v ∈ H) {c₁ c₂ : ℝ} (h : c₁ < c₂) : ∃ y ∈ Ioo c₁ c₂, ∃ θ : ℚ, toOut v (pt (cis θ)) = realPt y := by
  have hO : IsOpen (pt '' {z : ℂ | z.re ∈ Ioo c₁ c₂}) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_Ioo.preimage Complex.continuous_re)
  have hc : Continuous fun θ : ℝ => toOut v (pt (cis θ)) := by
    have h1 : Continuous cis := by unfold cis; fun_prop
    exact N17_2Rev.continuous_exchange.comp ((continuous_toH hv).comp h1)
  obtain ⟨y₀, hy₀⟩ : ∃ y, y ∈ Ioo c₁ c₂ := nonempty_Ioo.2 h
  have hf : exchange (realPt y₀) ∈ frontier half := N56_9Fin.exch_front.1 (N47_2Fin.realPt_front y₀)
  have hn := norm_toD_frontier hv hf
  have h2 : toOut v (pt (cis (toD v (exchange (realPt y₀))).arg)) = realPt y₀ := by
    have h3 : cis (toD v (exchange (realPt y₀))).arg = toD v (exchange (realPt y₀)) := by
      have := Complex.norm_mul_exp_arg_mul_I (toD v (exchange (realPt y₀)))
      rw [hn, Complex.ofReal_one, one_mul] at this
      exact this
    rw [h3]
    show exchange (toH v (toD v (exchange (realPt y₀)))) = _
    rw [toH_toD hv (frontier_subset_closure hf)]; exact N3_2.exchange_exchange _
  have h4 := hc.continuousAt.eventually (hO.mem_nhds (show toOut v (pt (cis (toD v (exchange (realPt y₀))).arg)) ∈ _ by
    rw [h2]; exact ⟨(y₀ : ℂ), hy₀, rfl⟩))
  obtain ⟨_, ⟨θ, rfl⟩, hθ⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).inter_nhds_nonempty h4
  obtain ⟨z, hz, e⟩ := hθ
  have h5 : toOut v (pt (cis θ)) ∈ frontier half := N56_9Fin.exch_front.1 (toH_frontier hv (Complex.norm_exp_ofReal_mul_I _))
  rcases N17_2Far.frontier_half_cases h5 with h6 | ⟨y, h6⟩
  · exact absurd (e.trans h6) (OnePoint.coe_ne_infty z)
  · have h7 : z = y := OnePoint.coe_injective (e.trans h6)
    refine ⟨y, ?_, θ, h6⟩
    have h8 : z.re ∈ Ioo c₁ c₂ := hz
    rwa [h7, Complex.ofReal_re] at h8

/-- **The visits of the image of a bank.** -/
theorem arv_of (hw : Whole r) (hA : AllGen r.W) (hv : v ∈ H) (h0 : r.W 0 = 2 * v.arg) (V : Vis r) (hZ : Is Z (liftC r))
    (hO : ContinuousOn (coverDisk v) Z.closed) (s : Side) : Arv ((Z s).map (coverOut v)) := by
  obtain ⟨κ, k⟩ := N57_2Fin.exists_kap hw hA
  have hP := N47_2Fin.pre_of_ordered hZ.ord
  have hcl : ∀ x ∈ Icc (0:ℝ) 1, (Z s).run x ∈ closure half := fun x hx => hZ.sub (N47_2Fin.walk_closed s ⟨x, hx, rfl⟩)
  have hc := out_cont hv hO s
  have hrc := (N17_2Window.continuous_run (Z s)).continuousOn (s := Icc (0:ℝ) 1)
  have hfc : ContinuousOn (fun x => coverOut v ((Z s).run x)) (Icc 0 1) := hc.comp hrc fun x hx => ⟨x, hx, rfl⟩
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hfc
  set J := (Z s).map (coverOut v) with hJ
  have hrun : ∀ x ∈ Icc (0:ℝ) 1, J.run (φ x) = coverOut v ((Z s).run x) := hφ.run
  have zs : (Z s).run 0 = pt 0 := (hZ.ord.1 s).2.1.trans (N57_2Fin.lift_end hA hw)
  have zf : (Z s).run 1 = pole := by
    have h1 := k.run 0
    rw [k.zero, lc_zero hA, wp_zero] at h1
    exact ((hZ.ord.1 s).2.2 : (Z s).run 1 = (liftC r).start).trans h1
  -- the points of the bank
  have hwp : ∀ t, coverOut v (wp (lc r t)) = toOut v (pt (r.tip t)) := fun t => by
    show toOut v (coverDisk v _) = _
    rw [cover_wp, lc_exp hA v h0]
  have hpts : ∀ x ∈ Icc (0:ℝ) 1, (Z s).run x = pt 0 ∨ ∃ t, (Z s).run x = wp (lc r t) := fun x hx => by
    obtain ⟨q, hq, h2⟩ := N47_2Fin.rim_trace hP (N57_2Fin.rim_of ⟨x, hx, rfl⟩ : (Z s).run x ∈ Z.rim)
    rcases hq.2.eq_or_lt with h3 | h3
    · left; rw [← h2, h3, N57_2Fin.lift_end hA hw]
    · obtain ⟨t, rfl⟩ := k.surj q ⟨hq.1, h3⟩
      right; exact ⟨t, by rw [← h2, k.run]⟩
  have hv0 : v ≠ 0 := fun h => by rw [h] at hv; exact lt_irrefl _ (show (0:ℝ) < (0:ℂ).im from hv)
  have h4 : coverOut v (pt 0) = pt (-v⁻¹) := by
    show exchange (diskToHalf v (coverDisk v (pt 0))) = _
    rw [N57_2Fin.cov_zero, show diskToHalf v (pt 0) = pt v by simp [diskToHalf, pt]]
    exact N33_1Fin.exchange_pt hv0
  have h4' : coverOut v (pt 0) ∈ half := by rw [h4]; exact ⟨_, N7_1F.mapsTo_J hv, rfl⟩
  have hinj : ∀ {p q : ℂ}, toOut v (pt p) = toOut v (pt q) → p = q := fun {p q} h => by
    have h1 := congrArg exchange h
    have e : ∀ x, exchange (toOut v x) = diskToHalf v x := fun x => N3_2.exchange_exchange _
    rw [e, e] at h1
    exact OnePoint.coe_injective (N36_2Fin.inj_toHalf hv h1)
  have hbase : toOut v (pt (r.tip 0)) = pole := by rw [tip_start hA h0]; exact out_base hv
  -- infinity
  have hpole : ∀ x ∈ Icc (0:ℝ) 1, coverOut v ((Z s).run x) = pole → x = 1 := fun x hx he => by
    rcases hpts x hx with h | ⟨t, h⟩
    · rw [h, h4] at he; exact absurd he (OnePoint.coe_ne_infty _)
    · rw [h, hwp] at he
      have h6 : t = 0 := by
        by_contra hn
        exact V.ret t (pos_iff_ne_zero.2 hn) (hinj (he.trans hbase.symm))
      refine (hZ.ord.1 s).1 hx ⟨zero_le_one, le_rfl⟩ ?_
      rw [zf, h, h6, lc_zero hA, wp_zero]
  have honly : ∀ t ∈ Icc (0:ℝ) 1, J.run t = pole → t = 1 := eo_map hc hpole
  have hsub : J.trace ⊆ closure half := by
    rw [hJ, N62_6Fin.trace_map' hc]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact cover_out hv (hcl x hx)
  have J0 : J.run 0 = coverOut v (pt 0) := by have := hrun 0 ⟨le_rfl, zero_le_one⟩; rwa [hφ.zero, zs] at this
  have J1 : J.run 1 = pole := by
    have := hrun 1 ⟨zero_le_one, le_rfl⟩
    rw [hφ.one, zf] at this
    have h1 := hwp 0
    rw [lc_zero hA, wp_zero] at h1
    exact this.trans (h1.trans hbase)
  have hlen : 0 < N1_1.Lc J := N1_1.Lc_pos_of_ne fun h => by
    have h1 : J.run 0 = J.run 1 := h
    rw [J0, J1, h4] at h1; exact OnePoint.coe_ne_infty _ h1
  refine ⟨hlen, hsub, by rw [J0]; exact h4', J1, honly, fun a b ha hab hb => ?_, ?_⟩
  · by_contra hn
    push Not at hn
    have hin : ∀ t ∈ Ioo a b, t ∈ Icc (0:ℝ) 1 := fun t ht => ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
    have hnp : ∀ t ∈ Ioo a b, J.run t ≠ pole := fun t ht e => (ht.2.trans_le hb).ne (honly t (hin t ht) e)
    obtain ⟨c₁, c₂, hc12, h1⟩ := line_run hlen ha hab hb (fun t ht => by
      rw [N60_1Fin.half_open.frontier_eq]; exact ⟨hsub ⟨t, hin t ht, rfl⟩, hn t ht⟩) hnp
    obtain ⟨y, hy, θ, hθ⟩ := rat_line hv hc12
    obtain ⟨t, ht, h2⟩ := h1 y hy
    obtain ⟨x, hx, rfl⟩ := hφ.surj (hin t ht)
    have h3 := hnp _ ht
    have h5 := hn _ ht
    rw [hrun x hx] at h2 h3 h5
    rcases hpts x hx with h | ⟨τ, h⟩
    · rw [h] at h5; exact h5 h4'
    · rw [h, hwp] at h2 h3
      have h6 : 0 < τ := pos_iff_ne_zero.2 fun h7 => h3 (by rw [h7]; exact hbase)
      exact V.mis θ τ h6 (hinj (h2.trans hθ.symm))
  · obtain ⟨t, t1, t2⟩ := V.two s.opp
    set θ := (lc r t).re with hθ
    have e1 : lc r t = (θ : ℂ) := Complex.ext rfl (by rw [t1, Complex.ofReal_im])
    have hs2 : s.opp.sign = -s.sign := N63_1Fin.sign_opp s
    have hθ0 : θ ≠ 0 := fun h => by rw [h, mul_zero] at t2; exact lt_irrefl _ t2
    have e2 : wp (lc r t) = realPt (-θ⁻¹) := by rw [e1]; exact N9_4Fin.exch_real hθ0
    have hx : 0 < s.sign * -θ⁻¹ := by
      rw [hs2] at t2
      have h1 : 0 < (-s.sign * θ) * (θ⁻¹ * θ⁻¹) := mul_pos t2 (mul_self_pos.2 (inv_ne_zero hθ0))
      calc (0:ℝ) < _ := h1
        _ = s.sign * -θ⁻¹ := by field_simp
    have h1 : realPt (-θ⁻¹) ∈ Z.closed := N47_2Fin.trace_closed hP ⟨κ t, ⟨by rw [← k.zero]; exact k.mono.monotone bot_le, (k.lt t).le⟩, by rw [k.run, e2]⟩
    have h2 : realPt (-θ⁻¹) ∈ Z.rim := h1.resolve_left fun h => by
      obtain ⟨C, hC, h3⟩ := mem_iUnion₂.1 h
      exact (N4_5B.realPt_mem_frontier _).2 (hZ.disk C hC h3)
    obtain ⟨x, hx', h3⟩ := N68_3Fin.side_pt hZ.ord (by have := k.run 0; rwa [k.zero, lc_zero hA, wp_zero] at this)
      (N57_2Fin.lift_end hA hw) (subset_union_right.trans hZ.sub) hZ.disk hx h2
    have h5 : coverOut v ((Z s).run x) ∉ half := by
      rw [h3, ← e2, hwp]
      have h6 : ‖r.tip t‖ = 1 := by
        rw [← lc_exp hA v h0, e1, norm_mul, show ‖cis (2 * v.arg)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul, Complex.norm_exp_I_mul_ofReal]
      have h7 : toOut v (pt (r.tip t)) ∈ frontier half := N56_9Fin.exch_front.1 (toH_frontier hv h6)
      rw [N60_1Fin.half_open.frontier_eq] at h7
      exact h7.2
    refine ⟨φ x, ⟨lt_of_le_of_ne (hφ.maps hx').1 fun e => ?_, lt_of_le_of_ne (hφ.maps hx').2 fun e => ?_⟩, by rw [hrun x hx']; exact h5⟩
    · have := hrun x hx'
      rw [← e, J0] at this
      exact h5 (this ▸ h4')
    · have := hrun x hx'
      rw [e, J1] at this
      have h8 := hpole x hx' this.symm
      rw [h8, zf] at h3
      exact OnePoint.coe_ne_infty _ h3.symm

/-- **The visits of the lifted arms of a clean host.** -/
theorem arv_host (I : Inp) : Every fun d => ∀ s, Arv (N63_1Fin.arm d s) := by
  intro K z L R hK hR
  filter_upwards [N50_2Fin.bandForm I K z L R hK hR, N50_2Fin.pathStep I K z L R hK hR, N50_2Fin.siteStep I K z L R hK hR,
    N50_2Fin.resStep I K z L R hK hR, vis_host I K z L R hK hR, N50_2Fin.rad_ae I K z L R hK hR] with x h1 h2 h3 h4 h5 h6 i j hc s
  obtain ⟨F, C, hF⟩ := N50_2Fin.covStep _ hK hc (h3 i j hc) (h4 i j hc)
  obtain ⟨Z, hZ⟩ := h1 i j hc F C hF (h2 i j hc F C hF)
  have S := h3 i j hc
  have G := h6 i j hc
  have hbk := N63_1Fin.banks_of hZ.bnd.shape
  have hoc := hZ.bnd.shape.2.2.2.2
  have e : N56_9Fin.fullLift (hst K z L R x i j).K .bare (hst K z L R x i j).q (hst K z L R x i j).g =
      liftC (N49_1Fin.RT K (hst K z L R x i j).q (hst K z L R x i j).g) := N57_2Fin.trace_eq G.whole G.gen _ G.start
  rw [e] at hoc
  have key := arv_of G.whole G.gen S.q_mem G.start (h5 i j hc) ⟨hoc.1.1, hoc.1.2.2.1, hoc.1.2.2.2⟩ hoc.2.1 s
  rw [← hbk] at key
  exact key

end IGBlueprint.Lib.N63_3Fin
