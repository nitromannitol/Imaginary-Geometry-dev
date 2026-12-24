import IGBlueprint.Lib.N78_MldArc
import IGBlueprint.Lib.N78_MwkGud
import IGBlueprint.Lib.N78_MzoVal

/-!
# Node 78.1, `PoleFarStep`: the end of a seed line which goes to the pole

`ae_ride`: almost surely the end of a seed line which has merged with the boundary line and ends at the pole runs along the boundary line, forward.
`ride_arg`: there the argument of the ray is the one of the boundary line. `ae_tail`: hence `Tail`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mzo

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc IGBlueprint.Lib.N78_Mom IGBlueprint.Lib.N78_Mld
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N79_1FedMrg (Turns ae_turns ae_rides linePass)
open IGBlueprint.Lib.N78_MwkLand (Good ae_good lifts_int)
open IGBlueprint.Lib.N62_8Fin (Banked Carries)
open IGBlueprint.Lib.N66_1Fin (reoff Sided Seat)

variable {q : ℝ} {w : Word} {z : ℂ} {h : HField}

/-- The end of the ray on the line `X`. -/
structure Rid (z : ℂ) (γ : Ray) (X : Curve) (s₀ : ℝ) (ψ : ℝ → ℝ) : Prop where
  mem : s₀ ∈ Alive (around hWin z) γ
  cont : ContinuousOn ψ (Alive (around hWin z) γ ∩ Ici s₀)
  mono : StrictMonoOn ψ (Alive (around hWin z) γ ∩ Ici s₀)
  run : ∀ s ∈ Alive (around hWin z) γ ∩ Ici s₀, ψ s ∈ Ioo (0:ℝ) 1 ∧ X.run (ψ s) = pt (N43_1Fin.pos hWin z γ s)
  lim : Tendsto (fun s => pt (N43_1Fin.pos hWin z γ s)) (late (Alive (around hWin z) γ)) (𝓝 pole)

/-- A late part of a ray to the pole is on the end of its curve. -/
theorem late_any {γ : Ray} {L : Curve} (hW : N62_2Fin.Wlk z γ L pole) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    ∃ s₀ ∈ Alive (around hWin z) γ, ∀ s ∈ Alive (around hWin z) γ, s₀ ≤ s → pt (N43_1Fin.pos hWin z γ s) ∈ L.run '' Icc t 1 := by
  have hP := N43_2Fin.path_of_fine hW.fine
  have hK : IsClosed (L.run '' Icc 0 t) := (isCompact_Icc.image_of_continuousOn (N17_2Window.continuous_run L).continuousOn).isClosed
  have hn : pole ∉ L.run '' Icc 0 t := by
    rintro ⟨v, hv, h1⟩
    rcases hv.1.eq_or_lt with h2 | h2
    · have h3 : L.run 0 = pt z := hW.start
      rw [← h2, h3] at h1; exact OnePoint.coe_ne_infty _ h1
    · obtain ⟨y, -, h3⟩ := hW.open_sub ⟨v, ⟨h2, hv.2.trans_lt ht.2⟩, rfl⟩
      rw [h1] at h3; exact OnePoint.coe_ne_infty _ h3
  obtain ⟨a, ha, h2⟩ := (N43_2Fin.mem_late hP.ne).1 (hW.lim (hK.isOpen_compl.mem_nhds hn))
  obtain ⟨s₀, hs₀, h3⟩ := N78_Mvr.exists_rat hW.fine ha
  refine ⟨s₀, hs₀, fun s hs hle => ?_⟩
  obtain ⟨v, hv, h4⟩ := (hW.trace _).2 (Or.inr (Or.inr ⟨s, hs, rfl⟩))
  have h5 : pt (N43_1Fin.pos hWin z γ s) ∉ L.run '' Icc 0 t := h2 ⟨hs, h3.trans_le hle⟩
  refine ⟨v, ⟨le_of_not_gt fun h6 => h5 ⟨v, ⟨hv.1, h6.le⟩, h4⟩, hv.2⟩, h4⟩

/-- **The end of a merged seed line to the pole.** -/
theorem ae_ride (hq : flowing q) (hw : w.legal) (hz : z ∈ H) : ∀ᵐ h ∂w.field q,
    Merged (graphPath q w h) (seedCurve q w z 0 h) → (seedCurve q w z 0 h).finish = pole →
      ∃ s₀ ψ, Rid z (halfRay q 0 (N7_1H.stepsOf q w) z h) (graphPath q w h) s₀ ψ := by
  set b := N7_1H.stepsOf q w with hb0
  have hb : b.valid := N7_1H.stepsOf_valid _ _
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℂ, denseList hWin d := N43_1Fin.exists_dense hWin ⟨z, hz⟩
  have hdH : ∀ i, d i ∈ H := fun i => hd.1 ⟨i, rfl⟩
  have e : ∀ h, b.line q 0 0 h = graphPath q w h := N65_1Fin.ArmS.line_zero hq.1 hw.1
  have hr := ready_steps hq hw
  have g1 := ae_turns hq hb hr
  have g2 := ae_rides hq hb hr hd
  have g3 : ∀ᵐ h ∂b.law, ∀ j, N68_2Fin.PairFact q 0 0 b z (d j) h := ae_all_iff.2 fun j => N68_2Fin.pair_fact hq hb hz (hdH j)
  have g4 := N62_2Fin.ae_wlk (θ := 0) hq hb hz
  rw [law_eq] at g1 g2 g3 g4
  filter_upwards [ae_chordX hq hw, ae_stem (w := w) hq hz, g1, g2, g3, g4] with h hX hst ⟨S, hS⟩ hR hP ⟨y, hW⟩ hM hf
  rw [e] at hS hR
  set X := graphPath q w h
  have hst' : halfPath q 0 b z h = seedCurve q w z 0 h := hst
  rw [hst'] at hW
  set L := seedCurve q w z 0 h
  obtain rfl : y = pole := hW.finish.symm.trans hf
  obtain ⟨t₀, ht₀, -, hsub⟩ := hM
  obtain ⟨s₀, hs₀, hlate⟩ := late_any hW ht₀
  have hPa := N43_2Fin.path_of_fine hW.fine
  have hA : (lv q w z h ∩ Ici s₀).OrdConnected := hPa.oc.inter ordConnected_Ici
  have hhalf : ∀ s ∈ lv q w z h ∩ Ici s₀, pt (ry q w z h s) ∈ half := fun s hs => ⟨_, hPa.maps hs.1, rfl⟩
  obtain ⟨ψ, p1, p2, p3, -⟩ := run_time (X := X) (p := ry q w z h) (A := lv q w z h ∩ Ici s₀) hX.1 hA
    (fun s hs => N43_2Fin.locArc_of_fine hW.fine s hs.1) (fun s hs => hsub (hlate s hs.1 hs.2))
    (fun s hs h1 => by
      obtain ⟨v, hv, h2⟩ := hhalf s hs
      rw [h1, hS.start] at h2
      have h3 : 0 < v.im := hv
      rw [OnePoint.coe_injective h2, Complex.ofReal_im] at h3
      exact lt_irrefl _ h3)
    (fun s hs h1 => OnePoint.coe_ne_infty _ (h1.trans hX.2.1))
    (fun s hs τ hτ h1 => by
      obtain ⟨j, τ', h2⟩ := hR τ hτ (h1 ▸ hhalf s hs)
      exact ⟨_, τ', h2.germ, N68_2Fin.no_co_neg hq (hP j).fz (hP j).fw' (hP j).maps (hP j).delta hs.1 h2.mem⟩)
  exact ⟨s₀, ψ, hs₀, p1, p2, p3, hW.lim⟩

variable {b : Steps} {X : Curve} {S : ℝ → ℝ → ℝ} {s₀ : ℝ} {ψ : ℝ → ℝ}

/-- The argument of a ray is one of its secants for near times. -/
theorem ray_secants {γ : Ray} (hf : N28_2Fin.Fine (around hWin z) γ) {s₂ : ℝ} (hs : s₂ ∈ Alive (around hWin z) γ) :
    ∃ δ > 0, Ioo (s₂ - δ) (s₂ + δ) ⊆ Alive (around hWin z) γ ∧
      liftedSecants (Ioo (s₂ - δ) (s₂ + δ)) (N43_1Fin.pos hWin z γ) (Passage.ray hWin z γ q 0).arg := by
  have hP := N43_2Fin.path_of_fine hf
  set v := deck 0 ∘ Ray.logPath (around hWin z) γ with hv
  have hve : ∀ s, v s = Ray.logPath (around hWin z) γ s := fun s => by simp [hv, deck]
  have hL := hf.logArc 0
  have hcv : ContinuousOn v (Alive (around hWin z) γ) := hL.cont
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hP.op.mem_nhds hs)
    ((hcv.continuousAt (hP.op.mem_nhds hs)) (ball_mem_nhds _ (half_pos Real.pi_pos))))
  rw [Real.ball_eq_Ioo] at h1
  have hsub : Ioo (s₂ - δ) (s₂ + δ) ⊆ Alive (around hWin z) γ := fun x hx => (h1 hx).1
  refine ⟨δ, hδ, hsub, ?_⟩
  have him : ∀ p ∈ secantDomain (Ioo (s₂ - δ) (s₂ + δ)), |(v p.2 - v p.1).im| < π := fun p hp => by
    have a1 : dist (v p.1) (v s₂) < π / 2 := (h1 hp.1).2
    have a2 : dist (v p.2) (v s₂) < π / 2 := (h1 hp.2.1).2
    refine (Complex.abs_im_le_norm _).trans_lt ?_
    rw [← dist_eq_norm]
    exact (dist_triangle_right _ _ (v s₂)).trans_lt (by linarith)
  have hsp := (N27_1Fin.LogArc.spec hL).1
  have hm : secantDomain (Ioo (s₂ - δ) (s₂ + δ)) ⊆ secantDomain (Alive (around hWin z) γ) := fun p hp => ⟨hsub hp.1, hsub hp.2.1, hp.2.2⟩
  constructor
  · exact (hsp.1.mono hm).add (N27_1Q5.expTurn_cont (hcv.comp continuousOn_fst fun p hp => hsub hp.1) (hcv.comp continuousOn_snd fun p hp => hsub hp.2.1) him)
  · intro p hp
    have h3 := hsp.2 p (hm hp)
    have h4 := N29_1.argOf_product h3 (N27_1Q5.argOf_expTurn (him p hp))
    have h5 : v p.1 ≠ v p.2 := fun h => h3.1 (sub_eq_zero.2 h.symm)
    have hlog : ∀ s ∈ Alive (around hWin z) γ, Complex.exp (v s) = N43_1Fin.pos hWin z γ s - z := fun s hs => by rw [hve]; exact N78_Mvr.exp_pos hf hs
    have h6 : v p.1 - v p.2 ≠ 0 := sub_ne_zero.2 h5
    have h7 : N43_1Fin.pos hWin z γ p.2 - N43_1Fin.pos hWin z γ p.1 = (v p.2 - v p.1) * N4_2.dd Complex.exp (v p.1) (v p.2) := by
      unfold N4_2.dd
      rw [ite_eq_right h5, hlog _ (hsub hp.1), hlog _ (hsub hp.2.1)]
      field_simp
      ring
    rw [h7]
    exact h4

theorem value_run {γ : Ray} (hR : Rid z γ X s₀ ψ) {s : ℝ} (hs : s ∈ Alive (around hWin z) γ ∩ Ici s₀) : value (X.run (ψ s)) = N43_1Fin.pos hWin z γ s := by
  rw [(hR.run s hs).2, N79_1Cross.value_pt]

/-- **The argument of the ray is the one of the line.** -/
theorem ride_arg {k : ℝ} (hk : flowing k) (g : Good k b z h) (hS : Turns k h X 0 S) (hR : Rid z (halfRay k 0 b z h) X s₀ ψ) {s₂ : ℝ}
    (hs : s₂ ∈ Alive (around hWin z) (halfRay k 0 b z h)) (h0 : s₀ < s₂) :
    ∃ δ > 0, ∀ x ∈ Ioo (s₂ - δ) (s₂ + δ), ∀ y ∈ Ioo (s₂ - δ) (s₂ + δ), x < y →
      (Passage.ray hWin z (halfRay k 0 b z h) k 0).arg x y = S (ψ x) (ψ y) := by
  have hF := g.fine
  set γ := halfRay k 0 b z h with hγ
  set L := Passage.ray hWin z γ k 0 with hL
  have hχ : 0 < chi k := N43_1Fin.chi_pos hk
  have hPa := N43_2Fin.path_of_fine hF
  obtain ⟨δ', hδ', hs1, hs2⟩ := ray_secants (q := k) hF hs
  set δ := min δ' (s₂ - s₀) with hδ
  have hδ0 : 0 < δ := lt_min hδ' (by linarith)
  have hI : Ioo (s₂ - δ) (s₂ + δ) ⊆ Ioo (s₂ - δ') (s₂ + δ') := Ioo_subset_Ioo (by linarith [min_le_left δ' (s₂ - s₀)]) (by linarith [min_le_left δ' (s₂ - s₀)])
  have hA : Ioo (s₂ - δ) (s₂ + δ) ⊆ Alive (around hWin z) γ ∩ Ici s₀ := fun x hx =>
    ⟨hs1 (hI hx), by show s₀ ≤ x; linarith [hx.1, min_le_right δ' (s₂ - s₀)]⟩
  have s1 : liftedSecants (Ioo (s₂ - δ) (s₂ + δ)) (N43_1Fin.pos hWin z γ) L.arg := N27_5.liftedSecants_mono hI hs2
  have s2 : liftedSecants (Ioo (s₂ - δ) (s₂ + δ)) (N43_1Fin.pos hWin z γ) fun x y => S (ψ x) (ψ y) := by
    have hm : ∀ p ∈ secantDomain (Ioo (s₂ - δ) (s₂ + δ)), (ψ p.1, ψ p.2) ∈ secantDomain (Ico (0:ℝ) 1) := fun p hp =>
      ⟨Ioo_subset_Ico_self (hR.run _ (hA hp.1)).1, Ioo_subset_Ico_self (hR.run _ (hA hp.2.1)).1, hR.mono (hA hp.1) (hA hp.2.1) hp.2.2⟩
    have hc := hR.cont.mono hA
    refine ⟨hS.secants.1.comp (f := fun p : ℝ × ℝ => (ψ p.1, ψ p.2)) ((hc.comp continuousOn_fst fun p hp => hp.1).prodMk
      (hc.comp continuousOn_snd fun p hp => hp.2.1)) hm, fun p hp => ?_⟩
    have := hS.secants.2 _ (hm p hp)
    simp only at this
    rwa [value_run hR (hA hp.1), value_run hR (hA hp.2.1)] at this
  obtain ⟨m, hm⟩ := lifts_int (show s₂ - δ < s₂ + δ by linarith) s2 s1
  have hm0 : m = 0 := by
    have hrI : s₂ ∈ Ioo (s₂ - δ) (s₂ + δ) := ⟨by linarith, by linarith⟩
    have hN : Ioo (s₂ - δ) (s₂ + δ) ∈ 𝓝 s₂ := Ioo_mem_nhds hrI.1 hrI.2
    have hseat := (g.seat s₂ hs).self_of_nhds
    have hyO : ∀ s ∈ Alive (around hWin z) γ, L.pos s = N43_1Fin.pos hWin z γ s := fun s hs => N43_1Fin.ray_pos_eq hF hs
    have hi : 0 < (value (X.run (ψ s₂))).im := by rw [value_run hR (hA hrI)]; exact hPa.maps hs
    have C : Carries k 0 (points hWin) id (fun _ _ => 0) (reoff L (-(chi k * (m * fullTurn)))) (linePass X S) (Ioo (s₂ - δ) (s₂ + δ)) ψ := by
      refine ⟨fun y hy => (hA hy).1, fun y hy => (hR.run y (hA hy)).1, fun y hy y' hy' h => hR.mono (hA hy) (hA hy') h, hR.cont.mono hA, fun y hy => ?_,
        fun y hy y' hy' h => ?_⟩
      · have h1 : (linePass X S).pos (ψ y) = N43_1Fin.pos hWin z γ y := value_run hR (hA hy)
        exact ⟨by rw [h1]; exact hPa.maps (hA hy).1, h1.trans (hyO y (hA hy).1).symm⟩
      · show -(chi k * (m * fullTurn)) + 0 + chi k * L.arg y y' = 0 + chi k * (S (ψ y) (ψ y') + 0)
        rw [hm y hy y' hy' h]; ring
    have b1 := N79_1RulCal.banked_ride (O := hWin) (W := hWin) (U := hWin) (g := h) (h := h) le_rfl le_rfl (by rw [N25_2Pin.shift_zero]) C hN
      (hS.banked _ (hR.run _ (hA hrI)).1 hi)
    have hoff : L.offset = 0 := by
      show -(0:ℝ) * _ - ((0:ℤ):ℝ) * _ = 0
      simp
    have b2 : Banked k h (reoff L 0) s₂ := by rw [show reoff L 0 = L by rw [← hoff]; rfl]; exact hseat.1
    have hp : L.pos s₂ ∈ points hWin := by rw [hyO s₂ hs]; exact hPa.maps hs
    have e := N79_1RulCal.off_eq (W := hWin) le_rfl le_rfl rfl (c := L) hp b1 b2 (hseat.2.up (subset_univ _))
    have hT : fullTurn ≠ 0 := Real.two_pi_pos.ne'
    have h2 : chi k * (m * fullTurn) = 0 := by linarith
    have h3 : (m : ℝ) = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h hχ.ne'
      · exact (mul_eq_zero.1 h).resolve_right hT
    exact_mod_cast h3
  refine ⟨δ, hδ0, fun x hx y hy hxy => ?_⟩
  rw [hm x hx y hy hxy, hm0]; simp

/-- **The end of the ray.** -/
theorem tail_of {k : ℝ} (hk : flowing k) (g : Good k b z h) (hS : Turns k h X 0 S) (hR : Rid z (halfRay k 0 b z h) X s₀ ψ) :
    Tail k 0 z (halfRay k 0 b z h) := by
  have hF := g.fine
  set γ := halfRay k 0 b z h with hγ
  have hPa := N43_2Fin.path_of_fine hF
  have hfar : ∀ R : ℝ, ∃ T ∈ Alive (around hWin z) γ, ∀ v ∈ Alive (around hWin z) γ, T < v → R < ‖N43_1Fin.pos hWin z γ v‖ := fun R => by
    have h1 : (pt '' closedBall (0 : ℂ) R)ᶜ ∈ 𝓝 pole := by
      refine ((isCompact_closedBall (0:ℂ) R).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds ?_
      rintro ⟨y, -, h2⟩; exact OnePoint.coe_ne_infty _ h2
    obtain ⟨T, hT, h2⟩ := (N43_2Fin.mem_late hPa.ne).1 (hR.lim h1)
    refine ⟨T, hT, fun v hv hlt => ?_⟩
    by_contra h3
    exact h2 ⟨hv, hlt⟩ ⟨_, mem_closedBall_zero_iff.2 (not_lt.1 h3), rfl⟩
  refine ⟨hfar, s₀, hR.mem, fun t₂ ht₂ hlt => ?_⟩
  have hA : ∀ x ∈ Alive (around hWin z) γ ∩ Ioi t₂, x ∈ Alive (around hWin z) γ ∩ Ici s₀ := fun x hx => ⟨hx.1, (hlt.trans hx.2).le⟩
  have hA2 : t₂ ∈ Alive (around hWin z) γ ∩ Ici s₀ := ⟨ht₂, hlt.le⟩
  have hr₂ := (hR.run t₂ hA2).1
  have hm : ∀ x ∈ Alive (around hWin z) γ ∩ Ioi t₂, (ψ t₂, ψ x) ∈ secantDomain (Ico (0:ℝ) 1) := fun x hx =>
    ⟨Ioo_subset_Ico_self hr₂, Ioo_subset_Ico_self (hR.run x (hA x hx)).1, hR.mono hA2 (hA x hx) hx.2⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn (hS.cont.mono (Icc_subset_Ico_right hr₂.2))).isBounded.exists_norm_le
  obtain ⟨T₃, hT₃, hb⟩ := hfar C
  refine ⟨fun x => S (ψ t₂) (ψ x), max t₂ T₃, max_alive ht₂ hT₃, ?_, fun x hx => ?_, ?_, fun q hq hlt' => ?_⟩
  · exact hS.secants.1.comp (f := fun x => (ψ t₂, ψ x)) (continuousOn_const.prodMk (hR.cont.mono hA)) hm
  · have := hS.secants.2 _ (hm x hx)
    simp only at this
    rwa [value_run hR hA2, value_run hR (hA x hx)] at this
  · obtain ⟨δ, hδ, h1⟩ := ride_arg hk g hS hR ht₂ hlt
    filter_upwards [Ioo_mem_nhdsGT (show t₂ < t₂ + δ by linarith)] with x hx
    exact (h1 t₂ ⟨by linarith, by linarith⟩ x ⟨by linarith [hx.1], hx.2⟩ hx.1).symm
  · have hqA : q ∈ Alive (around hWin z) γ ∩ Ioi t₂ := ⟨hq, (le_max_left _ _).trans_lt hlt'⟩
    have hbq := hb q hq ((le_max_right _ _).trans_lt hlt')
    have hlt2 : ψ t₂ < ψ q := hR.mono hA2 (hA q hqA) hqA.2
    have hq1 := (hR.run q (hA q hqA)).1
    have hmr : ∀ r ∈ Icc 0 (ψ t₂), (r, ψ q) ∈ secantDomain (Ico (0:ℝ) 1) := fun r hr =>
      ⟨⟨hr.1, hr.2.trans_lt hr₂.2⟩, Ioo_subset_Ico_self hq1, hr.2.trans_lt hlt2⟩
    obtain ⟨i, hi⟩ := far_arg (S := Icc 0 (ψ t₂)) isPreconnected_Icc (P := N43_1Fin.pos hWin z γ q) (p := fun r => value (X.run r))
      (hS.cont.mono (Icc_subset_Ico_right hr₂.2)) (fun r hr => (hC _ ⟨r, hr, rfl⟩).trans_lt hbq) (a := fun r => S r (ψ q))
      (hS.secants.1.comp (f := fun r => (r, ψ q)) (by fun_prop) hmr) fun r hr => by
        have := hS.secants.2 _ (hmr r hr)
        simp only at this
        rwa [value_run hR (hA q hqA)] at this
    have a0 : S 0 (ψ q) = _ := hi 0 ⟨le_rfl, hr₂.1.le⟩
    have a1 : S (ψ t₂) (ψ q) = _ := hi (ψ t₂) ⟨hr₂.1.le, le_rfl⟩
    rw [hS.norm _ hq1, hS.start, N79_1Cross.value_pt, value_run hR (hA q hqA)] at a0
    simp only [Complex.ofReal_zero, sub_zero, zero_div, Complex.arg_one, add_zero] at a0
    have hi0 : i = 0 := N78_Mvr.key_int (by push_cast; linarith)
    show S (ψ t₂) (ψ q) = _
    rw [a1, value_run hR hA2, hi0]; simp

end IGBlueprint.Lib.N78_Mzo
