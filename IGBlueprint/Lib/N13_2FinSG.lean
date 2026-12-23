import IGBlueprint.Lib.N13_2FinSF

/-!
# Node 13.2: a chord follows a stub, for words with marks at the origin

`follow_all`: `follow` for every word with all partial sums at least `avoid k`. The chord is stopped at the first
visit of a small circle around the origin; a logarithmic spiral joins the tip with the stub.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N13_1Fin
open IGBlueprint.Lib.N7_3Fin (trace_join simple_join map_facts start_mem finish_mem)
open IGBlueprint.Lib.N17_2Chart (mem_half)
open QuantumZipper (H)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The spiral between two points of the half-plane. -/
def sp (z w : ℂ) (t : ℝ) : ℂ := Complex.exp (sg (Complex.log z) (Complex.log w) t)

theorem sp_cont (z w : ℂ) : Continuous (sp z w) := Complex.continuous_exp.comp (sg_cont _ _)

theorem sp_norm (z w : ℂ) (t : ℝ) :
    ‖sp z w t‖ = Real.exp (Real.log ‖z‖ + t * (Real.log ‖w‖ - Real.log ‖z‖)) := by
  unfold sp sg
  rw [Complex.norm_exp]
  simp [Complex.log_re, Complex.mul_re]

theorem arg_mem {z : ℂ} (hz : z ∈ H) : (Complex.log z).im ∈ Ioo 0 Real.pi := by
  have h : 0 < z.im := hz
  rw [Complex.log_im]
  refine ⟨(Complex.arg_nonneg_iff.2 h.le).lt_of_ne fun e => ?_, Complex.arg_lt_pi_iff.2 (Or.inr h.ne')⟩
  exact h.ne' (Complex.arg_eq_zero_iff.1 e.symm).2

theorem sp_mem {z w : ℂ} (hz : z ∈ H) (hw : w ∈ H) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : sp z w t ∈ H := by
  have h1 := arg_mem hz
  have h2 := arg_mem hw
  show 0 < (sp z w t).im
  unfold sp sg
  rw [Complex.exp_im]
  refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_mem_Ioo ?_)
  have e : (Complex.log z + (t : ℂ) * (Complex.log w - Complex.log z)).im =
      (1 - t) * (Complex.log z).im + t * (Complex.log w).im := by
    simp [Complex.mul_im]; ring
  rw [e]
  exact (convex_Ioo 0 Real.pi) h1 h2 (by linarith [ht.2]) ht.1 (by ring)

/-- **The chord follows a stub.** -/
theorem follow_all {k : ℝ} (hk : ordinary k) {S : Shp} {σ : Vals S} (hσ : ∀ s j, avoid k ≤ σ s j)
    {l : List (Set Sph)} (ho : ∀ V ∈ l, IsOpen V) {a : Curve} (ha : Stub a) (ht : Trk l a) {N : Set Sph}
    (hN : IsOpen N) (haN : a.finish ∈ N) : chordal k (S.word σ) (Ev l N) ≠ 0 := by
  match l, ho, ht with
  | [], _, ht => exact ht.elim
  | V :: l, ho, ht =>
  obtain ⟨G, hGo, hsG, hGV, hG⟩ := ht.tail ha.simple (ho V (by simp))
  rw [ha.start] at hsG
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hGo.preimage (OnePoint.continuous_coe (X := ℂ))).mem_nhds (show (0 : ℂ) ∈ pt ⁻¹' G from hsG))
  set δ := ρ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set O := pt '' ball (0 : ℂ) δ with hO
  have hOo : IsOpen O := OnePoint.isOpenMap_coe _ isOpen_ball
  have hcl : ∀ ε : ℝ, IsClosed (pt '' closedBall (0 : ℂ) ε) := fun ε =>
    ((isCompact_closedBall 0 ε).image OnePoint.continuous_coe).isClosed
  have hK : Met (Oᶜ ∪ ∅) := met_of (Q := (pt '' closedBall (0 : ℂ) δ)ᶜ) hOo ⟨0, mem_ball_self hδ0, rfl⟩
    (hcl δ).isOpen_compl (by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e)
    (Set.disjoint_left.2 fun q hq hq' => hq (image_mono ball_subset_closedBall hq')) isClosed_empty (by simp)
  -- the last visit of the disk of twice the radius
  set T : Set ℝ := {t ∈ Icc 0 1 | a.run t ∈ pt '' closedBall (0 : ℂ) ρ} with hT
  have hTc : IsClosed T := isClosed_Icc.inter ((hcl ρ).preimage (N17_2Window.continuous_run a))
  have hb : BddAbove T := ⟨1, fun t ht => ht.1.2⟩
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, by
    rw [show a.run 0 = pt 0 from ha.start]; exact ⟨0, mem_closedBall_self hρ.le, rfl⟩⟩
  have hu := hTc.csSup_mem ⟨0, h0T⟩ hb
  set u := sSup T with hud
  have hlast : ∀ t ∈ Ioc u 1, a.run t ∉ pt '' closedBall (0 : ℂ) ρ := fun t ht h =>
    not_lt.2 (le_csSup hb ⟨⟨hu.1.1.trans ht.1.le, ht.2⟩, h⟩) ht.1
  obtain ⟨⟨hu0, hu1'⟩, w, hw, hwu⟩ := hu
  have hwG : a.run u ∈ G := by rw [← hwu]; exact hball hw
  obtain ⟨hu1, htail⟩ := hG u ⟨hu0, hu1'⟩ hwG
  have hwρ : ‖w‖ = ρ := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hw) (not_lt.1 fun hlt => ?_)
    have h1 : ∀ᶠ t in 𝓝[>] u, a.run t ∈ pt '' ball (0 : ℂ) ρ :=
      ((N17_2Window.continuous_run a).tendsto u).mono_left nhdsWithin_le_nhds
        ((OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds (by rw [← hwu]; exact ⟨w, mem_ball_zero_iff.2 hlt, rfl⟩))
    obtain ⟨t, ht, ht'⟩ := (h1.and (Ioc_mem_nhdsGT hu1)).exists
    exact hlast t ht' (image_mono ball_subset_closedBall ht)
  have hu0' : 0 < u := hu0.lt_of_ne fun e => by
    rw [← e, show a.run 0 = pt 0 from ha.start] at hwu
    rw [pt_injective hwu, norm_zero] at hwρ
    exact hρ.ne hwρ
  have hwH : w ∈ H := mem_half.1 (hwu ▸ ha.sub ⟨u, ⟨hu0', hu1'⟩, rfl⟩)
  refine restart_pos hk hσ hK (G := {b | b.trace ⊆ pt '' closedBall (0 : ℂ) δ ∧ ∃ z ∈ H, b.finish = pt z ∧ ‖z‖ = δ})
    (fun hnull => ?_) ?_
  · have hle : chordal k (S.word σ) univ = 0 := by
      refine measure_mono_null (fun X _ => ?_) (measure_union_null hnull (ae_iff.1 (ae_mid hk hσ)))
      by_cases hm : Middle X
      swap; · exact Or.inr hm
      obtain ⟨f0, f1, f2, f3, f4⟩ := first_stub hK hm
      set τ := X.firstTime (Oᶜ ∪ ∅) with hτ
      have f3' : ∀ v ∈ Ico 0 τ, X.run v ∈ O := fun v hv => by
        by_contra hc; exact f3 v hv (Or.inl hc)
      have hτc : X.run τ ∈ pt '' closedBall (0 : ℂ) δ := by
        refine (hcl δ).mem_of_tendsto (((N17_2Window.continuous_run X).tendsto τ).mono_left
          (nhdsWithin_le_nhds (s := Iio τ))) ?_
        filter_upwards [Ico_mem_nhdsLT f0] with v hv using image_mono ball_subset_closedBall (f3' v hv)
      have hfin : (X.through (Oᶜ ∪ ∅)).finish = X.run τ := N31_6.finish_part X 0 τ
      have hhalf : X.run τ ∈ half := by rw [← hfin]; exact f4.finish_mem
      refine Or.inl ⟨?_, ?_⟩
      · rw [show (X.through (Oᶜ ∪ ∅)).trace = _ from N15_1.trace_part X le_rfl f0.le f1.le]
        rintro _ ⟨v, hv, rfl⟩
        rcases hv.2.lt_or_eq with h | h
        · exact image_mono ball_subset_closedBall (f3' v ⟨hv.1, h⟩)
        · rw [h]; exact hτc
      · obtain ⟨z, hz, e⟩ := hτc
        refine ⟨z, mem_half.1 (e ▸ hhalf), by rw [hfin, e], le_antisymm (mem_closedBall_zero_iff.1 hz)
          (not_lt.1 fun hlt => ?_)⟩
        rcases f2 with h | h
        · exact h ⟨z, mem_ball_zero_iff.2 hlt, e⟩
        · exact h
    have hp : IsProbabilityMeasure (chordal k (S.word σ)) :=
      StageLaw.isProbabilityMeasure_chordal hk.1 (S.legal fun s j => (avoid_gt' hk).trans_le (hσ s j)).1
    rw [measure_univ] at hle
    exact one_ne_zero hle
  · rintro b ⟨hbB, z, hzH, hbz, hzδ⟩ sb
    obtain ⟨h, r, hs⟩ := exists_slit sb
    refine ⟨h, r, hs, ?_⟩
    -- the spiral
    have hz0 : 0 < ‖z‖ := by rw [hzδ]; exact hδ0
    have hw0 : 0 < ‖w‖ := by rw [hwρ]; exact hρ
    have hlog : Real.log ‖z‖ < Real.log ‖w‖ := Real.log_lt_log hz0 (by rw [hzδ, hwρ, hδ]; linarith)
    have hsmono : StrictMono fun t => ‖sp z w t‖ := fun x y hxy => by
      simp only [sp_norm]
      exact Real.exp_lt_exp.2 (by nlinarith)
    have hsp0 : sp z w 0 = z := by simp [sp, sg, Complex.exp_log (norm_pos_iff.1 hz0)]
    have hsp1 : sp z w 1 = w := by simp [sp, sg, Complex.exp_log (norm_pos_iff.1 hw0)]
    set e := cv _ (sp_cont z w) with he
    have te : e.trace = pt '' (sp z w '' Icc 0 1) := cv_trace _
    have e0 : e.start = pt z := by rw [he, cv_start, hsp0]
    have e1 : e.finish = a.run u := by rw [he, cv_finish, hsp1, hwu]
    have es : e.Simple := cv_simple _ fun x _ y _ exy => hsmono.injective (congrArg norm exy)
    have heρ : ∀ q ∈ e.trace, q ∈ pt '' closedBall (0 : ℂ) ρ := by
      rw [te]
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨_, mem_closedBall_zero_iff.2 ?_, rfl⟩
      have := hsmono.monotone ht.2
      simp only [hsp1, hwρ] at this
      exact this
    have t3 : (a.part u 1).trace = a.run '' Icc u 1 := N15_1.trace_part a hu0 hu1.le le_rfl
    have hoff : ∀ q ∈ (a.part u 1).trace, q ∈ pt '' closedBall (0 : ℂ) ρ → q = a.run u := by
      rw [t3]
      rintro _ ⟨t, ht, rfl⟩ hq
      rcases ht.1.eq_or_lt with h' | h'
      · rw [h']
      · exact absurd hq (hlast t ⟨h', ht.2⟩)
    have hδρ : pt '' closedBall (0 : ℂ) δ ⊆ pt '' closedBall (0 : ℂ) ρ :=
      image_mono (closedBall_subset_closedBall (by rw [hδ]; linarith))
    have hwb : a.run u ∉ b.trace := fun h' => by
      obtain ⟨y, hy, hy'⟩ := hbB h'
      rw [← hwu] at hy'
      have := mem_closedBall_zero_iff.1 hy
      rw [pt_injective hy', hwρ, hδ] at this
      linarith
    obtain ⟨c1, c2, c3, c4⟩ := connect hs ha.simple hu0 hu1 es (e0.trans hbz.symm) e1
      (fun q hq hq' => hoff q hq' (heρ q hq))
      (fun q hq hq' => by
        rw [te] at hq
        obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hq
        refine ⟨mem_half.2 (sp_mem hzH hwH ht), fun h' => ?_⟩
        obtain ⟨y, hy, hy'⟩ := hbB h'
        have h1 := mem_closedBall_zero_iff.1 hy
        rw [pt_injective hy'] at h1
        have h2 : 0 < t := ht.1.lt_of_ne fun h3 => hq' (by rw [← h3, hsp0, hbz])
        have h3 := hsmono h2
        simp only [hsp0, hzδ] at h3
        linarith)
      (fun q hq => ⟨by
          rw [t3] at hq
          obtain ⟨t, ht, rfl⟩ := hq
          exact ha.sub ⟨t, ⟨hu0'.trans_le ht.1, ht.2⟩, rfl⟩,
        fun h' => hwb (hoff q hq (hδρ (hbB h')) ▸ h')⟩)
    have hzn : pt z ∉ (a.part u 1).trace := fun h' => by
      have h1 := hoff _ h' (hδρ (hbB (hbz ▸ finish_mem b)))
      exact hwb (h1 ▸ hbz ▸ finish_mem b)
    have heG : e.trace ⊆ G := fun q hq => by
      obtain ⟨y, hy, rfl⟩ := heρ q hq
      exact hball hy
    have hd : Trk (V :: l) (e.join (a.part u 1)) := htail.prepend (heG.trans hGV) c1 (by rw [e0]; exact hzn)
    have hfin : (e.join (a.part u 1)).finish = a.finish := by
      rw [N42_1Fin.finish_join c1, N31_6.finish_part]; rfl
    have hW0 : ∀ s, (cutW (r := r) (hr := hs.pos) (hm := hs.mono) σ) s 0 = 0 := fun s => rfl
    have hWσ := cutW_ge hk hσ (r := r) (hr := hs.pos) (hm := hs.mono)
    have hfine := hs.fine sb
    have hmain := chart_ev hk hWσ hfine ho (fun a ha h' N hN hN' => follow hk _ _ rfl _ _ hW0 hWσ (fun U hU => by
      obtain ⟨U', hU', rfl⟩ := List.mem_map.1 hU
      exact (pull_spec hfine.cont (ho U' hU')).1) a ha h' N hN hN') c2 c3 c4 hd hN (by rw [hfin]; exact haN)
    rw [cutD, tl_chordal hk.1 _ hW0]
    refine fun h' => hmain (measure_mono_null (fun C hC => ev_prepend sb hs ?_ hC) h')
    intro q hq
    obtain ⟨y, hy, rfl⟩ := hδρ (hbB hq)
    exact hGV (hball hy)

end IGBlueprint.Lib.N13_2Fin
