import IGBlueprint.Lib.N48_2FinCrv
import IGBlueprint.Lib.N48_2FinTrf
import IGBlueprint.Lib.N32_2FinGap
import IGBlueprint.Lib.N36_2FinReaPl

/-!
# Node 48.2: a side of the piece is covered by the rays from the labels

`part_of_map'`: an arc of a mapped curve is the image of a part, also when its ends agree. `time_sim`: a ray has simple points in every interval of
time. `rail`: a piece of the line whose image runs along a ray of the plane field is a part of a ray of the half-plane from the label of a mark.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function
open scoped Real

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N28_2Fin (arc)
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N43_1Fin (Trk ex)
open IGBlueprint.Lib.N29_11Fin (line prj_line properLine)
open IGBlueprint.Lib.N31_6Fin (Hub no_run)
open IGBlueprint.Lib.N31_7Fin (Sim sim_of_once)
open IGBlueprint.Lib.N31_2Fin (dy)
open IGBlueprint.Lib.N36_2Fin (stp)

local notation "I" => unitInterval

/-- **An arc of the image of a prefix is the image of a part.** The ends of the arc may agree. -/
theorem part_of_map' {β : ℝ → ℂ} {z : ℂ} {T σ₁ σ₂ : ℝ} (h : Trk β z T) (h12 : σ₁ < σ₂) (h2 : σ₂ ≤ T) (hne : ∃ r ∈ Icc σ₁ σ₂, β r ≠ β σ₁)
    {c b Y : Curve} {f g : SphereMap} {S : Set Sph} (hc : c.trace ⊆ S) (hY : Y.trace ⊆ S) (hf : ContinuousOn f S) (hg : ContinuousOn g (f '' S))
    (hgf : ∀ x ∈ S, g (f x) = x) (hcf : c.map f = h.crv) (hYf : Y.map f = arc β σ₁ σ₂) (hb : c.Prefix b) :
    ∃ r ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ioc r 1, b.part r t = Y := by
  obtain ⟨r, hr, hne⟩ := hne
  have m₁ := h12.le.trans h2
  have mr := hr.2.trans h2
  have hLr : 0 < Curve.clock h.raw 1 := N43_1Fin.clock_pos_of_ne (x := Trk.ti T r) (y := Trk.ti T σ₁) fun e => by
    rw [h.at_ti m₁, h.at_ti mr] at e
    exact hne (OnePoint.coe_injective e)
  have hti : Trk.ti T σ₁ < Trk.ti T σ₂ := Trk.ti_lt h12
  have e1 : h.crv.part (phr h.raw (Trk.ti T σ₁)) (phr h.raw (Trk.ti T σ₂)) = arc β σ₁ σ₂ := by
    rw [← h.ofRaw_arc h12 h2, ofRaw_partOf]
    exact part_ofRaw hLr (Trk.ti_mem m₁) (Trk.ti_mem h2) hti.le
  set P := phr h.raw (Trk.ti T σ₁) with hP
  set Q := phr h.raw (Trk.ti T σ₂) with hQ
  have hPQ : P < Q := by
    refine lt_of_le_of_ne (monotone_phr _ hti.le) fun e => hne ?_
    have e2 : phr h.raw (Trk.ti T r) = P :=
      le_antisymm (e ▸ monotone_phr _ (Trk.ti_le hr.2)) (monotone_phr _ (Trk.ti_le hr.1))
    have h3 := run_phr hLr (Trk.ti T σ₁)
    have h4 := run_phr hLr (Trk.ti T r)
    rw [e2, h3] at h4
    have h5 : ex h.raw (Trk.ti T σ₁) = ex h.raw (Trk.ti T r) := h4
    rw [h.at_ti m₁, h.at_ti mr] at h5
    exact (OnePoint.coe_injective h5).symm
  have hcr : ∀ u, c.rep u ∈ c.trace := fun u => N17_2Chart.rep_mem_trace c u
  have hcm : c.map f = Curve.ofRaw (N17_2Chart.comp f c.rep (hf.mono hc) hcr) :=
    N17_2Chart.map_eq (N37_3.isCompact_trace c) Subset.rfl (hf.mono hc)
  set R : RawCurve := N17_2Chart.comp f c.rep (hf.mono hc) hcr with hR
  have hLR : 0 < Curve.clock R 1 := by
    refine N4_6Lifted.clock_pos_of_nonsingleton fun hs => hne ?_
    rw [← hcm, hcf, Trk.trace_crv] at hs
    exact OnePoint.coe_injective (hs ⟨_, Or.inr ⟨r, mr, rfl⟩, rfl⟩ ⟨_, Or.inr ⟨σ₁, m₁, rfl⟩, rfl⟩)
  obtain ⟨s, hs, t, ht, hst, -, -, e⟩ := raw_part hLR (phr_mem _ _) (phr_mem _ _) hPQ
  have h6 : (c.part s t).trace ⊆ c.trace := N30_1Subparts.trace_part_subset hs.1 hst.le ht.2
  have h7 : (c.part s t).map f = Y.map f := by
    rw [hYf, ← e1, ← hcf, hcm, e, part_eq_partOf]
    have hin : ∀ u, partOf c.rep s t u ∈ c.trace := fun u => hcr _
    rw [N17_2Chart.map_ofRaw (N37_3.isCompact_trace c) hin (hf.mono hc)]
    symm
    exact N17_2Chart.ofFun_eq fun u => rfl
  have h8 := map_cancel (h6.trans hc) hY hf hg hgf h7
  obtain ⟨T', hT', h9⟩ := prefix_part hb
  rw [h9 s hs t ht] at h8
  have hT0 : 0 < T' := hT'.1.lt_of_ne fun h0 => by
    rw [← h0, zero_mul, zero_mul] at h8
    have h10 : (arc β σ₁ σ₂).trace.Subsingleton := by
      rw [← hYf, ← h8]
      have h11 : b.part 0 0 = Curve.ofFun fun _ => b.run 0 := N1_2.ofFun_congr fun u _ => by simp
      have h12 : (b.part 0 0).trace ⊆ {b.run 0} := by
        rw [h11, N17_2Chart.ofFun_eq (p := ContinuousMap.const _ (b.run 0)) fun _ => rfl, N19_2.trace_ofRaw]
        rintro _ ⟨u, rfl⟩; rfl
      have h13 : ((b.part 0 0).map f).trace ⊆ {f (b.run 0)} := by
        have h14 : (b.part 0 0).trace ⊆ S := by rw [h8]; exact hY
        rw [N17_2Chart.map_eq (N37_3.isCompact_trace _) Subset.rfl (hf.mono h14), N19_2.trace_ofRaw]
        rintro _ ⟨u, rfl⟩
        exact congrArg f (h12 (N17_2Chart.rep_mem_trace _ u))
      exact subsingleton_singleton.anti h13
    have h15 : ContinuousOn β (Icc σ₁ σ₂) := h.cont.mono fun x hx => hx.2.trans h2
    rw [N43_1Fin.trace_arc h12.le h15] at h10
    exact hne (OnePoint.coe_injective (h10 ⟨_, ⟨r, hr, rfl⟩, rfl⟩ ⟨_, ⟨σ₁, left_mem_Icc.2 h12.le, rfl⟩, rfl⟩))
  have hlt : T' * s < T' * t := mul_lt_mul_of_pos_left hst hT0
  have hle : T' * t ≤ 1 := by nlinarith [hT'.1, hT'.2, ht.1, ht.2]
  exact ⟨T' * s, ⟨mul_nonneg hT'.1 hs.1, hlt.trans_le hle⟩, T' * t, ⟨hlt, hle⟩, h8⟩

/-- **A ray has simple points in every interval of time.** -/
theorem time_sim {E : PlaneRay} {v : ℂ} (H : Hub E v) {p₀ q₀ : ℝ} (hpq : p₀ < q₀) : ∃ t ∈ Ioo p₀ q₀, Sim (pos E v) t := by
  have hn := H.nice
  obtain ⟨t, ht, htN⟩ := N31_7Fin.exists_off (N := fun m : ℤ => if m = 0 then ∅ else line E 0 ⁻¹' range (line E m)) (fun m => by
    split_ifs
    · exact isClosed_empty
    · exact (N32_1Fin.closed_line hn _).preimage (properLine hn 0).cont) hpq (fun m p q _ hpq _ hsub => by
    split_ifs at hsub with h2
    · exact hsub ⟨le_rfl, hpq.le⟩
    · exact no_run H (Ne.symm h2) hpq (image_subset_iff.2 hsub))
  refine ⟨t, ht, sim_of_once (hn.ridge v) (fun h => ?_) fun q hq he => ?_⟩
  · have h1 : Complex.exp (line E 0 t) + v = v := (N31_6Fin.exp_line hn 0 t).trans h
    exact Complex.exp_ne_zero _ (add_eq_right.1 h1)
  · have h1 : Complex.exp (line E 0 q) = Complex.exp (line E 0 t) := by
      have h2 := congrFun (prj_line hn 0 v) q
      have h3 := congrFun (prj_line hn 0 v) t
      exact add_right_cancel (b := v) (h2.trans (he.trans h3.symm))
    obtain ⟨n, hn'⟩ := N31_6Fin.exists_turn h1.symm
    have h2 : line E 0 t = line E n q := by rw [hn', ← N31_6Fin.line_turn, zero_add]
    by_cases h0 : n = 0
    · rw [h0] at h2; exact hq ((properLine hn 0).inj h2.symm)
    · refine htN n ?_
      show t ∈ if n = 0 then ∅ else line E 0 ⁻¹' range (line E n)
      rw [ite_eq_right h0]
      exact ⟨q, h2.symm⟩

/-- A ray as a run from its seed. -/
theorem nice_trk {E : PlaneRay} (hn : Nice E) (v : ℂ) (T : ℝ) : Trk (pos E v) v T :=
  ⟨(hn.ridge v).cont.continuousOn, (hn.ridge v).bot⟩

variable {k θ : ℝ} {b : Steps} {l : Lens} {z : ℂ} {g : HField}

/-- **A side is covered by the rays from the labels.** The path `B` in the half-plane goes along the ray from `v` with increasing time `μ`. -/
theorem rail (hv : l.valid) (hi : InjOn l.project H) {e : ℂ → PlaneRay} {v : ℂ} (hub : Hub (e v) v) (hn : ∀ u ∈ dy, Nice (e u))
    (fork : N31_7Fin.Fork (pos (e v) v) fun u => pos (e u) u) (cov : ∀ u ∈ dy, Cvr k θ b l z g (e u) u) {B : ℝ → ℂ} (hB : Continuous B)
    (hBH : ∀ s ∈ Ioo (0 : ℝ) 1, B s ∈ H) (hBn : ∀ s t, s < t → ∃ r ∈ Icc s t, B r ≠ B s) {μ : ℝ → ℝ} (hμc : ContinuousOn μ (Ioo 0 1))
    (hμm : StrictMonoOn μ (Ioo 0 1)) (hμ : ∀ s ∈ Ioo (0 : ℝ) 1, Iv l z (B s) = pos (e v) v (μ s)) {s₁ t₁ : ℝ} (h0 : 0 < s₁) (h1 : s₁ < t₁) (h2 : t₁ < 1) :
    ∃ u ∈ dy, u ∈ points (l.window z) ∧ ∀ ℓ ∈ H, Iv l z ℓ = u → ∃ n, ∃ r ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ioc r 1,
      (Ray.geometry hWin ℓ (halfRay k θ b ℓ g) n).part r t = arc B s₁ t₁ := by
  obtain ⟨V, hVe, C⟩ := iv_conf hv hi z
  have hsub : Icc (s₁ / 2) t₁ ⊆ Ioo (0 : ℝ) 1 := fun s hs => ⟨by linarith [hs.1], hs.2.trans_lt h2⟩
  have hsub' : Icc s₁ t₁ ⊆ Icc (s₁ / 2) t₁ := Icc_subset_Icc (by linarith) le_rfl
  have ma : s₁ / 2 ∈ Ioo (0 : ℝ) 1 := hsub ⟨le_rfl, by linarith⟩
  have mb : s₁ ∈ Ioo (0 : ℝ) 1 := hsub ⟨by linarith, h1.le⟩
  have mc : t₁ ∈ Ioo (0 : ℝ) 1 := hsub ⟨by linarith, le_rfl⟩
  have hab : μ (s₁ / 2) < μ s₁ := hμm ma mb (by linarith)
  have hbc : μ s₁ < μ t₁ := hμm mb mc h1
  -- the points of the ray in the window
  have hin : ∀ ρ ∈ Icc (μ (s₁ / 2)) (μ t₁), pos (e v) v ρ ∈ points V := fun ρ hρ => by
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc (by linarith) (hμc.mono hsub) hρ
    rw [← hμ s (hsub hs)]; exact C.bij.mapsTo (hBH s (hsub hs))
  obtain ⟨σ, hσ, hsim⟩ := time_sim hub hab
  obtain ⟨f', hf'⟩ := exists_flat ((hub.nice.ridge v).arc σ)
  have hfar := hsim _ (isOpen_Ioo.mem_nhds hσ)
  have hO : points V ∩ (closure (pos (e v) v '' (Ioo (μ (s₁ / 2)) (μ s₁))ᶜ))ᶜ ∈ 𝓝 (pos (e v) v σ) :=
    (V.isOpen.inter isClosed_closure.isOpen_compl).mem_nhds ⟨hin σ ⟨hσ.1.le, (hσ.2.trans hbc).le⟩, hfar⟩
  obtain ⟨u, hud, huO, -, s', t', ⟨φ, hφ⟩, hback⟩ := fork σ hsim f' hf' _ hO .left
  change ∀ r : Ici s', pos (e u) u (φ r) = pos (e v) v r at hφ
  have hs' : s' ∈ Ioo (μ (s₁ / 2)) (μ s₁) := by
    by_contra hc
    have e1 : pos (e u) u t' = pos (e v) v s' := by
      have := hφ ⟨s', self_mem_Ici⟩; rwa [N28_4Fin.iso_base] at this
    have e2 : pos (e u) u t' ∈ (closure (pos (e v) v '' (Ioo (μ (s₁ / 2)) (μ s₁))ᶜ))ᶜ := (hback t' le_rfl).2
    rw [e1] at e2
    exact e2 (subset_closure ⟨s', hc, rfl⟩)
  refine ⟨u, hud, hVe ▸ huO.1, fun ℓ hℓ hℓu => ?_⟩
  -- the change of time
  set κ : ℝ → ℝ := fun s => φ (projIci s' (μ s)) with hκ
  have hproj : ∀ s ∈ Icc s₁ t₁, ((projIci s' (μ s) : Ici s') : ℝ) = μ s := fun s hs => by
    have h3 : s' ≤ μ s := hs'.2.le.trans (hμm.monotoneOn mb (hsub (hsub' hs)) hs.1)
    rw [coe_projIci, max_eq_right h3]
  have hκc : ContinuousOn κ (Icc s₁ t₁) := (continuous_subtype_val.comp (φ.continuous.comp ((continuous_const.max continuous_id).subtype_mk _))).comp_continuousOn (hμc.mono (hsub'.trans hsub))
  have hκm : StrictMonoOn κ (Icc s₁ t₁) := fun s hs t ht hst => by
    have h3 : projIci s' (μ s) < projIci s' (μ t) := by
      rw [← Subtype.coe_lt_coe, hproj s hs, hproj t ht]
      exact hμm (hsub (hsub' hs)) (hsub (hsub' ht)) hst
    exact Subtype.coe_lt_coe.2 (φ.lt_iff_lt.2 h3)
  have hκe : ∀ s ∈ Icc s₁ t₁, pos (e u) u (κ s) = Iv l z (B s) := fun s hs => by
    rw [hμ s (hsub (hsub' hs)), ← hproj s hs]; exact hφ _
  have m1 : s₁ ∈ Icc s₁ t₁ := left_mem_Icc.2 h1.le
  have m2 : t₁ ∈ Icc s₁ t₁ := right_mem_Icc.2 h1.le
  -- the run of the merging ray
  have hu := hn u hud
  have hrun : ∀ r ≤ κ t₁, pos (e u) u r ∈ points V := fun r hr => by
    rcases le_total r t' with h3 | h3
    · exact (hback r h3).1
    · obtain ⟨ρ, hρ⟩ := φ.surjective ⟨r, h3⟩
      have h4 : pos (e u) u r = pos (e v) v ρ := by rw [← hφ ρ, hρ]
      have h5 : ρ ≤ projIci s' (μ t₁) := φ.le_iff_le.1 (by rw [hρ]; exact hr)
      rw [h4]
      exact hin _ ⟨hs'.1.le.trans ρ.2, by rw [← hproj t₁ m2]; exact h5⟩
  obtain ⟨c1, c2⟩ := N43_4Fin.trk_compact (nice_trk hu u (κ t₁))
  obtain ⟨W, c, n, C₀, hKW, hWc, hCc, hCH, hct, hcm, hpre⟩ := cov u hud _ c1 c2 (mem_insert _ _) (by
    rw [← hVe]; refine insert_subset huO.1 ?_
    rintro _ ⟨r, hr, rfl⟩; exact hrun r hr) ℓ hℓ hℓu
  obtain ⟨T, -, hT2, hT, hstp⟩ := N36_2Fin.exit_trk hu (hKW (mem_insert _ _)) hWc
  have hTT : κ t₁ ≤ T := not_lt.1 fun h3 => hT2 (hKW (Or.inr ⟨T, h3.le, rfl⟩))
  refine ⟨n, part_of_map' (f := atInfinity (Iv l z)) (g := atInfinity (invFunOn (Iv l z) (points hWin))) (S := pt '' (C₀ ∪ B '' Icc s₁ t₁)) hT
    (hκm m1 m2 h1) hTT ?_ (hct.trans (image_mono subset_union_left)) ?_ ?_ ?_ ?_ (hcm.trans hstp) ?_ hpre⟩
  · obtain ⟨r, hr, hne⟩ := hBn s₁ t₁ h1
    refine ⟨κ r, ⟨hκm.monotoneOn m1 hr hr.1, hκm.monotoneOn hr m2 hr.2⟩, fun e1 => hne ?_⟩
    rw [hκe r hr, hκe s₁ m1] at e1
    exact C.bij.injOn (hBH r (hsub (hsub' hr))) (hBH s₁ mb) e1
  · rw [trace_arc' hB, uIcc_of_le h1.le]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, Or.inr ⟨x, hx, rfl⟩, rfl⟩
  · exact (N43_1Fin.contOn_atInfinity hWin.isOpen C.fd.continuousOn).mono (image_mono (union_subset hCH (by
      rintro _ ⟨x, hx, rfl⟩; exact hBH x (hsub (hsub' hx)))))
  · refine (N43_1Fin.contOn_atInfinity V.isOpen C.gd.continuousOn).mono ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨Iv l z w, C.bij.mapsTo ?_, rfl⟩
    rcases hw with hw | ⟨x, hx, rfl⟩
    exacts [hCH hw, hBH x (hsub (hsub' hx))]
  · rintro _ ⟨w, hw, rfl⟩
    refine congrArg pt (C.inv.1 ?_)
    rcases hw with hw | ⟨x, hx, rfl⟩
    exacts [hCH hw, hBH x (hsub (hsub' hx))]
  · rw [arc_map (B := fun s => Iv l z (B s)) hB ?_ fun x _ => rfl, ← arc_time (hu.ridge u).cont (by rw [uIcc_of_le h1.le]; exact hκc) (hκm m1 m2 h1) ?_]
    · refine N1_2.ofFun_congr fun r hr => ?_
      have hm : s₁ + (t₁ - s₁) * r ∈ Icc s₁ t₁ := ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
      exact congrArg pt (hκe _ hm).symm
    · intro r hr r' hr' hrr
      exact hκm.monotoneOn ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩ ⟨by nlinarith [hr'.1], by nlinarith [hr'.2]⟩ (by nlinarith)
    · rw [trace_arc' hB, uIcc_of_le h1.le]
      refine (N43_1Fin.contOn_atInfinity hWin.isOpen C.fd.continuousOn).mono ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hBH x (hsub (hsub' hx)), rfl⟩

end IGBlueprint.Lib.N48_2Fin
