import IGBlueprint.Lib.N62_6FinWgm

/-!
# Node 62.6: the probe reaches the landing point

`west_arc`: if the whole line from `ξ` stays outside a disk and its image lies on the probe, then the probe reaches the landing point, and until then it runs along
this image.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good)
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf ext)

variable {k θ φ c₀ : ℝ} {d : Steps} {z : ℂ} {G : Set HField} {ρ : HField → Rec} {p : Side → Rec → ℝ} {x : Rec → ℝ} {t : ℚ → Rec → ℝ} {Z : HField → HField}
  {Φ : Curve × ℂ → ℂ} {h g T : HField} {i : Idx} {R' ε : ℝ} {B : Set ℂ} {J : Set ℝ} {U : Set (Word × (Curve × HField))} {d₀ : ℕ → ℂ}

/-- A curve which stays in a compact part of `B` is not followed by a curve to the pole. -/
theorem no_stay {L A' : Curve} (hT : Together B L A') (hB : IsOpen B) {K : Set ℂ} (hK : IsCompact K) (hKB : K ⊆ B) (hL : L.trace ⊆ pt '' K) (h0 : A'.run 0 ∈ pt '' K)
    (h1 : A'.run 1 = pole) : False := by
  have hKc : IsClosed (pt '' K) := (hK.image OnePoint.continuous_coe).isClosed
  have hBo : IsOpen (pt '' B) := OnePoint.isOpenEmbedding_coe.isOpenMap _ hB
  have step : ∀ u ∈ Ico (0:ℝ) 1, A'.run '' Icc 0 u ⊆ pt '' B → A'.run '' Icc 0 u ⊆ pt '' K := fun u hu h => by
    obtain ⟨u', hu', h2⟩ := hT.2 u hu h
    rw [h2.image]
    rintro _ ⟨r, hr, rfl⟩
    exact hL ⟨r, ⟨hr.1, hr.2.trans hu'.2.le⟩, rfl⟩
  have hc := N1_2.continuousOn_run A'
  let V : Set ℝ := {u | A'.run '' Icc 0 u ⊆ pt '' K}
  have key : Icc (0:ℝ) 1 ⊆ V := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (a := 0) (b := 1) (s := V) ?_ ?_ fun u hu => ?_
    · have e : V ∩ Icc 0 1 = Icc (0:ℝ) 1 ∩ {u | ∀ r ∈ Ico (0:ℝ) 1, r < u → A'.run r ∈ pt '' K} := by
        ext u
        constructor
        · rintro ⟨h2, h3⟩; exact ⟨h3, fun r hr hru => h2 ⟨r, ⟨hr.1, hru.le⟩, rfl⟩⟩
        · rintro ⟨h3, h2⟩
          refine ⟨?_, h3⟩
          rintro _ ⟨r, hr, rfl⟩
          rcases hr.2.lt_or_eq with h4 | rfl
          · exact h2 r ⟨hr.1, h4.trans_le h3.2⟩ h4
          · rcases hr.1.eq_or_lt with rfl | h5
            · exact h0
            · have hcl : r ∈ closure (Ico 0 r) := by rw [closure_Ico h5.ne]; exact ⟨h5.le, le_rfl⟩
              have h6 : ContinuousWithinAt A'.run (Ico 0 r) r := (hc r h3).mono fun s hs => ⟨hs.1, hs.2.le.trans h3.2⟩
              refine hKc.closure_subset_iff.2 ?_ (h6.mem_closure_image hcl)
              rintro _ ⟨s, hs, rfl⟩
              exact h2 s ⟨hs.1, hs.2.trans_le h3.2⟩ hs.2
      rw [e]
      refine isClosed_Icc.inter ?_
      simp only [ofPred_forall]
      refine isClosed_iInter fun r => isClosed_iInter fun _ => ?_
      by_cases h7 : A'.run r ∈ pt '' K
      · simp only [h7, implies_true]; exact isClosed_univ
      · simp only [h7, imp_false, not_lt]; exact isClosed_Iic
    · rintro _ ⟨r, hr, rfl⟩
      rw [Icc_self] at hr
      rw [mem_singleton_iff.1 hr]; exact h0
    · have h2 : A'.run u ∈ pt '' B := image_mono hKB (hu.1 ⟨u, ⟨hu.2.1, le_rfl⟩, rfl⟩)
      obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 ((hc u ⟨hu.2.1, hu.2.2.le⟩) (hBo.mem_nhds h2))
      have h4 : Ioo u (min 1 (u + δ)) ∈ 𝓝[>] u := Ioo_mem_nhdsGT (lt_min hu.2.2 (by linarith))
      filter_upwards [h4] with w hw
      have hw1 : w < 1 := hw.2.trans_le (min_le_left _ _)
      refine step w ⟨hu.2.1.trans hw.1.le, hw1⟩ ?_
      rintro _ ⟨r, hr, rfl⟩
      rcases le_or_gt r u with h5 | h5
      · exact image_mono hKB (hu.1 ⟨r, ⟨hr.1, h5⟩, rfl⟩)
      · refine h3 ⟨?_, hr.1, hr.2.trans hw1.le⟩
        rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        have := hw.2.trans_le (min_le_right 1 (u + δ)); linarith [hr.2]
  have h2 := key ⟨zero_le_one, le_rfl⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  rw [h1] at h2
  obtain ⟨w, -, h3⟩ := h2
  exact OnePoint.coe_ne_infty w h3

/-- **The probe reaches the landing point.** -/
theorem west_arc (Fr : Frame k (westΨ ⟨k,θ,d,z,h⟩) (westF p (ρ h)) (westA p (ρ h)) (outer R') .right (invM k g) h) (hR : Read k θ d z G ρ p x t Z) (hh : h ∈ G)
    (hΦ : ∀ (A : Curve) (z : ℂ) (x p : ℝ) (e : Side → ℝ), Slit A z x e p → ∀ w : ℂ, 0 ≤ w.im → Φ (A, w) = hf A w) (hR0 : 0 < R')
    (h1R : 1 / R' ≤ (⟨k,θ,d,z,h⟩ : Arrival).seam - (⟨k,θ,d,z,h⟩ : Arrival).port .left) (hA : Adm Φ p x R' ε (ρ h))
    (Ho : Host k φ c₀ d B T U d₀ J h) (hB : IsOpen B) (hcl : closedBall (x (ρ h) : ℂ) ε ⊆ B) {v : ℚ} (hvJ : (v:ℝ) ∈ J) {ξ : ℝ}
    (hv : westF p (ρ h) ξ = ((v:ℝ):ℂ)) {c : Curve} (hc : Good c) (far : c ∈ Far ξ (R' + 1))
    (run : ∀ s : ℚ, (s:ℝ) ∈ Ico (0:ℝ) 1 → pt (westF p (ρ h) (ξ + value (c.run s))) ∈ (d.line k v φ h).trace) :
    let Γ : ℝ → Sph := fun s => westT ⟨k,θ,d,z,h⟩ (translate (ξ:ℂ) (c.run s))
    ContinuousOn Γ (Icc 0 1) ∧ InjOn Γ (Icc 0 1) ∧ (∀ s ∈ Icc (0:ℝ) 1, translate (ξ:ℂ) (c.run s) ∈ shutP R') ∧
      (∀ s ∈ Icc (0:ℝ) 1, Γ s ∈ pt '' closedBall (x (ρ h) : ℂ) ε) ∧ (d.line k v φ h).run 0 = realPt v ∧
      ∃ τ ∈ Ioo (0:ℝ) 1, Lk Γ (d.line k v φ h).run 0 0 1 τ ∧ (d.line k v φ h).run τ = realPt (⟨k,θ,d,z,h⟩ : Arrival).x := by
  intro Γ
  set a : Arrival := ⟨k,θ,d,z,h⟩ with ha
  set L := d.line k v φ h with hLdef
  have hax : a.x = x (ρ h) := hR.land h hh
  obtain ⟨q1, q2, q3, -⟩ := westT_facts hR hh hR0 h1R
  have hLs : L.Simple := (Ho.rider v hvJ).simple
  -- the moved path
  have hpt : ∀ s ∈ Ico (0:ℝ) 1, ∃ w : ℂ, 0 ≤ w.im ∧ c.run s = pt w ∧ R' < ‖(ξ:ℂ) + w‖ := fun s hs => by
    have h1 := run_upper hc ⟨hs.1, hs.2.le⟩
    have h2 := run_ne_pole hc hs
    have h3 := far ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩
    generalize c.run s = q at h1 h2 h3
    induction q using OnePoint.rec with
    | infty => exact absurd rfl h2
    | coe w =>
      refine ⟨w, N10_8Fin.mem_closed.1 h1, rfl, ?_⟩
      have h4 : R' + 1 ≤ ‖w + (ξ:ℂ)‖ := h3.resolve_left h2
      rw [add_comm]; linarith
  have hmem : ∀ s ∈ Icc (0:ℝ) 1, translate (ξ:ℂ) (c.run s) ∈ shutP R' := fun s hs => by
    rcases hs.2.lt_or_eq with h1 | rfl
    · obtain ⟨w, h2, h3, h4⟩ := hpt s ⟨hs.1, h1⟩
      refine .inr ⟨(ξ:ℂ) + w, ⟨by simpa using h2, h4⟩, ?_⟩
      rw [h3]; show pt _ = pt (w + (ξ:ℂ)); rw [add_comm]
    · have h5 : c.run 1 = pole := hc.2.2.1
      rw [h5]; exact .inl rfl
  have hval : ∀ s ∈ Ico (0:ℝ) 1, Γ s = pt (westF p (ρ h) (ξ + value (c.run s))) ∧ ‖westF p (ρ h) (ξ + value (c.run s)) - x (ρ h)‖ ≤ ε := fun s hs => by
    obtain ⟨w, h2, h3, h4⟩ := hpt s hs
    have h5 : (ξ:ℂ) + w ≠ 0 := fun h0 => by rw [h0, norm_zero] at h4; linarith
    have h6 : 0 ≤ ((ξ:ℂ) + w).im := by simpa using h2
    have h7 : value (c.run s) = w := by rw [h3]; rfl
    rw [h7]
    refine ⟨?_, adm_all Fr hR hh hΦ hA h6 h4⟩
    show westT a (translate (ξ:ℂ) (c.run s)) = _
    rw [h3, show translate (ξ:ℂ) (pt w) = pt ((ξ:ℂ) + w) from by show pt (w + (ξ:ℂ)) = _; rw [add_comm], westT_pt a h5]
    exact Fr.val _ h4 h6
  have cΓ : ContinuousOn Γ (Icc 0 1) := q1.comp ((N5_2.continuous_translate _).comp_continuousOn (N1_2.continuousOn_run c)) hmem
  have iΓ : InjOn Γ (Icc 0 1) := fun s hs s' hs' e => hc.1 hs hs' (N5_2L.translate_injective _ (q2 (hmem s hs) (hmem s' hs') e))
  have hKc : IsCompact (closedBall (x (ρ h) : ℂ) ε) := isCompact_closedBall _ _
  have hΓK : ∀ s ∈ Icc (0:ℝ) 1, Γ s ∈ pt '' closedBall (x (ρ h) : ℂ) ε :=
    rat_closed (hKc.image OnePoint.continuous_coe).isClosed cΓ fun q hq => ⟨_, mem_closedBall_iff_norm.2 (hval q hq).2, (hval q hq).1.symm⟩
  have hΓL : ∀ s ∈ Icc (0:ℝ) 1, Γ s ∈ L.trace := rat_closed (N12_1Fin.closed_trace L) cΓ fun q hq => by rw [(hval q hq).1]; exact run q hq
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have c0 : c.run 0 = pt 0 := hc.2.1
  have g0 : Γ 0 = realPt v := by
    rw [(hval 0 ⟨le_rfl, one_pos⟩).1, c0, show value (pt 0) = 0 from rfl, add_zero, hv]; rfl
  have g1 : Γ 1 = realPt a.x := by
    show westT a (translate (ξ:ℂ) (c.run 1)) = _
    rw [show c.run 1 = pole from hc.2.2.1]; exact q3
  -- the companion with constant data
  set A' := (two c₀ c₀).line k v φ (h + T) with hA'
  have hA0 : A'.run 0 = realPt v := by
    have h1 : A'.start = translate (v:ℝ) (chd (two c₀ c₀) k v φ (h + T)).start := start_map' (N5_2.continuous_translate _).continuousOn
    have h2 : (chd (two c₀ c₀) k v φ (h + T)).start = pt 0 := (Ho.facts v).1.2.1
    rw [h2] at h1
    refine h1.trans ?_
    show pt (0 + ((v:ℝ):ℂ)) = _
    rw [zero_add]; rfl
  have hA1 : A'.run 1 = pole := by
    have h1 : A'.finish = translate (v:ℝ) (chd (two c₀ c₀) k v φ (h + T)).finish := finish_map' (N5_2.continuous_translate _).continuousOn
    have h2 : (chd (two c₀ c₀) k v φ (h + T)).finish = pole := (Ho.facts v).1.2.2.1
    rw [h2] at h1
    exact h1
  have hvK : realPt v ∈ pt '' closedBall (x (ρ h) : ℂ) ε := g0 ▸ hΓK 0 h01
  have hL0 : L.run 0 = realPt v := by
    obtain ⟨u', hu', h1⟩ := (Ho.tog v hvJ).2 0 ⟨le_rfl, one_pos⟩ (by
      rw [Icc_self, image_singleton, singleton_subset_iff]
      show A'.run 0 ∈ _
      rw [hA0]; exact image_mono hcl hvK)
    exact h1.bot.symm.trans hA0
  obtain ⟨τ, hτ, hlk⟩ := arc_in_arc hLs cΓ iΓ (g0.trans hL0.symm) hΓL
  have hLτ : L.run τ = realPt a.x := hlk.top.symm.trans g1
  have hτ1 : τ < 1 := lt_of_le_of_ne hτ.2 fun h1 => by
    refine no_stay (Ho.tog v hvJ) hB hKc hcl (L := L) (A' := A') ?_ (by rw [hA0]; exact hvK) hA1
    rintro _ ⟨u, hu, rfl⟩
    have h2 : L.run u ∈ Γ '' Icc 0 1 := by rw [hlk.image, h1]; exact ⟨u, hu, rfl⟩
    obtain ⟨s, hs, h3⟩ := h2
    show L.run u ∈ _
    rw [← h3]; exact hΓK s hs
  exact ⟨cΓ, iΓ, hmem, hΓK, hL0, τ, ⟨hτ.1, hτ1⟩, hlk, hLτ⟩

end IGBlueprint.Lib.N62_6Fin
