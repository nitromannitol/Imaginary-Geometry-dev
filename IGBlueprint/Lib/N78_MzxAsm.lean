import IGBlueprint.Lib.N78_MzxCns
import IGBlueprint.Lib.N78_MzxEnd

/-!
# Node 78.1, `FactF`: the facts hold almost surely, and the side of the arrival

`ae_fld`: the facts of one field. `held_of`: the ray with its closed curve and a clock. `Agree.held`, `Agree.twin`: two rays with the same reading.
`side_of`: a connected set in the strip off `L` is on one side. `sd_of`: so a line which visits it again and again before its first contact comes from this side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mzx
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N28_2Fin (IsPath Twin)
open IGBlueprint.Lib.N79_1FedMrg (Turns linePass)
open IGBlueprint.Lib.N78_Msm (rayPa)
open IGBlueprint.Lib.N62_2Fin (Wlk)

attribute [-instance] IGBlueprint.curveTopology

variable {q : ℝ} {w : Word} {z : ℂ} {d : ℕ → ℂ} {h : HField} {S : ℝ → ℝ → ℝ} {L X : Curve} {κ : ℝ → ℝ} {r s t u : ℝ}
  {f : Flattening} {s₁ s₂ α β ρ₁ ρ₂ η : ℝ}

/-- **The facts of one field hold almost surely.** -/
theorem ae_fld (hq : flowing q) (hw : w.legal) (hz : z ∈ H) (hd : denseList hWin d) : ∀ᵐ h ∂w.field q, ∃ S, Fld q w z d h S := by
  have hb : (N7_1H.stepsOf q w).valid := N7_1H.stepsOf_valid _ _
  have e : ∀ h, (N7_1H.stepsOf q w).line q 0 0 h = graphPath q w h := N65_1Fin.ArmS.line_zero hq.1 hw.1
  have g1 := N79_1FedMrg.ae_turns hq hb (N78_Mom.ready_steps hq hw)
  have g2 := N78_Msm.ae_con hq hb hz hd
  have g3 := N79_1FedMrg.ae_env hq hb hz hd
  rw [N78_Mom.law_eq] at g1 g2 g3
  filter_upwards [N78_Msm.ae_go hq hw hz hd, g1, g2, g3, N78_Mom.ae_chordX hq hw, N78_Mvs.ae_off hq hw hz] with h G ⟨S, hS⟩ hC hE hX ho
  rw [e] at hS
  exact ⟨S, hq, G, hC, hE, hS, ⟨hX.1, hS.start, hX.2.1, hX.2.2⟩, ho⟩

/-- **The ray with its closed curve.** -/
theorem held_of (F : Fld q w z d h S) {y : Sph} (W : Wlk z (halfRay q 0 (N7_1H.stepsOf q w) z h) L y) (h0 : pt 0 ∉ L.trace) :
    ∃ κ, Held (rayPa q (N7_1H.stepsOf q w) z h) L κ := by
  obtain ⟨ρ, a1, a2, a3⟩ := N78_Msm.ray_times W
  have hI : ∀ r ∈ Ioo (0:ℝ) 1, ρ r ∈ (rayPa q (N7_1H.stepsOf q w) z h).I := fun r hr => (a3 r hr).1
  refine ⟨ρ, F.path, ?_, a1, a2, fun r hr => ⟨hI r hr, ?_⟩, fun v hv => ?_, h0, ?_⟩
  · show -0 * (Seed.flow q 0 0).σ - ((0 : ℤ) : ℝ) * (Seed.flow q 0 0).r = 0
    push_cast; ring
  · rw [(F.ry_eq (hI r hr)).2]; exact (a3 r hr).2
  · rw [(F.ry_eq hv).2]; exact (N43_2Fin.path_of_fine W.fine).maps (F.ry_eq hv).1
  · have h1 : L.run 1 ∈ frontier half := by rw [show L.run 1 = y from W.finish]; exact W.front
    rcases N17_2Far.frontier_half_cases h1 with h2 | ⟨x, h2⟩
    · rw [h2]; simp [value, pole]
    · rw [h2]; simp [value]

variable {a a' : Passage}

/-- A ray with the same reading holds the same curve. -/
theorem Agree.held (A : Agree a a') (pa : IsPath a') (E : Held a L κ) : Held a' L κ := by
  refine ⟨pa, A.off ▸ E.off, E.cont, E.mono, fun r hr => ?_, fun v hv => ?_, E.zero, E.wall⟩
  · obtain ⟨h1, h2⟩ := E.run r hr
    exact ⟨A.I ▸ h1, by rw [h2, A.pos _ h1]⟩
  · rw [← A.I] at hv
    rw [← A.pos _ hv]; exact E.up _ hv

/-- Two rays with the same reading are twins. -/
theorem Agree.twin (A : Agree a a') (pa : IsPath a) (pa' : IsPath a') {v : ℝ} (hv : v ∈ a.I) : Twin a a' v v := by
  obtain ⟨δ, h1, h2, -⟩ := pa.arc v hv
  have h2' : Icc (v - δ) (v + δ) ⊆ a'.I := A.I ▸ h2
  exact ⟨⟨A.off, δ, h1, id, rfl, h2, h2', continuousOn_id, strictMonoOn_id, fun r hr => (A.pos r (h2 hr)).symm, fun r hr r' hr' h => A.arg _ (h2 hr') _ (h2 hr) h⟩,
    ⟨A.off.symm, δ, h1, id, rfl, h2', h2, continuousOn_id, strictMonoOn_id, fun r hr => A.pos r (h2 hr), fun r hr r' hr' h => (A.arg _ (h2 hr') _ (h2 hr) h).symm⟩,
    pa, pa', hv, A.I ▸ hv⟩

/-- The rectangle of a strip. -/
def rect (f : Flattening) (ρ₁ ρ₂ η : ℝ) : Set ℂ := {z | (f.F z).re ∈ Ioo ρ₁ ρ₂ ∧ |(f.F z).im| < η}

theorem rect_open : IsOpen (rect f ρ₁ ρ₂ η) :=
  (isOpen_Ioo.preimage (Complex.continuous_re.comp f.F.continuous)).inter (isOpen_lt (Complex.continuous_im.comp f.F.continuous).abs continuous_const)

/-- **A connected set in the rectangle off `L` is on one side.** -/
theorem side_of (Q : Strip L f s₁ s₂ α β ρ₁ ρ₂ η) {W : Set ℂ} (hWr : W ⊆ rect f ρ₁ ρ₂ η) (hW : IsPreconnected W) (hWL : ∀ p ∈ W, pt p ∉ L.trace) :
    ∃ e : Side, ∀ p ∈ W, 0 < -e.sign * (f.F p).im := by
  have hne : ∀ p ∈ W, (f.F p).im ≠ 0 := fun p hp h0 => by
    obtain ⟨r, hr, e⟩ := Q.onto p (hWr hp).1 h0
    exact hWL p hp ⟨r, ⟨(Q.lo.1.trans hr.1).le, (hr.2.trans Q.hi.2).le⟩, e⟩
  have hc : Continuous fun p => (f.F p).im := Complex.continuous_im.comp f.F.continuous
  rcases W.eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
  · exact ⟨.left, fun p hp => by rw [h0] at hp; exact hp.elim⟩
  have hO : ∀ p ∈ W, ∀ p' ∈ W, (f.F p).im < 0 → 0 < (f.F p').im → False := fun p hp p' hp' h1 h2 => by
    obtain ⟨p₁, h3, h4⟩ := hW.intermediate_value hp hp' hc.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨h1.le, h2.le⟩)
    exact hne p₁ h3 h4
  rcases lt_or_gt_of_ne (hne p₀ hp₀) with h1 | h1
  · refine ⟨.right, fun p hp => ?_⟩
    have := lt_of_le_of_ne (not_lt.1 fun h2 => hO p₀ hp₀ p hp h1 h2) (hne p hp)
    simp only [Side.sign]; linarith
  · refine ⟨.left, fun p hp => ?_⟩
    have := lt_of_le_of_ne (not_lt.1 fun h2 => hO p hp p₀ hp₀ h2 h1) (hne p hp).symm
    simp only [Side.sign]; linarith

/-- **A line which visits the side `e` again and again before its first contact comes from this side.** -/
theorem sd_of (Q : Strip L f s₁ s₂ α β ρ₁ ρ₂ η) (hX : ContinuousOn (fun u => value (X.run u)) (Ico 0 1)) (hfin : ∀ u ∈ Ico (0:ℝ) 1, X.run u ≠ pole)
    (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc s₁ s₂) (hst : X.run t = L.run s) (hf : ∀ u ∈ Ico (0:ℝ) t, X.run u ∉ L.trace)
    {W : Set ℂ} {e : Side} (he : ∀ p ∈ W, 0 < -e.sign * (f.F p).im) (hfr : ∃ᶠ r in 𝓝[<] t, ∃ p ∈ W, X.run r = pt p) : Sd f ρ₁ ρ₂ η e X t := by
  have hxt : value (X.run t) ∈ rect f ρ₁ ρ₂ η := by
    rw [hst]; exact ⟨Q.mem s hs, by rw [Q.real s (Q.sub hs), abs_zero]; exact Q.pos⟩
  have h1 : ∀ᶠ u in 𝓝[<] t, value (X.run u) ∈ rect f ρ₁ ρ₂ η :=
    ((hX.continuousAt (Ico_mem_nhds ht.1 ht.2)).eventually (rect_open.mem_nhds hxt)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t₀, ht₀, h2⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ht.1).1 h1
  have hsub : Ioo t₀ t ⊆ Ico 0 1 := fun u hu => ⟨ht₀.1.trans hu.1.le, hu.2.trans ht.2⟩
  obtain ⟨e', he'⟩ := side_of Q (W := (fun u => value (X.run u)) '' Ioo t₀ t) (by rintro _ ⟨u, hu, rfl⟩; exact h2 hu)
    (isPreconnected_Ioo.image _ (hX.mono hsub)) (by
      rintro _ ⟨u, hu, rfl⟩
      show pt (value (X.run u)) ∉ _
      rw [N79_1Cross.pt_value (hfin u (hsub hu))]; exact hf u ⟨(hsub hu).1, hu.2⟩)
  obtain ⟨u, ⟨p, hp, hup⟩, hu⟩ := (hfr.and_eventually (Ioo_mem_nhdsLT ht₀.2)).exists
  have hee : e' = e := by
    have h3 := he' _ ⟨u, hu, rfl⟩
    have h4 := he p hp
    have h5 : value (X.run u) = p := by rw [hup]; rfl
    change 0 < -e'.sign * (f.F (value (X.run u))).im at h3
    rw [h5] at h3
    cases e <;> cases e' <;> simp only [Side.sign] at h3 h4 <;> first | rfl | (exfalso; linarith)
  subst hee
  filter_upwards [Ioo_mem_nhdsLT ht₀.2] with u hu
  exact ⟨(h2 hu).1, (h2 hu).2, he' _ ⟨u, hu, rfl⟩⟩

/-- **The side of `z` is read from the side of the arrival.** -/
theorem side_z (F : Fld q w z d h S) (E : Held (rayPa q (N7_1H.stepsOf q w) z h) L κ) (hz : z ∈ H) (h0 : L.run 0 = pt z)
    (Q : Strip L f s₁ s₂ α β ρ₁ ρ₂ η) {e : Side} (hsI : s ∈ Icc s₁ s₂) (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) (hst : (graphPath q w h).run t = L.run s)
    (hf : ∀ u ∈ Ico (0:ℝ) t, (graphPath q w h).run u ∉ L.trace) (hSd : Sd f ρ₁ ρ₂ η e (graphPath q w h) t)
    (hR : N78_Mzr.RunsOn (graphPath q w h) L s) : onRight (graphPath q w h) z ↔ e = .left := by
  obtain ⟨r, ⟨h1, h2⟩, h3⟩ := ((side_end F E hs ht hst Q hsI hSd (runs_on F E hs hR)).and_eventually (Ioo_mem_nhdsLT hs.1)).exists
  exact (side_const F E hs ht hst hf hz h0 r (Ioo_subset_Ico_self h3) h1).symm.trans h2

end IGBlueprint.Lib.N78_Mzx
