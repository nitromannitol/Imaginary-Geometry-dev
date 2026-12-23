import IGBlueprint.Lib.N66_1FinRLnz
import IGBlueprint.Lib.N66_1FinCelRun
import IGBlueprint.Lib.N67_1FinTsa

/-!
# Node 66.1, `ReadStep`: the landings of the banks

`landed_zero`: an excursion of a bank which ends at a real contact inside `(0, 1)`, with the local description `RealTurn` of 67.1 there, has the heights without
extra turns.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Tip CutBoth seen seen_iff LandsAt Meet)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N65_4Fin (turnAngle Spot)
open IGBlueprint.Lib.N67_1Fin (RealTurn LandBoth Pic arc_cut' bank_in read_side opp_ray)

variable {u : ℂ} {J : Curve} {a : ℝ → ℝ → ℝ} {σ s : Side} {m : ℕ} {n : ℤ} {t₀ b y : ℝ} {K : ℝ} {C : Set Sample} {bb : Steps} {g : HField}

/-- A real image comes from a real point. -/
theorem Bnk.real (B : Bnk u J a) (hu : u ∈ H) (hb : b ∈ Ioo (0 : ℝ) 1) (hy : coverOut u (J.run b) = realPt y) : ∃ v₀ : ℝ, J.run b = IGBlueprint.pt (v₀ : ℂ) := by
  have h4 : J.run b ∉ half := fun h5 => not_half ⟨y, hy.symm⟩ (N57_2Fin.out_half hu h5)
  have h1 := B.mem hb
  have h2 := B.pt (Ioo_subset_Ico_self hb)
  rw [← h2] at h1 h4 ⊢
  have h5 : 0 ≤ ((cp J a).pos b).im := N9_4Fin.mem_shut.1 h1
  have h6 : ((cp J a).pos b).im = 0 := le_antisymm (not_lt.1 fun h7 => h4 ⟨_, h7, rfl⟩) h5
  exact ⟨((cp J a).pos b).re, congrArg IGBlueprint.pt (Complex.ext rfl (by simp [h6]))⟩

/-- **An excursion which lands at a contact has no extra turns.** -/
theorem landed_zero (hK : flowing (dual K)) (hu : u ∈ H) (B : Bnk u J a) {φ : ℝ → ℝ} (hφ : Pic (coverOut u) J φ) (hφm : StrictMonoOn φ (Icc 0 1))
    (h0 : 0 ≤ t₀) (h0b : t₀ < b) (hb : b < 1) (hup : ∀ r ∈ Ioo t₀ b, coverOut u (J.run r) ∈ half) (hy : coverOut u (J.run b) = realPt y)
    (hT : RealTurn C K bb s g (J.map (coverOut u)) (φ b) y m σ) (hlap : σ.sign * N64_4Fin.lapOf (J.run b) ∈ Ioo (-(m + 1 : ℝ)) (-m))
    (hrid : ∀ r ∈ Ioo t₀ b, RidAt (dual K) u (centeredOut (dual K) g) J a s n r) : n = 0 := by
  have hb01 : b ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_lt h0b, hb⟩
  obtain ⟨v₀, hv₀⟩ := B.real hu hb01 hy
  have hlap' : InLap σ m v₀ := by
    rw [hv₀] at hlap
    have : N64_4Fin.lapOf (pt (v₀ : ℂ)) = coverLap v₀ := lapOf_real v₀
    rw [this] at hlap; exact hlap
  obtain ⟨r, S, A, t₁, hM, -, hS, -, hLB⟩ := hT
  set P := J.map (coverOut u) with hP
  have hbI := Ioo_subset_Icc_self hb01
  have ht₀I : t₀ ∈ Icc (0 : ℝ) 1 := ⟨h0, h0b.le.trans hb.le⟩
  have hφ1 : φ b ≤ 1 := by have := hφ.mono hbI ⟨zero_le_one, le_rfl⟩ hb.le; rwa [hφ.one] at this
  have hφ0 : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ φ r := fun r hr => by have := hφ.mono ⟨le_rfl, zero_le_one⟩ hr hr.1; rwa [hφ.zero] at this
  obtain ⟨a₀, ha₀, b₀, hb₀, e₀⟩ := hM
  have ht₁ := hS.time
  -- the times of the walk and of the bank
  have hsurj : ∀ c ∈ Icc (0 : ℝ) 1, c ≤ b → ∀ p ∈ Icc (φ c) (φ b), ∃ r ∈ Icc c b, φ r = p := fun c hc hcb p hp =>
    intermediate_value_Icc hcb (hφ.cts.mono (Icc_subset_Icc hc.1 hb.le)) hp
  obtain ⟨c₁, hc₁, hc₁a⟩ : ∃ c₁ ∈ Ioo t₀ b, a₀ ≤ φ c₁ := by
    obtain ⟨c, hc, h1⟩ : ∃ c ∈ Ico t₀ b, a₀ ≤ φ c := by
      by_cases h : a₀ ≤ φ t₀
      · exact ⟨t₀, ⟨le_rfl, h0b⟩, h⟩
      · obtain ⟨c, hc, e⟩ := hsurj t₀ ht₀I h0b.le a₀ ⟨(not_le.1 h).le, ha₀.2.le⟩
        exact ⟨c, ⟨hc.1, lt_of_le_of_ne hc.2 fun e' => by rw [e'] at e; exact ha₀.2.ne e.symm⟩, e.ge⟩
    refine ⟨(c + b) / 2, ⟨by linarith [hc.1, hc.2], by linarith [hc.2]⟩, h1.trans (hφ.mono ?_ ?_ (by linarith [hc.2]))⟩ <;> constructor <;> linarith [hc.1, hc.2]
  have hc₁I : ∀ c ∈ Ico c₁ b, c ∈ Icc (0 : ℝ) 1 := fun c hc => ⟨h0.trans (hc₁.1.le.trans hc.1), hc.2.le.trans hb.le⟩
  have cut : ∀ c ∈ Ico c₁ b, ∃ c' ∈ Ico b₀ t₁, A.run c' = coverOut u (J.run c) ∧
      (∀ s ∈ Icc c' t₁, ∃ r ∈ Icc c b, A.run s = coverOut u (J.run r)) ∧ ∀ r ∈ Icc c b, ∃ s ∈ Icc c' t₁, A.run s = coverOut u (J.run r) := fun c hc => by
    have hcI := hc₁I c hc
    have hφc : φ c < φ b := hφm hcI hbI hc.2
    obtain ⟨c', hc', e1, e2, -⟩ := arc_cut' hφ.len (A := A) (B := P) hb₀.2 ha₀.1 ha₀.2 hφ1 e₀.symm (c := φ c)
      ⟨hc₁a.trans (hφ.mono (hc₁I c₁ ⟨le_rfl, hc₁.2⟩) hcI hc.1), hφc⟩
    have h1 : A.run '' Icc c' t₁ = P.run '' Icc (φ c) (φ b) := by
      rw [← N47_3Fin.trace_part A (hb₀.1.trans hc'.1) hc'.2.le ht₁.2.le, ← N47_3Fin.trace_part P (hφ0 c hcI) hφc.le hφ1, e2]
    refine ⟨c', hc', by rw [e1, hφ.run c hcI], fun s hs => ?_, fun r hr => ?_⟩
    · obtain ⟨p, hp, e⟩ := h1.subset ⟨s, hs, rfl⟩
      obtain ⟨r, hr, rfl⟩ := hsurj c hcI hc.2.le p hp
      exact ⟨r, hr, by rw [← e, hφ.run r ⟨hcI.1.trans hr.1, hr.2.trans hb.le⟩]⟩
    · have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hcI.1.trans hr.1, hr.2.trans hb.le⟩
      obtain ⟨s, hs, e⟩ := h1.symm.subset ⟨φ r, ⟨hφ.mono hcI hrI hr.1, hφ.mono hrI hbI hr.2⟩, rfl⟩
      exact ⟨s, hs, by rw [e, hφ.run r hrI]⟩
  obtain ⟨b₁, hb₁, hAb, d1, d2⟩ := cut c₁ ⟨le_rfl, hc₁.2⟩
  have hb₁0 : 0 ≤ b₁ := hb₀.1.trans hb₁.1
  -- the walk is in the half-plane just before
  have hAup : ∀ s ∈ Ioo b₁ t₁, A.run s ∈ half := fun s hs => by
    obtain ⟨r, hr, e⟩ := d1 s (Ioo_subset_Icc_self hs)
    rw [e]
    refine hup r ⟨hc₁.1.trans_le hr.1, lt_of_le_of_ne hr.2 fun e' => ?_⟩
    rw [e', hy, ← hS.real] at e
    exact hs.2.ne (hS.simple ⟨hb₁0.trans hs.1.le, hs.2.le.trans ht₁.2.le⟩ (Ioo_subset_Icc_self ht₁) e)
  have hopen : (A.part b₁ t₁).openTrace ⊆ half := by
    rw [N59_1Fin.arc_open hS.simple hb₁0 hb₁.2 ht₁.2.le]; rintro _ ⟨s, hs, rfl⟩; exact hAup s hs
  obtain ⟨f, θ, tip, cA⟩ := hLB ⟨b₁, ⟨hb₁0, hb₁.2⟩, hopen⟩ b₁ ⟨hb₁0, hb₁.2⟩ hopen
  have hseen : ∀ r ∈ Icc c₁ b, ∀ z : ℂ, pt z = coverOut u (J.run r) → z ∈ seen S A t₁ := fun r hr z hz => by
    obtain ⟨s, hs, e⟩ := d2 r hr
    exact (seen_iff ht₁.1.le ht₁.2.le).2 (Or.inr ⟨s, ⟨hb₁0.trans hs.1, hs.2⟩, by rw [e, hz]⟩)
  have hLA : LandAt u J a σ m c₁ b v₀ y f θ := by
    refine ⟨hu, B, h0.trans hc₁.1.le, hc₁.2, hb, fun r hr => hup r ⟨hc₁.1.trans hr.1, hr.2⟩, hv₀, hlap', tip.plate, by rw [← hv₀]; exact hy, tip.tip,
      ⟨1, one_pos, fun x hx _ => ?_⟩, fun c hcb => ?_, fun z hz r hr e => tip.disj z hz (hseen r hr _ e)⟩
    · have h1 := tip.free x hx
      exact ⟨((tip.bd σ x hx).resolve_left h1).1, tip.flat x (by rintro rfl; simp at hx) h1⟩
    · obtain ⟨b₂, hb₂, -, d3, -⟩ := cut ((max c c₁ + b) / 2) ⟨by linarith [le_max_right c c₁, max_lt hcb hc₁.2], by linarith [max_lt hcb hc₁.2]⟩
      have hb₂0 : 0 ≤ b₂ := hb₀.1.trans hb₂.1
      -- a disc which the earlier points do not meet
      have hcl : IsClosed (S.trace ∪ A.run '' Icc 0 b₂) := (N4_1.isCompact_trace S).isClosed.union (isCompact_Icc.image (N17_2Window.continuous_run A)).isClosed
      have hyn : pt (y : ℂ) ∉ S.trace ∪ A.run '' Icc 0 b₂ := by
        rintro (h1 | ⟨v, hv, h1⟩)
        · exact hS.off h1
        · refine hb₂.2.not_ge ?_
          rw [show pt (y : ℂ) = A.run t₁ from hS.real.symm] at h1
          rw [← hS.simple ⟨hv.1, hv.2.trans (hb₂.2.le.trans ht₁.2.le)⟩ (Ioo_subset_Icc_self ht₁) h1]; exact hv.2
      have h1 : ∀ᶠ z in 𝓝 (y : ℂ), pt z ∉ S.trace ∪ A.run '' Icc 0 b₂ :=
        (OnePoint.continuous_coe (X := ℂ)).continuousAt.eventually_mem (hcl.isOpen_compl.mem_nhds hyn)
      have h2 : ∀ᶠ z in 𝓝 (y : ℂ), 0 < σ.sign * (z.re - r) := by
        have h3 : ContinuousAt (fun z : ℂ => σ.sign * (z.re - r)) (y : ℂ) := by fun_prop
        exact h3.eventually (lt_mem_nhds (by simpa using hS.side))
      obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
      have h4 : ∀ᶠ z in 𝓝[QuantumZipper.Hbar] (0 : ℂ), f z ∈ ball (y : ℂ) ρ :=
        (tip.plate.cont 0 (by show (0 : ℝ) ≤ (0 : ℂ).im; simp)).eventually_mem (by rw [tip.tip]; exact ball_mem_nhds _ hρ)
      obtain ⟨δ, hδ, h5⟩ := Metric.mem_nhdsWithin_iff.1 h4
      refine ⟨δ, hδ, fun x hx hxδ => ?_⟩
      obtain ⟨s, hs, e⟩ := bank_in hb₂.2.le hb₂0 ht₁.2.le tip (fun z hz => not_or.1 (h3 z hz).1) (fun w hw => by simpa using (h3 _ hw).2) hx
        (h5 ⟨by rw [mem_ball_zero_iff, Complex.norm_real]; exact hxδ, N59_1Fin.real_mem x⟩)
      obtain ⟨r', hr', e'⟩ := d3 s (Ioc_subset_Icc_self hs)
      exact ⟨r', ⟨by linarith [le_max_left c c₁, max_lt hcb hc₁.2, hr'.1], hr'.2⟩, by rw [e, e']⟩
  refine land_zero hK hLA (fun r hr => hrid r ⟨hc₁.1.trans hr.1, hr.2⟩) ?_
  obtain ⟨δ, hδ, hbk⟩ := hLA.bank c₁ hc₁.2
  -- the first point of the piece is not close to the tip
  obtain ⟨δ', hδ', hne⟩ : ∃ δ' > 0, ∀ x : ℝ, |x| < δ' → pt (f x) ≠ A.run b₁ := by
    obtain ⟨z₁, hz₁, e1⟩ := hup c₁ hc₁
    have h1 : f 0 ≠ z₁ := fun h2 => by
      have h3 : 0 < z₁.im := hz₁
      rw [← h2, tip.tip, Complex.ofReal_im] at h3; exact lt_irrefl _ h3
    have h4 : ∀ᶠ z in 𝓝[QuantumZipper.Hbar] (0 : ℂ), f z ∈ ({z₁}ᶜ : Set ℂ) :=
      (tip.plate.cont 0 (by show (0 : ℝ) ≤ (0 : ℂ).im; simp)).eventually_mem (isOpen_compl_singleton.mem_nhds h1)
    obtain ⟨δ', hδ', h5⟩ := Metric.mem_nhdsWithin_iff.1 h4
    refine ⟨δ', hδ', fun x hx h6 => h5 ⟨by rw [mem_ball_zero_iff, Complex.norm_real]; exact hx, N59_1Fin.real_mem x⟩ ?_⟩
    rw [hAb, ← e1] at h6
    exact OnePoint.coe_injective h6
  refine ⟨min δ δ', lt_min hδ hδ', fun x hx hxδ hfx => ?_⟩
  obtain ⟨r', hr', e⟩ := hbk x hx (hxδ.trans_le (min_le_left _ _))
  obtain ⟨s, hs, e'⟩ := d2 r' (Ioc_subset_Icc_self hr')
  have hst : s < t₁ := lt_of_le_of_ne hs.2 fun h1 => by
    rw [h1, hS.real, ← e] at e'
    rw [← OnePoint.coe_injective e', Complex.ofReal_im] at hfx; exact lt_irrefl _ hfx
  have hsb : b₁ < s := lt_of_le_of_ne hs.1 fun h1 => hne x (hxδ.trans_le (min_le_right _ _)) (by rw [e, h1, e'])
  obtain ⟨q, hq, hsq, _, _, _, _, _, _, C₁⟩ := cA s hst
  exact read_side C₁ tip.plate hS.simple hb₁0 ht₁.2.le (fun s hs => by
    rcases hs.2.eq_or_lt with h1 | h1
    · rw [h1, hS.real]; exact OnePoint.coe_ne_infty _
    · exact (N67_1Fin.half_ne (hAup s ⟨hs.1, h1⟩)).1) hq.2.le ⟨hsb, hsq⟩ (opp_ray.2 hx) (by rw [e, e'])

end IGBlueprint.Lib.N66_1Fin
