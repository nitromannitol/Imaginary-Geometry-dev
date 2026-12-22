import IGBlueprint.Lib.N34_4ArcGerm
import IGBlueprint.Lib.N34_4CapDefs
import IGBlueprint.Lib.N27_4_VTSets
import IGBlueprint.Lib.N27_4_VTData
import IGBlueprint.Lib.N27_4HeldExit
import IGBlueprint.Lib.N27_4_HeldPocket
import IGBlueprint.Lib.N27_3_Extend
import InteractingSLE.Spec.Supplement.GB10ProofDet

/-! The second line of a record cap, read in the half-disk (node 34.4). In the chart of a valid
record cap the second line is an arc in the closed half-disk whose real points move away from the
origin along the side of the first line; the first line is the real half-line of that side. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real

namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_4
open IGBlueprint.Lib.SphereRiemann
open QuantumZipper (H Hbar)

theorem gateArc_mono {a : Passage} {s u : ℝ} (h : a.gateArc u) (h0 : 0 < s) (hsu : s ≤ u) :
    a.gateArc s :=
  ⟨h0, hsu.trans_lt h.2.1, h.2.2.1.mono (Icc_subset_Icc_right hsu),
    h.2.2.2.mono_left (Ioc_subset_Ioc_right hsu)⟩

/-- `β` is the second line in the chart `f`, and `m` is the parameter of the first line along the
real half-line in the direction `σ`. -/
structure CapArc (f : ℂ → ℂ) (σ : ℝ) (a b : Passage) (old u' i F : ℝ) (β : ℝ → ℂ) (m : ℝ → ℝ) :
    Prop where
  arc : HalfArc σ β i F
  val : ∀ x ∈ Icc i F, f (β x) = b.pos x
  zero : β i = 0
  m0 : m 0 = old
  mc : ContinuousOn m (Icc 0 2)
  mmono : StrictMonoOn m (Icc 0 2)
  mmem : ∀ r ∈ Icc (0:ℝ) 2, m r ∈ Icc old u'
  mval : ∀ r ∈ Icc (0:ℝ) 2, a.pos (m r) = f ((σ * r : ℝ) : ℂ)
  real : ∀ p ∈ Icc i F, (β p).im = 0 →
    σ * (β p).re ∈ Icc (0:ℝ) 1 ∧ a.pos (m (σ * (β p).re)) = b.pos p

/-- The chart of a valid record cap. -/
theorem cap_chart {e : Side} {a b : Passage} {R : RecordCap} (hR : R.valid e a b) :
    ContinuousOn R.chart.f (closure (halfDisk 2)) ∧ InjOn R.chart.f (closure (halfDisk 2)) ∧
      DifferentiableOn ℂ R.chart.f (halfDisk 2) ∧ R.chart.f 0 = a.pos R.old ∧
      R.chart.f 0 = b.pos R.incoming ∧ ∃ y : ℝ → ℝ, Tendsto y (𝓝[<] R.incoming) (𝓝 0) ∧
        ∀ᶠ v in 𝓝[<] R.incoming, R.chart.f (y v) = b.pos v := by
  obtain ⟨hr, -, -, -, -, ⟨x, y, hre, -⟩, -⟩ := hR
  obtain ⟨-, hfc, hfi, hfd, -, hfa, hfb, -, hy, -, hyv⟩ := hre
  rw [hr] at hfc hfi hfd
  exact ⟨hfc, hfi, hfd, hfa, hfb, y, hy, hyv.mono fun v hv => hv.2⟩

theorem cap_halfarc {k d : ℝ} {e : Side} {a b : Passage} (hS : Site44 k e a b d) {R : RecordCap}
    (hR : R.valid e a b) :
    ∃ (u' : ℝ) (β : ℝ → ℂ) (m : ℝ → ℝ), R.old < u' ∧ a.gateArc u' ∧
      Disjoint (R.chart.f '' halfDisk 2) (a.pos '' Icc 0 u' ∪ b.pos '' Icc 0 R.incoming) ∧
      CapArc R.chart.f e.opp.sign a b R.old u' R.incoming R.finish β m := by
  obtain ⟨hfc, hfi, hfd, hfa, hfb, -⟩ := cap_chart hR
  obtain ⟨-, -, hold, hfin, hinc, -, -, ⟨u', hu', hau, hdis, haray⟩, hbray, hball, hcirc⟩ := hR
  set f := R.chart.f with hf
  set K := closure (halfDisk 2) with hK
  set σ := e.opp.sign with hσ
  set i := R.incoming with hi
  set F := R.finish with hF
  have hKc : IsCompact K := isCompact_vtCap two_pos
  have hσ1 : σ = 1 ∨ σ = -1 := N27_4StageLanding.sign_eq e.opp
  have hσσ : ∀ x : ℝ, σ * (σ * x) = x := by
    intro x
    rcases hσ1 with h | h <;> rw [h] <;> ring
  have hσa : ∀ x : ℝ, |σ * x| = |x| := by
    intro x
    rcases hσ1 with h | h <;> rw [h] <;> simp
  have hes : e.sign = -σ := by rw [hσ, N27_4.sign_opp, neg_neg]
  have h0i : 0 < i := hinc.1
  have hiF : i < F := hinc.2
  have hF1 : F < 1 := hfin.2.1
  have hbI : Icc i F ⊆ Ico 0 1 := fun x hx => ⟨h0i.le.trans hx.1, hx.2.trans_lt hF1⟩
  have haI : Icc R.old u' ⊆ Ico 0 1 := fun x hx => ⟨hold.1.le.trans hx.1, hx.2.trans_lt hau.2.1⟩
  -- the arc
  set β : ℝ → ℂ := fun x => invFunOn f K (b.pos x) with hβdef
  have hβ : ∀ x ∈ Icc i F, β x ∈ K ∧ f (β x) = b.pos x ∧ (x < F → ‖β x‖ < 1) ∧
      (x = F → ‖β x‖ = 1) := by
    intro x hx
    have key : ∀ w ∈ K, f w = b.pos x → β x = w := fun w hw h =>
      hfi (invFunOn_mem ⟨w, hw, h⟩) hw ((invFunOn_eq ⟨w, hw, h⟩).trans h.symm)
    rcases hx.2.lt_or_eq with hlt | heq
    · obtain ⟨w, ⟨hw1, hw2⟩, hw⟩ := hball x ⟨hx.1, hlt⟩
      have hwK : w ∈ K := vt_ball_subset one_le_two ⟨hw1, ball_subset_closedBall hw2⟩
      rw [key w hwK hw]
      exact ⟨hwK, hw, fun _ => by simpa using hw2, fun h => absurd h hlt.ne⟩
    · obtain ⟨w, ⟨hw1, hw2⟩, hw⟩ := hcirc
      have hw3 : ‖w‖ = 1 := by simpa [circle] using hw2
      have hwK : w ∈ K := vt_ball_subset one_le_two ⟨hw1, by simp [hw3]⟩
      rw [heq] at key ⊢
      rw [key w hwK hw]
      exact ⟨hwK, hw, fun h => absurd h (lt_irrefl _), fun _ => hw3⟩
  have hβc : ContinuousOn β (Icc i F) :=
    (N27_4HeldCut.continuousOn_invFunOn hKc hfc hfi).comp (hS.contb.mono hbI)
      fun x hx => ⟨β x, (hβ x hx).1, (hβ x hx).2.1⟩
  have hβim : ∀ x ∈ Icc i F, 0 ≤ (β x).im := fun x hx => (vt_of_mem_closure two_pos (hβ x hx).1).1
  have hβn : ∀ x ∈ Icc i F, ‖β x‖ ≤ 1 := by
    intro x hx
    rcases hx.2.lt_or_eq with h | h
    · exact ((hβ x hx).2.2.1 h).le
    · exact ((hβ x hx).2.2.2 h).le
  -- the parameter of the first line
  set m : ℝ → ℝ := fun r => invFunOn a.pos (Icc R.old u') (f ((σ * r : ℝ) : ℂ)) with hmdef
  have hrK : ∀ r ∈ Icc (0:ℝ) 2, ((σ * r : ℝ) : ℂ) ∈ K := fun r hr =>
    vt_real_mem two_pos (by rw [hσa, abs_of_nonneg hr.1]; exact hr.2)
  have hm1 : ∀ r ∈ Icc (0:ℝ) 2, f ((σ * r : ℝ) : ℂ) ∈ a.pos '' Icc R.old u' := by
    intro r hr
    rcases hr.1.eq_or_lt with h | h
    · rw [← h, mul_zero, ofReal_zero, hfa]
      exact ⟨R.old, ⟨le_rfl, hu'.le⟩, rfl⟩
    · refine image_mono Ioc_subset_Icc_self (haray ⟨_, ⟨σ * r, ⟨?_, ?_⟩, rfl⟩, rfl⟩)
      · change 0 < σ * (σ * r)
        rwa [hσσ]
      · exact abs_le.1 (by rw [hσa, abs_of_nonneg hr.1]; exact hr.2)
  have hai : InjOn a.pos (Icc R.old u') := hS.inja.mono haI
  have hmm : ∀ r ∈ Icc (0:ℝ) 2, m r ∈ Icc R.old u' := fun r hr => invFunOn_mem (hm1 r hr)
  have hmv : ∀ r ∈ Icc (0:ℝ) 2, a.pos (m r) = f ((σ * r : ℝ) : ℂ) := fun r hr =>
    invFunOn_eq (hm1 r hr)
  have hmc : ContinuousOn m (Icc 0 2) := by
    have h1 : ContinuousOn (fun r : ℝ => f ((σ * r : ℝ) : ℂ)) (Icc 0 2) :=
      hfc.comp (by fun_prop) hrK
    exact (Theorem14.GB10.continuousOn_invFunOn_image isCompact_Icc (hS.conta.mono haI) hai).comp h1 hm1
  have hmi : InjOn m (Icc 0 2) := by
    intro r hr r' hr' h
    have h1 := hfi (hrK r hr) (hrK r' hr') (by rw [← hmv r hr, ← hmv r' hr', h])
    have h2 : σ * r = σ * r' := by exact_mod_cast h1
    rw [← hσσ r, h2, hσσ]
  have hm0 : m 0 = R.old := by
    refine hai (hmm 0 ⟨le_rfl, two_pos.le⟩) ⟨le_rfl, hu'.le⟩ ?_
    rw [hmv 0 ⟨le_rfl, two_pos.le⟩, mul_zero, ofReal_zero, hfa]
  have hmmono : StrictMonoOn m (Icc 0 2) :=
    hmc.strictMonoOn_of_injOn_Icc two_pos.le
      (hm0 ▸ (hmm 2 ⟨two_pos.le, le_rfl⟩).1) hmi
  -- real points of the arc
  have hreal : ∀ p ∈ Icc i F, (β p).im = 0 →
      σ * (β p).re ∈ Icc (0:ℝ) 1 ∧ a.pos (m (σ * (β p).re)) = b.pos p := by
    intro p hp him
    have hz : β p = (((β p).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
    have habs : |(β p).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (hβn p hp)
    have hle : σ * (β p).re ≤ 1 := (le_abs_self _).trans (by rwa [hσa])
    have hge : 0 ≤ σ * (β p).re := by
      by_contra hneg
      rw [not_le] at hneg
      have h1 : f (((β p).re : ℝ) : ℂ) ∈ b.pos '' Ico 0 i := by
        refine hbray ⟨_, ⟨(β p).re, ⟨?_, abs_le.1 (habs.trans one_le_two)⟩, rfl⟩, rfl⟩
        change 0 < e.sign * (β p).re
        rw [hes]
        linarith
      rw [← hz, (hβ p hp).2.1] at h1
      obtain ⟨q, hq, h2⟩ := h1
      have h3 : q = p := hS.injb ⟨hq.1, (hq.2.trans hiF).trans hF1⟩ (hbI hp) h2
      linarith [hq.2, hp.1]
    refine ⟨⟨hge, hle⟩, ?_⟩
    rw [hmv _ ⟨hge, hle.trans one_le_two⟩, hσσ, ← hz, (hβ p hp).2.1]
  have hcon : ∀ p ∈ Icc i F, (β p).im = 0 → (m (σ * (β p).re), p) ∈ a.gateContacts b := by
    intro p hp him
    obtain ⟨h1, h2⟩ := hreal p hp him
    have h3 := hmm _ ⟨h1.1, h1.2.trans one_le_two⟩
    exact ⟨gateArc_mono hau (hold.1.trans_le h3.1) h3.2,
      gateArc_mono hfin (h0i.trans_le hp.1) hp.2, h2⟩
  have hord : ∀ p ∈ Icc i F, ∀ q ∈ Icc i F, p < q → (β p).im = 0 → (β q).im = 0 →
      σ * (β p).re < σ * (β q).re := by
    intro p hp q hq hpq h1 h2
    by_contra hle
    rw [not_lt] at hle
    have h3 := (hreal p hp h1).1
    have h4 := (hreal q hq h2).1
    have h5 : m (σ * (β q).re) ≤ m (σ * (β p).re) :=
      hmmono.monotoneOn ⟨h4.1, h4.2.trans one_le_two⟩ ⟨h3.1, h3.2.trans one_le_two⟩ hle
    have h6 := ((hS.order _ (hcon q hq h2)).2.2.2.1 _ (hcon p hp h1)).1 h5
    exact absurd h6 (not_le.2 hpq)
  refine ⟨u', β, m, hu', hau, hdis, ⟨hβc, ?_, hβim, ?_, ?_, ?_, hord, ?_⟩, fun x hx => (hβ x hx).2.1,
    ?_, hm0, hmc, hmmono, hmm, hmv, hreal⟩
  · intro x hx y hy h
    refine hS.injb (hbI hx) (hbI hy) ?_
    rw [← (hβ x hx).2.1, ← (hβ y hy).2.1, h]
  · have h1 : β i = 0 := hfi (hβ i ⟨le_rfl, hiF.le⟩).1 (vt_zero_mem two_pos)
      (by rw [(hβ i ⟨le_rfl, hiF.le⟩).2.1, hfb])
    rw [h1, zero_im]
  · exact fun x hx => (hβ x ⟨hx.1, hx.2.le⟩).2.2.1 hx.2
  · exact (hβ F ⟨hiF.le, le_rfl⟩).2.2.2 rfl
  · -- the arc does not run along the real line
    intro p q hp hpq hqF
    by_contra hno
    have him : ∀ x ∈ Ioo p q, (β x).im = 0 := fun x hx =>
      le_antisymm (not_lt.1 fun h => hno ⟨x, hx, h⟩)
        (hβim x ⟨hp.trans hx.1.le, hx.2.le.trans hqF⟩)
    set p' := (p + q) / 2 with hp'
    set q₁ := (p' + q) / 2 with hq₁
    have h1 : p < p' := by rw [hp']; linarith
    have h2 : p' < q₁ := by rw [hq₁, hp']; linarith
    have h3 : q₁ < q := by rw [hq₁, hp']; linarith
    have hsub : Icc p' q₁ ⊆ Ioo p q := fun x hx => ⟨h1.trans_le hx.1, hx.2.trans_lt h3⟩
    have hsub' : Icc p' q₁ ⊆ Icc i F := fun x hx =>
      ⟨hp.trans (hsub hx).1.le, (hsub hx).2.le.trans hqF⟩
    set ψ : ℝ → ℝ := fun x => m (σ * (β x).re) with hψ
    have hψr : ∀ x ∈ Icc p' q₁, σ * (β x).re ∈ Icc (0:ℝ) 2 := fun x hx =>
      have h := (hreal x (hsub' hx) (him x (hsub hx))).1
      ⟨h.1, h.2.trans one_le_two⟩
    have hψc : ContinuousOn ψ (Icc p' q₁) :=
      hmc.comp (continuousOn_const.mul
        (Complex.continuous_re.comp_continuousOn (hβc.mono hsub'))) hψr
    have hψm : StrictMonoOn ψ (Icc p' q₁) := fun x hx y hy hxy =>
      hmmono (hψr x hx) (hψr y hy)
        (hord x (hsub' hx) y (hsub' hy) hxy (him x (hsub hx)) (him y (hsub hy)))
    have hp1 : p' ∈ Icc p' q₁ := ⟨le_rfl, h2.le⟩
    have hc := hcon p' (hsub' hp1) (him p' (hsub hp1))
    obtain ⟨⟨⟨⟨d₁, hd₁, hI₁, -⟩, ⟨d₂, hd₂, hI₂, -⟩, -⟩, -⟩, -, ⟨N, hN, V, hV, hNV⟩, -⟩ :=
      hS.order _ hc
    have h4 : ∀ᶠ x in 𝓝[>] p', ψ x < ψ p' + d₁ :=
      ((hψc p' hp1).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT h2)).eventually
        (Iio_mem_nhds (by linarith))
    have h5 : ∀ᶠ x in 𝓝[>] p', x ∈ Ioo p' (min q₁ (p' + d₂)) :=
      Ioo_mem_nhdsGT (lt_min h2 (by linarith))
    obtain ⟨q', h6, h7⟩ := (h4.and h5).exists
    have h8 : q' ≤ q₁ := h7.2.le.trans (min_le_left _ _)
    have h9 : q' < p' + d₂ := h7.2.trans_le (min_le_right _ _)
    have hs2 : Icc p' q' ⊆ Icc p' q₁ := Icc_subset_Icc_right h8
    have h10 : ψ p' < ψ q' := hψm hp1 ⟨h7.1.le, h8⟩ h7.1
    have hcorr : Corr b a p' q' (ψ p') (ψ q') ψ :=
      { mono := hψm.mono hs2
        cont := hψc.mono hs2
        left := rfl
        right := rfl
        onto := intermediate_value_Icc h7.1.le (hψc.mono hs2)
        pos := fun x hx => (hreal x (hsub' (hs2 hx)) (him x (hsub (hs2 hx)))).2.symm }
    have h11 : Icc (ψ p') (ψ q') ⊆ Icc R.old u' := fun x hx =>
      ⟨(hmm _ (hψr p' hp1)).1.trans hx.1, hx.2.trans (hmm _ (hψr q' ⟨h7.1.le, h8⟩)).2⟩
    have h12 : b.piece p' q' = a.piece (ψ p') (ψ q') :=
      piece_eq_of_corr h7.1 h10 hcorr (hS.contb.mono ((hs2.trans hsub').trans hbI))
        (hS.conta.mono (h11.trans haI))
    exact hNV _ (mem_of_mem_nhds hN) _ (mem_of_mem_nhds hV)
      ⟨ψ q', hI₁ ⟨by change ψ p' - d₁ ≤ ψ q'; linarith, h6.le⟩, q', hI₂ ⟨by linarith [h7.1], h9.le⟩,
        h10, h7.1, h12.symm⟩
  · exact hfi (hβ i ⟨le_rfl, hiF.le⟩).1 (vt_zero_mem two_pos)
      (by rw [(hβ i ⟨le_rfl, hiF.le⟩).2.1, hfb])

end IGBlueprint.Lib.N34_4
