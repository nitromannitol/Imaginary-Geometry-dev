import IGBlueprint.Lib.N27_4PocketCut
import IGBlueprint.Lib.N27_4_RefSample

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut
open QuantumZipper (Hbar)

/-- Card 255. Uses the trimmed bank only. -/
theorem bank_near_contact {k δ_col : ℝ} {e : Side} {g : GatePair} {p : CorridorNestSpec g δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {sx sy : ℝ≥0}
    {f : ℂ → ℂ} {α : ℂ → ℝ} {A B : Stage}
    (hsx : 0 < sx) (hsy : 0 < sy) (hsam : RefSample k e g p sx sy f α A B (Ψ w))
    {Q : Stage} {P : ℂ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₁ t₀ : ℝ}
    (hc : PocketCut e.opp.sign Q P f (fun v => value ((Ψ w).1.run v))
      (fun v => value ((Ψ w).2.run v)) X φ s₁ t₀)
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo t₀ 1)
    (he : value ((Ψ w).1.run s) = value ((Ψ w).2.run t))
    (ho : value ((Ψ w).1.run s) ∈ points p.obsWin) :
    ∃ r > 0, ∀ x : ℝ, 1 < e.opp.sign * x →
      ∀ y ∈ ball (value ((Ψ w).1.run s)) r, P x = f y →
        y ∈ (fun v => value ((Ψ w).1.run v)) '' Ioo 0 1 := by
  set a : ℝ → ℂ := fun v => value ((Ψ w).1.run v) with ha
  set b : ℝ → ℂ := fun v => value ((Ψ w).2.run v) with hb
  change ∃ r > 0, ∀ x : ℝ, 1 < e.opp.sign * x → ∀ y ∈ ball (a s) r, P x = f y → y ∈ a '' Ioo 0 1
  set σ := e.opp.sign with hσ
  have hσ2 : σ * σ = 1 := by rcases hc.sign with h | h <;> rw [h] <;> norm_num
  have hs' : s ∈ Ioo s₁ 1 := hc.s_mem hs ht he
  have haH : a s ∈ QuantumZipper.H := hc.a_H s hs
  have hopen : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨ρ, hρ, hρH⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds haH)
  by_contra hcon
  push Not at hcon
  have hn : ∀ n : ℕ, 0 < min ρ (1/((n:ℝ)+1)) := fun n => lt_min hρ (by positivity)
  choose x hx y hy hPf hnot using fun n => hcon _ (hn n)
  have hyρ : ∀ n, y n ∈ closedBall (a s) ρ := fun n =>
    mem_closedBall.2 ((mem_ball.1 (hy n)).le.trans (min_le_left _ _))
  have hyt : Tendsto y atTop (𝓝 (a s)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun n => dist_nonneg)
      (fun n => (mem_ball.1 (hy n)).le.trans (min_le_right _ _)) tendsto_one_div_add_atTop_nhds_zero_nat
  have hfy : Tendsto (fun n => f (y n)) atTop (𝓝 (f (a s))) :=
    (hc.f_cont.continuousAt (hopen.mem_nhds haH)).tendsto.comp hyt
  have hreal : ∀ u : ℝ, (u : ℂ) ∈ Hbar := fun u => show (0:ℝ) ≤ (u:ℂ).im by simp
  have hbdd : Bornology.IsBounded (Set.range x) := by
    have hA : IsCompact (f '' closedBall (a s) ρ) :=
      (isCompact_closedBall _ _).image_of_continuousOn (hc.f_cont.mono hρH)
    obtain ⟨C, hC⟩ := (hc.isBounded_preimage hA).exists_norm_le
    refine isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 := hC (x n : ℂ) ⟨hreal _, ⟨y n, hyρ n, (hPf n).symm⟩⟩
    simpa using h1
  obtain ⟨z, -, ψ, hψ, hz⟩ := tendsto_subseq_of_bounded hbdd (x := x) (fun n => Set.mem_range_self n)
  have hzσ : 1 ≤ σ * z :=
    ge_of_tendsto' (hz.const_mul σ) fun n => (hx (ψ n)).le
  have hPz : P z = f (a s) := by
    have h1 : Tendsto (fun n => P (x (ψ n))) atTop (𝓝 (P z)) := by
      refine (hc.P_cont.continuousWithinAt (hreal z)).tendsto.comp ?_
      exact tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto z).comp hz,
        Eventually.of_forall fun n => hreal _⟩
    have h2 : Tendsto (fun n => P (x (ψ n))) atTop (𝓝 (f (a s))) := by
      have := hfy.comp hψ.tendsto_atTop
      exact this.congr fun n => (hPf (ψ n)).symm
    exact tendsto_nhds_unique h1 h2
  have hbinj : InjOn b (Ioo 0 1) := by
    intro u hu v hv huv
    have hr := RefSample.read_y hsam hsy
    have hfin : ∀ w' ∈ Ioo (0:ℝ) 1, (Ψ w).2.run w' = pt (b w') := by
      intro w' hw'
      obtain ⟨q, -, hq⟩ := hr.2.2.1 (Ioo_subset_Ioc_self hw')
      simp only [hb, ← hq]
      rfl
    exact hr.1 ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩ (by rw [hfin u hu, hfin v hv, huv])
  have ht01 : t ∈ Ioo (0:ℝ) 1 := ⟨hc.t_mem.1.trans_lt ht.1, ht.2⟩
  have hzσ' : 1 < σ * z := by
    refine lt_of_le_of_ne hzσ fun h1 => ?_
    obtain ⟨v, hv, hbv⟩ := hc.P_past z h1.ge (a s) haH hPz
    have hv01 : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1, hv.2.trans_lt hc.t_mem.2⟩
    have : v = t := hbinj hv01 ht01 (hbv.trans he)
    linarith [hv.2, ht.1]
  have hXs : 1 < σ * X s := by
    have him := hc.im_eq_zero hs ht he
    rw [(hc.at_contact hs ht he).2]
    exact hc.hits _ (hc.φ_pos ht) him
  have hzX : z = X s := by
    have h1 : (z : ℂ) = (X s : ℂ) :=
      hc.P_inj (Or.inr ⟨z, hzσ', rfl⟩) (Or.inr ⟨X s, hXs, rfl⟩) (by rw [hPz, hc.X_eq s hs'])
    exact_mod_cast h1
  obtain ⟨s₃, h3, h3s⟩ := exists_between (show max s₁ 0 < s from max_lt hs'.1 hs.1)
  obtain ⟨s₄, h4s, h4⟩ := exists_between (show s < 1 from hs.2)
  have h31 : s₃ ∈ Ioo s₁ 1 := ⟨(le_max_left _ _).trans_lt h3, h3s.trans hs.2⟩
  have h41 : s₄ ∈ Ioo s₁ 1 := ⟨hs'.1.trans h4s, h4⟩
  have hIcc : Icc s₃ s₄ ⊆ Ioo s₁ 1 := Icc_subset_Ioo h31.1 h41.2
  have hW : Ioo (σ * X s₃) (σ * X s₄) ∈ 𝓝 (σ * z) := by
    rw [hzX]
    exact Ioo_mem_nhds (hc.X_mono h31 hs' h3s) (hc.X_mono hs' h41 h4s)
  obtain ⟨n, hn'⟩ := ((hz.const_mul σ).eventually hW).exists
  have hsub := intermediate_value_Icc (h3s.trans h4s).le
    (show ContinuousOn (fun u => σ * X u) (Icc s₃ s₄) from
      continuousOn_const.mul (hc.X_cont.mono hIcc))
  obtain ⟨v, hv, hvx⟩ := hsub (Ioo_subset_Icc_self hn')
  have hXv : X v = x (ψ n) := by
    have h1 : σ * X v = σ * x (ψ n) := hvx
    have h2 := congrArg (fun q => σ * q) h1
    simpa only [← mul_assoc, hσ2, one_mul] using h2
  have hv01 : v ∈ Ioo (0:ℝ) 1 :=
    ⟨((le_max_right _ _).trans_lt h3).trans_le hv.1, hv.2.trans_lt h4⟩
  have hav : a v = y (ψ n) := by
    refine hc.f_inj (hc.a_H v hv01) (hρH (hyρ _)) ?_
    rw [hc.X_eq v (hIcc hv), hXv, hPf]
  exact hnot (ψ n) ⟨v, hv01, hav⟩

end IGBlueprint.Lib.N27_4
