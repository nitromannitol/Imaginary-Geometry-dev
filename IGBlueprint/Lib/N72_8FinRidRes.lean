import IGBlueprint.Lib.N72_8FinRidStg
import IGBlueprint.Lib.N62_8FinPrHlp
import IGBlueprint.Lib.N62_8FinRig
import IGBlueprint.Lib.N62_8FinStDet
import IGBlueprint.Lib.N59_1FinTrkRst

/-!
# Node 72.8, `RideStep`: the rest of a strand and the next strand

`same_go`: two samples of a rigid carrier with one field and the same weights at the root begin as the same curve. `rest_go`: **the rest of a strand after a restart and a
second strand of the same field are the same trace for a while**, on the clocks of the two strands. `active_zero`: the field after no time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Rid

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid later)

variable {k : ℝ} {C : Set Sample} {w₁ w₂ v : Word} {c₁ c₂ : Curve} {g : HField} {X Y Z : Stage} {s₀ : ℝ≥0}

/-- There is no other mark near the root. -/
theorem near_root (w : Word) : ∃ δ > 0, ∀ s, ∀ y ∈ w.sites s, |y| < δ → y = 0 := by
  have h1 : (w.marks \ {0})ᶜ ∈ 𝓝 (0 : ℝ) := ((N7_1H.finite_marks w).sdiff (t := {0})).isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨δ, hδ, fun s y hy hs => ?_⟩
  by_contra hn
  refine h2 (show y ∈ ball (0 : ℝ) δ by rwa [mem_ball_zero_iff, Real.norm_eq_abs]) ⟨?_, hn⟩
  rw [N7_1H.mem_marks]
  obtain ⟨m, hm⟩ := hy
  cases s
  · exact Or.inr (Or.inl ⟨_, hm, rfl⟩)
  · exact Or.inr (Or.inr ⟨_, hm, rfl⟩)

/-- **Two samples with one field** and the same weights at the root begin as the same curve. -/
theorem same_go (hR : Rigid k C) (h₁ : (w₁, (c₁, g)) ∈ C) (h₂ : (w₂, (c₂, g)) ∈ C) (hW : openingWord w₁ = openingWord w₂) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ ContinuousOn σ (Icc 0 t) ∧ MapsTo σ (Icc 0 t) (Ico 0 1) ∧ ∀ u ∈ Icc 0 t, c₁.run u = c₂.run (σ u) := by
  obtain ⟨δ₁, hδ₁, m1⟩ := near_root w₁
  obtain ⟨δ₂, hδ₂, m2⟩ := near_root w₂
  have hR0 : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  obtain ⟨t, ht, s, s0, sc, -, sI, hrun, -⟩ := hR w₁ w₂ c₁ c₂ g g h₁ h₂ hW id (fun _ => 0) (min δ₁ δ₂) hR0 differentiableOn_id (injOn_id _) rfl
    (fun z hz => (N62_8Fin.hCap_sub (min δ₁ δ₂) (show z ∈ points (hCap (min δ₁ δ₂)) from by rw [N62_8Fin.cap_pts]; exact hz) : z ∈ points hWin))
    (differentiableOn_const _)
    (fun z _ => by simp) (fun x _ => by simp) (fun s y hy h => m1 s y hy (h.trans_le (min_le_left _ _)))
    (fun s y hy u hu h => m2 s y hy (by rw [h]; simpa using hu.trans_le (min_le_right _ _)))
    (N62_8Fin.coord_id (N62_8Fin.hCap_sub _) g).symm (min δ₁ δ₂ / 2) ⟨half_pos hR0, half_lt_self hR0⟩
  exact ⟨t, ht, s, s0, sc, sI, fun u hu => by obtain ⟨z, -, -, h3, h4⟩ := hrun u hu; exact h3.trans h4.symm⟩

/-- The restarted trace is injective. -/
theorem rst_inj (hX : Reg v X) (R : Rst X Z s₀) : InjOn Z.η {t : ℝ≥0 | (t : ℝ≥0∞) < Z.life} := fun s hs t ht hst => by
  have h1 := N4_6PathTip.tip_eq_all R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift
  have h2 : X.η (s₀ + s) = X.η (s₀ + t) := OnePoint.coe_injective ((h1 s).symm.trans ((congrArg (fun z => X.zipChart s₀ (pt z)) hst).trans (h1 t)))
  have h3 : ∀ {u : ℝ≥0}, (u : ℝ≥0∞) < Z.life → ((s₀ + u : ℝ≥0) : ℝ≥0∞) ≤ X.life := fun {u} hu => by
    rw [R.life] at hu
    rw [ENNReal.coe_add]
    exact (add_le_add_right (le_of_lt hu) _).trans (add_tsub_cancel_of_le R.lt.le).le
  exact add_left_cancel (hX.inj (h3 hs) (h3 ht) h2)

/-- The clock of the restarted trace. -/
theorem rst_clock (hX : Reg v X) (R : Rst X Z s₀) : ∃ τ : ℝ → ℝ≥0, N27_4Fin.Rides (boundaryPassage 0 0 Z.path) Z.η Z.life τ ∧
    ∀ r ∈ Ico (0 : ℝ) 1, Z.path.run r = pt (Z.η (τ r)) := by
  have hr : N5_2.Regular Z.η Z.life := ⟨(N2_5.continuous_eta_of_generated R.gb).continuousOn, fun h => R.gb.2.2.2 h⟩
  have hi := rst_inj hX R
  have hl : 0 < Z.life := by rw [R.life]; exact tsub_pos_of_lt R.lt
  have hp := N5_2Fin.path_eq_ct R.gb
  obtain ⟨τ, A⟩ := N27_4Fin.rides_ct hr hi hl (by rw [R.gb.1.1]; rfl) (fun t ht => R.gb.2.1 t (le_of_lt ht)) 0 0
  rw [← hp] at A
  refine ⟨τ, A, fun r hrI => ?_⟩
  obtain ⟨φ, -, hs, -, hrun, hlt⟩ := N27_4Fin.ct_clock hr hi hl
  obtain ⟨u, hu⟩ := hs ⟨r, hrI.1, hrI.2.le⟩
  have hu' : (φ u : ℝ) = r := congrArg Subtype.val hu
  obtain ⟨h1, h2⟩ := (hlt u).1 (by rw [hu']; exact hrI.2)
  have h3 := hrun u
  rw [hu', ← hp] at h3
  have h4 : Z.path.run r = pt (Z.η ((u : ℝ) / (1 - u)).toNNReal) := by
    rw [h3]; unfold N5_2.ctFun
    rw [ite_eq_left h1, min_eq_right h2.le, ENNReal.toNNReal_coe]
  have h5 := A.pos r hrI
  change value (Z.path.run r) = _ at h5
  rw [h4] at h5 ⊢
  exact congrArg pt h5

/-- **The rest of a strand and a second strand of the same field are the same trace for a while.** -/
theorem rest_go (hR : Rigid k C) (hX : Reg v X) (R : Rst X Z s₀) (h₁ : (w₁, (X.liftedFuture s₀, g)) ∈ C) (hY : Reg w₂ Y) (hl : 0 < Y.life) (h₂ : (w₂, (Y.path, g)) ∈ C)
    (hW : openingWord w₁ = openingWord w₂) {s₁ : ℝ≥0} (hs₁ : 0 < s₁) : ∀ᶠ s : ℝ≥0 in 𝓝 0, ∃ s' ≤ s₁, Z.η s = Y.η s' := by
  rw [N4_6Lifted.liftedFuture_eq R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift] at h₁
  obtain ⟨t, ht, σ, σ0, σc, σI, hrun⟩ := same_go hR h₁ h₂ hW
  obtain ⟨τ, D, hτ⟩ := rst_clock hX R
  obtain ⟨τ', D', hτ'⟩ := N62_8Fin.stage_clock hY hl 0
  have h0t : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.1.le⟩
  have hc : ContinuousWithinAt (fun u => τ' (σ u)) (Icc 0 t) 0 := (D'.cont.comp σc σI) 0 h0t
  have h3 : ∀ᶠ u in 𝓝[Icc 0 t] (0 : ℝ), τ' (σ u) < s₁ := hc.eventually (by simp only [σ0, D'.zero]; exact Iio_mem_nhds hs₁)
  obtain ⟨δ, hδ, h4⟩ := Metric.mem_nhdsWithin_iff.1 h3
  set u₀ := min t (δ / 2) with hu₀
  have hu0 : 0 < u₀ := lt_min ht.1 (half_pos hδ)
  have hu1 : u₀ < 1 := (min_le_left _ _).trans_lt ht.2
  have h5 : 0 < τ u₀ := by rw [← D.zero]; exact D.mono ⟨le_rfl, zero_lt_one⟩ ⟨hu0.le, hu1⟩ hu0
  filter_upwards [Iio_mem_nhds h5] with s hs
  obtain ⟨u, hu, rfl⟩ := D.surj s ((ENNReal.coe_lt_coe.2 hs).trans (D.lt u₀ ⟨hu0.le, hu1⟩))
  have h6 : u < u₀ := by
    by_contra hc
    exact absurd (D.mono.monotoneOn ⟨hu0.le, hu1⟩ hu (not_lt.1 hc)) (not_le.2 hs)
  have h7 : u ∈ Icc 0 t := ⟨hu.1, h6.le.trans (min_le_left _ _)⟩
  have h8 : τ' (σ u) < s₁ := h4 ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg hu.1]; linarith [min_le_right t (δ / 2)], h7⟩
  refine ⟨τ' (σ u), h8.le, OnePoint.coe_injective ?_⟩
  show pt _ = pt _
  rw [← hτ u hu, hrun u h7, hτ' _ (σI h7)]

/-- The field after no time. -/
theorem active_zero (hX : Reg v X) (g : HField) : X.active k g 0 = g := by
  refine (N4_6FieldRead.pullAdd_congr_on (V := hWin) (g := fun z => z + ((0 : ℝ) : ℂ)) (b := fun _ => 0) g (fun z hz => ?_) fun z hz => ?_).trans (N42_1Fin.pullAdd_zero _)
  · have h1 : X.unzip 0 z = z := InteractingSLE.fwdMapInv_zero_time (N27_4Fin.drv_cont hX) (N27_4Fin.drv_zero hX) hz
    show X.unzip 0 z = z + ((0 : ℝ) : ℂ)
    rw [h1]; simp
  simp only [NNReal.coe_zero, InteractingSLE.Coupling.MartMeans2.logDerivFwd_zero, Complex.zero_im, mul_zero]

/-- A turn by no angle does not change the weights at the root. -/
theorem opening_turn (w : Word) : openingWord (turnW k w 0) = openingWord w := by
  unfold openingWord; rw [N59_1Fin.turn_zero, N59_1Fin.turn_zero]

theorem ready_turn {w : Word} (hw : w.ready) : (turnW k w 0).ready :=
  ready_iff.2 ⟨turnW_ordered hw.1 _, fun s => by rw [N59_1Fin.turn_zero]; exact (ready_iff.1 hw).2 s⟩

end IGBlueprint.Lib.N72_8Fin.Rid
