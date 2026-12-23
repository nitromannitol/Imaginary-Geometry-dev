import IGBlueprint.Lib.N72_6FinHlrStr
import IGBlueprint.Lib.N72_6FinCarTrn

/-!
# Node 72.6, the banks which ride: from the strand to the bank

`ride_bank`: near a ride a curve `B` has the flow line heights of its angle on both sides, in the field of the ride, for one number `n` of full turns: a ride does not know the number of
turns, since its lift is given up to full turns only. `off_eq`: the heights and one side chart determine the offset, so `n` is a matter of the curve and the field.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Hlr

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N66_1Fin (Sided sided_carry carries_ex pair_ball' cont_inv cp reoff reoff_chart)
open IGBlueprint.Lib.N72_6Fin.Car (pl arc_cont arc_inj)
open IGBlueprint.Lib.N57_2Fin (Arc0)
open IGBlueprint.Lib.N72_8Fin.Goi (Ride)

variable {k θ : ℝ} {W : Window} {g : Fld W} {B : Curve} {α : ℝ → ℝ → ℝ} {t o o' : ℝ} {p : Passage}

/-- **The heights determine the offset.** -/
theorem off_eq (h1 : Banked k g (reoff p o) t) (h2 : Banked k g (reoff p o') t) (hs : Sided (points W) p t) : o = o' := by
  obtain ⟨σ, r, Φ, L, α, ρ, S, hΦ⟩ := hs
  obtain ⟨r₁, hr₁, a1⟩ := h1 σ r Φ L α ρ (reoff_chart S o) hΦ
  obtain ⟨r₂, hr₂, a2⟩ := h2 σ r Φ L α ρ (reoff_chart S o') hΦ
  have hq : 0 < min r₁ r₂ := lt_min hr₁.1 hr₂.1
  have m1 : ∀ {x : ℝ}, x ∈ Ioo (-min r₁ r₂) (min r₁ r₂) → x ∈ Ioo (-r₁) r₁ := fun hx => ⟨by linarith [hx.1, min_le_left r₁ r₂], hx.2.trans_le (min_le_left _ _)⟩
  have m2 : ∀ {x : ℝ}, x ∈ Ioo (-min r₁ r₂) (min r₁ r₂) → x ∈ Ioo (-r₂) r₂ := fun hx => ⟨by linarith [hx.1, min_le_right r₁ r₂], hx.2.trans_le (min_le_right _ _)⟩
  have hx : (0 : ℝ) ∈ Ioo (-min r₁ r₂) (min r₁ r₂) := ⟨by linarith, hq⟩
  have hy : min r₁ r₂ / 2 ∈ Ioo (-min r₁ r₂) (min r₁ r₂) := ⟨by linarith, by linarith⟩
  have b1 := a1 0 (m1 hx) _ (m1 hy) (by linarith)
  have b2 := a2 0 (m2 hx) _ (m2 hy) (by linarith)
  have hα : ContinuousOn α (halfDisk r) := diag_cont (half_convex r) (half_open r) (half_nonempty S.pos) S.diff (S.inj.mono half_base)
    (N27_3Fin.pairLift_mono S.pair half_base) S.diag
  -- both values on the smaller half disc
  have key : ∀ {r' c : ℝ}, r' ≤ r → min r₁ r₂ ≤ r' → boundaryValue (coordField (hCap r') Φ α (chi k) g) (Ioo (-r') r') c →
      boundaryValue (coordField (hCap (min r₁ r₂)) Φ α (chi k) g) (Ioo (-min r₁ r₂) (min r₁ r₂)) c := fun {r' c} hr hle hv => by
    have hH : halfDisk r' ⊆ halfDisk r := half_mono hr
    have hle' : hCap (min r₁ r₂) ≤ hCap r' := fun z hz => by
      have hz' : z ∈ points (hCap (min r₁ r₂)) := hz
      rw [cap_pts] at hz'
      show z ∈ points (hCap r')
      rw [cap_pts]; exact half_mono hle hz'
    have e : coordField (hCap (min r₁ r₂)) Φ α (chi k) g = restrictField (hCap (min r₁ r₂)) (coordField (hCap r') Φ α (chi k) g) :=
      (N21_2.restrictField_pullAdd (U := W) hle' (by rw [cap_pts]; exact S.diff.mono hH) (by rw [cap_pts]; exact (S.inj.mono half_base).mono hH)
        (by rw [cap_pts]; exact hΦ.mono_left hH) (by rw [cap_pts]; exact continuousOn_const.mul (hα.mono hH)) g).symm
    rw [e]
    refine bv_restrict hle' (q := 0) (ε := min r₁ r₂) (by rw [cap_pts, Complex.ofReal_zero]; exact inter_comm _ _) hv (Ioo_subset_Ioo (by linarith) hle) fun x hx => ?_
    rwa [zero_sub, zero_add]
  have := N59_2Fin.boundaryValue_unique isOpen_Ioo ⟨0, hx⟩ (key hr₁.2 (min_le_left _ _) b1) (key hr₂.2 (min_le_right _ _) b2)
  unfold bankHeight reoff at this
  dsimp only at this
  linarith

/-- **Near a ride the curve has the heights of its angle**, for one number of turns. -/
theorem ride_bank {C : Set Sample} (hC : ∀ q ∈ C, q.1.ready) (hR : ∀ q ∈ C, Reads k q.1 q.2.2) {v : Word} {X : Stage} {h : HField} {φ : ℂ → ℂ} {a : ℂ → ℝ} {s₀ ρ ε : ℝ}
    {κ : ℝ → ℝ} (r : Ride C k θ g B t v X h φ a s₀ ρ ε κ) (hα : liftedSecants (Ico 0 1) (pl B) α) :
    ∃ n : ℤ, ∀ᶠ t' in 𝓝 t, Banked k g (reoff (cp B α) (-θ * chi k + n * (2 * π * chi k))) t' ∧ Sided (points W) (cp B α) t' := by
  have hε := r.eps
  have hs₀ : 0 < s₀ := hε.trans r.low
  have hlife : ∀ {s : ℝ}, s ≤ s₀ + ε → ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < X.life := fun hs => (ENNReal.ofReal_le_ofReal hs).trans_lt r.high
  have hl : 0 < X.life := bot_le.trans_lt (hlife (s := s₀) (by linarith))
  obtain ⟨τ, A, -⟩ := stage_clock r.reg hl k
  set p : Passage := boundaryPassage k 0 X.path with hp
  have hp0 : p.offset = 0 := by simp [hp, boundaryPassage]
  set z₀ := X.η s₀.toNNReal with hz₀
  obtain ⟨L, hL, hLd⟩ := pair_ball' r.rad r.diff r.inj r.lift
  set V := ball z₀ (ρ / 2) with hV
  have hVB : V ⊆ ball z₀ ρ := ball_subset_ball (by linarith [r.rad])
  -- the time of the strand on the path
  obtain ⟨r₀, hr₀, hτ₀⟩ := A.surj s₀.toNNReal (hlife (by linarith))
  have hr₀0 : r₀ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hr₀.1 fun e => ?_, hr₀.2⟩
    rw [← e, A.zero] at hτ₀
    exact (Real.toNNReal_pos.2 hs₀).ne hτ₀
  have hτc : ContinuousAt (fun u => (τ u : ℝ)) r₀ := (NNReal.continuous_coe.comp_continuousOn A.cont).continuousAt (Ico_mem_nhds hr₀0.1 hr₀0.2)
  have hτe : (τ r₀ : ℝ) = s₀ := by rw [hτ₀, Real.coe_toNNReal _ hs₀.le]
  have hpc : ContinuousAt p.pos r₀ := A.posCont.continuousAt (Ico_mem_nhds hr₀0.1 hr₀0.2)
  have hp₀ : p.pos r₀ = z₀ := by rw [A.pos _ hr₀, hτ₀]
  have e1 : ∀ᶠ u in 𝓝 r₀, u ∈ Ioo (0 : ℝ) 1 ∧ (τ u : ℝ) ∈ Ioo (s₀ - ε) (s₀ + ε) ∧ p.pos u ∈ V := by
    filter_upwards [Ioo_mem_nhds hr₀0.1 hr₀0.2, hτc.eventually (show Ioo (s₀ - ε) (s₀ + ε) ∈ 𝓝 ((τ r₀ : ℝ≥0) : ℝ) by rw [hτe]; exact Ioo_mem_nhds (show s₀ - ε < s₀ by linarith) (show s₀ < s₀ + ε by linarith)),
      hpc.eventually (show V ∈ 𝓝 (p.pos r₀) by rw [hp₀]; exact ball_mem_nhds _ (half_pos r.rad))] with u a1 a2 a3 using ⟨a1, a2, a3⟩
  obtain ⟨η, hη, e2⟩ := Metric.eventually_nhds_iff_ball.1 e1
  set J := Icc (r₀ - η / 2) (r₀ + η / 2) with hJ
  have hJ' : ∀ u ∈ J, u ∈ Ioo (0 : ℝ) 1 ∧ (τ u : ℝ) ∈ Ioo (s₀ - ε) (s₀ + ε) ∧ p.pos u ∈ V := fun u hu =>
    e2 u (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hle : r₀ - η / 2 ≤ r₀ + η / 2 := by linarith
  -- the clock from the path of the strand to the curve
  set m : ℝ → ℝ := fun u => κ (τ u) with hm
  have mc : ContinuousOn m J := r.cont.comp ((NNReal.continuous_coe.comp_continuousOn A.cont).mono fun u hu => Ioo_subset_Ico_self (hJ' u hu).1)
    fun u hu => Ioo_subset_Icc_self (hJ' u hu).2.1
  have mm : StrictMonoOn m J := fun u hu u' hu' huu => r.mono (Ioo_subset_Icc_self (hJ' u hu).2.1) (Ioo_subset_Icc_self (hJ' u' hu').2.1)
    (NNReal.coe_lt_coe.2 (A.mono (Ioo_subset_Ico_self (hJ' u hu).1) (Ioo_subset_Ico_self (hJ' u' hu').1) huu))
  have hrJ : r₀ ∈ J := ⟨by linarith, by linarith⟩
  have m0 : m r₀ = t := by show κ (τ r₀) = t; rw [hτe]; exact r.at_
  have hI : m '' J = Icc (m (r₀ - η / 2)) (m (r₀ + η / 2)) := by
    refine Subset.antisymm ?_ (intermediate_value_Icc hle mc)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨mm.monotoneOn (left_mem_Icc.2 hle) hx hx.1, mm.monotoneOn hx (right_mem_Icc.2 hle) hx.2⟩
  set σ := Function.invFunOn m J with hσ
  have k1 : ∀ y ∈ m '' J, σ y ∈ J ∧ m (σ y) = y := fun y hy => ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have k3 : StrictMonoOn σ (m '' J) := fun y hy y' hy' hyy => (mm.lt_iff_lt (k1 y hy).1 (k1 y' hy').1).1 (by rwa [(k1 y hy).2, (k1 y' hy').2])
  have hsub : m '' J ⊆ Ioo 0 1 := by rintro _ ⟨u, hu, rfl⟩; exact r.mem (Ioo_subset_Icc_self (hJ' u hu).2.1)
  have hpos : ∀ u ∈ J, φ (p.pos u) = pl B (m u) := fun u hu => by
    have h1 := (r.run (τ u) (Ioo_subset_Icc_self (hJ' u hu).2.1)).2
    show _ = value (B.run (κ (τ u)))
    rw [h1, Real.toNNReal_coe, A.pos _ (Ioo_subset_Ico_self (hJ' u hu).1)]; rfl
  have ms : ∀ {S S' : Set ℝ} {f : ℝ → ℂ} {c : ℝ → ℝ → ℝ}, S ⊆ S' → liftedSecants S' f c → liftedSecants S f c := fun hAB hs =>
    ⟨hs.1.mono fun q hq => ⟨hAB hq.1, hAB hq.2.1, hq.2.2⟩, fun q hq => hs.2 q ⟨hAB hq.1, hAB hq.2.1, hq.2.2⟩⟩
  obtain ⟨n, D⟩ := carries_ex (k := k) hL (a := cp B α) (p := p) (I := m '' J) (J := Ico 0 1) (hI ▸ convex_Icc _ _) hsub (κ := σ)
    (fun y hy => by rw [A.I]; exact (hJ' _ (k1 y hy).1).1) (fun y hy => Ioo_subset_Ico_self (hJ' _ (k1 y hy).1).1) k3 (cont_inv isCompact_Icc mc mm.injOn)
    (fun y hy => ⟨(hJ' _ (k1 y hy).1).2.2, by rw [hpos _ (k1 y hy).1, (k1 y hy).2]; rfl⟩) A.posCont A.posInj (ms (hsub.trans Ioo_subset_Ico_self) hα) A.sec
  have D' : Carries k (θ * chi k) V φ L (reoff (cp B α) (-θ * chi k + ((-n : ℤ) : ℝ) * (2 * π * chi k))) p (m '' J) σ :=
    ⟨D.sub, D.maps, D.mono, D.cont, D.pos, fun y hy y' hy' hyy => by
      have h1 := D.arg y hy y' hy' hyy
      simp only [reoff, cp] at h1 ⊢
      rw [hp0]; push_cast; linarith⟩
  refine ⟨-n, ?_⟩
  have hpts : points (win V) = V := isOpen_ball.interior_eq
  have hpts0 : points (win (ball z₀ ρ)) = ball z₀ ρ := isOpen_ball.interior_eq
  have hle1 : win V ≤ win (ball z₀ ρ) := by show points (win V) ⊆ points (win (ball z₀ ρ)); rw [hpts, hpts0]; exact hVB
  have hle2 : win (ball z₀ ρ) ≤ hWin := by show points (win (ball z₀ ρ)) ⊆ points hWin; rw [hpts0]; exact r.up
  have hfld : restrictField (win V) h = shift (coordField (win V) φ a (chi k) g) (θ * chi k) := by
    rw [← N28_2Fin.restrict_restrict hle1 hle2, r.fld, N29_12Fin.restrict_shift hle1]
    congr 1
    exact N21_2.restrictField_pullAdd (U := W) hle1 (by rw [hpts0]; exact r.diff) (by rw [hpts0]; exact r.inj) (by rw [hpts0]; exact r.maps)
      (by rw [hpts0]; exact continuousOn_const.mul r.lift.1) g
  have hnear : Ioo (m (r₀ - η / 2)) (m (r₀ + η / 2)) ∈ 𝓝 t := by
    rw [← m0]; exact Ioo_mem_nhds (mm (left_mem_Icc.2 hle) hrJ (by linarith)) (mm hrJ (right_mem_Icc.2 hle) (by linarith))
  filter_upwards [hnear] with t' ht'
  have htJ : t' ∈ m '' J := hI ▸ Ioo_subset_Icc_self ht'
  have hN : m '' J ∈ 𝓝 t' := by rw [hI]; exact Icc_mem_nhds ht'.1 ht'.2
  obtain ⟨q1, q2, q3⟩ := hJ' _ (k1 t' htJ).1
  obtain ⟨h1, h2⟩ := strand_hgt hC hR r.reg (b := s₀ - ε) (c := s₀ + ε) (by linarith [r.low]) r.high r.good (fun s hs => r.up (r.run s (Ioo_subset_Icc_self hs)).1) A hp0 q1 q2
  refine ⟨?_, ?_⟩
  · refine banked_carry (V := win V) (W := hWin) (O := W) (f := φ) (β := a) (T := L) (c := θ * chi k) (hle1.trans hle2) (by rw [hpts]; exact r.diff.mono hVB)
      (by rw [hpts]; exact r.inj.mono hVB) (by rw [hpts]; exact r.maps.mono_left hVB) (by rw [hpts]; exact r.lift.1.mono hVB) (by rw [hpts]; exact hL)
      (by rw [hpts]; exact hLd) hfld (by rw [hpts]; exact D') hN rfl h1
  · obtain ⟨σ', r', Φ, L', α', ρ', S, hS⟩ := sided_carry (O := points W) isOpen_ball (r.diff.mono hVB) (r.inj.mono hVB) (r.maps.mono_left hVB) hL hLd D' hN rfl h2
    exact ⟨σ', r', Φ, L', α', ρ', reoff_chart S 0, hS⟩

end IGBlueprint.Lib.N72_6Fin.Hlr
