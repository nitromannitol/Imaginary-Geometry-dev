import IGBlueprint.Lib.N62_6FinQKLaw
import IGBlueprint.Lib.N79_1CovEqv

/-!
# The corner at the exit of a pocket: constant data and scaling

The field of a pocket with constant data `C` on its base has the data `Qk.fla s C (lam k)`. Seen from the base point `s ρ` its word is the word seen
from `s 1`, scaled by `ρ` (`fla_word`). The path from there leaves through the flank, a.s. off the origin of the pocket coordinate (`exists_far`), so by
scaling it stays off a fixed ball about the origin with probability near `1` when `ρ` is large.

**`ae_far_base`**: for base points `ρ n → ∞`, almost surely for each `R` one of the paths leaves through the flank and stays off the ball of radius `R`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1Cov

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N62_6Fin.Qk
open IGBlueprint.Lib.N61_1 (wdil chordal_wdil' continuous_dilation)

variable {k C ρ R : ℝ} {s : Side}

/-! ### The word -/

theorem fla_valid (s : Side) (C L : ℝ) : (fla s C L).valid := by
  intro y hy
  have h0 : y ≠ 0 := by simpa [fla] using hy
  have key : ∀ᶠ z in 𝓝 y, (z ∈ s.ray ↔ y ∈ s.ray) := by
    by_cases h : y ∈ s.ray
    · filter_upwards [(ray_open s).mem_nhds h] with z hz using ⟨fun _ => h, fun _ => hz⟩
    · have h1 : 0 < s.sign * -y := by
        have h2 : ¬ 0 < s.sign * y := h
        refine lt_of_le_of_ne (by linarith) fun h3 => h0 ?_
        have h4 : s.sign * (s.sign * -y) = 0 := by rw [← h3, mul_zero]
        rw [← mul_assoc, sign_sq', one_mul] at h4; linarith
      have hc : Continuous fun z : ℝ => s.sign * -z := by fun_prop
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h1)] with z hz
      refine ⟨fun h' => absurd (show 0 < s.sign * z from h') (by linarith), fun h' => absurd h' h⟩
  filter_upwards [key] with z hz
  by_cases h : y ∈ s.ray
  · exact (ite_eq_left (hz.2 h)).trans (ite_eq_left h).symm
  · exact (ite_eq_right fun h' => h (hz.1 h')).trans (ite_eq_right h).symm

theorem fla_jump {L : ℝ} (hC : C ≠ s.sign * L) :
    InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (fla s C L).value (fla s C L).changes = {0} := by
  have hl : limL (fla s C L).value 0 ≠ limR (fla s C L).value 0 := by
    cases s
    · have h1 : limL (fla .left C L).value 0 = C := limL_eq (by
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact ite_eq_left (by show 0 < (-1:ℝ) * z; linarith [show z < 0 from hz]))
      have h2 : limR (fla .left C L).value 0 = Side.left.sign * L := limR_eq (by
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact ite_eq_right (by show ¬ 0 < (-1:ℝ) * z; linarith [show 0 < z from hz]))
      rw [h1, h2]; exact hC
    · have h1 : limR (fla .right C L).value 0 = C := limR_eq (by
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact ite_eq_left (by show 0 < (1:ℝ) * z; linarith [show 0 < z from hz]))
      have h2 : limL (fla .right C L).value 0 = Side.right.sign * L := limL_eq (by
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact ite_eq_right (by show ¬ 0 < (1:ℝ) * z; linarith [show z < 0 from hz]))
      rw [h1, h2]; exact hC.symm
  ext y
  rw [InteractingSLE.PiecewiseConstantBoundaryData.jumpSet, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · exact fun h => Finset.mem_singleton.1 h.1
  · rintro rfl; exact ⟨Finset.mem_singleton_self _, hl⟩

theorem list_one (S : Finset ℝ) (hS : S = {0}) (x A : ℝ) (J : ℝ → ℝ) (rev : ∀ n, Fin n → Fin n) :
    List.ofFn (fun i : Fin (S.card + 1) => ((Fin.cons 0 fun i => S.orderEmbOfFin rfl (rev _ i) - x : Fin (S.card + 1) → ℝ) i,
      (Fin.cons A fun i => J (S.orderEmbOfFin rfl (rev _ i)) : Fin (S.card + 1) → ℝ) i)) = [(0, A), (-x, J 0)] := by
  subst hS
  have h : ∀ i, ({0} : Finset ℝ).orderEmbOfFin rfl i = 0 := fun i => Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem _ rfl i)
  simp [List.ofFn_succ, h]

theorem list_none (S : Finset ℝ) (hS : S = ∅) (x A : ℝ) (J : ℝ → ℝ) (rev : ∀ n, Fin n → Fin n) :
    List.ofFn (fun i : Fin (S.card + 1) => ((Fin.cons 0 fun i => S.orderEmbOfFin rfl (rev _ i) - x : Fin (S.card + 1) → ℝ) i,
      (Fin.cons A fun i => J (S.orderEmbOfFin rfl (rev _ i)) : Fin (S.card + 1) → ℝ) i)) = [(0, A)] := by
  subst hS
  simp

theorem fla_word {L : ℝ} (hC : C ≠ s.sign * L) (k : ℝ) (hρ : 0 < ρ) :
    (fla s C L).word k (s.sign * ρ) 0 = wdil ρ ((fla s C L).word k (s.sign * 1) 0) := by
  have hj := fla_jump hC
  have hlim : ∀ r : ℝ, 0 < r → limL (fla s C L).value (s.sign * r) = C ∧ limR (fla s C L).value (s.sign * r) = C := by
    intro r hr
    have hm := N62_6Fin.Qk.sign_mem s hr
    have hn : s.sign * r ∉ (fla s C L).changes := by
      simp only [fla, Finset.mem_singleton]
      intro h; rw [h] at hm; have : 0 < s.sign * 0 := hm; rw [mul_zero] at this; exact lt_irrefl _ this
    obtain ⟨h1, h2⟩ := lim_eq_of_notMem (fla_valid s C L) hn
    have h3 : (fla s C L).value (s.sign * r) = C := ite_eq_left hm
    exact ⟨h1.trans h3, h2.trans h3⟩
  have key : ∀ r : ℝ, 0 < r → (fla s C L).word k (s.sign * r) 0 = wdil r ((fla s C L).word k (s.sign * 1) 0) := by
    intro r hr
    have hw : ∀ r : ℝ, 0 < r → (fla s C L).word k (s.sign * r) 0 =
        s.select (⟨[(0, -(C + 0 * QuantumZipper.chiC k) / InteractingSLE.sleLambda k - 1)], [(0, (C + 0 * QuantumZipper.chiC k) / InteractingSLE.sleLambda k - 1), (-(s.sign * r), (limR (fla s C L).value 0 - limL (fla s C L).value 0) / InteractingSLE.sleLambda k)]⟩ : Word)
          ⟨[(0, -(C + 0 * QuantumZipper.chiC k) / InteractingSLE.sleLambda k - 1), (-(s.sign * r), (limR (fla s C L).value 0 - limL (fla s C L).value 0) / InteractingSLE.sleLambda k)], [(0, (C + 0 * QuantumZipper.chiC k) / InteractingSLE.sleLambda k - 1)]⟩ := by
      intro r hr
      obtain ⟨h1, h2⟩ := hlim r hr
      have e1 := h1; have e2 := h2
      cases s
      · have f1 : ({0} : Finset ℝ).filter (· < Side.left.sign * r) = ∅ := by
          ext y; rw [Finset.mem_filter, Finset.mem_singleton]; constructor
          · rintro ⟨rfl, h⟩; simp only [Side.sign] at h; linarith
          · intro h; exact absurd h (Finset.notMem_empty _)
        have f2 : ({0} : Finset ℝ).filter (Side.left.sign * r < ·) = {0} := by
          ext y; rw [Finset.mem_filter, Finset.mem_singleton]; constructor
          · exact fun h => h.1
          · rintro rfl; exact ⟨rfl, by simp only [Side.sign]; linarith⟩
        rw [← hj] at f1 f2
        have l1 := list_none _ (f1.trans rfl) (Side.left.sign * r) (-(limL (fla .left C L).value (Side.left.sign * r) + 0 * QuantumZipper.chiC k) / InteractingSLE.sleLambda k - 1)
          (fun y => (limR (fla .left C L).value y - limL (fla .left C L).value y) / InteractingSLE.sleLambda k) (fun _ => Fin.rev)
        have l2 := list_one _ (f2.trans hj) (Side.left.sign * r) ((limR (fla .left C L).value (Side.left.sign * r) + 0 * QuantumZipper.chiC k) / InteractingSLE.sleLambda k - 1)
          (fun y => (limR (fla .left C L).value y - limL (fla .left C L).value y) / InteractingSLE.sleLambda k) (fun _ i => i)
        exact (congrArg₂ Word.mk l1 l2).trans (by rw [e1, e2]; rfl)
      · have f1 : ({0} : Finset ℝ).filter (Side.right.sign * r < ·) = ∅ := by
          ext y; rw [Finset.mem_filter, Finset.mem_singleton]; constructor
          · rintro ⟨rfl, h⟩; simp only [Side.sign] at h; linarith
          · intro h; exact absurd h (Finset.notMem_empty _)
        have f2 : ({0} : Finset ℝ).filter (· < Side.right.sign * r) = {0} := by
          ext y; rw [Finset.mem_filter, Finset.mem_singleton]; constructor
          · exact fun h => h.1
          · rintro rfl; exact ⟨rfl, by simp only [Side.sign]; linarith⟩
        rw [← hj] at f1 f2
        have l1 := list_none _ (f1.trans rfl) (Side.right.sign * r) ((limR (fla .right C L).value (Side.right.sign * r) + 0 * QuantumZipper.chiC k) / InteractingSLE.sleLambda k - 1)
          (fun y => (limR (fla .right C L).value y - limL (fla .right C L).value y) / InteractingSLE.sleLambda k) (fun _ i => i)
        have l2 := list_one _ (f2.trans hj) (Side.right.sign * r) (-(limL (fla .right C L).value (Side.right.sign * r) + 0 * QuantumZipper.chiC k) / InteractingSLE.sleLambda k - 1)
          (fun y => (limR (fla .right C L).value y - limL (fla .right C L).value y) / InteractingSLE.sleLambda k) (fun _ => Fin.rev)
        exact (congrArg₂ Word.mk l2 l1).trans (by rw [e1, e2]; rfl)
    rw [hw r hr, hw 1 one_pos]
    cases s <;> simp [wdil, Side.select, mul_comm]
  exact key ρ hρ

/-! ### The event and its scaling -/

/-- Everything off the open ball of radius `R` about the point `-(s ρ)`, which is the origin of the pocket coordinate seen from `s ρ`. -/
def far (s : Side) (ρ R : ℝ) : Set Sph := (pt '' ball (-((s.sign * ρ : ℝ) : ℂ)) R)ᶜ

theorem isClosed_far (s : Side) (ρ R : ℝ) : IsClosed (far s ρ R) :=
  (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).isClosed_compl

theorem far_mono {R' : ℝ} (h : R ≤ R') : far s ρ R' ⊆ far s ρ R := compl_subset_compl.2 (image_mono (ball_subset_ball h))

/-- The path leaves through the flank, and stays off the ball until then. -/
def Exi (s : Side) (ρ R : ℝ) (e : Curve) : Prop := Esc s.opp ρ e ∧ Bnd (flk s.opp ρ) (far s ρ R) e

theorem measurableSet_exi (s : Side) (ρ R : ℝ) : MeasurableSet {e : Curve | Exi s ρ R e} :=
  (measurableSet_esc _ _).inter (measurableSet_bnd (isClosed_flk _ _) (isClosed_far _ _ _))

/-- **A path which leaves through the flank stays off some ball.** -/
theorem exists_far {e : Curve} (h : Esc s.opp 1 e) : ∃ n : ℕ, Exi s 1 (1 / ((n:ℝ) + 1)) e := by
  have h' := h
  obtain ⟨t, ⟨x, hx, hxe⟩, hbef⟩ := h
  set z₀ : ℂ := -((s.sign * 1 : ℝ) : ℂ) with hz₀
  have ht : e.rep t ∈ flk s.opp 1 := by rw [hxe]; exact realPt_mem_flk.2 hx.le
  have hz : pt z₀ = realPt (-(s.sign * 1)) := by show pt _ = pt _; rw [hz₀]; push_cast; rfl
  have hK : IsCompact (e.rep '' Iic t) := isClosed_Iic.isCompact.image e.rep.continuous
  have hcov : e.rep '' Iic t ⊆ ⋃ n : ℕ, (pt '' closedBall z₀ (1 / ((n:ℝ) + 1)))ᶜ := by
    rintro _ ⟨r, hr, rfl⟩
    have h1 : e.rep r ≠ pt z₀ := by
      rw [hz]
      rcases (show r ≤ t from hr).lt_or_eq with h1 | rfl
      · intro h2
        refine hbef r h1 (h2 ▸ realPt_mem_flk.2 ?_)
        rw [N5_2Fin.opp_sign]; linarith [sign_sq' s]
      · rw [hxe]; intro h2
        have h3 : x = -(s.sign * 1) := by exact_mod_cast OnePoint.coe_injective h2
        rw [h3, N5_2Fin.opp_sign] at hx; linarith [sign_sq' s]
    rw [mem_iUnion]
    by_contra hn
    push Not at hn
    have hn' : ∀ n : ℕ, ∃ z ∈ closedBall z₀ (1 / ((n:ℝ) + 1)), pt z = e.rep r := fun n => not_not.1 (hn n)
    obtain ⟨z, -, hze⟩ := hn' 0
    refine h1 ?_
    rw [← hze]; congr 1
    refine eq_of_dist_eq_zero (le_antisymm (ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) fun n => ?_) dist_nonneg)
    obtain ⟨z', hz', hze'⟩ := hn' n
    have : z' = z := OnePoint.coe_injective (hze'.trans hze.symm)
    rw [← this]; exact hz'
  obtain ⟨n, hn⟩ := hK.elim_directed_cover _ (fun n => ((isCompact_closedBall z₀ _).image OnePoint.continuous_coe).isClosed.isOpen_compl) hcov
    (directed_of_isDirected_le fun i j hij => compl_subset_compl.2 (image_mono (closedBall_subset_closedBall (by gcongr))))
  exact ⟨n, h', t, ht, fun r hr => compl_subset_compl.2 (image_mono ball_subset_closedBall) (hn (mem_image_of_mem _ hr))⟩

theorem dil_pt (a : ℝ) (z : ℂ) : dilation a (pt z) = pt (a * z) := PocketExist.dilation_pt a z

theorem dil_flk (hρ : 0 < ρ) {q : Sph} (h : dilation ρ q ∈ flk s ρ) : q ∈ flk s 1 := by
  induction q using OnePoint.rec with
  | infty => exact mem_insert _ _
  | coe z =>
    rcases h with h | ⟨x, hx, h⟩
    · rw [show ((z : ℂ) : Sph) = pt z from rfl, dil_pt] at h; exact absurd h (OnePoint.coe_ne_infty _)
    · rw [show ((z : ℂ) : Sph) = pt z from rfl, dil_pt] at h
      have h1 : (x:ℂ) = ρ * z := OnePoint.coe_injective h
      have h2 : z = ((x / ρ : ℝ) : ℂ) := by
        push_cast; rw [h1]; have : (ρ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
        field_simp
      rw [h2]
      refine realPt_mem_flk.2 ?_
      have h3 : ρ ≤ s.sign * x := hx
      rw [← mul_div_assoc, le_div_iff₀ hρ, one_mul]; exact h3

theorem dil_far {a : ℝ} (hρ : 0 < ρ) {q : Sph} (h : q ∈ far s 1 a) : dilation ρ q ∈ far s ρ (ρ * a) := by
  rintro ⟨w, hw, he⟩
  induction q using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty _ he
  | coe z =>
    rw [show ((z : ℂ) : Sph) = pt z from rfl, dil_pt] at he
    have h1 : w = ρ * z := OnePoint.coe_injective he
    refine h ⟨z, ?_, rfl⟩
    rw [mem_ball, dist_eq_norm, h1] at hw
    have h2 : (ρ:ℂ) * z - -((s.sign * ρ : ℝ) : ℂ) = ρ * (z - -((s.sign * 1 : ℝ) : ℂ)) := by push_cast; ring
    rw [h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ] at hw
    rw [mem_ball, dist_eq_norm]; exact lt_of_mul_lt_mul_left hw hρ.le

/-- **Scaling of the event.** -/
theorem exi_dil {a : ℝ} (hρ : 0 < ρ) {c : Curve} (h : Exi s 1 a c) : Exi s ρ (ρ * a) (c.map (dilation ρ)) := by
  obtain ⟨⟨t, ⟨x, hx, hxe⟩, hbef⟩, ⟨t₁, h1, h2⟩⟩ := h
  have hr : ∀ t : unitInterval, c.run t = c.rep t := N17_2Chart.run_coe c
  obtain ⟨ψ, hm, hs, hψ⟩ := N5_2Fin.exists_clock (F := dilation ρ ∘ c.run) ((continuous_dilation hρ.ne').comp (N17_2Window.continuous_run c)).continuousOn
  have hψ' : ∀ u : unitInterval, (c.map (dilation ρ)).rep (ψ u) = dilation ρ (c.rep u) := fun u => by
    rw [← N17_2Chart.run_coe, ← hr u]; exact hψ u
  refine ⟨⟨ψ t, ⟨ρ * x, ?_, ?_⟩, fun r hrt => ?_⟩, ⟨ψ t₁, ?_, fun r hrt => ?_⟩⟩
  · rw [show s.opp.sign * (ρ * x) = ρ * (s.opp.sign * x) by ring]; nlinarith
  · rw [hψ', hxe, N7_4Fin.dil_real]
  · obtain ⟨u, rfl⟩ := hs r
    rw [hψ']
    exact fun h => hbef u (hm.reflect_lt hrt) (dil_flk hρ h)
  · rw [hψ']
    rcases h1 with h1 | ⟨y, hy, h1⟩
    · rw [h1]; exact mem_insert _ _
    · rw [← h1, N7_4Fin.dil_real]
      refine realPt_mem_flk.2 ?_
      have hy' : 1 ≤ s.opp.sign * y := hy
      rw [show s.opp.sign * (ρ * y) = ρ * (s.opp.sign * y) by ring]; nlinarith
  · obtain ⟨u, rfl⟩ := hs r
    rw [hψ']
    rcases le_total u t₁ with h | h
    · exact dil_far hρ (h2 u h)
    · rw [← hψ', le_antisymm hrt (hm h), hψ']; exact dil_far hρ (h2 t₁ le_rfl)

/-! ### Far base points -/

theorem mvf_zero (k x : ℝ) (h : HField) : N62_6Fin.mvf k x 0 h = shiftField x h := by
  unfold N62_6Fin.mvf shiftField coordField
  congr 1
  funext z; simp

/-- **Far base points.** -/
theorem ae_far_base (hk : flowing k) (hC : C ≠ s.sign * lam k) (hF : FlankWord s.opp 1 (wor s k C)) {ρ : ℕ → ℝ} (h0 : ∀ n, 0 < ρ n)
    (hρ : Tendsto ρ atTop atTop) :
    ∀ᵐ g ∂(fla s C (lam k)).law, ∀ R : ℝ, ∃ n, R < ρ n ∧
      Exi s (ρ n) R (graphPath k ((fla s C (lam k)).word k (s.sign * ρ n) 0) (shiftField (s.sign * ρ n) g)) := by
  have hd := fla_valid s C (lam k)
  set d := fla s C (lam k) with hdd
  suffices H : ∀ m : ℕ, ∀ᵐ g ∂d.law, ∃ n, (m:ℝ) < ρ n ∧ Exi s (ρ n) m (graphPath k (d.word k (s.sign * ρ n) 0) (shiftField (s.sign * ρ n) g)) by
    filter_upwards [ae_all_iff.2 H] with g hg R
    obtain ⟨m, hm⟩ := exists_nat_gt R
    obtain ⟨n, h1, h2, t, h3, h4⟩ := hg m
    exact ⟨n, hm.trans h1, h2, t, h3, fun r hr => far_mono hm.le (h4 r hr)⟩
  intro m
  have hP : IsProbabilityMeasure (chordal k (wor s k C)) := StageLaw.isProbabilityMeasure_chordal hk.1 hF.ready.1
  -- the limit for the base point `1`
  have hlim : ∀ δ : ℝ≥0∞, 0 < δ → ∃ N : ℕ, chordal k (wor s k C) {c | ¬ Exi s 1 (1 / ((N:ℝ) + 1)) c} < δ := by
    intro δ hδ
    have h1 := tendsto_measure_iInter_atTop (μ := chordal k (wor s k C)) (s := fun N : ℕ => {c | ¬ Exi s 1 (1 / ((N:ℝ) + 1)) c})
      (fun N => (measurableSet_exi _ _ _).compl.nullMeasurableSet)
      (fun i j hij c hc h => hc ⟨h.1, h.2.imp fun t ht => ⟨ht.1, fun r hr => far_mono (by gcongr) (ht.2 r hr)⟩⟩) ⟨0, measure_ne_top _ _⟩
    have h2 : chordal k (wor s k C) (⋂ N : ℕ, {c | ¬ Exi s 1 (1 / ((N:ℝ) + 1)) c}) = 0 := by
      refine measure_mono_null (fun c hc => ?_) (ae_iff.1 (ae_esc hk hF))
      intro h
      obtain ⟨n, hn⟩ := exists_far h
      exact mem_iInter.1 hc n hn
    rw [h2] at h1
    exact (h1.eventually (gt_mem_nhds hδ)).exists
  rw [ae_iff]
  refine le_antisymm (le_of_forall_gt fun δ hδ => ?_) bot_le
  obtain ⟨N, hN⟩ := hlim δ hδ
  obtain ⟨n, hn⟩ := (hρ.eventually (eventually_gt_atTop ((m:ℝ) * ((N:ℝ) + 1) + m))).exists
  have hmn : (m:ℝ) < ρ n := lt_of_le_of_lt (by nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) N]) hn
  refine lt_of_le_of_lt ?_ hN
  have hl := N62_6Fin.Qk.law_line hk hd (s.sign * ρ n) 0
  have hle : AEMeasurable (fun g => N62_6Fin.chd d k (s.sign * ρ n) 0 g) d.law := measurable_fst.comp_aemeasurable hl.1
  have hlaw : d.law.map (fun g => N62_6Fin.chd d k (s.sign * ρ n) 0 g) = (chordal k (wor s k C)).map fun A => A.map (dilation (ρ n)) := by
    have h1 : d.law.map (fun g => N62_6Fin.chd d k (s.sign * ρ n) 0 g) = (paired k (d.word k (s.sign * ρ n) 0)).map Prod.fst := by
      rw [← hl.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hl.1]; rfl
    rw [h1, N15_6.paired_fst hk.1 (N5_2.word_ordered _ _ _ _), hdd, fla_word hC k (h0 n)]
    exact chordal_wdil' hk.1 hF.ready.1 (h0 n)
  have hD : Measurable fun A : Curve => A.map (dilation (ρ n)) := N61_1.measurable_cmap (continuous_dilation (h0 n).ne')
  have hE : MeasurableSet {c | ¬ Exi s (ρ n) m c} := (measurableSet_exi _ _ _).compl
  calc d.law {g | ¬ ∃ n, (m:ℝ) < ρ n ∧ Exi s (ρ n) m (graphPath k (d.word k (s.sign * ρ n) 0) (shiftField (s.sign * ρ n) g))}
      ≤ d.law ((fun g => N62_6Fin.chd d k (s.sign * ρ n) 0 g) ⁻¹' {c | ¬ Exi s (ρ n) m c}) := by
        refine measure_mono fun g hg h => hg ⟨n, hmn, ?_⟩
        have h' : Exi s (ρ n) m (N62_6Fin.chd d k (s.sign * ρ n) 0 g) := h
        unfold N62_6Fin.chd at h'
        rwa [mvf_zero] at h'
    _ = (chordal k (wor s k C)) ((fun A : Curve => A.map (dilation (ρ n))) ⁻¹' {c | ¬ Exi s (ρ n) m c}) := by
        rw [← Measure.map_apply_of_aemeasurable hle hE, hlaw, Measure.map_apply hD hE]
    _ ≤ _ := by
        refine measure_mono fun c hc h => hc ?_
        have h1 := exi_dil (h0 n) h
        refine ⟨h1.1, h1.2.imp fun t ht => ⟨ht.1, fun r hr => far_mono ?_ (ht.2 r hr)⟩⟩
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) m]

end IGBlueprint.Lib.N79_1Cov
