import IGBlueprint.Lib.N27_1Q11Cut
import IGBlueprint.Lib.N27_1Q6Tip
import IGBlueprint.Lib.N27_1FinSees
import IGBlueprint.Lib.N27_3K8Det
import IGBlueprint.Lib.N27_5FinLRChart

/-!
# Node 27.1, piece Q11: equal stopped rays give the relation `Sees`

`exists_logG`: the logarithm of `(f w - f i)/(w - i)` with the given argument at `i`. `sees_of`: if a ray `γ`
from `f i`, stopped at the exit from the image of each window `B m`, is the image of the model ray `g` stopped at
the exit from `B m`, and the windows `B m` exhaust the domain of `f`, then `γ` is the image of `g`: `Sees`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Q11

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (Adm Leaves SamePast)
open IGBlueprint.Lib.N25_1Fin (Rg mem_around)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N28_2Fin (Fine low_alive)
open IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N27_5FinLR (seen)
open IGBlueprint.Lib.N27_1Fin (Sees)

/-- The logarithm of the difference quotient at `z`, with the given argument at `z`. -/
theorem exists_logG {A : Window} (hAs : IsSimplyConnected (points A)) {z : ℂ} (hz : z ∈ points A) {f : ℂ → ℂ}
    {α : ℂ → ℝ} (hfd : DifferentiableOn ℂ f (points A)) (hfi : InjOn f (points A)) (hα : Lift (points A) f α) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (points A) ∧
      (∀ w ∈ points A, (w - z) * Complex.exp (G w) = f w - f z) ∧ (G z).im = α z := by
  have hq : DifferentiableOn ℂ (dslope f z) (points A) :=
    (Complex.differentiableOn_dslope (A.isOpen.mem_nhds hz)).2 hfd
  have hd : dslope f z z = deriv f z := dslope_same f z
  have hne : ∀ w ∈ points A, dslope f z w ≠ 0 := fun w hw => by
    rcases eq_or_ne w z with rfl | h
    · rw [hd]; exact (hα.2 w hw).1
    · rw [dslope_of_ne _ h, slope_def_field]
      exact div_ne_zero (sub_ne_zero.2 fun e => h (hfi hw hz e)) (sub_ne_zero.2 h)
  obtain ⟨G, hG, hGe⟩ := InteractingSLE.exists_differentiableOn_exp_eq_of_isSimplyConnected A.isOpen hAs hq hne
  -- the value at the seed
  obtain ⟨h0, h1⟩ := hα.2 z hz
  have h2 : Complex.exp (G z) = Complex.exp ((Real.log ‖deriv f z‖ : ℂ) + (α z : ℂ) * Complex.I) := by
    rw [hGe z hz, hd, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 h0)]
    exact h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  refine ⟨fun w => G w - n * (2 * π * Complex.I), hG.sub_const _, fun w hw => ?_, ?_⟩
  · rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, hGe w hw]
    exact (sub_smul_dslope f z w)
  · show (G z - n * (2 * π * Complex.I)).im = α z
    rw [hn, add_sub_cancel_right]
    simp

section Sees

variable {k : ℝ} {p : Seed} {U A V₀ : Window} {θ : ℝ} {f g₁ : ℂ → ℂ} {α a : ℂ → ℝ} {g γ : Ray} {B : ℕ → Window}
  {C O C' O' : ℕ → Set ℂ} {h h' : ℕ → ℝ}

/-- **Equal stopped rays give the relation `Sees`.** -/
theorem sees_of (hAs : IsSimplyConnected (points A)) (hAI : Complex.I ∈ points A)
    (hfd : DifferentiableOn ℂ f (points A)) (hfi : InjOn f (points A)) (hα : Lift (points A) f α)
    (ha0 : a 0 = -α Complex.I)
    (X : ∀ m, Ctx (around A Complex.I) V₀ (seen f Complex.I) g₁ a (C m) (O m) (h m) (C' m) (O' m) (h' m) (B m))
    (hex : ∀ K : Set ℂ, IsCompact K → IsConnected K → (0 : ℂ) ∈ K → (∀ w ∈ K, w + Complex.I ∈ points A) →
      ∃ m, K ⊆ points (B m))
    (hBV : ∀ m, insideCompactly (B m) (around hWin Complex.I))
    (hWV : ∀ m, insideCompactly (win (seen f Complex.I '' points (B m))) (around U (f Complex.I)))
    (hg : Rg p (around hWin Complex.I) g) (hgF : Fine (around hWin Complex.I) g)
    (hγ : Fine (around U (f Complex.I)) γ)
    (he : ∀ m, Ray.stop (around U (f Complex.I)) (win (seen f Complex.I '' points (B m))) γ =
      imgE (seen f Complex.I) a (h m) (B m) (Ray.stop (around hWin Complex.I) (B m) g)) :
    Sees k U (f Complex.I) θ A f α g γ := by
  set F := seen f Complex.I with hF
  set H₀ := around hWin Complex.I with hH₀
  set V := around U (f Complex.I) with hV
  set e : ℕ → PlaneRay := fun m => Ray.stop H₀ (B m) g with hedef
  have h0B : ∀ m, (0 : ℂ) ∈ points (B m) := fun m => (X m).exB.1
  have hA : ∀ m, Adm p (B m) (e m) := fun m => hg.adm_stop (h0B m) (hBV m)
  have E : ∀ m, Emb F (C m) (C' m) (e m) ((e m).exitTime (B m)) := fun m => emb_of (X m) (hA m)
  have read : ∀ m t, t ≤ (e m).exitTime (B m) →
      t ∈ Alive H₀ g ∧ Ray.logPath H₀ g t = (e m).tipLog t ∧ posAt H₀ g t = (e m).η t := fun m t ht =>
    stop_read hgF.walks hgF.cover (h0B m) (hBV m) ht
  -- the change of time
  set ω : ℝ → ℝ := fun t => capOf (F '' (Ray.atClock H₀ g t).trace t) with hω
  have hωe : ∀ m t, t ≤ (e m).exitTime (B m) → ω t = clk F (e m) t := fun m t ht => by
    show capOf (F '' (Ray.atClock H₀ g t).trace t) = capOf (F '' (e m).trace t)
    rw [N27_3K8.clock_stop hg (h0B m) (hBV m) ht, ← (SamePast.absolute (e m) t).trace le_rfl]
  -- the times in question come before the exit from one of the windows
  have hpos : ∀ t ∈ Alive H₀ g, (Passage.ray hWin Complex.I g k 0).pos t = posAt H₀ g t + Complex.I := fun t ht =>
    hgF.pos_eq ht
  have hJ : ∀ t, (t ∈ (Passage.ray hWin Complex.I g k 0).I ∧
      ∀ s ≤ t, (Passage.ray hWin Complex.I g k 0).pos s ∈ points A) → ∃ m, t < (e m).exitTime (B m) := by
    rintro t ⟨ht, hs⟩
    obtain ⟨n, hn⟩ : ∃ n, t ≤ Ray.endTime H₀ g n := ht
    have hc := (hg.adm n).continuous_η
    have hb := (hg.adm n).tendsto
    obtain ⟨m, hm⟩ := hex ((g n).trace t) (N25_1Fin.isCompact_trace' hc hb t)
      (N22_1Fin.trace_isConnected hb hc.continuousOn) (mem_insert _ _) (by
        rintro w (rfl | ⟨s, hst, rfl⟩)
        · rwa [zero_add]
        · have h1 : s ≤ Ray.endTime H₀ g n := le_trans hst hn
          have h2 := hs s hst
          rwa [hpos s ⟨n, h1⟩, (hgF.walks.read h1).2] at h2)
    exact ⟨m, hg.lt_of_trace_sub (h0B m) (hBV m) hn hm⟩
  -- the clock of the image
  have hlive : ∀ m t, t ≤ (e m).exitTime (B m) → ω t ∈ Alive V γ ∧
      Ray.logPath V γ (ω t) = (imgE F a (h m) (B m) (e m)).tipLog (clk F (e m) t) := fun m t ht => by
    have h1 : ω t ≤ (Ray.stop V (win (F '' points (B m))) γ).exitTime (win (F '' points (B m))) := by
      rw [he m, (exit_img (X m) (hA m)).1, hωe m t ht]
      exact clk_le (X m).S (E m) ht
    obtain ⟨h2, h3, -⟩ := stop_read hγ.walks hγ.cover (img_exit (X m).S.c (X m).exB).1 (hWV m) h1
    refine ⟨h2, h3.trans ?_⟩
    rw [he m, hωe m t ht]
  obtain ⟨G, hG, hGe, hG0⟩ := exists_logG hAs hAI hfd hfi hα
  have hG' : DifferentiableOn ℂ (fun w => G (w + Complex.I)) (points (around A Complex.I)) :=
    hG.comp (differentiable_id.add_const Complex.I).differentiableOn fun w hw => mem_around.1 hw
  have hlog : ∀ m t, t ≤ (e m).exitTime (B m) →
      Ray.logPath V γ (ω t) = Ray.logPath H₀ g t + G (posAt H₀ g t + Complex.I) := fun m t ht => by
    obtain ⟨r1, r2, r3⟩ := read m t ht
    rw [(hlive m t ht).2, r2, r3]
    refine N27_1Q6.tipLog_image (X m) (hA m) hG' (fun w hw => ?_) ?_ ht ?_
    · have h1 := hGe (w + Complex.I) (mem_around.1 hw)
      rwa [add_sub_cancel_right] at h1
    · show (G (0 + Complex.I)).im = -a 0
      rw [zero_add, hG0, ha0, neg_neg]
    · rw [← r3]; exact hgF.ne_zero r1
  refine ⟨ω, ?_, ?_, ?_, ?_, ?_, G, hG.continuousOn, hGe, hG0, ?_⟩
  · intro s hs t ht hst
    obtain ⟨m, hm⟩ := hJ t ht
    rw [hωe m s (hst.trans hm).le, hωe m t hm.le]
    exact clk_strict (X m).S (E m) (hst.trans hm).le hm.le hst
  · intro t ht
    obtain ⟨m, hm⟩ := hJ t ht
    have h1 : ContinuousAt (clk F (e m)) t := (clk_cont (X m).S (E m)).continuousAt (Iic_mem_nhds hm)
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds hm] with s hs
    exact (hωe m s (le_of_lt hs)).symm
  · refine (clk_bot (X 0).S (E 0)).congr' ?_
    filter_upwards [Iic_mem_atBot ((e 0).exitTime (B 0))] with s hs
    exact (hωe 0 s hs).symm
  · intro t ht
    obtain ⟨m, hm⟩ := hJ t ht
    exact (hlive m t hm.le).1
  · intro t ht
    obtain ⟨m, hm⟩ := hJ t ht
    have hl := (read m t hm.le).1
    have hA' := ht.2 t le_rfl
    rw [hpos t hl] at hA' ⊢
    show Complex.exp (deck 0 (Ray.logPath V γ (ω t))) + f Complex.I = _
    have h1 := hGe _ hA'
    rw [N29_1.exp_deck, hlog m t hm.le, Complex.exp_add, hgF.walks.exp_logPath hl (hgF.ne_zero hl)]
    rw [add_sub_cancel_right] at h1
    rw [h1, sub_add_cancel]
  · intro t ht
    obtain ⟨m, hm⟩ := hJ t ht
    rw [hpos t (read m t hm.le).1]
    exact hlog m t hm.le

end Sees

end IGBlueprint.Lib.N27_1Q11
