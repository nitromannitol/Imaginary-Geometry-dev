import IGBlueprint.Lib.PrintedP4OneSidedDefs
import IGBlueprint.Lib.PrintedP4OSTopo
import IGBlueprint.Lib.PrintedP4OSConf
import IGBlueprint.Lib.PrintedP4OSRayArcs
import IGBlueprint.Lib.PrintedP4OSLand
import IGBlueprint.Lib.PrintedP4OSApart
import IGBlueprint.Lib.PrintedP4OSRayLine
import IGBlueprint.Lib.PrintedP4OSLineArcs
import IGBlueprint.Lib.PrintedP4OSRays
import InteractingSLE.Spec.Restart.ClockTrace

/-!
# The one-sided finiteness for several lines: the assembly

`core` is the statement at one sample point, from the facts about the lines which hold almost surely.  `K` is the
component of the union of the traces and the real line at `a`, and in the coordinate `(w - z₀)⁻¹` its boundary is
covered by finitely many arcs: two on the real line (three after a cut at the point at infinity), one for each
boundary line and finitely many for each interior line.  The arcs do not cross one another, so off finitely many
points a conformal map onto the component at `z₀` ends on one side of one of them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Bornology
open scoped Real unitInterval NNReal ENNReal

namespace IGBlueprint.PrintedIV.OneSidedAssembly

open SupercriticalConformalCovariance (IsConformalBijection)
open IGBlueprint IGBlueprint.Lib.N62_8Fin IGBlueprint.Lib.N30_1Fin
open IGBlueprint.PrintedIV.OneSidedLife IGBlueprint.PrintedIV.OneSidedPaths
open IGBlueprint.PrintedIV.OneSidedRays IGBlueprint.PrintedIV.OneSidedCore
open IGBlueprint.PrintedIV.OneSidedTopo

/-! ### Two plane facts -/

/-- A chart of a half disc into the half plane which is real on the diameter covers a half disc about the image of
the centre, by Schwarz reflection and the open mapping theorem. -/
lemma half_nbhd {Φ : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hc : ContinuousOn Φ (base r)) (hi : InjOn Φ (base r))
    (hd : DifferentiableOn ℂ Φ (halfDisk r)) (hup : ∀ z ∈ halfDisk r, 0 < (Φ z).im)
    (hre : ∀ x ∈ Ioo (-r) r, (Φ x).im = 0) :
    ∃ ε > 0, ∀ w : ℂ, 0 < w.im → ‖w - Φ 0‖ < ε → w ∈ Φ '' halfDisk r := by
  have hball : ∀ z : ℂ, z ∈ ball ((0 : ℝ) : ℂ) r ↔ ‖z‖ < r := fun z => by simp
  have hHD : H ∩ ball ((0 : ℝ) : ℂ) r ⊆ halfDisk r := fun z hz =>
    ⟨hz.1, by simpa [mem_ball_zero_iff] using hz.2⟩
  have hBD : QuantumZipper.Hbar ∩ ball ((0 : ℝ) : ℂ) r ⊆ base r := fun z hz => ⟨hz.1, (hball z).1 hz.2⟩
  have hreal : ∀ z ∈ ball ((0 : ℝ) : ℂ) r, z.im = 0 → (Φ z).im = 0 := by
    intro z hz h0
    have e : (z.re : ℂ) = z := Complex.ext rfl (by simp [h0])
    have h1 : |z.re| < r := lt_of_le_of_lt (Complex.abs_re_le_norm z) ((hball z).1 hz)
    have h2 := hre z.re ⟨(abs_lt.1 h1).1, (abs_lt.1 h1).2⟩
    rwa [e] at h2
  obtain ⟨G, hG, hGΦ, hGc⟩ := QuantumZipper.CA.exists_reflection_extension (hd.mono hHD) (hc.mono hBD) hreal
  have hB : ball ((0 : ℝ) : ℂ) r = ball (0 : ℂ) r := by simp
  rw [hB] at hG hGΦ hGc
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hG0 : G 0 = Φ 0 := hGΦ ⟨show (0 : ℝ) ≤ (0 : ℂ).im by simp, h0⟩
  have hopen : IsOpen (G '' ball (0 : ℂ) r) := by
    rcases (hG.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball _ _).isPreconnected with
      ⟨c, hcst⟩ | h
    · exfalso
      have h1 : (((r / 2 : ℝ)) : ℂ) ∈ ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      have h1' : (((r / 2 : ℝ)) : ℂ) ∈ QuantumZipper.Hbar := show (0 : ℝ) ≤ _ by simp
      have e1 : Φ ((r / 2 : ℝ) : ℂ) = Φ 0 := by
        rw [← hGΦ ⟨h1', h1⟩, ← hG0, hcst _ h1, hcst _ h0]
      have e2 := hi (hBD ⟨h1', by rwa [hB]⟩) (hBD ⟨show (0 : ℝ) ≤ (0 : ℂ).im by simp, by rwa [hB]⟩) e1
      have : r / 2 = 0 := by exact_mod_cast e2
      linarith
    · exact h _ subset_rfl isOpen_ball
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hopen (Φ 0) ⟨0, h0, hG0⟩
  refine ⟨ε, hε, fun w hw hd' => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hsub (show w ∈ ball (Φ 0) ε by rwa [mem_ball, dist_eq_norm])
  have hzr : ‖z‖ < r := mem_ball_zero_iff.1 hz
  rcases le_or_gt 0 z.im with h | h
  · rw [hGΦ ⟨h, hz⟩] at hw ⊢
    refine ⟨z, ⟨lt_of_le_of_ne h fun h0' => ?_, mem_ball_zero_iff.2 hzr⟩, rfl⟩
    have := hreal z (by rwa [hB]) h0'.symm
    linarith
  · exfalso
    have hcz : (starRingEnd ℂ) z ∈ ball (0 : ℂ) r := by rwa [mem_ball_zero_iff, Complex.norm_conj]
    have hci : 0 < ((starRingEnd ℂ) z).im := by rw [Complex.conj_im]; linarith
    have e := hGc z hz
    rw [hGΦ ⟨hci.le, hcz⟩] at e
    have := hup _ ⟨hci, mem_ball_zero_iff.2 (mem_ball_zero_iff.1 hcz)⟩
    rw [e, Complex.conj_im] at this
    linarith

/-- A lift on a set is a lift on every smaller set. -/
lemma pairLift_mono {S T : Set ℂ} {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ} (h : PairLift T f L) (hs : S ⊆ T) :
    PairLift S f L :=
  ⟨h.1.mono fun _ hz => ⟨hs hz.1, hs hz.2.1, hz.2.2⟩, fun z hz w hw => h.2 z (hs hz) w (hs hw)⟩

lemma back_eq (z0 w : ℂ) : z0 + ((w - z0)⁻¹)⁻¹ = w := by rw [inv_inv, add_sub_cancel]

lemma inv_back (z0 u : ℂ) : (z0 + u⁻¹ - z0)⁻¹ = u := by rw [add_sub_cancel_left, inv_inv]

/-- A path in the coordinate is the closure of the part of it which comes from a set off `z₀`. -/
lemma path_sub_closure {z0 : ℂ} {α : ℝ → ℂ} (hα : Continuous α) {K : Set ℂ}
    (h : ∀ s ∈ Ioo (0 : ℝ) 1, z0 + (α s)⁻¹ ∈ K) :
    α '' Icc 0 1 ⊆ closure ((fun w => (w - z0)⁻¹) '' K) := by
  have h1 : α '' Ioo 0 1 ⊆ (fun w => (w - z0)⁻¹) '' K := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, h s hs, inv_back z0 (α s)⟩
  rw [← closure_Ioo (zero_ne_one' ℝ)]
  exact (image_closure_subset_closure_image hα).trans (closure_mono h1)

/-! ### The arcs -/

/-- One of the three arcs of the real line. -/
def RealArc (z0 : ℂ) (α : ℝ → ℂ) : Prop :=
  ∀ w ∈ α '' Icc (0 : ℝ) 1, w = 0 ∨ ∃ x : ℝ, w = ((x : ℂ) - z0)⁻¹

/-- The arcs of the real line in the coordinate at `z₀`. -/
lemma real_arcs {z0 : ℂ} (hz : 0 < z0.im) :
    ∃ 𝒜 : Set (ℝ → ℂ), 𝒜.Finite ∧
      (∀ α ∈ 𝒜, Continuous α ∧ InjOn α (Icc 0 1) ∧ RealArc z0 α ∧
        ∀ s ∈ Ioo (0 : ℝ) 1, z0 + (α s)⁻¹ ∈ range Complex.ofReal) ∧
      ∀ x : ℝ, ((x : ℂ) - z0)⁻¹ ∈ ⋃ α ∈ 𝒜, α '' Icc (0 : ℝ) 1 := by
  have h1 : (0 : ℝ) < 1 := one_pos
  have hfc : Continuous (realFar 1 z0) := realFar_cont h1 hz
  have hfi := realFar_inj h1 hz
  have h0h : (0 : ℝ) < 1 / 2 := by norm_num
  have hh1 : (1 / 2 : ℝ) < 1 := by norm_num
  have A1 := arcOf_seg hfc h0h (hfi.mono (Icc_subset_Icc le_rfl hh1.le))
  have A2 := arcOf_seg hfc hh1 (hfi.mono (Icc_subset_Icc h0h.le le_rfl))
  have hmem : ∀ α ∈ ({realNear 1 z0, seg (realFar 1 z0) 0 (1 / 2), seg (realFar 1 z0) (1 / 2) 1} :
      Set (ℝ → ℂ)), RealArc z0 α := by
    intro α hα w hw
    refine real_mem h1 (R := 1) ?_
    rcases hα with rfl | rfl | rfl
    · exact Or.inl hw
    · rw [seg_image h0h] at hw
      exact Or.inr (image_mono (Icc_subset_Icc le_rfl hh1.le) hw)
    · rw [seg_image hh1] at hw
      exact Or.inr (image_mono (Icc_subset_Icc h0h.le le_rfl) hw)
  have hreal : ∀ α : ℝ → ℂ, RealArc z0 α → ∀ s ∈ Ioo (0 : ℝ) 1, α s ≠ 0 →
      z0 + (α s)⁻¹ ∈ range Complex.ofReal := by
    intro α hα s hs hne
    rcases hα _ (mem_image_of_mem α (Ioo_subset_Icc_self hs)) with h | ⟨x, h⟩
    · exact absurd h hne
    · exact ⟨x, by rw [h, back_eq]⟩
  have hfar : ∀ u ∈ Icc (0 : ℝ) 1, u ≠ 1 / 2 → realFar 1 z0 u ≠ 0 := by
    intro u hu hne h
    have h2 : (1 - 2 * u : ℝ) ≠ 0 := fun h3 => hne (by linarith)
    have hden : ((1 : ℝ) : ℂ) - ((1 - 2 * u : ℝ) : ℂ) * z0 ≠ 0 := by
      intro h3
      have := congrArg Complex.im h3
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero,
        zero_sub, neg_eq_zero, Complex.zero_im] at this
      exact (mul_ne_zero h2 hz.ne') this
    have e : realFar 1 z0 u = ((1 - 2 * u : ℝ) : ℂ) / (((1 : ℝ) : ℂ) - ((1 - 2 * u : ℝ) : ℂ) * z0) := by
      unfold realFar
      rw [min_eq_left hu.2, max_eq_right hu.1]
    rw [e, div_eq_zero_iff] at h
    rcases h with h | h
    · exact h2 (by exact_mod_cast h)
    · exact hden h
  have hnear : ∀ s : ℝ, realNear 1 z0 s ≠ 0 := by
    intro s
    unfold realNear
    refine inv_ne_zero fun h => ?_
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_eq_zero, Complex.zero_im] at this
    exact hz.ne' this
  refine ⟨{realNear 1 z0, seg (realFar 1 z0) 0 (1 / 2), seg (realFar 1 z0) (1 / 2) 1},
    ((finite_singleton _).insert _).insert _, fun α hα => ?_, fun x => ?_⟩
  · have hR := hmem α hα
    rcases hα with rfl | rfl | rfl
    · exact ⟨realNear_cont hz, realNear_inj h1, hR, fun s hs => hreal _ hR s hs (hnear s)⟩
    · refine ⟨A1.cont, A1.inj, hR, fun s hs => hreal _ hR s hs ?_⟩
      rw [seg_of_mem (Ioo_subset_Icc_self hs)]
      refine hfar _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by intro h; linarith [hs.2])
    · refine ⟨A2.cont, A2.inj, hR, fun s hs => hreal _ hR s hs ?_⟩
      rw [seg_of_mem (Ioo_subset_Icc_self hs)]
      refine hfar _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by intro h; linarith [hs.1])
  · simp only [biUnion_insert, biUnion_singleton]
    rcases real_cover z0 h1 x with h | h
    · exact Or.inl h
    · rw [seg_image h0h, seg_image hh1, ← image_union, Icc_union_Icc_eq_Icc h0h.le hh1.le]
      exact Or.inr h

/-! ### The paths of one ray -/

/-- The closure of an interior line, stopped or whole, read in the coordinate at `z₀`, is a path. -/
lemma ray_path {γ : Ray} {z z0 : ℂ} (h : Good γ z) (hz0 : z0 ∈ H) (hz : z ≠ z0)
    (hland : (∃ w : ℝ, Tendsto (rpos γ z) (late (life γ z)) (𝓝 (w : ℂ))) ∨
      Tendsto (rpos γ z) (late (life γ z)) (cobounded ℂ)) (t : EReal)
    (htne : (life γ z ∩ {s : ℝ | (s : EReal) ≤ t}).Nonempty)
    (hne : ∀ s ∈ life γ z ∩ {s : ℝ | (s : EReal) ≤ t}, rpos γ z s ≠ z0) :
    ∃ f : ℝ → ℂ, ContinuousOn f (Icc 0 1) ∧ f '' Icc 0 1 =
      closure ((fun w => (w - z0)⁻¹) '' (rpos γ z '' (life γ z ∩ {s : ℝ | (s : EReal) ≤ t}))) := by
  have hM : Tendsto (fun w => (w - z0)⁻¹) (𝓝 z) (𝓝 (z - z0)⁻¹) :=
    (tendsto_id.sub_const z0).inv₀ (sub_ne_zero.2 hz)
  by_cases ht : ∃ t1 ∈ life γ z, (t1 : EReal) = t
  · obtain ⟨t, ht, rfl⟩ := ht
    have e : {s : ℝ | (s : EReal) ≤ (t : EReal)} = Iic t := Set.ext fun s => EReal.coe_le_coe_iff
    rw [e] at hne ⊢
    have hmem : ∀ s, min s t ∈ life γ z ∩ Iic t := fun s =>
      ⟨life_lower (min_le_right s t) ht, min_le_right s t⟩
    set y : ℝ → ℂ := fun s => (rpos γ z (min s t) - z0)⁻¹ with hy
    have hyc : Continuous y :=
      ((h.continuousOn.comp_continuous (continuous_id.min continuous_const) fun s => (hmem s).1).sub
        continuous_const).inv₀ fun s => sub_ne_zero.2 (hne _ (hmem s))
    have h0 : Tendsto y atBot (𝓝 (z - z0)⁻¹) := by
      refine (hM.comp h.atBot).congr' ?_
      filter_upwards [Iic_mem_atBot t] with s hs
      simp only [hy, Function.comp, min_eq_left (show s ≤ t from hs)]
    have h1 : Tendsto y atTop (𝓝 (y t)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ici_mem_atTop t] with s hs
      simp only [hy, min_self, min_eq_right (show t ≤ s from hs)]
    have hr : range y = (fun w => (w - z0)⁻¹) '' (rpos γ z '' (life γ z ∩ Iic t)) := by
      rw [image_image]
      apply Subset.antisymm
      · rintro _ ⟨s, rfl⟩
        exact ⟨_, hmem s, rfl⟩
      · rintro _ ⟨s, hs, rfl⟩
        exact ⟨s, by simp only [hy, min_eq_left (show s ≤ t from hs.2)]⟩
    rw [← hr]
    exact pathImage hyc h0 h1
  · have hsub : life γ z ∩ {s : ℝ | (s : EReal) ≤ t} = life γ z := by
      refine inter_eq_left.2 fun s hs => show (s : EReal) ≤ t from le_of_not_ge fun hts => ht ?_
      obtain ⟨u, -, hut⟩ := htne
      induction t with
      | bot => exact absurd (le_bot_iff.1 hut) (EReal.coe_ne_bot _)
      | coe v => exact ⟨v, life_lower (EReal.coe_le_coe_iff.1 hts) hs, rfl⟩
      | top => exact absurd (top_le_iff.1 hts) (EReal.coe_ne_top _)
    obtain ⟨a, a', ha⟩ := exists_clock h.isOpen life_nonempty life_lower
    set y : ℝ → ℂ := fun r => (rpos γ z (a r) - z0)⁻¹ with hy
    have hyc : Continuous y :=
      ((h.continuousOn.comp_continuous ha.cont fun r => ha.mem r).sub continuous_const).inv₀
        fun r => sub_ne_zero.2 (hne _ (by rw [hsub]; exact ha.mem r))
    have h0 : Tendsto y atBot (𝓝 (z - z0)⁻¹) := hM.comp (h.atBot.comp (clock_atBot ha life_lower))
    have h1 : ∃ q, Tendsto y atTop (𝓝 q) := by
      rcases hland with ⟨w, hw⟩ | hw
      · have hwz : (w : ℂ) - z0 ≠ 0 := by
          refine sub_ne_zero.2 fun h' => ?_
          rw [← h'] at hz0
          exact lt_irrefl (0 : ℝ) (by simpa using (show (0 : ℝ) < ((w : ℂ)).im from hz0))
        exact ⟨_, ((tendsto_id.sub_const z0).inv₀ hwz).comp (hw.comp (clock_late ha))⟩
      · refine ⟨0, tendsto_inv₀_cobounded.comp ?_⟩
        refine tendsto_norm_atTop_iff_cobounded.1 ?_
        have h2 : Tendsto (fun r => ‖rpos γ z (a r)‖) atTop atTop :=
          tendsto_norm_cobounded_atTop.comp (hw.comp (clock_late ha))
        refine tendsto_atTop_mono (fun r => norm_sub_norm_le (rpos γ z (a r)) z0) ?_
        exact tendsto_atTop_add_const_right _ (-‖z0‖) h2
    obtain ⟨q, h1⟩ := h1
    have hr : range y = (fun w => (w - z0)⁻¹) '' (rpos γ z '' (life γ z ∩ {s : ℝ | (s : EReal) ≤ t})) := by
      rw [image_image, hsub, ← ha.range, ← range_comp]
      rfl
    rw [← hr]
    exact pathImage hyc h0 h1

/-! ### The statement at one sample point -/

/-- The statement at one sample point, with times in `EReal` (`⊤` is a whole line), at any union `K` of components
of the traces and the real line which holds `a`, lies in one component of the complement of the rest and whose
image in the coordinate at `z₀` has a connected closure. -/
theorem core_gen {p q : ℕ} (z0 : ℂ) (hz0H : z0 ∈ H) (L : Fin p → Set ℂ) (Y : Fin p → ℝ → ℂ) (T : Fin p → Set ℂ)
    (x : Fin p → ℝ) (γ : Fin q → Ray) (z : Fin q → ℂ) (t : Fin q → EReal) (Jp : Finset ℝ) (A : Fin q → Passage)
    (B : Fin p → Passage) (hLc : ∀ i, IsClosed (L i)) (hLp : ∀ i, IsPreconnected (L i))
    (hLx : ∀ i, (x i : ℂ) ∈ L i) (hLd : ∀ i, ∀ y ∈ L i, y ≠ (x i : ℂ) → y ∈ closure (L i ∩ H))
    (hTL : ∀ i, T i ⊆ L i)
    (hlines : ∀ i, z0 ∉ L i → (L i).Subsingleton ∨ ∃ c β, LineData (Y i) z0 c β ∧
      (∀ u ∈ Ioo 0 c, Y i u ∈ T i) ∧ (fun w => (w - z0)⁻¹) '' L i ⊆ β '' Icc 0 1)
    (hll : ∀ i j, ∀ (c c' : ℝ) (β β' : ℝ → ℂ), LineData (Y i) z0 c β → LineData (Y j) z0 c' β' →
      (∀ u ∈ Ioo 0 c, Y i u ≠ z0) → Apart β β')
    (hrl : ∀ j i (a : ℝ → ℝ), Continuous a → StrictMono a → (∀ r, a r ∈ life (γ j) (z j)) →
      (∀ r, rpos (γ j) (z j) (a r) ≠ z0) → ∀ (α : ℝ → ℂ) (g : ℝ → ℝ),
      ArcOf α (fun r => (rpos (γ j) (z j) (a r) - z0)⁻¹) g →
      ∀ (c : ℝ) (β : ℝ → ℂ), LineData (Y i) z0 c β → Apart α β)
    (hG : ∀ j, Good (γ j) (z j)) (hzH : ∀ j, z j ∈ H)
    (hland : ∀ j, (∃ w : ℝ, Tendsto (rpos (γ j) (z j)) (late (life (γ j) (z j))) (𝓝 (w : ℂ))) ∨
      Tendsto (rpos (γ j) (z j)) (late (life (γ j) (z j))) (cobounded ℂ))
    (hpair : ∀ i j (a a' c c' : ℝ → ℝ) (A C : Set ℝ), Clock a a' A → Clock c c' C → A ⊆ life (γ i) (z i) →
      C ⊆ life (γ j) (z j) → PairRule (rpos (γ i) (z i) ∘ a) (rpos (γ j) (z j) ∘ c))
    (hAI : ∀ j, (A j).I = life (γ j) (z j))
    (hApos : ∀ j, EqOn (A j).pos (rpos (γ j) (z j)) (life (γ j) (z j)))
    (hBI : ∀ i, (B i).I = Ioo 0 1) (hBpos : ∀ i, (B i).pos = Y i) :
    let U := (⋃ i, L i) ∪ ⋃ j, closure ((A j).pos '' ((A j).I ∩ {s : ℝ | (s : EReal) ≤ t j}))
    z0 ∈ H \ U →
      let V := connectedComponentIn (H \ U) z0
      ∀ a ∈ closure V ∩ (U ∪ range Complex.ofReal), ∀ K : Set ℂ, a ∈ K → K ⊆ U ∪ range Complex.ofReal →
        (∀ y ∈ K, connectedComponentIn (U ∪ range Complex.ofReal) y ⊆ K) →
        K ⊆ connectedComponentIn ((U ∪ range Complex.ofReal) \ K)ᶜ a →
        IsPreconnected (closure ((fun w => (w - z0)⁻¹) '' K)) →
        CollarOneSided A (fun j => (A j).I ∩ {s : ℝ | (s : EReal) < t j}) B
          (fun i => {r ∈ (B i).I | (B i).pos r ∈ T i}) U Jp V (connectedComponentIn Kᶜ z0) := by
  intro U hz0U V a ha K haK hKF hKsat hKO hFcl D hD g hg
  have hz0i : 0 < z0.im := hz0H
  -- the pieces
  set R : Fin q → Set ℂ := fun j => closure (rpos (γ j) (z j) '' (life (γ j) (z j) ∩ {s : ℝ | (s : EReal) ≤ t j})) with hR
  have hRA : ∀ j, closure ((A j).pos '' ((A j).I ∩ {s : ℝ | (s : EReal) ≤ t j})) = R j := fun j => by
    rw [hR, hAI j]
    exact congrArg closure (image_congr fun s hs => hApos j hs.1)
  have hU : U = (⋃ i, L i) ∪ ⋃ j, R j := by
    simp only [U, hRA]
  let ι := Unit ⊕ Fin p ⊕ {j : Fin q // (life (γ j) (z j) ∩ {s : ℝ | (s : EReal) ≤ t j}).Nonempty}
  let S : ι → Set ℂ := Sum.elim (fun _ => range Complex.ofReal) (Sum.elim L fun j => R j.1)
  have hRe : ∀ j, ¬(life (γ j) (z j) ∩ {s : ℝ | (s : EReal) ≤ t j}).Nonempty → R j = ∅ := fun j h => by
    simp only [hR, not_nonempty_iff_eq_empty.1 h, image_empty, closure_empty]
  have hS : ⋃ i, S i = U ∪ range Complex.ofReal := by
    rw [hU]
    apply Subset.antisymm
    · refine iUnion_subset fun i => ?_
      rcases i with _ | i | j
      · exact subset_union_right
      · exact (subset_iUnion L i).trans (subset_union_left.trans subset_union_left)
      · exact (subset_iUnion R j.1).trans (subset_union_right.trans subset_union_left)
    · refine union_subset (union_subset (iUnion_subset fun i => ?_) (iUnion_subset fun j => ?_)) ?_
      · exact subset_iUnion S (.inr (.inl i))
      · by_cases h : (life (γ j) (z j) ∩ {s : ℝ | (s : EReal) ≤ t j}).Nonempty
        · exact subset_iUnion S (.inr (.inr ⟨j, h⟩))
        · rw [hRe j h]
          exact empty_subset _
      · exact subset_iUnion S (.inl ())
  have hSc : ∀ i, IsClosed (S i) := by
    rintro (_ | i | j)
    · exact Complex.isometry_ofReal.isClosedEmbedding.isClosed_range
    · exact hLc i
    · exact isClosed_closure
  have hSp : ∀ i, IsPreconnected (S i) := by
    rintro (_ | i | j)
    · exact isPreconnected_range Complex.continuous_ofReal
    · exact hLp i
    · refine (IsPreconnected.image ?_ _ ((hG j.1).continuousOn.mono inter_subset_left)).closure
      refine Set.OrdConnected.isPreconnected ⟨fun u hu v hv w hw => ?_⟩
      exact ⟨life_lower hw.2 hv.1, (EReal.coe_le_coe_iff.2 hw.2).trans hv.2⟩
  have hSne : ∀ i, (S i).Nonempty := by
    rintro (_ | i | j)
    · exact range_nonempty _
    · exact ⟨_, hLx i⟩
    · obtain ⟨s, hs⟩ := j.2
      exact ⟨_, subset_closure (mem_image_of_mem _ hs)⟩
  obtain ⟨J, hJ⟩ : ∃ J : Set ι, J = {i | S i ⊆ K} := ⟨_, rfl⟩
  have hsat : ∀ i, (S i ∩ K).Nonempty → i ∈ J := fun i ⟨y, hy, hyK⟩ => by
    rw [hJ]
    exact ((hSp i).subset_connectedComponentIn hy (hS ▸ subset_iUnion S i)).trans (hKsat y hyK)
  have hSK : ∀ i ∈ J, S i ⊆ K := fun i hi => by
    rw [hJ] at hi
    exact hi
  have hKe : K = ⋃ i ∈ J, S i := by
    refine Subset.antisymm (fun y hy => ?_) (iUnion₂_subset hSK)
    have hyS := hKF hy
    rw [← hS] at hyS
    obtain ⟨i, hi⟩ := mem_iUnion.1 hyS
    exact mem_biUnion (hsat i ⟨y, hi, hy⟩) hi
  set E := ⋃ i ∈ Jᶜ, S i with hE
  have hSE : ∀ i ∉ J, S i ⊆ E := fun i hi => subset_biUnion_of_mem (u := S) (show i ∈ Jᶜ from hi)
  have hEK : E = (U ∪ range Complex.ofReal) \ K := by
    apply Subset.antisymm
    · refine iUnion₂_subset fun i hi y hy => ⟨hS ▸ mem_iUnion.2 ⟨i, hy⟩, fun hyK => hi (hsat i ⟨y, hy, hyK⟩)⟩
    · rintro y ⟨hyF, hyK⟩
      rw [← hS] at hyF
      obtain ⟨i, hi⟩ := mem_iUnion.1 hyF
      exact hSE i (fun h => hyK (hSK i h hi)) hi
  have hKc : IsClosed K := hKe ▸ (toFinite J).isClosed_biUnion fun i _ => hSc i
  have hEc : IsClosed E := (toFinite Jᶜ).isClosed_biUnion fun i _ => hSc i
  have hKE : Disjoint K E := hEK ▸ disjoint_sdiff_right
  have hun : K ∪ E = U ∪ range Complex.ofReal := hEK ▸ union_sdiff_cancel hKF
  have hz0S : z0 ∉ U ∪ range Complex.ofReal := by
    rintro (h | ⟨y, hy⟩)
    · exact hz0U.2 h
    · rw [← hy] at hz0i
      simp at hz0i
  have hz0K : z0 ∉ K := fun h => hz0S (hKF h)
  have hz0L : ∀ i, z0 ∉ L i := fun i h => hz0U.2 (Or.inl (mem_iUnion.2 ⟨i, h⟩))
  -- a piece which meets the real line is in `K` together with the line
  have hJreal : ∀ i, ∀ y : ℝ, (y : ℂ) ∈ S i → (i ∈ J ↔ (.inl () : ι) ∈ J) := by
    intro i y hy
    have hy' : (y : ℂ) ∈ S (.inl ()) := mem_range_self y
    constructor
    · intro hi
      by_contra h
      exact hKE.le_bot ⟨hSK i hi hy, hSE _ h hy'⟩
    · intro h
      by_contra hi
      exact hKE.le_bot ⟨hSK _ h hy', hSE i hi hy⟩
  -- heights
  have hLim : ∀ i, ∀ y ∈ L i, 0 ≤ y.im := by
    intro i y hy
    by_cases h : y = x i
    · simp [h]
    · exact closure_minimal (show L i ∩ H ⊆ {w : ℂ | 0 ≤ w.im} from
        fun w hw => le_of_lt (show (0 : ℝ) < w.im from hw.2))
        (isClosed_le continuous_const Complex.continuous_im) (hLd i y hy h)
  have hlow : ∀ w ∈ K ∪ E, 0 ≤ w.im := by
    intro w hw
    rw [hun] at hw
    rcases hw with hw | ⟨y, rfl⟩
    · rw [hU] at hw
      rcases hw with hw | hw
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hw
        exact hLim i w hi
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hw
        refine closure_minimal ?_ (isClosed_le continuous_const Complex.continuous_im) hj
        rintro _ ⟨s, hs, rfl⟩
        exact le_of_lt (show (0 : ℝ) < _ from (hG j).mem_H hs.1)
    · simp
  -- the component at `z₀`
  set W := connectedComponentIn Kᶜ z0 with hW
  have hz0W : z0 ∈ W := mem_connectedComponentIn hz0K
  have hWo : IsOpen W := hKc.isOpen_compl.connectedComponentIn
  have hWc : IsPreconnected W := isPreconnected_connectedComponentIn
  have hWK : ∀ w ∈ W, w ∉ K := fun w hw => connectedComponentIn_subset _ _ hw
  -- the coordinate
  set F : Set ℂ := closure ((fun w => (w - z0)⁻¹) '' K) with hF
  have hbdd : IsBounded ((fun w => (w - z0)⁻¹) '' K) := by
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hKc.isOpen_compl z0 hz0K
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := ε⁻¹)).subset ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_closedBall_zero_iff, norm_inv]
    refine inv_anti₀ hε (le_of_not_gt fun h => hsub (a := w) ?_ hw)
    rwa [mem_ball, dist_eq_norm]
  have hMc : ContinuousOn (fun w => (w - z0)⁻¹) K := fun w hw =>
    ((continuousAt_id.sub continuousAt_const).inv₀
      (sub_ne_zero.2 fun h => hz0K (by have e : w = z0 := h; rw [← e]; exact hw))).continuousWithinAt
  have hMi : Function.Injective fun w : ℂ => (w - z0)⁻¹ := fun u v e => sub_left_injective (inv_injective e)
  have hFk : IsCompact F := hbdd.isCompact_closure
  have hFc : IsConnected F := ⟨(Set.Nonempty.image _ ⟨a, haK⟩).closure, hFcl⟩
  have hKn : K.Nontrivial := by
    obtain ⟨i, hiJ, hai⟩ : ∃ i ∈ J, a ∈ S i := by
      rw [hKe] at haK
      simpa only [mem_iUnion, exists_prop] using haK
    have hreal : (.inl () : ι) ∈ J → K.Nontrivial := fun h =>
      ⟨((0 : ℝ) : ℂ), hSK _ h (mem_range_self 0), ((1 : ℝ) : ℂ), hSK _ h (mem_range_self 1), by simp⟩
    rcases i with _ | i | j
    · exact hreal hiJ
    · exact hreal ((hJreal (.inr (.inl i)) (x i) (hLx i)).1 hiJ)
    · obtain ⟨s, hs⟩ := j.2
      have h1 : rpos (γ j.1) (z j.1) s ∈ S (.inr (.inr j)) := subset_closure (mem_image_of_mem _ hs)
      have h2 : z j.1 ∈ S (.inr (.inr j)) := by
        refine mem_closure_of_tendsto (hG j.1).atBot ?_
        filter_upwards [Iic_mem_atBot s] with u hu
        exact mem_image_of_mem _ ⟨life_lower (show u ≤ s from hu) hs.1, (EReal.coe_le_coe_iff.2 (show u ≤ s from hu)).trans hs.2⟩
      exact ⟨_, hSK _ hiJ h1, _, hSK _ hiJ h2, (hG j.1).ne hs.1⟩
  have hFn : F.Nontrivial := (hKn.image hMi).mono subset_closure
  -- the paths
  have hpaths : ∀ i ∈ J, ∃ f : Bool → ℝ → ℂ, (∀ b, ContinuousOn (f b) (Icc 0 1)) ∧
      ⋃ b, f b '' Icc (0 : ℝ) 1 = closure ((fun w => (w - z0)⁻¹) '' S i) := by
    have one : ∀ s : Set ℂ, ∀ f : ℝ → ℂ, ContinuousOn f (Icc 0 1) → f '' Icc 0 1 = s →
        ∃ f : Bool → ℝ → ℂ, (∀ b, ContinuousOn (f b) (Icc 0 1)) ∧ ⋃ b, f b '' Icc (0 : ℝ) 1 = s :=
      fun s f hf e => ⟨fun _ => f, fun _ => hf, by rw [iUnion_const, e]⟩
    rintro (_ | i | j) hiJ
    · have h1 : (0 : ℝ) < 1 := one_pos
      refine ⟨fun b => bif b then realNear 1 z0 else realFar 1 z0, fun b => ?_, ?_⟩
      · cases b
        exacts [(realFar_cont h1 hz0i).continuousOn, (realNear_cont hz0i).continuousOn]
      rw [show (⋃ b : Bool, (bif b then realNear 1 z0 else realFar 1 z0) '' Icc (0 : ℝ) 1) =
          realNear 1 z0 '' Icc 0 1 ∪ realFar 1 z0 '' Icc 0 1 by
        rw [union_eq_iUnion]
        exact iUnion_congr fun b => by cases b <;> rfl]
      apply Subset.antisymm
      · have h0 : (0 : ℂ) ∈ closure ((fun w => (w - z0)⁻¹) '' range Complex.ofReal) := by
          have h2 : Tendsto (fun n : ℕ => (((n : ℝ) : ℂ) - z0)⁻¹) atTop (𝓝 0) := by
            refine tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 ?_)
            have h3 : Tendsto (fun n : ℕ => (n : ℝ) + -‖z0‖) atTop atTop :=
              tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
            refine tendsto_atTop_mono (fun n => ?_) h3
            have := norm_sub_norm_le ((n : ℝ) : ℂ) z0
            rwa [Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg n)] at this
          exact mem_closure_of_tendsto h2 (Eventually.of_forall fun n =>
            mem_image_of_mem (fun w => (w - z0)⁻¹) (mem_range_self ((n : ℝ))))
        rintro w hw
        rcases real_mem h1 hw with rfl | ⟨y, rfl⟩
        · exact h0
        · exact subset_closure (mem_image_of_mem (fun w => (w - z0)⁻¹) (mem_range_self y))
      · refine closure_minimal ?_ ((isCompact_Icc.image (realNear_cont hz0i)).union
          (isCompact_Icc.image (realFar_cont h1 hz0i))).isClosed
        rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
        exact real_cover z0 h1 y
    · rcases hlines i (hz0L i) with hss | ⟨c, β, hβ, hβT, hβL⟩
      · have e : L i = {(x i : ℂ)} := hss.eq_singleton_of_mem (hLx i)
        refine one _ (fun _ => ((x i : ℂ) - z0)⁻¹) continuousOn_const ?_
        show _ = closure ((fun w => (w - z0)⁻¹) '' L i)
        rw [e, image_singleton, closure_singleton, (nonempty_Icc.2 zero_le_one).image_const]
      · refine one _ β hβ.arc.cont.continuousOn (Subset.antisymm ?_
          (closure_minimal hβL (isCompact_Icc.image hβ.arc.cont).isClosed))
        refine path_sub_closure hβ.arc.cont fun s hs => ?_
        have hcs : c * s ∈ Ioo 0 c := ⟨mul_pos hβ.pos hs.1, by
          simpa using mul_lt_mul_of_pos_left hs.2 hβ.pos⟩
        rw [hβ.arc.read s hs, back_eq]
        exact hTL i (hβT _ hcs)
    · have hjS : S (.inr (.inr j)) ⊆ K := hSK _ hiJ
      have hmem : ∀ s ∈ life (γ j.1) (z j.1) ∩ {s : ℝ | (s : EReal) ≤ t j.1}, rpos (γ j.1) (z j.1) s ∈ K :=
        fun s hs => hjS (subset_closure (mem_image_of_mem _ hs))
      have hzK : z j.1 ∈ K := by
        obtain ⟨s, hs⟩ := j.2
        refine hjS (mem_closure_of_tendsto (hG j.1).atBot ?_)
        filter_upwards [Iic_mem_atBot s] with u hu
        exact mem_image_of_mem _ ⟨life_lower (show u ≤ s from hu) hs.1, (EReal.coe_le_coe_iff.2 (show u ≤ s from hu)).trans hs.2⟩
      obtain ⟨f, hf, he⟩ := ray_path (hG j.1) hz0H (fun h => hz0K (h ▸ hzK)) (hland j.1) (t j.1) j.2
        fun s hs h => hz0K (h ▸ hmem s hs)
      refine one _ f hf (he.trans (Subset.antisymm (closure_mono (image_mono subset_closure)) ?_))
      refine closure_minimal ?_ isClosed_closure
      exact (hMc.mono hjS).image_closure
  have hFl : LocallyConnectedSpace F := by
    choose f hf hfe using fun i : J => hpaths i.1 i.2
    have e : F = ⋃ m : J × Bool, f m.1 m.2 '' Icc (0 : ℝ) 1 := by
      rw [iUnion_prod']
      simp only [hfe]
      rw [hF, hKe, biUnion_eq_iUnion, image_iUnion, closure_iUnion_of_finite]
    rw [e]
    exact (lc_of_paths (fun m : J × Bool => f m.1 m.2) fun m => hf m.1 m.2).2
  -- the arcs
  let LineArc : (ℝ → ℂ) → Prop := fun α => ∃ i c, LineData (Y i) z0 c α ∧ ∀ u ∈ Ioo 0 c, Y i u ∈ T i ∧ Y i u ∈ K
  let RayArc : (ℝ → ℂ) → Prop := fun α => ∃ j, ∃ a a' : ℝ → ℝ, ∃ C : Set ℝ, ∃ f : ℝ → ℝ,
    Clock a a' C ∧ C ⊆ life (γ j) (z j) ∧ (∀ r, rpos (γ j) (z j) (a r) ≠ z0) ∧
    ArcOf α (fun r => (rpos (γ j) (z j) (a r) - z0)⁻¹) f ∧ ∀ s ∈ Ioo (0 : ℝ) 1, (a (f s) : EReal) < t j
  let Src : (ℝ → ℂ) → Prop := fun α => Continuous α ∧ InjOn α (Icc 0 1) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, z0 + (α s)⁻¹ ∈ K) ∧ (RealArc z0 α ∨ LineArc α ∨ RayArc α)
  have hcover : ∀ i ∈ J, ∃ 𝒜 : Set (ℝ → ℂ), 𝒜.Finite ∧ (∀ α ∈ 𝒜, Src α) ∧
      ∀ w ∈ S i, w ∈ closure W → (w - z0)⁻¹ ∈ ⋃ α ∈ 𝒜, α '' Icc (0 : ℝ) 1 := by
    have hreal : (.inl () : ι) ∈ J → ∃ 𝒜 : Set (ℝ → ℂ), 𝒜.Finite ∧ (∀ α ∈ 𝒜, Src α) ∧
        ∀ y : ℝ, ((y : ℂ) - z0)⁻¹ ∈ ⋃ α ∈ 𝒜, α '' Icc (0 : ℝ) 1 := by
      intro h
      obtain ⟨𝒜, hf, h1, h2⟩ := real_arcs hz0i
      refine ⟨𝒜, hf, fun α hα => ?_, h2⟩
      obtain ⟨c1, c2, c3, c4⟩ := h1 α hα
      exact ⟨c1, c2, fun s hs => hSK _ h (c4 s hs), Or.inl c3⟩
    rintro (_ | i | j) hiJ
    · obtain ⟨𝒜, hf, h1, h2⟩ := hreal hiJ
      refine ⟨𝒜, hf, h1, ?_⟩
      rintro _ ⟨y, rfl⟩ -
      exact h2 y
    · rcases hlines i (hz0L i) with hss | ⟨c, β, hβ, hβT, hβL⟩
      · obtain ⟨𝒜, hf, h1, h2⟩ := hreal ((hJreal (.inr (.inl i)) (x i) (hLx i)).1 hiJ)
        refine ⟨𝒜, hf, h1, fun w hw _ => ?_⟩
        rw [hss (show w ∈ L i from hw) (hLx i)]
        exact h2 _
      · refine ⟨{β}, finite_singleton _, fun α hα => ?_, fun w hw _ => ?_⟩
        · rw [mem_singleton_iff] at hα
          subst hα
          have hYK : ∀ u ∈ Ioo 0 c, Y i u ∈ T i ∧ Y i u ∈ K := fun u hu =>
            ⟨hβT u hu, hSK _ hiJ (hTL i (hβT u hu))⟩
          refine ⟨hβ.arc.cont, hβ.arc.inj, fun s hs => ?_, Or.inr (Or.inl ⟨i, c, hβ, hYK⟩)⟩
          have hcs : c * s ∈ Ioo 0 c := ⟨mul_pos hβ.pos hs.1, by
            simpa using mul_lt_mul_of_pos_left hs.2 hβ.pos⟩
          rw [hβ.arc.read s hs, back_eq]
          exact (hYK _ hcs).2
        · rw [biUnion_singleton]
          exact hβL (mem_image_of_mem _ hw)
    · have hjS : S (.inr (.inr j)) ⊆ K := hSK _ hiJ
      have hdis : Disjoint W (rpos (γ j.1) (z j.1) '' (life (γ j.1) (z j.1) ∩ {s : ℝ | (s : EReal) ≤ t j.1})) :=
        disjoint_left.2 fun w hw hw' => hWK w hw (hjS (subset_closure hw'))
      have htb : t j.1 ≠ ⊥ := fun h => by
        obtain ⟨s, -, hs⟩ := j.2
        rw [h] at hs
        exact EReal.coe_ne_bot _ (le_bot_iff.1 hs)
      obtain ⟨b, b', C, hC, hCl, hne, Sj, hSt, hSi, 𝒜, hf, h1, h2⟩ :=
        ray_cover_ereal (hG j.1) (hzH j.1) (t j.1) htb (fun _ => hland j.1) hWo hWc hz0W hdis
      refine ⟨Prod.fst '' 𝒜, hf.image _, ?_, fun w hw hwW => ?_⟩
      · rintro _ ⟨m, hm, rfl⟩
        obtain ⟨c1, c2, -⟩ := h1 m hm
        have hlt : ∀ s ∈ Ioo (0 : ℝ) 1, (b (m.2 s) : EReal) < t j.1 := fun s hs => hSi _ (c2 hs)
        refine ⟨c1.cont, c1.inj, fun s hs => ?_, Or.inr (Or.inr ⟨j.1, b, b', C, m.2, hC, hCl, hne, c1, hlt⟩)⟩
        rw [c1.read s hs, back_eq]
        exact hjS (subset_closure (mem_image_of_mem _ ⟨hCl (hC.mem _), (hlt s hs).le⟩))
      · rw [biUnion_image]
        exact h2 (mem_image_of_mem (fun w => (w - z0)⁻¹) ⟨hw, hwW⟩)
  obtain ⟨𝒜, h𝒜f, h𝒜, h𝒜c⟩ : ∃ 𝒜 : Set (ℝ → ℂ), 𝒜.Finite ∧ (∀ α ∈ 𝒜, Src α) ∧
      ∀ w ∈ K, w ∈ closure W → (w - z0)⁻¹ ∈ ⋃ α ∈ 𝒜, α '' Icc (0 : ℝ) 1 := by
    choose f hff hfs hfc using fun i : J => hcover i.1 i.2
    refine ⟨⋃ i, f i, finite_iUnion hff, fun α hα => ?_, fun w hw hwW => ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hα
      exact hfs i α hi
    · rw [hKe] at hw
      obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 hw
      obtain ⟨α, hα, h⟩ := mem_iUnion₂.1 (hfc ⟨i, hi⟩ w hwi hwW)
      exact mem_iUnion₂.2 ⟨α, mem_iUnion.2 ⟨⟨i, hi⟩, hα⟩, h⟩
  obtain ⟨n, α, -, hαr⟩ := h𝒜f.fin_param
  have hSrc : ∀ i, Src (α i) := fun i => h𝒜 _ (hαr ▸ mem_range_self i)
  -- the arcs do not cross one another
  have happ : ∀ β β' : ℝ → ℂ, Src β → RealArc z0 β' → Apart β β' := by
    intro β β' hβ hβ'
    have h0 : ∀ s ∈ Ioo (0 : ℝ) 1, β s ≠ 0 := fun s hs h => by
      have := hβ.2.2.1 s hs
      rw [h, inv_zero, add_zero] at this
      exact hz0K this
    refine apart_real hβ.1 (γ := fun s => z0 + (β s)⁻¹)
      (continuousOn_const.add (hβ.1.continuousOn.inv₀ h0)) hz0i
      (fun s hs => hlow _ (Or.inl (hβ.2.2.1 s hs))) (fun s hs h => hz0K (h ▸ hβ.2.2.1 s hs))
      (fun s _ => (inv_back z0 (β s)).symm) hβ'
  have hap : ∀ i j, i ≠ j → Apart (α i) (α j) ∨ Apart (α j) (α i) := by
    intro i j _
    have hi := hSrc i
    have hj := hSrc j
    rcases hj.2.2.2 with hj' | ⟨i₂, c₂, h₂, hY₂⟩ | ⟨j₂, a₂, a₂', C₂, f₂, hC₂, hC₂l, hne₂, A₂, -⟩
    · exact Or.inl (happ _ _ hi hj')
    all_goals rcases hi.2.2.2 with hi' | ⟨i₁, c₁, h₁, hY₁⟩ | ⟨j₁, a₁, a₁', C₁, f₁, hC₁, hC₁l, hne₁, A₁, -⟩
    · exact Or.inr (happ _ _ hj hi')
    · exact Or.inl (hll i₁ i₂ c₁ c₂ _ _ h₁ h₂ fun u hu h => hz0K (h ▸ (hY₁ u hu).2))
    · exact Or.inl (hrl j₁ i₂ a₁ hC₁.cont hC₁.mono (fun r => hC₁l (hC₁.mem r)) hne₁ _ _ A₁ c₂ _ h₂)
    · exact Or.inr (happ _ _ hj hi')
    · exact Or.inr (hrl j₂ i₁ a₂ hC₂.cont hC₂.mono (fun r => hC₂l (hC₂.mem r)) hne₂ _ _ A₂ c₁ _ h₁)
    · refine Or.inl (apart_of_arcs A₁ A₂ (pairRule_inv (hpair j₁ j₂ _ _ _ _ _ _ hC₁ hC₂ hC₁l hC₂l) ?_ ?_ hne₁))
      · exact (hG j₁).continuousOn.comp_continuous hC₁.cont fun r => hC₁l (hC₁.mem r)
      · exact (hG j₂).continuousOn.comp_continuous hC₂.cont fun r => hC₂l (hC₂.mem r)
  -- the conformal statement
  have hαF : ∀ i, α i '' Icc 0 1 ⊆ F := fun i => path_sub_closure (hSrc i).1 (hSrc i).2.2.1
  have hcov : frontier (connectedComponentIn (pt '' F)ᶜ pole) ⊆ pt '' ⋃ i, α i '' Icc (0 : ℝ) 1 := by
    refine frontier_cover hFk hFc.isPreconnected hFn
      (isCompact_iUnion fun i => isCompact_Icc.image (hSrc i).1).isClosed fun y hy hy0 hfr => ?_
    have hwK : z0 + y⁻¹ ∈ K := by
      obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hy
      refine hKc.mem_of_tendsto (tendsto_const_nhds.add (hlim.inv₀ hy0)) (Eventually.of_forall fun m => ?_)
      obtain ⟨w, hw, e⟩ := hu m
      rw [← e, back_eq]
      exact hw
    have hwW : z0 + y⁻¹ ∈ closure W := by
      have h1 : y ∈ closure (pt ⁻¹' connectedComponentIn (pt '' F)ᶜ pole) :=
        OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_subset_closure_preimage
          (frontier_subset_closure hfr)
      have h2 : y ∈ closure (pt ⁻¹' connectedComponentIn (pt '' F)ᶜ pole ∩ {0}ᶜ) := by
        rw [_root_.mem_closure_iff] at h1 ⊢
        intro o ho hyo
        obtain ⟨v, ⟨hv1, hv2⟩, hv3⟩ := h1 (o ∩ {0}ᶜ) (ho.inter isOpen_compl_singleton) ⟨hyo, hy0⟩
        exact ⟨v, hv1, hv3, hv2⟩
      have hc : ContinuousAt (fun v : ℂ => z0 + v⁻¹) y := continuousAt_const.add (continuousAt_inv₀ hy0)
      refine hc.continuousWithinAt.mem_closure h2 fun v hv => ?_
      refine (mem_dom hKc hz0K hbdd _).2 (Or.inr ?_)
      rw [inv_back]
      exact hv.1
    have h3 := h𝒜c _ hwK hwW
    rw [inv_back, ← hαr, biUnion_range] at h3
    exact h3
  obtain ⟨Q, hQf, hQ⟩ := arc_half_discs (z₀ := z0) (W := W) hFk hFc hFn hFl α
    (fun i => (hSrc i).1.continuousOn) (fun i => (hSrc i).2.1)
    (fun i s hs h => by
      have := (hSrc i).2.2.1 s hs
      rw [h, inv_zero, add_zero] at this
      exact hz0K this)
    (fun i s hs h => connectedComponentIn_subset _ _ h (mem_image_of_mem pt (hαF i (mem_image_of_mem _ hs))))
    hcov hap (mem_dom hKc hz0K hbdd) hD g hg
  -- the exceptional points
  let Half : ℂ → ℝ → Prop := fun ξ y => ∀ δ > 0, ∃ ε > 0, ∀ w : ℂ, 0 < w.im → ‖w - y‖ < ε →
    w ∈ g '' (D ∩ ball ξ δ)
  have hHalf : ∀ y : ℝ, {ξ | ξ ∈ sphere (0 : ℂ) 1 ∧ Half ξ y}.Subsingleton := by
    intro y ξ hξ ξ' hξ'
    by_contra hne
    have hd : 0 < dist ξ ξ' / 2 := half_pos (dist_pos.2 hne)
    obtain ⟨ε, hε, h⟩ := hξ.2 _ hd
    obtain ⟨ε', hε', h'⟩ := hξ'.2 _ hd
    set m := min ε ε' with hm
    have hm0 : 0 < m := lt_min hε hε'
    set w : ℂ := y + ((m / 2 : ℝ) : ℂ) * Complex.I with hw
    have hwy : ‖w - y‖ = m / 2 := by
      rw [hw, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hw0 : 0 < w.im := by simpa [hw] using half_pos hm0
    obtain ⟨u, hu, hu'⟩ := h w hw0 (by rw [hwy]; exact lt_of_lt_of_le (half_lt_self hm0) (min_le_left _ _))
    obtain ⟨v, hv, hv'⟩ := h' w hw0 (by rw [hwy]; exact lt_of_lt_of_le (half_lt_self hm0) (min_le_right _ _))
    have e := hg.2.injOn hu.1 hv.1 (hu'.trans hv'.symm)
    have h1 := mem_ball.1 hu.2
    have h2 := mem_ball.1 hv.2
    rw [← e] at h2
    have := dist_triangle_left ξ ξ' u
    linarith
  set Tset : Set ℝ := range x ∪ (Jp : Set ℝ) with hTset
  have hTf : Tset.Finite := (finite_range _).union Jp.finite_toSet
  refine ⟨Q ∪ ⋃ y ∈ Tset, {ξ | ξ ∈ sphere (0 : ℂ) 1 ∧ Half ξ y},
    hQf.union (hTf.biUnion fun y _ => (hHalf y).finite), fun ξ hξ hξQ => ?_⟩
  obtain ⟨i, r₀, hr₀, Φ, h, Lf, af, hΦc, hΦi, hΦd, hΦW, hΦP, hΦL, hhc, hhm, hhv, hgt, hin, hout⟩ :=
    hQ ξ hξ fun h => hξQ (Or.inl h)
  have h0I : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨neg_lt_zero.2 hr₀, hr₀⟩
  have hΦ0 : Φ 0 = z0 + (α i (h 0))⁻¹ := by simpa using (hhv 0 h0I).2
  have hwK : Φ 0 ∈ K := hΦ0 ▸ (hSrc i).2.2.1 _ (hhv 0 h0I).1
  -- the half neighbourhood is in `V`
  have hVsub : V ⊆ H \ U := connectedComponentIn_subset _ _
  have hVE : Disjoint V E := by
    refine disjoint_left.2 fun v hv hvE => ?_
    have h1 : v ∈ U ∪ range Complex.ofReal := hun ▸ Or.inr hvE
    rcases h1 with h1 | ⟨y, rfl⟩
    · exact (hVsub hv).2 h1
    · exact lt_irrefl (0 : ℝ) (by simpa using (show (0 : ℝ) < ((y : ℂ)).im from (hVsub hv).1))
  have hz0V : z0 ∈ V := mem_connectedComponentIn hz0U
  have hnear := near_comp_of_subset hKc hEc hKE (a := a) (by rw [hEK]; exact hKO) hlow isPreconnected_connectedComponentIn hVE hz0V haK ha.1 hwK
  rw [hun] at hnear
  set V' := connectedComponentIn (U ∪ range Complex.ofReal)ᶜ z0 with hV'
  have hV'V : V' ⊆ V := by
    have h1 : V' ⊆ (U ∪ range Complex.ofReal)ᶜ := connectedComponentIn_subset _ _
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hz0S) fun v hv => ?_
    refine ⟨?_, fun h => h1 hv (Or.inl h)⟩
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpen_lt continuous_const Complex.continuous_im)
      (isOpen_lt Complex.continuous_im continuous_const)
      (disjoint_left.2 fun w (h : (0 : ℝ) < w.im) (h' : w.im < 0) => lt_asymm h h')
      (fun w hw => ?_) ⟨z0, mem_connectedComponentIn hz0S, hz0i⟩ hv
    rcases lt_trichotomy (0 : ℝ) w.im with h | h | h
    · exact Or.inl h
    · exact absurd (Or.inr ⟨w.re, Complex.ext rfl (by simp [h])⟩) (h1 hw)
    · exact Or.inr h
  obtain ⟨δ₁, hδ₁, hgV⟩ : ∃ δ > 0, g '' (D ∩ ball ξ δ) ⊆ V := by
    have h1 : ∀ᶠ ζ in 𝓝[D] ξ, g ζ ∈ V := by
      filter_upwards [hgt.eventually hnear, self_mem_nhdsWithin] with ζ h1 h2
      exact hV'V (h1 (hg.2.mapsTo h2))
    obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨δ, hδ, ?_⟩
    rintro _ ⟨ζ, hζ, rfl⟩
    exact h2 ⟨hζ.2, hζ.1⟩
  obtain ⟨t₁, ht₁, hsub₁⟩ := hin δ₁ hδ₁
  set r := min t₁ r₀ with hr
  have hr0 : 0 < r := lt_min ht₁ hr₀
  have hrr : r ≤ r₀ := min_le_right _ _
  have hΦV : MapsTo Φ (halfDisk r) V := fun w hw => hgV (hsub₁ (mem_image_of_mem Φ
    ⟨hw.1, mem_ball_zero_iff.2 (lt_of_lt_of_le (mem_ball_zero_iff.1 hw.2) (min_le_left _ _))⟩))
  obtain ⟨⟨δ₂, hδ₂, hg₂⟩, hinv⟩ := hout r ⟨hr0, hrr⟩
  set δ := min δ₁ δ₂ with hδ
  have hsm : ∀ e : ℝ, δ ≤ e → g '' (D ∩ ball ξ δ) ⊆ g '' (D ∩ ball ξ e) := fun e he =>
    image_mono (inter_subset_inter_right _ (ball_subset_ball he))
  refine ⟨Φ 0, hgt, δ, lt_min hδ₁ hδ₂, (hsm _ (min_le_left _ _)).trans hgV, ?_⟩
  have hWsub : g '' (D ∩ ball ξ δ) ⊆ Φ '' halfDisk r := (hsm _ (min_le_right _ _)).trans hg₂
  have hIsub : Ioo (-r) r ⊆ Ioo (-r₀) r₀ := Ioo_subset_Ioo (neg_le_neg hrr) hrr
  have hbsub : base r ⊆ base r₀ := fun w hw => ⟨hw.1, lt_of_lt_of_le hw.2 hrr⟩
  have hhsub : halfDisk r ⊆ halfDisk r₀ := fun w hw =>
    ⟨hw.1, mem_ball_zero_iff.2 (lt_of_lt_of_le (mem_ball_zero_iff.1 hw.2) hrr)⟩
  have hhI : MapsTo h (Ioo (-r) r) (Ioo (0 : ℝ) 1) := fun u hu => (hhv u (hIsub hu)).1
  -- a chart from a clock on the arc
  have chart : ∀ (c : Passage) (Tc : Set ℝ) (τ : ℝ → ℝ), ContinuousOn τ (Ioo 0 1) → StrictMonoOn τ (Ioo 0 1) →
      (∀ s ∈ Ioo (0 : ℝ) 1, τ s ∈ c.I ∧ c.pos (τ s) = z0 + (α i s)⁻¹) → τ (h 0) ∈ Tc →
      ChartInAt c Tc V g D ξ (Φ 0) (g '' (D ∩ ball ξ δ)) := by
    intro c Tc τ hτc hτm hτ hτT
    have h0r : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.2 hr0, hr0⟩
    have mk : ∀ e : Side, StrictMonoOn (fun u => e.opp.sign * τ (h u)) (Ioo (-r) r) →
        ChartInAt c Tc V g D ξ (Φ 0) (g '' (D ∩ ball ξ δ)) := by
      intro e he
      refine ⟨e, τ (h 0), r, Φ, Lf, af, fun u => τ (h u), ?_, hΦV, hτT, ?_, hWsub, hinv⟩
      · exact { pos := hr0, cont := hΦc.mono hbsub, inj := hΦi.mono hbsub, diff := hΦd.mono hhsub,
                pair := pairLift_mono hΦP hbsub, diag := fun w hw => hΦL w (hhsub hw), at_ := rfl,
                time := hτc.comp (hhc.mono hIsub) hhI, mono := he,
                mem := fun u hu => ⟨(hτ _ (hhI hu)).1, by rw [(hhv u (hIsub hu)).2, (hτ _ (hhI hu)).2]⟩ }
      · rw [(hτ _ (hhv 0 h0I).1).2, hΦ0]
    rcases hhm with hm | hm
    · refine mk .left fun u hu v hv huv => ?_
      simpa [Side.opp, Side.sign] using hτm (hhI hu) (hhI hv) (hm (hIsub hu) (hIsub hv) huv)
    · refine mk .right fun u hu v hv huv => ?_
      simpa [Side.opp, Side.sign] using hτm (hhI hv) (hhI hu) (hm (hIsub hu) (hIsub hv) huv)
  rcases (hSrc i).2.2.2 with hreal | ⟨i₁, c, hβ, hY⟩ | ⟨j, b, b', C, f, hC, hCl, hne, Ar, hlt⟩
  · -- the arc is on the real line
    left
    have hre : ∀ u ∈ Ioo (-r₀) r₀, ∃ y : ℝ, Φ u = y := by
      intro u hu
      rcases hreal _ (mem_image_of_mem (α i) (Ioo_subset_Icc_self (hhv u hu).1)) with h0 | ⟨y, hy⟩
      · have := (hSrc i).2.2.1 _ (hhv u hu).1
        rw [h0, inv_zero, add_zero] at this
        exact absurd this hz0K
      · exact ⟨y, by rw [(hhv u hu).2, hy, back_eq]⟩
    obtain ⟨y, hy⟩ := hre 0 h0I
    rw [Complex.ofReal_zero] at hy
    have hRJ : (.inl () : ι) ∈ J := by
      by_contra h
      exact hKE.le_bot ⟨hy ▸ hwK, hSE _ h (mem_range_self y)⟩
    have hWH : W ⊆ H := by
      refine fun v hv => hWc.subset_left_of_subset_union
        (isOpen_lt continuous_const Complex.continuous_im)
        (isOpen_lt Complex.continuous_im continuous_const)
        (disjoint_left.2 fun w (h : (0 : ℝ) < w.im) (h' : w.im < 0) => lt_asymm h h')
        (fun w hw => ?_) ⟨z0, hz0W, hz0i⟩ hv
      rcases lt_trichotomy (0 : ℝ) w.im with h | h | h
      · exact Or.inl h
      · exact absurd (hSK _ hRJ (show w ∈ range Complex.ofReal from ⟨w.re, Complex.ext rfl (by simp [← h])⟩))
          (hWK w hw)
      · exact Or.inr h
    have hHy : Half ξ y := by
      intro d hd
      obtain ⟨t₂, ht₂, hsub₂⟩ := hin d hd
      set r' := min t₂ r₀ with hr'
      have hr'r : r' ≤ r₀ := min_le_right _ _
      have hb' : base r' ⊆ base r₀ := fun w hw => ⟨hw.1, lt_of_lt_of_le hw.2 hr'r⟩
      have hh' : halfDisk r' ⊆ halfDisk r₀ := fun w hw =>
        ⟨hw.1, mem_ball_zero_iff.2 (lt_of_lt_of_le (mem_ball_zero_iff.1 hw.2) hr'r)⟩
      obtain ⟨ε, hε, hn⟩ := half_nbhd (lt_min ht₂ hr₀) (hΦc.mono hb') (hΦi.mono hb') (hΦd.mono hh')
        (fun w hw => hWH (hΦW (hh' hw))) fun u hu => by
          obtain ⟨y', hy'⟩ := hre u (Ioo_subset_Ioo (neg_le_neg hr'r) hr'r hu)
          rw [hy', Complex.ofReal_im]
      rw [hy] at hn
      refine ⟨ε, hε, fun w hw hwd => hsub₂ (image_mono (fun v hv => ?_) (hn w hw hwd))⟩
      exact ⟨hv.1, mem_ball_zero_iff.2 (lt_of_lt_of_le (mem_ball_zero_iff.1 hv.2) (min_le_left _ _))⟩
    have hyT : y ∉ Tset := fun h => hξQ (Or.inr (mem_iUnion₂.2 ⟨_, h, hξ, hHy⟩))
    refine ⟨y, hy, ?_, fun h => hyT (Or.inr h)⟩
    rw [hy]
    intro hyU
    obtain ⟨ε, hε, hn⟩ := hHy 1 one_pos
    -- no point of `K` of the half plane is near `y`
    have hfree : ∀ w ∈ K, w ∈ H → ¬‖w - y‖ < ε := by
      intro w hwK' hwH hwd
      obtain ⟨u, hu, e⟩ := hn w hwH hwd
      exact hWK w (e ▸ hg.2.mapsTo hu.1) hwK'
    have hnot : ∀ P : Set ℂ, P ⊆ K → (y : ℂ) ∉ closure (P ∩ H) := by
      intro P hP h
      obtain ⟨w, hw, hwd⟩ := Metric.mem_closure_iff.1 h ε hε
      rw [dist_comm, dist_eq_norm] at hwd
      exact hfree w (hP hw.1) hw.2 hwd
    rw [hU] at hyU
    rcases hyU with hyU | hyU
    · obtain ⟨i₂, hi₂⟩ := mem_iUnion.1 hyU
      have hiJ : (.inr (.inl i₂) : ι) ∈ J := (hJreal (.inr (.inl i₂)) y hi₂).2 hRJ
      refine hnot (L i₂) (hSK _ hiJ) (hLd i₂ _ hi₂ fun h => hyT (Or.inl ⟨i₂, (Complex.ofReal_inj.1 h).symm⟩))
    · obtain ⟨j₂, hj₂⟩ := mem_iUnion.1 hyU
      have hne₂ : (life (γ j₂) (z j₂) ∩ {s : ℝ | (s : EReal) ≤ t j₂}).Nonempty := by
        by_contra h
        rw [hRe j₂ h] at hj₂
        exact hj₂
      have hiJ : (.inr (.inr ⟨j₂, hne₂⟩) : ι) ∈ J := (hJreal (.inr (.inr ⟨j₂, hne₂⟩)) y hj₂).2 hRJ
      refine hnot (rpos (γ j₂) (z j₂) '' (life (γ j₂) (z j₂) ∩ {s : ℝ | (s : EReal) ≤ t j₂}))
        (subset_closure.trans (hSK _ hiJ)) (closure_mono ?_ hj₂)
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨mem_image_of_mem _ hs, (hG j₂).mem_H hs.1⟩
  · -- the arc is one of a boundary line
    right; right
    have hc : ∀ s ∈ Ioo (0 : ℝ) 1, c * s ∈ Ioo 0 c := fun s hs => ⟨mul_pos hβ.pos hs.1, by
      simpa using mul_lt_mul_of_pos_left hs.2 hβ.pos⟩
    have hτ : ∀ s ∈ Ioo (0 : ℝ) 1, c * s ∈ (B i₁).I ∧ (B i₁).pos (c * s) = z0 + (α i s)⁻¹ := by
      intro s hs
      refine ⟨?_, ?_⟩
      · rw [hBI]
        exact ⟨(hc s hs).1, lt_of_lt_of_le (hc s hs).2 hβ.le⟩
      · rw [hBpos, hβ.arc.read s hs, back_eq]
    refine ⟨i₁, chart (B i₁) _ (fun s => c * s) (continuousOn_const.mul continuousOn_id)
      (fun u _ v _ huv => mul_lt_mul_of_pos_left huv hβ.pos) hτ ⟨(hτ _ (hhv 0 h0I).1).1, ?_⟩⟩
    rw [hBpos]
    exact (hY _ (hc _ (hhv 0 h0I).1)).1
  · -- the arc is one of an interior line
    right; left
    have hτ : ∀ s ∈ Ioo (0 : ℝ) 1, b (f s) ∈ (A j).I ∧ (A j).pos (b (f s)) = z0 + (α i s)⁻¹ := by
      intro s hs
      have hl : b (f s) ∈ life (γ j) (z j) := hCl (hC.mem _)
      refine ⟨by rw [hAI]; exact hl, ?_⟩
      rw [hApos j hl, Ar.read s hs, back_eq]
    exact ⟨j, chart (A j) _ (fun s => b (f s)) (hC.cont.comp_continuousOn Ar.clock)
      (fun u hu v hv huv => hC.mono (Ar.mono hu hv huv)) hτ
      ⟨(hτ _ (hhv 0 h0I).1).1, hlt _ (hhv 0 h0I).1⟩⟩

/-- The statement at one sample point for stopped lines, at the component of `a`. -/
theorem core {p q : ℕ} (z0 : ℂ) (hz0H : z0 ∈ H) (L : Fin p → Set ℂ) (Y : Fin p → ℝ → ℂ) (T : Fin p → Set ℂ)
    (x : Fin p → ℝ) (γ : Fin q → Ray) (z : Fin q → ℂ) (t : Fin q → ℝ) (Jp : Finset ℝ) (A : Fin q → Passage)
    (B : Fin p → Passage) (hLc : ∀ i, IsClosed (L i)) (hLp : ∀ i, IsPreconnected (L i))
    (hLx : ∀ i, (x i : ℂ) ∈ L i) (hLd : ∀ i, ∀ y ∈ L i, y ≠ (x i : ℂ) → y ∈ closure (L i ∩ H))
    (hTL : ∀ i, T i ⊆ L i)
    (hlines : ∀ i, z0 ∉ L i → (L i).Subsingleton ∨ ∃ c β, LineData (Y i) z0 c β ∧
      (∀ u ∈ Ioo 0 c, Y i u ∈ T i) ∧ (fun w => (w - z0)⁻¹) '' L i ⊆ β '' Icc 0 1)
    (hll : ∀ i j, ∀ (c c' : ℝ) (β β' : ℝ → ℂ), LineData (Y i) z0 c β → LineData (Y j) z0 c' β' →
      (∀ u ∈ Ioo 0 c, Y i u ≠ z0) → Apart β β')
    (hrl : ∀ j i (a : ℝ → ℝ), Continuous a → StrictMono a → (∀ r, a r ∈ life (γ j) (z j)) →
      (∀ r, rpos (γ j) (z j) (a r) ≠ z0) → ∀ (α : ℝ → ℂ) (g : ℝ → ℝ),
      ArcOf α (fun r => (rpos (γ j) (z j) (a r) - z0)⁻¹) g →
      ∀ (c : ℝ) (β : ℝ → ℂ), LineData (Y i) z0 c β → Apart α β)
    (hG : ∀ j, Good (γ j) (z j)) (hzH : ∀ j, z j ∈ H)
    (hland : ∀ j, (∃ w : ℝ, Tendsto (rpos (γ j) (z j)) (late (life (γ j) (z j))) (𝓝 (w : ℂ))) ∨
      Tendsto (rpos (γ j) (z j)) (late (life (γ j) (z j))) (cobounded ℂ))
    (hpair : ∀ i j (a a' c c' : ℝ → ℝ) (A C : Set ℝ), Clock a a' A → Clock c c' C → A ⊆ life (γ i) (z i) →
      C ⊆ life (γ j) (z j) → PairRule (rpos (γ i) (z i) ∘ a) (rpos (γ j) (z j) ∘ c))
    (hAI : ∀ j, (A j).I = life (γ j) (z j))
    (hApos : ∀ j, EqOn (A j).pos (rpos (γ j) (z j)) (life (γ j) (z j)))
    (hBI : ∀ i, (B i).I = Ioo 0 1) (hBpos : ∀ i, (B i).pos = Y i) :
    let U := (⋃ i, L i) ∪ ⋃ j, closure ((A j).pos '' ((A j).I ∩ Iic (t j)))
    z0 ∈ H \ U →
      let V := connectedComponentIn (H \ U) z0
      ∀ a ∈ closure V ∩ (U ∪ range Complex.ofReal),
        CollarOneSided A (fun j => (A j).I ∩ Iio (t j)) B (fun i => {r ∈ (B i).I | (B i).pos r ∈ T i}) U Jp V
          (connectedComponentIn (connectedComponentIn (U ∪ range Complex.ofReal) a)ᶜ z0) := by
  intro U hz0U V a ha
  have e1 : ∀ u : ℝ, {s : ℝ | (s : EReal) ≤ (u : EReal)} = Iic u := fun u => Set.ext fun _ => EReal.coe_le_coe_iff
  have e2 : ∀ u : ℝ, {s : ℝ | (s : EReal) < (u : EReal)} = Iio u := fun u => Set.ext fun _ => EReal.coe_lt_coe_iff
  have hz0i : 0 < z0.im := hz0H
  set F := U ∪ range Complex.ofReal with hF
  have haK : a ∈ connectedComponentIn F a := mem_connectedComponentIn ha.2
  have h := core_gen z0 hz0H L Y T x γ z (fun j => (t j : EReal)) Jp A B hLc hLp hLx hLd hTL hlines hll hrl hG
    hzH hland hpair hAI hApos hBI hBpos
  simp only [e1, e2] at h
  refine h hz0U a ha _ haK (connectedComponentIn_subset _ _) (fun y hy => ?_) ?_ ?_
  · rw [connectedComponentIn_eq hy]
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn haK fun v hv h' => h'.2 hv
  · refine (isPreconnected_connectedComponentIn.image _ fun w hw => ?_).closure
    refine ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.2 fun e => ?_)).continuousWithinAt
    have hw0 : z0 ∈ F := by
      have e' : w = z0 := e
      exact e' ▸ connectedComponentIn_subset _ _ hw
    rcases hw0 with h0 | ⟨y, hy⟩
    · exact hz0U.2 h0
    · rw [← hy] at hz0i
      simp at hz0i

/-! ### The statement almost surely -/

/-- A flow line starts at its seed, its stretches are connected, and it spends no time interval on the real
line. -/
lemma ae_dense {κ : ℝ} {b : ℝ → ℝ} {jumps : Finset ℝ} {x θ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hη : InteractingSLE.IsFlowLine κ b jumps x θ P h η ζ) :
    ∀ᵐ ω ∂P, η ω 0 = x ∧ ∀ s : ℝ≥0∞, s ≤ ζ ω →
      IsPreconnected (η ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s}) ∧
      ∀ y ∈ closure (η ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s}), y ≠ (x : ℂ) →
        y ∈ closure (closure (η ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s}) ∩ H) := by
  obtain ⟨_, _, W, _, _, _, _, hcpl, htr⟩ := hη
  filter_upwards [hcpl.1.2.2.2.2, htr] with ω hp hω
  have h0 : η ω 0 = x := sub_eq_zero.1 hω.1
  refine ⟨h0, fun s hs => ?_⟩
  have hcont : ContinuousOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω} := by
    have e : η ω = fun t => (η ω t - x) + x := funext fun t => (sub_add_cancel _ _).symm
    rw [e]
    exact hω.2.1.add continuousOn_const
  refine ⟨?_, fun y hy hyx => ?_⟩
  · have hoc : Set.OrdConnected {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s} :=
      ⟨fun _ _ _ hv _ hw => le_trans (ENNReal.coe_le_coe.2 hw.2) hv⟩
    exact hoc.isPreconnected.image _ (hcont.mono fun u hu => le_trans hu hs)
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  set ε' := min ε (dist y x) with hε'
  have hε'0 : 0 < ε' := lt_min hε (dist_pos.2 hyx)
  obtain ⟨_, ⟨t, ht, rfl⟩, hyt⟩ := Metric.mem_closure_iff.1 hy ε' hε'0
  have htζ : (t : ℝ≥0∞) ≤ ζ ω := le_trans ht hs
  have ht0 : 0 < t := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h, h0] at hyt
    exact absurd hyt (not_lt.2 (min_le_right _ _))
  obtain ⟨d, hd, hd'⟩ := Metric.continuousWithinAt_iff.1 (hcont t htζ) (ε' - dist y (η ω t)) (sub_pos.2 hyt)
  set d' : ℝ≥0 := ⟨d / 2, (half_pos hd).le⟩ with hd'e
  have had : t - d' < t := tsub_lt_self ht0 (show (0 : ℝ) < d / 2 from half_pos hd)
  obtain ⟨u, hu, huH⟩ := InteractingSLE.Restart.IsGeneratingTrace.exists_mem_H_add hω hp.2.2.2.1 hp.1 had htζ
  have hus : (u : ℝ≥0∞) ≤ s := le_trans (ENNReal.coe_le_coe.2 hu.2.le) ht
  have hut : dist u t < d := by
    have h1 : t ≤ u + d' := tsub_le_iff_right.1 hu.1.le
    have h2 : (t : ℝ) ≤ u + d / 2 := by exact_mod_cast h1
    have h3 : (u : ℝ) ≤ t := by exact_mod_cast hu.2.le
    rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h3)]
    linarith
  have h4 := hd' (show u ∈ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ ω} from le_trans hus hs) hut
  refine ⟨η ω u, ⟨subset_closure (mem_image_of_mem _ hus), huH⟩, ?_⟩
  have h5 := dist_triangle y (η ω t) (η ω u)
  rw [dist_comm (η ω t)] at h5
  exact lt_of_lt_of_le (by linarith) (min_le_left _ _)

/-- **One-sided finiteness for several lines**, from the two statements about two lines. -/
theorem one_sided_ends_many_of (hcov : CoverShared) (hLP : LinePairFinite) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (hlaw : HasLawOn P h b.law)
    (x φ : Fin p → ℝ) (hgap : ∀ i i', NarrowGap (x i) (x i') (φ i) (φ i')) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ j, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z j) (θ j) h (γ j)) :
    ∀ᵐ ω ∂P, ∀ s : Fin p → ℝ≥0∞, (∀ i, s i ≤ ζ i ω) → ∀ t : Fin q → ℝ,
      let A := fun j => Passage.ray hWin (z j) (γ j ω) k (θ j)
      let B := fun i => boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))
      let U := (⋃ i, closure (η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s i})) ∪
        ⋃ j, closure ((A j).pos '' ((A j).I ∩ Iic (t j)))
      ∀ z₀ ∈ H \ U,
        let V := connectedComponentIn (H \ U) z₀
        ∀ a ∈ closure V ∩ (U ∪ range Complex.ofReal),
          CollarOneSided A (fun j => (A j).I ∩ Iio (t j)) B
            (fun i => {r ∈ (B i).I | (B i).pos r ∈ η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) < s i}}) U b.changes V
            (connectedComponentIn (connectedComponentIn (U ∪ range Complex.ofReal) a)ᶜ z₀) := by
  have hzH : ∀ j, z j ∈ H := fun j => (hγ j).1
  have hfine : ∀ᵐ ω ∂P, ∀ j, Lib.N28_2Fin.Fine (around hWin (z j)) (γ j ω) := ae_all_iff.2 fun j =>
    Lib.N28_2Fin.ae_fine Lib.N22_1Fin.n22_1_of Lib.N23_1Fin.n23_1 (Lib.N26_1Fin.flow_good k hk) hk.2
      (Lib.N43_1Fin.half_fits hb) (hγ j)
  have hland : ∀ᵐ ω ∂P, ∀ j, (∃ w : ℝ, Tendsto (rpos (γ j ω) (z j)) (late (life (γ j ω) (z j))) (𝓝 (w : ℂ))) ∨
      Tendsto (rpos (γ j ω) (z j)) (late (life (γ j ω) (z j))) (cobounded ℂ) := ae_all_iff.2 fun j =>
    ae_landing k hk b hb h hlaw (z j) (hzH j) (θ j) (γ j) (hγ j)
  have hrl : ∀ᵐ ω ∂P, ∀ j i, ∀ (z0 : ℂ) (a : ℝ → ℝ), Continuous a → StrictMono a →
      (∀ r, a r ∈ life (γ j ω) (z j)) → (∀ r, rpos (γ j ω) (z j) (a r) ≠ z0) → ∀ (α : ℝ → ℂ) (g : ℝ → ℝ),
      ArcOf α (fun r => (rpos (γ j ω) (z j) (a r) - z0)⁻¹) g → ∀ (c : ℝ) (β : ℝ → ℂ),
      LineData (boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))).pos z0 c β → Apart α β :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun i =>
      ae_apart_ray_line hcov P k (x i) (θ j) (φ i) (z j) hk b hb h hh hlaw (γ j) (hγ j) (η i) (ζ i) (hη i)
  have hdense := ae_all_iff.2 fun i => ae_dense (hη i)
  filter_upwards [ae_life k hk b hb h hlaw z θ γ hγ, hfine, hland, hrl, hdense,
    ae_line_arcs P k hk b hb h hh hlaw x φ η ζ hη, ae_apart_lines hLP P k hk b hb h hh hlaw x φ hgap η ζ hη]
    with ω hlife hf hl hr hd hla hll s hs t A B U z0 hz0
  have hx : ∀ i, (x i : ℂ) ∈ closure (η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s i}) := fun i =>
    subset_closure ⟨0, by simp, (hd i).1⟩
  refine core z0 hz0.1 (fun i => closure (η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s i}))
    (fun i => (B i).pos) (fun i => η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) < s i}) x (fun j => γ j ω) z t b.changes A B
    (fun _ => isClosed_closure) (fun i => ((hd i).2 (s i) (hs i)).1.closure) hx
    (fun i => ((hd i).2 (s i) (hs i)).2)
    (fun i => (image_mono (show {u : ℝ≥0 | (u : ℝ≥0∞) < s i} ⊆ {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s i} from
      fun _ hu => le_of_lt (α := ℝ≥0∞) hu)).trans subset_closure)
    (fun i hz => ?_) (fun i j => hll z0 hz0.1 i j) (fun j i => hr j i z0) hlife.1 hzH hl hlife.2
    (fun _ => rfl) (fun j s hs => (hf j).pos_eq hs) (fun _ => rfl) (fun _ => rfl) hz0
  rcases hla z0 hz0.1 i (s i) (hs i) hz with h1 | ⟨c, β, h1, h2, h3, -⟩
  · exact Or.inl h1
  · exact Or.inr ⟨c, β, h1, fun u hu => (h2 u hu).1, h3⟩

end IGBlueprint.PrintedIV.OneSidedAssembly
