import IGBlueprint.Lib.N8_2FinGerm

/-!
# Node 8.2: means as functions of a small state

`phi_state_tendsto`: started from two adjacent seeds, the mean of `F` seen from the state at time
`τ n → 0` tends to the mean of `F`, in mean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint IGBlueprint.Lib.StageMarkov InteractingSLE.LawUnique IGBlueprint.Lib.N2_1
open InteractingSLE.LP.ZeroOne (pathPast pathPast_le pathPast_mono measurable_coord_pathPast
  comap_pathPast_le killedPath map_killedPath_germ measurable_killedPath)
open IGBlueprint.Lib.StrongMarkov (cW ContStage continuous_cW measurableSet_contStage)

variable {K α β : ℝ} {y : ℝ × ℝ}

/-- Two marks at the state `z`. -/
def posn (z : ℝ × ℝ) : St 1 1 := (fun _ => -z.1, fun _ => z.2)

theorem measurable_posn : Measurable posn :=
  (measurable_pi_iff.2 fun _ => measurable_fst.neg).prodMk
    (measurable_pi_iff.2 fun _ => measurable_snd)

theorem posn_stt (t : ℝ≥0) (a : Stage) : stSt (U α β y) t a = posn (stt t a) := by
  refine Prod.ext ?_ ?_
  · funext i
    obtain ⟨i, hi⟩ := i
    obtain rfl : i = 0 := by simpa [U] using hi
    simp [stSt, startAt, posn, stt, Drive.left]
  · funext i
    obtain ⟨i, hi⟩ := i
    obtain rfl : i = 0 := by simpa [U] using hi
    simp [stSt, startAt, posn, stt, Drive.right]

theorem aesm_phi_Gp (hK : ordinary K) (hα : -2 < α) (hβ : -2 < β) (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2)
    {t : ℝ≥0} (ht : 0 < t) {F : Pth → ℝ} (hF : Measurable F) :
    AEStronglyMeasurable[Gp t] (fun a => phi K α β F (stt t a)) (stageLaw K (U α β y)) := by
  have hm : Measurable fun z : ℝ × ℝ => Qk K (U α β y) (posn z) :=
    (measurable_Qk hK.1 _).comp measurable_posn
  let κ : Kernel (ℝ × ℝ) Pth := ⟨_, hm⟩
  haveI : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, fun a => Qk_univ_le K _ _⟩
  have hs : StronglyMeasurable fun z : ℝ × ℝ => ∫ x, F x ∂κ z :=
    hF.stronglyMeasurable.integral_kernel
  refine ⟨fun a => ∫ x, F x ∂κ (stR y t a), hs.comp_measurable (measurable_stR y t), ?_⟩
  filter_upwards [ae_QK hK.1 hα hβ h1 h2 ht, stt_eq hK hα hβ h1 h2 t] with a ha he
  rw [← he]
  show phi K α β F (stt t a) = ∫ x, F x ∂Qk K (U α β y) (posn (stt t a))
  rw [← posn_stt (α := α) (β := β) (y := y)]
  exact (congrArg (fun μ : Measure Pth => ∫ x, F x ∂μ) ha.2.2).symm

theorem condExp_phi (hK : ordinary K) (hα : -2 < α) (hβ : -2 < β) (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2)
    {t : ℝ≥0} (ht : 0 < t) {F : Pth → ℝ} (hF : Measurable F) {C : ℝ} (hb : ∀ x, |F x| ≤ C) :
    (fun a => phi K α β F (stt t a)) =ᵐ[stageLaw K (U α β y)]
      (stageLaw K (U α β y))[fun a => F (sW t a) | Gp t] := by
  have hl := legal_U hα hβ h1 h2
  haveI := isProb_stage hK.1 hl.1
  have hsm := aesm_phi_Gp (y := y) hK hα hβ h1 h2 ht hF
  have hint : Integrable (fun a => phi K α β F (stt t a)) (stageLaw K (U α β y)) := by
    refine Integrable.of_bound (hsm.mono (Gp_le t)) C ?_
    filter_upwards [ae_QK hK.1 hα hβ h1 h2 ht] with a ha
    exact abs_phi_le hK.1 hb ha.1 ha.2.1
  refine ae_eq_condExp_of_forall_setIntegral_eq (Gp_le t)
    (Integrable.of_bound (hF.comp (measurable_sW t)).aestronglyMeasurable C
      (ae_of_all _ fun a => hb _)) (fun _ _ _ => hint.integrableOn) (fun B hB _ => ?_) hsm
  obtain ⟨B', hB', he⟩ := exists_past hK hl hB
  rw [setIntegral_congr_set he, setIntegral_congr_set he]
  exact (setIntegral_shf hK hα hβ h1 h2 ht hF hb hB').symm

/-- **The germ of two adjacent seeds is trivial.** -/
theorem germ_two (hK : ordinary K) (hα : -2 < α) (hβ : -2 < β) {τ : ℕ → ℝ≥0}
    (hτ : Tendsto τ atTop (𝓝 0)) {A : Set Stage} (hA : ∀ n, MeasurableSet[Gp (τ n)] A) :
    stageLaw K (U α β (0, 0)) A = 0 ∨ stageLaw K (U α β (0, 0)) A = 1 := by
  have hl : (U α β (0, 0)).legal := legal_U hα hβ le_rfl le_rfl
  have hw : U α β (0, 0) = Word.adjacent α β := by simp [U, Word.adjacent]
  have hAm : MeasurableSet A := Gp_le _ _ (hA 0)
  choose A₀ hA₀ hAe using hA
  set D : Set Pth := ⋂ N : ℕ, ⋃ M : ℕ, ⋃ (_ : N ≤ M), A₀ M with hD
  have hDm : ∀ t : ℝ≥0, 0 < t → MeasurableSet[pathPast t] D := by
    intro t ht
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hτ.eventually (eventually_le_nhds ht))
    have e : D = ⋂ N : ℕ, ⋃ M : ℕ, ⋃ (_ : max N M₀ ≤ M), A₀ M := by
      ext x
      simp only [hD, mem_iInter, mem_iUnion, exists_prop]
      constructor
      · intro h N
        exact h (max N M₀)
      · intro h N
        obtain ⟨M, hM, hx⟩ := h N
        exact ⟨M, (le_max_left _ _).trans hM, hx⟩
    rw [e]
    exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun M => MeasurableSet.iUnion fun hM =>
      pathPast_mono (hM₀ M ((le_max_right _ _).trans hM)) _ (hA₀ M)
  have hDA : ∀ a : Stage, cW a ∈ D ↔ a ∈ A := fun a => by
    have h : ∀ M, cW a ∈ A₀ M ↔ a ∈ A := fun M => by rw [← hAe M]; rfl
    simp only [hD, mem_iInter, mem_iUnion, exists_prop, h]
    exact ⟨fun h => (h 0).choose_spec.2, fun h N => ⟨N, le_rfl, h⟩⟩
  have hae := ae_cW hK hl
  have hS := isStageLaw_stageLaw hK.1 hl.1
  rw [hw] at hS hae ⊢
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hE⟩, -⟩, hXa, hlaw⟩ := hS
  haveI := hE.1
  have h2 := hE.2
  rw [N6_3.xL_adjacent, N6_3.xR_adjacent, N6_3.ρL_adjacent, N6_3.ρR_adjacent] at h2
  have h01 := map_killedPath_germ hK.1 hα hβ h2 hDm
  have hDm' : MeasurableSet D := pathPast_le 1 D (hDm 1 one_pos)
  have hKm := measurable_killedPath h2.2.1
  have key : stageLaw K (Word.adjacent α β) A = e.law.map (killedPath
      (fun t ω => ((Stage.toDrive ∘ X) ω).W t) (Drive.life ∘ (Stage.toDrive ∘ X))) D := by
    rw [Measure.map_apply hKm hDm']
    rw [← hlaw] at hae ⊢
    rw [Measure.map_apply hXm hAm]
    refine measure_congr ?_
    filter_upwards [ae_of_ae_map hXa hae] with ω hω
    refine propext ?_
    have e1 : killedPath (fun t ω => ((Stage.toDrive ∘ X) ω).W t)
        (Drive.life ∘ (Stage.toDrive ∘ X)) ω = cW (X ω) := by
      rw [hω.2.2.2.2.2.1]
      funext t
      have hζ : (Drive.life ∘ (Stage.toDrive ∘ X)) ω = ⊤ := hω.1
      have hζ' : (X ω).life = ⊤ := hω.1
      simp [killedPath, InteractingSLE.Sec7.killedProc, hζ']
    show X ω ∈ A ↔ killedPath _ _ ω ∈ D
    rw [e1, hDA]
  rwa [key]

theorem phi_eq (F : Pth → ℝ) (hF : Measurable F) :
    phi K α β F y = ∫ a, F a.W ∂stageLaw K (U α β y) :=
  integral_map measurable_drvOf.aemeasurable hF.aestronglyMeasurable

/-- **Means seen from a small state.** -/
theorem phi_state_tendsto (hK : ordinary K) (hα : -2 < α) (hβ : -2 < β) {τ : ℕ → ℝ≥0}
    (hτ0 : ∀ n, 0 < τ n) (hanti : Antitone τ) (hτ : Tendsto τ atTop (𝓝 0))
    {F : Pth → ℝ} (hF : Measurable F) {C : ℝ} (hb : ∀ x, |F x| ≤ C)
    (hc : Tendsto (fun n => ∫ a, |F (sW (τ n) a) - F a.W| ∂stageLaw K (U α β (0, 0))) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ a, |phi K α β F (stt (τ n) a) - phi K α β F (0, 0)|
      ∂stageLaw K (U α β (0, 0))) atTop (𝓝 0) := by
  have hl : (U α β (0, 0)).legal := legal_U hα hβ le_rfl le_rfl
  haveI := isProb_stage hK.1 hl.1
  set P := stageLaw K (U α β (0, 0)) with hP
  have hFW : Measurable fun a : Stage => F a.W := hF.comp measurable_drvOf
  have hFs : ∀ n, Measurable fun a : Stage => F (sW (τ n) a) := fun n =>
    hF.comp (measurable_sW (τ n))
  have hi : ∀ {f : Stage → ℝ}, Measurable f → (∀ a, |f a| ≤ C) → Integrable f P := fun hf hb' =>
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hb')
  have hlevy := levy_down (P := P) (𝒢 := fun n => Gp (τ n)) (fun n => Gp_le _)
    (fun n k h => Gp_mono (hanti h)) hFW (fun a => hb a.W)
    (fun A hA => germ_two hK hα hβ hτ hA)
  have hsum := hc.add hlevy
  rw [add_zero] at hsum
  refine squeeze_zero (fun n => integral_nonneg fun a => abs_nonneg _) (fun n => ?_) hsum
  have hce := condExp_phi (y := (0, 0)) hK hα hβ le_rfl le_rfl (hτ0 n) hF hb
  have hsub : P[fun a => F (sW (τ n) a) - F a.W | Gp (τ n)] =ᵐ[P]
      P[fun a => F (sW (τ n) a) | Gp (τ n)] - P[fun a => F a.W | Gp (τ n)] :=
    condExp_sub (hi (hFs n) fun a => hb _) (hi hFW fun a => hb _) _
  have hd1 : Integrable (P[fun a => F (sW (τ n) a) - F a.W | Gp (τ n)]) P := integrable_condExp
  have hd2 : Integrable (fun a => (P[fun a => F a.W | Gp (τ n)]) a - ∫ a, F a.W ∂P) P :=
    integrable_condExp.sub (integrable_const _)
  calc ∫ a, |phi K α β F (stt (τ n) a) - phi K α β F (0, 0)| ∂P
      ≤ ∫ a, (|(P[fun a => F (sW (τ n) a) - F a.W | Gp (τ n)]) a| +
          |(P[fun a => F a.W | Gp (τ n)]) a - ∫ a, F a.W ∂P|) ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun a => abs_nonneg _) (hd1.abs.add hd2.abs) ?_
        filter_upwards [hce, hsub] with a ha1 ha2
        have ha1' : phi K α β F (stt (τ n) a) = (P[fun a => F (sW (τ n) a) | Gp (τ n)]) a := ha1
        rw [ha1', phi_eq F hF, ha2, Pi.sub_apply]
        refine le_trans (le_of_eq ?_) (abs_add_le _ _)
        congr 1; ring
    _ = ∫ a, |(P[fun a => F (sW (τ n) a) - F a.W | Gp (τ n)]) a| ∂P +
          ∫ a, |(P[fun a => F a.W | Gp (τ n)]) a - ∫ a, F a.W ∂P| ∂P :=
        integral_add hd1.abs hd2.abs
    _ ≤ _ := by
        exact add_le_add (integral_abs_condExp_le _) le_rfl

end IGBlueprint.Lib.N8_2Fin
