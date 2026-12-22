import IGBlueprint.Lib.N28_2BridgeDefs
import IGBlueprint.Lib.N25_1Seeds
import IGBlueprint.Lib.N29_1Fresh
import IGBlueprint.Lib.N27_1_ProjectLocal
import IGBlueprint.Lib.N27_1LiveSecants
import IGBlueprint.Lib.N27_1LiftInj
import IGBlueprint.Lib.N28_1_NextExterior

/-! Almost every whole-plane ray has the regularity which the bridge of node 28.2 uses. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint.Lib.N27_1.LiftInj

/-- Two continuous logarithms of one path differ by a fixed number of turns. -/
theorem lift_const {J : Set ℝ} (hJ : IsPreconnected J) {f g : ℝ → ℂ} (hf : ContinuousOn f J)
    (hg : ContinuousOn g J) (h : ∀ q ∈ J, Complex.exp (f q) = Complex.exp (g q)) :
    ∃ n : ℤ, ∀ q ∈ J, f q = deck n (g q) := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · exact ⟨0, fun q hq => absurd hq (notMem_empty q)⟩
  have hn : ∀ q ∈ J, ∃ n : ℤ, f q - g q = n * (2 * π * Complex.I) := fun q hq =>
    exists_int_of_exp_eq (h q hq) rfl
  set d : ℝ → ℝ := fun q => (f q - g q).im / (2 * π) with hd
  have hdc : ContinuousOn d J :=
    (Complex.continuous_im.comp_continuousOn (hf.sub hg)).div_const _
  have hval : ∀ q ∈ J, ∀ n : ℤ, f q - g q = n * (2 * π * Complex.I) → d q = n := by
    intro q _ n h1
    simp only [hd]
    rw [h1, im_int_mul]
  have hint : MapsTo d J (range ((↑) : ℤ → ℝ)) := fun q hq => by
    obtain ⟨n, h1⟩ := hn q hq
    exact ⟨n, (hval q hq n h1).symm⟩
  have hdisc : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.toIsEmbedding.toIsInducing.isDiscrete_range
  obtain ⟨n₀, h₀⟩ := hn q₀ hq₀
  refine ⟨n₀, fun q hq => ?_⟩
  obtain ⟨n, h1⟩ := hn q hq
  have h2 : (n : ℝ) = n₀ := by
    rw [← hval q hq n h1, ← hval q₀ hq₀ n₀ h₀]
    exact hJ.constant_of_mapsTo hdisc hdc hint hq hq₀
  have h3 : (n : ℂ) = n₀ := by exact_mod_cast h2
  have h4 : f q = g q + n₀ * (2 * π * Complex.I) := by
    rw [← h3, ← h1]; ring
  rw [h4]
  simp only [deck, fullTurn]
  push_cast
  ring

/-- A point adherent to the unbounded component and outside it lies on the set. -/
theorem mem_of_adherent {K : Set ℂ} {x : Sph} (h : x ∈ closure (unboundedComp K))
    (hx : x ∉ unboundedComp K) : x ∈ pt '' K := by
  by_contra hK
  have h1 : IsPreconnected (insert x (unboundedComp K)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset h subset_closure)
  have h2 : insert x (unboundedComp K) ⊆ (pt '' K)ᶜ :=
    insert_subset hK (N21_3.unboundedComp_subset K)
  exact hx (h1.subset_connectedComponentIn
    (mem_insert_of_mem _ (N21_3.pole_mem_unboundedComp K)) h2 (mem_insert _ _))

theorem loop_of_generated {a : PlaneRay} (hg : a.generated) {u t y : ℝ} (hc : a.closes u t)
    (hy : t < y) (h : a.η y ∈ a.η '' Iic t) : a.η y ∈ a.η '' Icc u t := by
  have hd : a.domain t = unboundedComp (a.η '' Icc u t) := hc.2.2.2.2.2
  have h1 := N28_1NextExterior.tip_in_old_closure hg hy.le
  have h2 : pt (a.η y) ∉ a.domain t := fun h' =>
    N21_3.unboundedComp_subset _ h' (mem_image_of_mem pt (mem_insert_of_mem _ h))
  rw [hd] at h1 h2
  obtain ⟨w, hw, hwy⟩ := mem_of_adherent h1 h2
  rwa [OnePoint.coe_injective hwy] at hw

theorem planeReg_of {p : Seed} {x : PlanePair p} (hg : x.1.generated)
    (hl : N29_1.LogProps x.1) (hc : Continuous x.1.tipLog) (hη : Continuous x.1.η) :
    PlaneReg p x := by
  have hexp : ∀ s, Complex.exp (x.1.tipLog s) = x.1.η s := fun s =>
    N29_1.exp_tipLog (hl.tip s) (hl.ne s)
  have hpt : ∀ (i : ℤ) (s : ℝ), Ray.atPoint ⊤ 0 (x.1.addIndex i).sequence s = x.1.η s :=
    fun i s => N29_1.atPoint_sequence hl.toTipProps i s
  refine ⟨hη, (hg 0).1, hl.ne, hpt, fun i j => ?_, fun u t h y hy h' =>
    loop_of_generated hg h hy h', fun i O l hz hov v w _ hm => ?_⟩
  · have e : strand p x i j =
        (Passage.logLine ⊤ (x.1.addIndex i).sequence p 0 j).project 0 := by
      unfold strand Passage.fromRay
      rw [N29_1.around_top_zero]
    set a := Passage.logLine ⊤ (x.1.addIndex i).sequence p 0 j with ha
    have hI : a.I = univ := N29_1.logLine_I hl.toTipProps i j p 0
    have hpos : a.pos = deck (i + j) ∘ x.1.tipLog :=
      N29_1.logLine_pos hl.toTipProps i j ⊤ rfl p 0
    have hac : Continuous a.pos := by
      rw [hpos]
      change Continuous fun s => x.1.tipLog s + fullTurn * ((i + j : ℤ) : ℂ) * Complex.I
      exact hc.add continuous_const
    have hinj : InjOn a.pos a.I := by
      rw [hpos]
      intro s _ t _ h
      exact N29_1.injective_tipLog hl hc (add_right_cancel
        (show x.1.tipLog s + fullTurn * ((i + j : ℤ) : ℂ) * Complex.I =
          x.1.tipLog t + fullTurn * ((i + j : ℤ) : ℂ) * Complex.I from h))
    have hlo : Tendsto (Complex.re ∘ a.pos) atBot atBot := by
      have h1 : Complex.re ∘ a.pos = Complex.re ∘ x.1.tipLog := by
        rw [hpos]
        funext s
        exact N29_1.re_deck _ _
      rw [h1]
      exact N29_1.tendsto_re_tipLog_atBot hl
    have hIo : IsOpen a.I := by rw [hI]; exact isOpen_univ
    have hIne : a.I.Nonempty := by rw [hI]; exact univ_nonempty
    have hId : ∀ t ∈ a.I, Iic t ⊆ a.I := fun t _ => by rw [hI]; exact subset_univ _
    rw [e]
    refine ⟨hI, ?_, fun s => ?_⟩
    · funext s
      change Complex.exp (a.pos s) + 0 = x.1.η s
      rw [hpos, add_zero, Function.comp_apply, N29_1.exp_deck, hexp]
    · exact N27_1.ProjectLocal hIo hac.continuousOn hinj
        (N27_1.LiveSecants.logSecants_spec_of hIo hIne hId hac.continuousOn hinj hlo).1 0
        (by rw [hI]; exact mem_univ s)
  · obtain ⟨n, hn⟩ := lift_const (isPreconnected_Icc (a := v) (b := w))
      (hov.1.continuousOn.comp hη.continuousOn hm) hc.continuousOn (fun q hq => by
        rw [Function.comp_apply, hov.2 _ (hm hq), hz, sub_zero, hexp])
    refine ⟨n - i, fun q hq => ?_⟩
    change l.log (Ray.atPoint ⊤ l.z _ q) = deck (n - i) (Ray.logPath (around ⊤ l.z) _ q)
    rw [hz, hpt, N29_1.around_top_zero, N29_1.logPath_sequence hl.toTipProps, N29_1.deck_deck,
      add_sub_cancel]
    exact hn q hq

theorem plane_reg {p : Seed} (hp : p.good) (hk : p.q < 4) :
    ∀ᵐ x ∂entrance p, PlaneReg p x := by
  have hEnt : ∀ᵐ q ∂entrance p, q.1.canonical := (N24_5.isEntrance hp).2.2.1
  have hsrc : ∀ᵐ a ∂p.rayLaw, N29_1.LogProps a ∧ Continuous a.tipLog :=
    (N29_1.ae_logProps hp hk).and (N29_1.ae_continuous_tipLog hp hk)
  have hent : ∀ᵐ q ∂entrance p, N29_1.LogProps q.1 ∧ Continuous q.1.tipLog :=
    ae_of_ae_map (p := fun a : PlaneRay => N29_1.LogProps a ∧ Continuous a.tipLog)
      measurable_fst.aemeasurable (by rw [N24_5.map_fst_entrance hp]; exact hsrc)
  filter_upwards [hEnt, hent] with x hx hxl
  have hg : x.1.generated := fun T => (hx.2 T).1
  exact planeReg_of hg hxl.1 hxl.2 (N20_0.continuous_of_generated hg).2

end IGBlueprint.Lib.N28_2
