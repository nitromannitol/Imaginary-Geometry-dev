import IGBlueprint.Lib.N66_1FinCelRun
import IGBlueprint.Lib.N66_1FinCelInh

/-!
# Node 66.1, the cells: the data of a cell from its two sides

`flat_of`: a cell whose two sides have the local description `Edg` has the data of `RoundCell.inherits` (`Flat`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample)

variable {K : ℝ} {w : Word} {u : ℂ} {g : HField} {C : Set Sample} {s : Side} {P : Curve} {T : ℝ → Sph} {ρ : ℝ → ℝ}

theorem front_real {x : Sph} (h : x ≠ pole) : x ∈ frontier half ↔ x ∈ range realPt := by
  constructor
  · intro h2
    rcases N17_2Far.frontier_half_cases h2 with h3 | ⟨r, h3⟩
    · exact absurd h3 h
    · exact ⟨r, h3.symm⟩
  · rintro ⟨r, rfl⟩
    exact N17_2Far.pt_real_mem r

/-- The real coordinate of the image. -/
def yT (u : ℂ) (T : ℝ → Sph) (v : ℝ) : ℝ := (value (coverOut u (T v))).re

theorem yT_eq {v y : ℝ} (h : coverOut u (T v) = realPt y) : yT u T v = y := by unfold yT; rw [h]; exact Complex.ofReal_re y

theorem Rl.eq {v : ℝ} (h : Rl u T v) : coverOut u (T v) = realPt (yT u T v) := by obtain ⟨y, hy⟩ := h; rw [yT_eq hy.symm, hy]

theorem Edg.ycts (h : Edg K w u g C s P T ρ) {v : ℝ} (hv : 0 < v) : ContinuousAt (yT u T) v :=
  Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (g := value) (N59_2Fin.continuousAt_value' (h.ne v hv)) (h.ccts.continuousAt (Ioi_mem_nhds hv)))

section
variable (h : Edg K w u g C s P T ρ) (hu : u ∈ H) (hK : 4 < K) (hw : w.branching K) {J : Set ℝ} (hJ : ∀ v, v ∈ J ↔ 0 < v ∧ ∀ᶠ r in 𝓝 v, Rl u T r)
include h hu hK hw hJ

theorem Edg.ends_fin : (ends J).Finite := by
  have key : ∀ e ∈ ends J, 0 < e ∧ Rl u T e ∧ yT u T e ∈ (w.outerSteps K).changes ∧ s.sign * lapOf (T e) ∈ Ioo (-1 : ℝ) 0 := by
    rintro e ⟨he, heJ, a, ha, hae, hsub⟩
    have hr : ∀ v ∈ Ioo ((a + e) / 2) e, Rl u T v := fun v hv => ((hJ v).1 (hsub ⟨by linarith [hv.1], hv.2⟩)).2.self_of_nhds
    have h1 : Rl u T e := by
      refine (front_real (h.ne e he)).1 (isClosed_frontier.mem_of_tendsto (b := 𝓝[<] e) ((h.ccts.continuousAt (Ioi_mem_nhds he)).tendsto.mono_left nhdsWithin_le_nhds) ?_)
      filter_upwards [Ioo_mem_nhdsLT (show (a + e) / 2 < e by linarith)] with v hv
      exact (front_real (h.ne v (by linarith [hv.1]))).2 (hr v hv)
    exact ⟨he, h1, h.at_end hu hK hw (by linarith) (by linarith) hr (fun hn => heJ ((hJ e).2 ⟨he, hn⟩)) h1.eq⟩
  refine Set.Finite.of_finite_image (f := yT u T) ((Finset.finite_toSet (w.outerSteps K).changes).subset ?_) fun e he e' he' hee => ?_
  · rintro _ ⟨e, he, rfl⟩; exact (key e he).2.2.1
  · obtain ⟨h1, h2, -, h4⟩ := key e he
    obtain ⟨h1', h2', -, h4'⟩ := key e' he'
    exact h.once hu h1 h1' h2.eq (h2'.eq.trans (by rw [hee])) h4 h4'

theorem Edg.pre : {v ∈ J | yT u T v ∈ (w.outerSteps K).changes}.Finite := by
  refine Set.Finite.of_finite_image (f := yT u T) ((Finset.finite_toSet (w.outerSteps K).changes).subset ?_) fun e he e' he' hee => ?_
  · rintro _ ⟨e, he, rfl⟩; exact he.2
  · obtain ⟨h1, h2⟩ := (hJ e).1 he.1
    obtain ⟨h1', h2'⟩ := (hJ e').1 he'.1
    have h3 := h2.self_of_nhds.eq
    have h3' := h2'.self_of_nhds.eq
    exact h.once hu h1 h1' h3 (h3'.trans (by rw [hee])) (h.inside hK hw h1 h2 h3).1 (h.inside hK hw h1' h2' h3').1

end

theorem sgn_tend (s : Side) (v : ℝ) : Tendsto (fun x => s.sign * x) (𝓝 (s.sign * v)) (𝓝 v) := by
  have h1 : Continuous fun x : ℝ => s.sign * x := by fun_prop
  have h2 := h1.tendsto (s.sign * v)
  have h3 : s.sign * (s.sign * v) = v := by cases s <;> simp [Side.sign]
  rwa [h3] at h2

theorem sgn_sq (s : Side) (x : ℝ) : s.sign * (s.sign * x) = x := by cases s <;> simp [Side.sign]

/-- **The two sides give the pieces of the cell.** -/
theorem flat_of {d : RoundCell} (hu : u ∈ H) (hK : 4 < K) (hw : w.branching K) {P : Side → Curve} {T : Side → ℝ → Sph} {ρ : Side → ℝ → ℝ}
    (h : ∀ s, Edg K w u g C s (P s) (T s) (ρ s)) (hT : ∀ s, ∀ v > 0, d.chart u (realPt (s.sign * v)) = coverOut u (T s v)) : Flat d K w u := by
  set j := d.genuine u with hj
  have hjo : IsOpen j := isOpen_interior
  set J : Side → Set ℝ := fun s => (fun v => s.sign * v) ⁻¹' j ∩ Ioi 0 with hJ
  have hs0 : ∀ s : Side, s.sign ≠ 0 := fun s => by cases s <;> simp [Side.sign]
  have hJo : ∀ s, IsOpen (J s) := fun s => (hjo.preimage (continuous_const.mul continuous_id)).inter isOpen_Ioi
  have hiff : ∀ s v, v ∈ J s ↔ 0 < v ∧ ∀ᶠ r in 𝓝 v, Rl u (T s) r := fun s v => by
    have e : ∀ r > 0, (d.chart u (realPt (s.sign * r)) ∈ frontier half ↔ Rl u (T s) r) := fun r hr => by
      rw [hT s r hr]; exact front_real ((h s).ne r hr)
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      filter_upwards [(hJo s).mem_nhds ⟨h1, h2⟩] with r hr
      have h3 : s.sign * r ∈ {x : ℝ | d.chart u (realPt x) ∈ frontier half} := interior_subset hr.1
      exact (e r hr.2).1 h3
    · rintro ⟨h1, h2⟩
      refine ⟨mem_interior_iff_mem_nhds.2 ?_, h1⟩
      have h3 := sgn_tend s v
      filter_upwards [h3.eventually h2, h3.eventually (Ioi_mem_nhds h1)] with x hx hx0
      have := (e _ hx0).2 hx
      rwa [sgn_sq] at this
  have hray : ∀ x : ℝ, x ≠ 0 → ∃ s : Side, ∃ v > 0, x = s.sign * v := fun x hx => by
    obtain ⟨s, hs⟩ := N9_3Fin.sign_pos_or hx
    exact ⟨s, s.sign * x, hs, (sgn_sq s x).symm⟩
  have hyT : ∀ s, ∀ v > 0, yOf d u (s.sign * v) = yT u (T s) v := fun s v hv => by unfold yOf yT; rw [hT s v hv]
  have hun : ∀ {S : Side → Set ℝ}, (∀ s, (S s).Finite) → ({0} ∪ ⋃ s, (fun v => s.sign * v) '' S s).Finite := fun hS =>
    (finite_singleton _).union (finite_iUnion fun s => (hS s).image _)
  refine ⟨(hun fun s => frontier_fin (hJo s) ((h s).ends_fin hu hK hw (hiff s))).subset fun x hx => ?_, fun x hx h0 => ?_, fun s x hs hx hy => ?_,
    (hun fun s => (h s).pre hu hK hw (hiff s)).subset fun x hx => ?_⟩
  · by_cases h0 : x = 0
    · exact Or.inl h0
    obtain ⟨s, v, hv, rfl⟩ := hray x h0
    refine Or.inr (mem_iUnion.2 ⟨s, v, ⟨?_, hv⟩, rfl⟩)
    have h1 : v ∈ (fun v => s.sign * v) ⁻¹' frontier j := hx
    rw [show (fun v => s.sign * v) ⁻¹' frontier j = frontier ((fun v => s.sign * v) ⁻¹' j) from (Homeomorph.mulLeft₀ s.sign (hs0 s)).preimage_frontier j] at h1
    have h2 : frontier (J s) ∩ Ioi 0 = frontier ((fun v => s.sign * v) ⁻¹' j) ∩ Ioi 0 := frontier_inter_open_inter isOpen_Ioi
    exact (h2.symm.subset ⟨h1, hv⟩).1
  · obtain ⟨s, v, hv, rfl⟩ := hray x h0
    have h3 := sgn_tend s v
    show Tendsto _ _ (𝓝 _)
    rw [hyT s v hv]
    refine (((h s).ycts hv).tendsto.comp h3).congr' ?_
    filter_upwards [h3.eventually (show ∀ᶠ r in 𝓝 v, 0 < r from Ioi_mem_nhds hv)] with x hx
    show yT u (T s) (s.sign * x) = _
    rw [← hyT s _ hx, sgn_sq]
  · have hv : 0 < s.sign * x := hs
    have hx' : s.sign * x ∈ J s := ⟨by show s.sign * (s.sign * x) ∈ j; rwa [sgn_sq], hv⟩
    have h1 := ((hiff s _).1 hx').2
    have h2 := ((h s).inside hK hw hv h1 h1.self_of_nhds.eq).2
    rw [← hyT s _ hv, sgn_sq] at h2
    exact h2 hy
  · by_cases h0 : x = 0
    · exact Or.inl h0
    obtain ⟨s, v, hv, rfl⟩ := hray x h0
    exact Or.inr (mem_iUnion.2 ⟨s, v, ⟨⟨hx.1, hv⟩, by rw [← hyT s v hv]; exact hx.2⟩, rfl⟩)

end IGBlueprint.Lib.N66_1Fin
