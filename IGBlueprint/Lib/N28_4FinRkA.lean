import IGBlueprint.Lib.N29_1ContactBase
import IGBlueprint.Lib.N24_5Closed
import IGBlueprint.Lib.N28_4FinRule
import IGBlueprint.Lib.N28_4FinTwin
import IGBlueprint.S23

/-!
# Node 28.4: the contact rule of a conic pair, with proved inputs

The library's proof of 28.3 calls the frozen statements 21.2, 22.1, 23.1, 24.1, 24.5, 27.5 and 28.2.
The files `N28_4FinRkA`, `RkB`, `RkC` repeat the lemmas between those statements and 28.3 word for
word, with the sealed theorems in place of the first five and with the exact frozen 27.5 and 28.2 as
hypotheses.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N28_4Fin.Rk
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin

/-! From `N29_1C`. -/

section

open IGBlueprint.Lib.N29_1

open Set Filter Topology MeasureTheory

open IGBlueprint

theorem ae_logProps {p : Seed} (hp : p.good) (hq : p.q < 4) : ∀ᵐ e ∂p.rayLaw, LogProps e := by
  have hL := (N24_5.planeLaw_rayLaw hp).2.1
  have hT := (n20_1 p.q p.ρ p.μ hp.1 hp.2).2
  have hO := (IGBlueprint.n23_1 p hp hq).1
  filter_upwards [hL, hT, hO] with e he ht ho
  have hg := he.1
  exact {
    cont := N24_5.continuous_η_of_generated hg
    zero := (hg 0).1
    infty := N24_5.tendsto_cobounded_of_pt ht
    tip := fun t => ((hg t).2.2.2 t le_rfl).2.1
    ne := fun t => ((ho t).2.2 t le_rfl).1
    lift := fun T => (ho T).2.1 }

theorem ae_entrance_fst {p : Seed} (hp : p.good) {Q : PlaneRay → Prop}
    (h : ∀ᵐ e ∂p.rayLaw, Q e) : ∀ᵐ y ∂entrance p, Q y.1 := by
  rw [← N24_5.Closed.map_fst_entrance hp] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

variable {Ω : Type} [MeasurableSpace Ω]

/-- In a plane ray family each sampled ray is, almost surely, a deck index shift of a ray with
the regularity `LogProps` and with any further almost sure property `Q` of the entrance law. -/
theorem ae_sample_shift {ι : Type} [Countable ι] {p : Seed} {P : Measure Ω} {z : ι → ℂ}
    {θ : ι → ℝ} {h : Ω → Fld (Background.plane p.r).U} {γ : Ω → ι → Ray} (hp : p.good)
    (hg : RayFamily (Background.plane p.r) p P z θ h γ) {Q : PlaneRay → Prop}
    (hQ : ∀ᵐ e ∂p.rayLaw, Q e) :
    ∀ᵐ x ∂P, ∀ k, ∃ e : PlaneRay, Q e ∧ ∃ i : ℤ, γ x k = (e.addIndex i).sequence := by
  rw [ae_all_iff]
  intro k
  have hs := (hg.2.2.2.1 k).2.2
  have hU : (Background.plane p.r).U = ⊤ := rfl
  simp only [hU, if_true] at hs
  obtain ⟨e, hlaw, hal⟩ := hs
  have h1 : ∀ᵐ x ∂P, Q (e x) := by
    have := ae_entrance_fst hp hQ
    rw [← hlaw.2] at this
    exact ae_of_ae_map hlaw.1 this
  filter_upwards [h1, hal] with x hx hx'
  obtain ⟨i, -, hi⟩ := hx'
  exact ⟨e x, hx, i, hi⟩

/-- The `line` clause of node 29.1, given the continuity of the log tip for almost every ray. -/
theorem ae_isLine {ι : Type} [Countable ι] {p : Seed} {P : Measure Ω} {z : ι → ℂ}
    {θ : ι → ℝ} {h : Ω → Fld (Background.plane p.r).U} {γ : Ω → ι → Ray} (hp : p.good)
    (hq : p.q < 4) (hg : RayFamily (Background.plane p.r) p P z θ h γ)
    (hcont : ∀ᵐ e ∂p.rayLaw, Continuous e.tipLog) :
    ∀ᵐ x ∂P, ∀ k (φ : ℝ) (j : ℤ), IsLine (Passage.logLine ⊤ (γ x k) p φ j) := by
  have hQ : ∀ᵐ e ∂p.rayLaw, LogProps e ∧ Continuous e.tipLog := by
    filter_upwards [ae_logProps hp hq, hcont] with e h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [ae_sample_shift hp hg hQ] with x hx
  intro k φ j
  obtain ⟨e, ⟨he, hc⟩, i, hi⟩ := hx k
  rw [hi]
  exact isLine_logLine he hc i j p φ

end

/-! From `N29_1V`. -/

section

open IGBlueprint.Lib.N29_1

open Set Filter Topology Metric

open scoped NNReal Real

open IGBlueprint

variable {e : PlaneRay}

theorem ae_continuous_tipLog {p : Seed} (hp : p.good) (hq : p.q < 4) :
    ∀ᵐ e ∂p.rayLaw, Continuous e.tipLog := by
  have hL := (N24_5.planeLaw_rayLaw hp).2.1
  filter_upwards [hL, ae_logProps hp hq] with e he hl
  exact continuous_tipLog he.1 hl.ne

/-- **The `line` clause of node 29.1.** -/
theorem ae_isLine' {Ω : Type} [MeasurableSpace Ω] {ι : Type} [Countable ι] {p : Seed}
    {P : MeasureTheory.Measure Ω} {z : ι → ℂ} {θ : ι → ℝ} {h : Ω → Fld (Background.plane p.r).U}
    {γ : Ω → ι → Ray} (hp : p.good) (hq : p.q < 4)
    (hg : RayFamily (Background.plane p.r) p P z θ h γ) :
    ∀ᵐ x ∂P, ∀ k (φ : ℝ) (j : ℤ), IsLine (Passage.logLine ⊤ (γ x k) p φ j) :=
  ae_isLine hp hq hg (ae_continuous_tipLog hp hq)

end

/-! From `N29_1Fresh`. -/

section

open IGBlueprint.Lib.N29_1

open Set Filter Topology MeasureTheory

open IGBlueprint

variable {e : PlaneRay}

/-- **27.5 at the fresh contacts of a conic pair.** -/
theorem ae_localRule (h27 : Frozen27_5) {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → Fld (Background.plane p.r).U} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hq : p.q < 4)
    (hg : RayFamily (Background.plane p.r) p P (fun _ => 0) θ h γ) :
    ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ s t : ℝ,
      (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos s = (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos t →
      ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0).fresh s →
      ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0).fresh t →
      ∃ (O : Window) (F : Fld O), LocalRule p.q (fun _ => univ) F
        ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0)
        ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0) s t := by
  have := hg.2.1
  have hflow : flowing p.q := ⟨hp.1, hq⟩
  have H : ∀ᵐ x ∂P, ∀ bN : Fin 2 × ℤ, _ := ae_all_iff.2 fun bN : Fin 2 × ℤ =>
    h27 P p.q (sheetWin bN.1) (Background.plane p.r) (Background.plane p.r) p p
      (sheetAt bN.1 bN.2) (sheetAt bN.1 bN.2) (θ 0) (θ 1) h h (fun x => γ x 0) (fun x => γ x 1)
      hflow hg.2.1 (onSheet_conic hp hg 0 bN.1 bN.2) (onSheet_conic hp hg 1 bN.1 bN.2)
      (fun _ => univ) (typical_univ p.q)
  filter_upwards [H, ae_sample_shift hp hg (ae_logProps hp hq)] with x hx hS
  intro i j s t hst hfa hfb
  obtain ⟨e₀, he₀, k₀, hk₀⟩ := hS 0
  obtain ⟨e₁, he₁, k₁, hk₁⟩ := hS 1
  set w := (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos s
  have hw0 : Complex.exp w = Ray.atPoint ⊤ 0 (γ x 0) s := by
    simp only [w, hk₀]
    exact exp_logLine he₀ k₀ i p (θ 0) s
  have hw1 : Complex.exp w = Ray.atPoint ⊤ 0 (γ x 1) t := by
    rw [hst]
    simp only [hk₁]
    exact exp_logLine he₁ k₁ j p (θ 1) t
  have hne : Complex.exp w ≠ 0 := Complex.exp_ne_zero w
  obtain ⟨b, N, hmem, hlog⟩ := exists_sheet hne
  have hR := hx (b, N) rfl i j s t
  simp only [show (sheetAt b N).z = 0 from rfl, fromRay_plane] at hR
  refine ⟨sheetWin b, _, hR ⟨hfa, hfb, ?_⟩ ?_ ?_ ?_⟩
  · show Complex.exp w + 0 = Complex.exp ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos t) + 0
    rw [hst]
  · show Complex.exp w + 0 ∈ _
    rw [add_zero]
    exact hmem
  · show sheetLog b N (Ray.atPoint ⊤ 0 (γ x 0) s) =
      deck i (Ray.logPath (around (Background.plane p.r).U 0) (γ x 0) s)
    rw [← hw0, hlog]
    show w = deck i (Ray.logPath (around ⊤ 0) (γ x 0) s)
    rw [around_top_zero]
    rfl
  · show sheetLog b N (Ray.atPoint ⊤ 0 (γ x 1) t) =
      deck j (Ray.logPath (around (Background.plane p.r).U 0) (γ x 1) t)
    rw [← hw1, hlog, hst]
    show _ = deck j (Ray.logPath (around ⊤ 0) (γ x 1) t)
    rw [around_top_zero]
    rfl

end

/-! From `N29_1RestartFresh`. -/

section

open IGBlueprint.Lib.N29_1

open Filter Set Topology MeasureTheory

open scoped NNReal

open IGBlueprint

/-- In the injective-projection regime every sampled projected log passage has fresh visits,
so the fresh common-field rule applies throughout. -/
theorem ae_projected_fresh_of_injective_tips {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray} (hp : p.good) (hk : p.q < 4)
    (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ)
    (hinj : ∀ᵐ e ∂p.rayLaw, Function.Injective e.η) :
    ∀ᵐ ω ∂P, ∀ (k : Fin 2) (i : ℤ) (s : ℝ),
      ((Passage.logLine ⊤ (γ ω k) p (θ k) i).project 0).fresh s := by
  have hQ : ∀ᵐ e ∂p.rayLaw, LogProps e ∧ Function.Injective e.η := (ae_logProps hp hk).and hinj
  filter_upwards [ae_sample_shift hp hg hQ, ae_isLine' hp hk hg] with ω hS hL
  intro k i s
  obtain ⟨e, ⟨he, hi⟩, j, hγ⟩ := hS k
  let a := Passage.logLine ⊤ (γ ω k) p (θ k) i
  have hLa : IsLine a := hL k (θ k) i
  have hpos : (a.project 0).pos = e.η := by
    funext t
    change Complex.exp (a.pos t) + 0 = e.η t
    rw [add_zero]
    change Complex.exp ((Passage.logLine ⊤ (γ ω k) p (θ k) i).pos t) = _
    rw [hγ, exp_logLine he j i p (θ k) t, atPoint_sequence he.toTipProps j t]
  have hI : (a.project 0).I = univ := hLa.1
  have hlocal : (a.project 0).localArc s :=
    project_localArc_of_logSecants hLa.1 (properLine_of_isLine hLa) rfl 0 s
  have hc : Continuous (a.project 0).pos := hpos.symm ▸ he.cont
  have hzero : Tendsto (a.project 0).pos atBot (𝓝 0) := hpos.symm ▸ he.zero
  have hne : (a.project 0).pos s ≠ 0 := by rw [hpos]; exact he.ne s
  apply (fresh_iff_first_visit hI hc hzero hne hlocal).2
  intro t ht
  rw [hpos]
  exact fun h => ht.ne (hi h)

/-- The all-contact common-field rule in the injective-projection regime follows from the
fresh rule and the preceding freshness lemma. -/
theorem ae_localRule_of_injective_tips (h27 : Frozen27_5) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray} (hp : p.good) (hk : p.q < 4)
    (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ)
    (hinj : ∀ᵐ e ∂p.rayLaw, Function.Injective e.η) :
    ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ s t : ℝ,
      (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos s = (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos t →
      ∃ (O : Window) (F : Fld O), LocalRule p.q (fun _ => univ) F
        ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0)
        ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0) s t := by
  filter_upwards [ae_projected_fresh_of_injective_tips hp hk hg hinj, ae_localRule h27 hp hk hg] with x hf hr
  intro i j s t he
  exact hr i j s t he (hf 0 i s) (hf 1 j t)

end

/-! From `N29_1AllContacts`. -/

section

open IGBlueprint.Lib.N29_1

open Set Filter Topology MeasureTheory

open IGBlueprint

/-- Given the earlier two-visit rule in 28.2, the same countable sheet argument covers all
contacts in the touching regime. This includes visits that are not physically fresh. -/
theorem ae_localRule_of_return_node (h28 : Frozen28_2) {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → Fld (Background.plane p.r).U} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hq : p.q < 4) (hc : p.ρ < avoid p.q)
    (hg : RayFamily (Background.plane p.r) p P (fun _ => 0) θ h γ) :
    ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ s t : ℝ,
      (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos s = (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos t →
      ∃ (O : Window) (F : Fld O), LocalRule p.q (fun _ => univ) F
        ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0)
        ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0) s t := by
  have H : ∀ᵐ x ∂P, ∀ bN : Fin 2 × ℤ, _ := ae_all_iff.2 fun bN : Fin 2 × ℤ =>
    (h28 p hp hq hc).2 (Background.plane p.r) P θ h γ hg (sheetWin bN.1) (sheetAt bN.1 bN.2)
      le_top rfl (sheetAt_over bN.1 bN.2) (fun _ => univ) (typical_univ p.q)
  filter_upwards [H, ae_sample_shift hp hg (ae_logProps hp hq), ae_isLine' hp hq hg] with x hx hS hL
  intro i j s t hst
  have hLa := hL 0 (θ 0) i
  have hLb := hL 1 (θ 1) j
  have hfa := project_localArc_of_logSecants hLa.1 (properLine_of_isLine hLa) rfl (0 : ℂ) s
  have hfb := project_localArc_of_logSecants hLb.1 (properLine_of_isLine hLb) rfl (0 : ℂ) t
  obtain ⟨e₀, he₀, k₀, hk₀⟩ := hS 0
  obtain ⟨e₁, he₁, k₁, hk₁⟩ := hS 1
  set w := (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos s
  have hw0 : Complex.exp w = Ray.atPoint ⊤ 0 (γ x 0) s := by
    simp only [w, hk₀]
    exact exp_logLine he₀ k₀ i p (θ 0) s
  have hw1 : Complex.exp w = Ray.atPoint ⊤ 0 (γ x 1) t := by
    rw [hst]
    simp only [hk₁]
    exact exp_logLine he₁ k₁ j p (θ 1) t
  have hne : Complex.exp w ≠ 0 := Complex.exp_ne_zero w
  obtain ⟨b, N, hmem, hlog⟩ := exists_sheet hne
  have hR := hx (b, N) i j s t
  simp only [show (sheetAt b N).z = 0 from rfl, fromRay_plane] at hR
  refine ⟨sheetWin b, _, hR ⟨hfa, hfb, ?_⟩ ?_ ?_ ?_⟩
  · show Complex.exp w + 0 = Complex.exp ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos t) + 0
    rw [hst]
  · show Complex.exp w + 0 ∈ _
    rw [add_zero]
    exact hmem
  · show sheetLog b N (Ray.atPoint ⊤ 0 (γ x 0) s) =
      deck i (Ray.logPath (around (Background.plane p.r).U 0) (γ x 0) s)
    rw [← hw0, hlog]
    show w = deck i (Ray.logPath (around ⊤ 0) (γ x 0) s)
    rw [around_top_zero]
    rfl
  · show sheetLog b N (Ray.atPoint ⊤ 0 (γ x 1) t) =
      deck j (Ray.logPath (around (Background.plane p.r).U 0) (γ x 1) t)
    rw [← hw1, hlog, hst]
    show _ = deck j (Ray.logPath (around ⊤ 0) (γ x 1) t)
    rw [around_top_zero]
    rfl

end

/-! From `N29_1ContactBase`. -/

section

open IGBlueprint.Lib.N29_1

open Set Filter Topology MeasureTheory

open IGBlueprint

/-- The touching regime follows from the earlier return-contact rule, and in the
boundary-avoiding regime every projected visit is fresh. -/
theorem ae_localRule_all_contacts (h27 : Frozen27_5) (h28 : Frozen28_2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hq : p.q < 4) (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ) :
    ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ s t : ℝ,
      (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos s = (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos t →
      ∃ (O : Window) (F : Fld O), LocalRule p.q (fun _ => univ) F
        ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0)
        ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0) s t := by
  by_cases hρ : p.ρ < avoid p.q
  · exact ae_localRule_of_return_node h28 hp hq hρ hg
  · exact ae_localRule_of_injective_tips h27 hp hq hg (ae_injective_rayLaw_of_avoid hp hq (le_of_not_gt hρ))

end

end IGBlueprint.Lib.N28_4Fin.Rk
