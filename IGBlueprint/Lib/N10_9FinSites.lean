import IGBlueprint.Lib.N10_9FinCuts
import IGBlueprint.Lib.N10_9FinSp

/-!
# Node 10.9: one chord at many sites

`stage_clock`: the clock of the path of a stage. `bad_of`: a site without returns through its three crosscuts
whose pattern occurs is bad. `site_bound`: patterns at all prescribed sites have at most the product of small
probabilities.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_6PrefixStop
open IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.N10_8Fin
open IGBlueprint.Lib.N4_6ClosedHit (closedHit closedHit_valid)

local notation "I" => unitInterval

variable {k l r : ℝ} {w : Word}

/-- **The clock of the path of a stage.** -/
theorem stage_clock {a : Stage} (h : Full w a) : ∃ v : ℝ≥0 → I, StrictMono v ∧
    (∀ t, a.path.run (v t) = pt (a.η t)) ∧ ∀ u : I, (u : ℝ) < 1 → ∃ t, v t = u := by
  obtain ⟨φ, hφm, hφs, hφ0, hφ1, hrun, hlife⟩ :=
    N5_2Fin.path_clock h.facts.gen h.facts.simple (by rw [h.life]; simp)
  have key : ∀ x : ℝ≥0, a.fromTime (N4_5ZF.par x) = pt (a.η x) := fun x => by
    unfold Stage.fromTime
    rw [ite_eq_left (N4_5ZF.par_lt x)]
    congr 2
    show (((x : ℝ) / (1 + x)) / (1 - (x : ℝ) / (1 + x))).toNNReal = x
    have h0 : (0 : ℝ) < 1 + x := by positivity
    rw [show ((x : ℝ) / (1 + x)) / (1 - (x : ℝ) / (1 + x)) = x by field_simp; ring, Real.toNNReal_coe]
  have hr : ∀ t, a.path.run (φ (N4_5ZF.par t)) = pt (a.η t) := fun t => (hrun _).trans (key t)
  have hm : Monotone fun t => φ (N4_5ZF.par t) := fun x y hxy => hφm (by
    show (x : ℝ) / (1 + x) ≤ (y : ℝ) / (1 + y)
    have h4 : (x : ℝ) ≤ y := hxy
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith)
  refine ⟨fun t => φ (N4_5ZF.par t), hm.strictMono_of_injective fun x y e => ?_, hr, fun u hu => ?_⟩
  · have e' : φ (N4_5ZF.par x) = φ (N4_5ZF.par y) := e
    have h1 := hr x
    rw [e', hr y] at h1
    exact (h.inj (OnePoint.coe_injective h1)).symm
  · obtain ⟨u₀, rfl⟩ := hφs u
    obtain ⟨h1, -⟩ := hlife u₀ hu
    refine ⟨((u₀ : ℝ) / (1 - u₀)).toNNReal, ?_⟩
    show φ _ = φ u₀
    congr 1
    refine Subtype.ext ?_
    show ((((u₀ : ℝ) / (1 - u₀)).toNNReal : ℝ≥0) : ℝ) / (1 + (((u₀ : ℝ) / (1 - u₀)).toNNReal : ℝ≥0)) = u₀
    have h2 : 0 < 1 - (u₀ : ℝ) := by linarith
    rw [Real.coe_toNNReal _ (div_nonneg u₀.2.1 h2.le)]
    field_simp
    ring

/-- Without returns through a crosscut the path is low before and high after it. -/
theorem no_back {Φ : SphereMap} {β ℓ g : ℝ} {γ : ℝ → Sph} {b : Side → ℝ} (hC : CutAt Φ β ℓ γ b)
    {a : Stage} (ha : Full w a) (hc : N4_5I.Good a.path) (hn : ¬ Back Φ γ ℓ g a.path) :
    ∃ T : ℝ≥0, a ∈ ES (closedHit (tr γ)) ∧ τ (tr γ) a = T ∧ 0 < T ∧ pt (a.η T) ∈ tr γ ∧
      (∀ s < T, ¬ high (ℓ + g) (Φ (pt (a.η s)))) ∧ ∀ t, T < t → ¬ low (ℓ - g) (Φ (pt (a.η t))) := by
  obtain ⟨hs, h0, h1, htr, -⟩ := hc
  obtain ⟨v, hv, hrun, hsurj⟩ := stage_clock ha
  obtain ⟨t', ht', hm⟩ := hC.wc.hits (N1_2.continuousOn_run a.path) h0 h1 fun t ht => htr ⟨t, ht, rfl⟩
  have ht1 : t' < 1 := lt_of_le_of_ne ht'.2 fun e => hC.wc.ne_pole (by rw [e, h1] at hm; exact hm) rfl
  obtain ⟨T', hT'⟩ := hsurj ⟨t', ht'⟩ ht1
  have h2 : pt (a.η T') ∈ tr γ := by rw [← hrun, hT']; exact hm
  have hcl := hC.wc.closed
  have hES : a ∈ ES (closedHit (tr γ)) :=
    ES_of_lt_top ha.gd (((τ_lt hcl hC.wc.ne_zero ha (t := T' + 1)).2 ⟨T', by simp, h2⟩).trans ENNReal.coe_lt_top)
  obtain ⟨h3, h4, h5⟩ := hit_spec hcl hC.wc.ne_zero hES
  refine ⟨_, hES, τ_ES hcl hES, h3, h5, fun s hs' hh => hn (Or.inr ?_), fun t ht hl => hn (Or.inl ?_)⟩
  · refine late_of_early hs (v s).2 (v _).2 (hv hs') (by rw [hrun]; exact h5) ?_
    rw [rv_exch, low_exch, hrun]
    exact high_mono (by linarith) hh
  · exact ⟨v _, (v _).2, v t, (v t).2, hv ht, by rw [hrun]; exact h5, by rw [hrun]; exact hl⟩

/-- **A site without returns whose pattern occurs is bad.** -/
theorem bad_of {Φ : SphereMap} (hΦ : Zp Φ) {β h A A₁ A₂ g : ℝ} (hg : 0 < g) (hA : A + g ≤ A₁) (hA0 : 0 ≤ A)
    (hA₂ : A₁ + g ≤ A₂) {γ : Fin 3 → ℝ → Sph} {b : Fin 3 → Side → ℝ}
    (hC : ∀ κ, CutAt Φ β (h + lv A₁ A₂ κ) (γ κ) (b κ)) {O : Set Tr} (hO : IsOpen O)
    (hOA : ∀ x ∈ O, high (h - A) x.1 ∧ low (h + A) x.2.2) {a : Stage} (ha : Full w a) (hc : N4_5I.Good a.path)
    (hn : ∀ κ, ¬ Back Φ (γ κ) (h + lv A₁ A₂ κ) g a.path) (ho : Occ (Φ ∘ a.path.rep) O) :
    Bad Φ γ h A₁ A₂ g O a := by
  choose T hES hT hT0 hTm hlow hhigh using fun κ => no_back (hC κ) ha hc (hn κ)
  have l0 : lv A₁ A₂ 0 = -A₂ := rfl
  have l1 : lv A₁ A₂ 1 = -A₁ := rfl
  have l2 : lv A₁ A₂ 2 = A₁ := rfl
  have hle : ∀ κ, T κ ≤ T 2 := by
    intro κ
    by_contra h1
    have h2 := hlow κ (T 2) (not_le.1 h1)
    refine h2 (not_low_high ?_ ((hC 2).lev _ (hTm 2)).2)
    rw [l2]
    fin_cases κ
    · show h + lv A₁ A₂ 0 + g < _; rw [l0]; linarith
    · show h + lv A₁ A₂ 1 + g < _; rw [l1]; linarith
    · exact absurd h1 (not_not.2 le_rfl)
  refine ⟨fun κ => ⟨by rw [hT, hT]; exact_mod_cast hle κ, ?_⟩, ?_⟩
  · rintro ⟨s, u, t, -, hsu, hut, htT, hp⟩
    rw [hT κ] at htT
    have hs : s < T κ := (hsu.trans hut).trans_lt (ENNReal.coe_lt_coe.1 htT)
    exact hlow κ s hs ((mem_pl hΦ.cont (isOpen_hi _) (eta_mem ha _) (eta_mem ha _) (eta_mem ha _)).1 hp)
  · have h1 : Occ a.path.rep (pl Φ O) := by
      obtain ⟨s, u, t, h1, h2, h3⟩ := ho
      have hm := fun x => rep_mem hc.2.2.2.1 x
      exact ⟨s, u, t, h1, h2, (mem_pl hΦ.cont hO (hm s) (hm u) (hm t)).2 h3⟩
    obtain ⟨s, u, t, hsu, hut, hp⟩ := (occ_stage ha.facts.gen (isOpen_pl _ _)).1 h1
    have hv := (mem_pl hΦ.cont hO (eta_mem ha _) (eta_mem ha _) (eta_mem ha _)).1 hp
    obtain ⟨o1, o2⟩ := hOA _ hv
    refine ⟨s, u, t, ?_, hsu, hut, ?_, hp⟩
    · rw [hT 0, ENNReal.coe_lt_coe]
      by_contra h2
      rcases (not_lt.1 h2).lt_or_eq with h3 | h3
      · refine hlow 0 s h3 (high_mono ?_ o1)
        rw [l0]; linarith
      · refine ((hC 0).lev _ (hTm 0)).1 (high_mono ?_ (h3 ▸ o1))
        rw [l0]; linarith
    · rw [hT 2, ENNReal.coe_lt_coe]
      by_contra h2
      rcases (not_lt.1 h2).lt_or_eq with h3 | h3
      · refine hhigh 2 t h3 (low_mono ?_ o2)
        rw [l2]; linarith
      · refine ((hC 2).lev _ (hTm 2)).2 (low_mono ?_ (h3 ▸ o2))
        rw [l2]; linarith

/-- **An enumeration of separated sites in the order of the levels.** -/
theorem enum_sites {ι : Type*} (S : Finset ι) (h : ι → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Δ < |h i - h j|) (hne : S.Nonempty) : ∃ e : ℕ → ι,
      (∀ i < S.card, e i ∈ S) ∧ (∀ x ∈ S, ∃ i < S.card, e i = x) ∧
      ∀ i j, i < j → j < S.card → h (e i) + Δ < h (e j) := by
  classical
  have hinj : Set.InjOn h S := fun i hi j hj e => by
    by_contra hn
    have := hS i hi j hj hn
    rw [e, sub_self, abs_zero] at this
    linarith
  have hcard : (S.image h).card = S.card := Finset.card_image_of_injOn hinj
  set o := (S.image h).orderEmbOfFin hcard with ho
  have hm : ∀ i : Fin S.card, ∃ x ∈ S, h x = o i := fun i => by
    have h1 := (S.image h).orderEmbOfFin_mem hcard i
    exact Finset.mem_image.1 h1
  choose f hf hfo using hm
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨fun i => if hi : i < S.card then f ⟨i, hi⟩ else x₀, fun i hi => ?_, fun x hx => ?_, fun i j hij hj => ?_⟩
  · show (if hi : i < S.card then f ⟨i, hi⟩ else x₀) ∈ S
    rw [dite_eq_left hi]; exact hf _
  · have h1 : h x ∈ Set.range o := by
      rw [ho, Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 (Finset.mem_image_of_mem h hx)
    obtain ⟨i, hi⟩ := h1
    refine ⟨i, i.2, ?_⟩
    show (if hi : (i : ℕ) < S.card then f ⟨i, hi⟩ else x₀) = x
    rw [dite_eq_left i.2]
    exact hinj (hf _) hx ((hfo i).trans hi)
  · show h (if hi : i < S.card then f ⟨i, hi⟩ else x₀) + Δ < h (if hi : j < S.card then f ⟨j, hi⟩ else x₀)
    rw [dite_eq_left hj, dite_eq_left (hij.trans hj)]
    have h1 : o ⟨i, hij.trans hj⟩ < o ⟨j, hj⟩ := o.strictMono hij
    rw [← hfo, ← hfo] at h1
    have h2 := hS _ (hf ⟨i, hij.trans hj⟩) _ (hf ⟨j, hj⟩) fun e => by rw [e] at h1; exact lt_irrefl _ h1
    rw [abs_of_neg (by linarith)] at h2
    linarith

end IGBlueprint.Lib.N10_9Fin
